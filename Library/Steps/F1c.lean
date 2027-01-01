/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.Gamma
public import Library.Steps.E1
public import Library.Steps.E3a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F1C

open F16

/-- (γ, λ_b) = 0 for all b ∈ S}` spans a space of dimension `n - |S|`, `n = |B|`; written without
subtraction as `dim span Φ_S + |S| = n`. -/
def UNIT_F1C : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool), ∀ S ∈ gammaC χ,
      Module.finrank ℝ (Submodule.span ℝ
        {γ : B →₀ ℝ | γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP χ e b) = 0}) + S.card =
        Fintype.card B

end F1C

namespace HXF1CAux

open F16

section Main

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `Φ_S` written with the sign form: -/
def Phi (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ ∀ b ∈ S, F26.epsForm χ.colour b γ = 0}

theorem formP_neg_right (x y : B →₀ ℝ) : E1.formP M x (-y) = -E1.formP M x y := by
  rw [HXE1Aux.fsymm, HXE1Aux.formP_neg, HXE1Aux.fsymm]

theorem pair_eps (χ : Bicolouring cs) (b γ : B →₀ ℝ) :
    E1.formP M γ (E1.lamP χ true b) = F26.epsForm χ.colour b γ := by
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair]
  unfold F26.epsForm
  refine Finset.sum_congr rfl ?_
  intro k _
  split_ifs <;> ring

theorem pair_iff (χ : Bicolouring cs) (e : Bool) (b γ : B →₀ ℝ) :
    E1.formP M γ (E1.lamP χ e b) = 0 ↔ F26.epsForm χ.colour b γ = 0 := by
  cases e
  · have h := HXE1Aux.lamP_not χ true b
    simp only [Bool.not_true] at h
    rw [h, formP_neg_right, neg_eq_zero, pair_eps]
  · rw [pair_eps]

theorem phi_iff (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (γ : B →₀ ℝ) :
    γ ∈ Phi χ S ↔ γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP χ e b) = 0 := by
  unfold Phi
  simp only [Set.mem_ofPred_eq, pair_iff]

theorem set_eq (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) :
    {γ : B →₀ ℝ | γ ∈ roots cs ∧ ∀ b ∈ S, E1.formP M γ (E1.lamP χ e b) = 0} = Phi χ S := by
  ext γ
  rw [phi_iff χ e]
  rfl

theorem root_act (g : W) {γ : B →₀ ℝ} (h : γ ∈ roots cs) :
    F16.CoxeterSystem.geometricRepresentation cs g γ ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨g * w, i, F16.Glue.geometricRepresentation_mul_apply cs g w _⟩

theorem simple_root (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩

theorem aPos_root {a : B →₀ ℝ} (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rcases (F16.CpfApi.mem_aPos cs a).1 ha with h | ⟨k, rfl⟩
  · exact h.1
  · exact (F16.Glue.neg_mem_roots_iff cs _).2 (simple_root k)

theorem span_roots : Submodule.span ℝ (roots cs) = ⊤ := by
  rw [eq_top_iff, ← (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  rw [Finsupp.coe_basisSingleOne]
  exact simple_root i

theorem phi_empty (χ : Bicolouring cs) : Phi χ ∅ = roots cs := by
  ext γ
  simp [Phi]

theorem invol (χ : Bicolouring cs) (d : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod d)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod d) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, F49.BaseApi.prod_mul_self16,
    F16.Glue.geometricRepresentation_one_apply]

theorem tau_lin (χ : Bicolouring cs) (d : Bool) {b : B →₀ ℝ} (hb : ∀ j, b ≠ -simpleRoot j) :
    F49.tauC χ d b = F16.CoxeterSystem.geometricRepresentation cs (χ.prod d) b := by
  unfold F49.tauC
  rw [if_neg]
  rintro ⟨j, -, hj⟩
  exact hb j hj

open Classical in
theorem tau_phi (χ : Bicolouring cs) (d : Bool) (S : Finset (B →₀ ℝ)) (hno : ∀ j, -simpleRoot j ∉ S)
    (γ : B →₀ ℝ) :
    γ ∈ Phi χ (S.image (F49.tauC χ d)) ↔
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!d)) γ ∈ Phi χ S := by
  rw [phi_iff χ d, phi_iff χ d]
  have hr : γ ∈ roots cs ↔ F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!d)) γ ∈ roots cs := by
    constructor
    · exact root_act _
    · intro h
      have h2 := root_act (cs := cs) (χ.prod (!d)) h
      rwa [invol] at h2
  have hp : ∀ b ∈ S, (E1.formP M γ (E1.lamP χ d (F49.tauC χ d b)) = 0 ↔
      E1.formP M (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!d)) γ) (E1.lamP χ d b) = 0) := by
    intro b hb
    have hb' : ∀ j, b ≠ -simpleRoot j := fun j h => hno j (h ▸ hb)
    rw [tau_lin χ d hb', HXE1Aux.lam_cJ χ d b, formP_neg_right, neg_eq_zero,
      ← HXE1Aux.form_inv cs _ (F49.BaseApi.prod_mul_self16 cs χ (!d))]
  rw [hr]
  apply and_congr_right
  intro _
  constructor
  · intro h b hb
    exact (hp b hb).1 (h _ (Finset.mem_image_of_mem _ hb))
  · intro h b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    exact (hp b hb).2 (h b hb)

open Classical in
theorem tau_step (χ : Bicolouring cs) (d : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ gammaC χ)
    (hno : ∀ j, -simpleRoot j ∉ S) :
    S.image (F49.tauC χ d) ∈ gammaC χ ∧ (S.image (F49.tauC χ d)).card = S.card ∧
      Module.finrank ℝ (Submodule.span ℝ (Phi χ (S.image (F49.tauC χ d)))) =
        Module.finrank ℝ (Submodule.span ℝ (Phi χ S)) := by
  have hsub := F60.Gamma.subset_aPos_of_mem_gammaC hS
  have hinj : Set.InjOn (F49.tauC χ d) S := fun a ha b hb h =>
    by_contra (fun hab => HXE3AAux.tau_ne χ d (hsub ha) (hsub hb) hab h)
  refine ⟨?_, Finset.card_image_of_injOn hinj, ?_⟩
  · rw [F16.CpfApi.mem_gammaC_iff] at hS ⊢
    obtain ⟨_, hc⟩ := hS
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact HXE3AAux.tau_mem χ d (hsub ha)
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact (HXE3AAux.tau_compat χ d (hsub ha) (hsub hb)).2 (hc a ha b hb (fun h => hxy (h ▸ rfl)))
  · set g := F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!d)) with hg
    have hPhi : Phi χ (S.image (F49.tauC χ d)) = g '' Phi χ S := by
      ext γ
      rw [tau_phi χ d S hno γ]
      constructor
      · intro h
        exact ⟨g γ, h, invol χ (!d) γ⟩
      · rintro ⟨δ, hδ, rfl⟩
        rw [invol χ (!d) δ]
        exact hδ
    rw [hPhi, Submodule.span_image,
      ← (Submodule.equivMapOfInjective g (F16.Glue.geometricRepresentation_apply_injective cs _) _).finrank_eq]

theorem eps_neg_simple (c : B → Bool) (i : B) (γ : B →₀ ℝ) :
    F26.epsForm c (-simpleRoot i) γ = -((if c i then (1 : ℝ) else -1) * γ i) := by
  unfold F26.epsForm
  rw [Finset.sum_eq_single i]
  · simp only [Finsupp.neg_apply, simpleRoot, Finsupp.single_eq_same]
    ring
  · intro k _ hk
    have hs : (Finsupp.single i (1 : ℝ)) k = 0 := by
      first
        | exact Finsupp.single_eq_of_ne hk
        | exact Finsupp.single_eq_of_ne hk.symm
        | simp [Finsupp.single_apply, hk, hk.symm]
    simp only [Finsupp.neg_apply, simpleRoot, hs]
    ring
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem eps_neg_simple_iff (c : B → Bool) (i : B) (γ : B →₀ ℝ) :
    F26.epsForm c (-simpleRoot i) γ = 0 ↔ γ i = 0 := by
  rw [eps_neg_simple, neg_eq_zero, mul_eq_zero]
  have : (if c i then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
  simp [this]

open Classical in
theorem link_phi (χ : Bicolouring cs) (i : B) {B' W' : Type} [Fintype B'] [Group W'] [Finite W']
    {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (ι : W' →* W)
    (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (hιs : ∀ k, ι (cs'.simple k) = cs.simple (e k))
    (S' : Finset (B' →₀ ℝ)) :
    Phi χ (insert (-simpleRoot i) (S'.image (Finsupp.mapDomain e))) = Finsupp.mapDomain e '' Phi χ' S' := by
  have hi : i ∉ Set.range e := by
    rintro ⟨k', hk'⟩
    exact ((hrange i).2 ⟨k', hk'⟩) rfl
  have h0 : ∀ v : B' →₀ ℝ, Finsupp.mapDomain e v i = 0 := fun v => Finsupp.mapDomain_of_notMem_range _ _ hi
  have heps : ∀ b' g' : B' →₀ ℝ, F26.epsForm χ.colour (Finsupp.mapDomain e b') (Finsupp.mapDomain e g') =
      F26.epsForm χ'.colour b' g' := fun b' g' =>
    F49.ParaApi.epsForm_mapDomain χ.colour χ'.colour i e he hrange hc _ _ b' g'
      (fun k => Finsupp.mapDomain_apply_of_injective he b' k) (fun k => Finsupp.mapDomain_apply_of_injective he g' k) (by rw [h0, zero_mul])
  have hroot : ∀ g' ∈ roots cs', Finsupp.mapDomain e g' ∈ roots cs := by
    rintro _ ⟨w', k, rfl⟩
    refine ⟨ι w', e k, ?_⟩
    rw [← F49.BaseApi.transport_apply cs cs' e hM ι hιs w' (simpleRoot k)]
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  have hback : ∀ γ ∈ roots cs, γ i = 0 → ∃ g' ∈ roots cs', Finsupp.mapDomain e g' = γ := by
    intro γ hγ hγi
    rcases ((F9.Glue.root_nonneg_or_nonpos cs γ hγ).1) with hn | hn
    · have ha : γ ∈ aPos cs := (F16.CpfApi.mem_aPos cs γ).2 (Or.inl ⟨hγ, hn⟩)
      obtain ⟨b', hb', hbe⟩ := (F49.ParaApi.aPos_restrict_iff cs i cs' e he hrange hM γ ha).1 hγi
      exact ⟨b', aPos_root hb', hbe⟩
    · have hn' : IsNonneg (-γ) := fun k => by
        rw [Finsupp.neg_apply]
        exact neg_nonneg.2 (hn k)
      have hr' : -γ ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs γ).2 hγ
      have ha : -γ ∈ aPos cs := (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨hr', hn'⟩)
      have hi' : (-γ) i = 0 := by rw [Finsupp.neg_apply, hγi, neg_zero]
      obtain ⟨b', hb', hbe⟩ := (F49.ParaApi.aPos_restrict_iff cs i cs' e he hrange hM _ ha).1 hi'
      refine ⟨-b', (F16.Glue.neg_mem_roots_iff cs' b').2 (aPos_root hb'), ?_⟩
      have hneg : Finsupp.mapDomain e (-b') = -Finsupp.mapDomain e b' :=
        map_neg (Finsupp.lmapDomain ℝ ℝ e) b'
      rw [hneg, hbe, neg_neg]
  ext γ
  unfold Phi
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_insert, eps_neg_simple_iff]
  constructor
  · rintro ⟨hγ, hγi, hS⟩
    obtain ⟨g', hg', rfl⟩ := hback γ hγ hγi
    refine ⟨g', ⟨hg', fun b' hb' => ?_⟩, rfl⟩
    rw [← heps]
    exact hS _ (Finset.mem_image_of_mem _ hb')
  · rintro ⟨g', ⟨hg', hS⟩, rfl⟩
    refine ⟨hroot g' hg', h0 g', fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [heps]
    exact hS b' hb'

end Main

end HXF1CAux

namespace HXF1CAux

open F16

open Classical in

theorem rank_aux : ∀ (n : ℕ) {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = n →
    ∀ S ∈ gammaC χ, Module.finrank ℝ (Submodule.span ℝ (Phi χ S)) + S.card = Fintype.card B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ _ M cs χ hn
    have base : ∀ S ∈ gammaC χ, ∀ i, -simpleRoot i ∈ S →
        Module.finrank ℝ (Submodule.span ℝ (Phi χ S)) + S.card = Fintype.card B := by
      intro S hS i hi
      refine F60.Rot.exists_link cs χ i _ ?_
      intro B' W' _ _ _ M' cs' χ' e ι he hrange hM hc _hι hιs hcard
      obtain ⟨S', hS', rfl⟩ := (F49.link_neg cs χ i cs' χ' e he hrange hM hc S).1 ⟨hS, hi⟩
      have h1 := ih (Fintype.card B') (by omega) cs' χ' rfl S' hS'
      have hfr : Module.finrank ℝ (Submodule.span ℝ
          (Phi χ (insert (-simpleRoot i) (S'.image (Finsupp.mapDomain e))))) =
          Module.finrank ℝ (Submodule.span ℝ (Phi χ' S')) := by
        rw [link_phi χ i cs' χ' e ι he hrange hM hc hιs S']
        have himg : Finsupp.mapDomain e '' Phi χ' S' = (Finsupp.lmapDomain ℝ ℝ e) '' Phi χ' S' := rfl
        rw [himg, Submodule.span_image]
        exact ((Submodule.equivMapOfInjective (Finsupp.lmapDomain ℝ ℝ e)
          (Finsupp.mapDomain_injective he) _).finrank_eq).symm
      rw [hfr, F60.Gamma.insert_neg_card e he i hrange S']
      omega
    have step : ∀ k : ℕ, ∀ S ∈ gammaC χ, ∀ a ∈ S, ∀ i, (Rphi χ)^[k] a = -simpleRoot i →
        Module.finrank ℝ (Submodule.span ℝ (Phi χ S)) + S.card = Fintype.card B := by
      intro k
      induction k with
      | zero =>
        intro S hS a ha i hai
        rw [Function.iterate_zero_apply] at hai
        exact base S hS i (hai ▸ ha)
      | succ k ihk =>
        intro S hS a ha i hai
        by_cases hneg : ∃ j, -simpleRoot j ∈ S
        · obtain ⟨j, hj⟩ := hneg
          exact base S hS j hj
        · push Not at hneg
          obtain ⟨hS1, hc1, hr1⟩ := tau_step χ false S hS hneg
          rw [← hr1, ← hc1]
          by_cases hneg1 : ∃ j, -simpleRoot j ∈ S.image (F49.tauC χ false)
          · obtain ⟨j, hj⟩ := hneg1
            exact base _ hS1 j hj
          · push Not at hneg1
            obtain ⟨hS2, hc2, hr2⟩ := tau_step χ true _ hS1 hneg1
            rw [← hr2, ← hc2]
            refine ihk _ hS2 (Rphi χ a) ?_ i ?_
            · rw [(F49.BaseApi.tau_eq16 cs χ).2.1 a]
              exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)
            · rw [← Function.iterate_succ_apply]
              exact hai
    intro S hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · subst h0
      rw [phi_empty, span_roots, finrank_top, Module.finrank_finsupp_self, Finset.card_empty, add_zero]
    · obtain ⟨k, i, hki⟩ := (F49.rot_neg cs χ).1 a (F60.Gamma.subset_aPos_of_mem_gammaC hS ha)
      exact step k S hS a ha i hki

end HXF1CAux

theorem F1C.unitProof_F1C : F1C.UNIT_F1C := by
  intro B W _ M _ _ cs χ e S hS
  rw [HXF1CAux.set_eq χ e S]
  exact HXF1CAux.rank_aux _ cs χ rfl S hS
