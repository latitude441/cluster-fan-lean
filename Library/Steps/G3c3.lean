/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3c1
public import Library.Steps.W3
public import Library.Steps.E3a
public import Library.Steps.E1
public import Library.Steps.W6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3C3

open F26

/-- if `T` is not empty, contains no negative simple root, and
no `α_i` with `i ∈ J'` (the class `!e`) is in `Φ_T`, then (a) and (b) hold for `T`, given (a) and (b) for `T' = F' T` with
`J` and `J'` exchanged (the induction on the number of steps of `F', F, F', ...`). -/
def UNIT_G3C3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)), G3C.Hyp χ T →
      (∀ i : B, -F16.simpleRoot i ∉ T) → T ≠ ∅ →
      (∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) →
      G3C.Good χ (!e) (G3C.Fp χ e T) →
      G3C.Good χ e T

end G3C3

namespace HXG3C3Aux

open F26

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open G3C

/-- F' of a cluster face is a cluster face with the same number of labels. -/
theorem fp_hyp (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (h : Hyp χ T) :
    Hyp χ (Fp χ e T) := by
  classical
  obtain ⟨h2, hT, hc⟩ := h
  have hTa : ∀ b ∈ T, b ∈ F16.aPos cs := fun b hb => (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hb
  have hTc : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → F16.Compat (Glue.toF16 χ) a b := (Finset.mem_filter.1 hT).2
  have feq : ∀ b, W6.Flab' (Glue.toF16 χ) e b = F49.tauC (Glue.toF16 χ) e b :=
    HXW6Aux.flab'_eq (Glue.toF16 χ) e
  refine ⟨h2, ?_, ?_⟩
  · rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      unfold Fp at hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      rw [feq]; exact HXE3AAux.tau_mem _ e (hTa b hb)
    · intro a ha b hb hab
      unfold Fp at ha hb
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
      rw [feq, feq] at hab ⊢
      have : a0 ≠ b0 := fun h => hab (by rw [h])
      exact (HXE3AAux.tau_compat _ e (hTa a0 ha0) (hTa b0 hb0)).2 (hTc a0 ha0 b0 hb0 this)
  · unfold Fp
    rw [Finset.card_image_of_injOn]
    · exact hc
    · intro a ha b hb hab
      simp only [feq] at hab
      by_contra hne
      exact HXE3AAux.tau_ne _ e (hTa a (Finset.mem_coe.1 ha)) (hTa b (Finset.mem_coe.1 hb)) hne hab

/-- `c_{J'}` acting on `V` (`J'` = the class `!e`). -/
noncomputable abbrev cK (χ : Bicolouring cs) (e : Bool) : (B →₀ ℝ) → (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e))

theorem cK_sq (χ : Bicolouring cs) (e : Bool) :
    (Glue.toF16 χ).prod (!e) * (Glue.toF16 χ).prod (!e) = 1 :=
  F49.BaseApi.prod_mul_self16 cs (Glue.toF16 χ) (!e)

theorem form_fp (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (hb : b ∈ F16.aPos cs)
    (hnb : ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b = -F16.simpleRoot i) (γ : B →₀ ℝ) :
    E1.formP M γ (E1.lamP (Glue.toF16 χ) (!e) (W6.Flab' (Glue.toF16 χ) e b)) =
      E1.formP M (cK χ e γ) (E1.lamP (Glue.toF16 χ) e b) := by
  have h3 : W3.lamP (Glue.toF16 χ) e (W3.Flab' (Glue.toF16 χ) e b) =
      -cK χ e (W3.lamP (Glue.toF16 χ) e b) :=
    (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.1 b hb hnb
  have h4 : E1.lamP (Glue.toF16 χ) (!e) (W6.Flab' (Glue.toF16 χ) e b) =
      cK χ e (E1.lamP (Glue.toF16 χ) e b) := by
    rw [HXE1Aux.lamP_not]
    have h5 : E1.lamP (Glue.toF16 χ) e (W6.Flab' (Glue.toF16 χ) e b) =
        -cK χ e (E1.lamP (Glue.toF16 χ) e b) := h3
    rw [h5, neg_neg]
  rw [h4]
  exact (HXE1Aux.form_inv cs _ (cK_sq χ e) γ _).symm

/-- `Φ_{F'T}` for the exchanged pair is `c_{J'} Φ_T`, for a cluster face with no negative simple root. -/
theorem phi_fp (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i, -F16.simpleRoot i ∉ T) (γ : B →₀ ℝ) :
    γ ∈ G3.PhiS χ (!e) (Fp χ e T) ↔ cK χ e γ ∈ G3.PhiS χ e T := by
  classical
  have hTa : ∀ b ∈ T, b ∈ F16.aPos cs := fun b hb => (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) hb
  have hroot : γ ∈ roots cs ↔ cK χ e γ ∈ roots cs := by
    constructor
    · intro h; exact F26.Glue.geometricRepresentation_mem_roots cs _ h
    · intro h
      have e2 : F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)) (cK χ e γ) = γ := by
        have := (F16.Glue.geometricRepresentation_mul_apply cs ((Glue.toF16 χ).prod (!e))
          ((Glue.toF16 χ).prod (!e)) γ).symm
        rw [cK_sq, F16.Glue.geometricRepresentation_one_apply] at this
        exact this
      rw [← e2]
      exact F26.Glue.geometricRepresentation_mem_roots cs ((Glue.toF16 χ).prod (!e)) h
  have hnb : ∀ b ∈ T, ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b = -F16.simpleRoot i :=
    fun b hb ⟨i, _, hi⟩ => hneg i (hi ▸ hb)
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  rw [hroot]
  apply and_congr_right
  intro _
  constructor
  · intro H b hb
    rw [← form_fp χ e b (hTa b hb) (hnb b hb)]
    exact H _ (Finset.mem_image.2 ⟨b, hb, rfl⟩)
  · intro H b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [form_fp χ e b (hTa b hb) (hnb b hb)]
    exact H b hb

theorem cK_twice (χ : Bicolouring cs) (e : Bool) (x : B →₀ ℝ) : cK χ e (cK χ e x) = x :=
  LD1Aux.colour_twice cs (Glue.toF16 χ) (!e) x

theorem cK_alpha (χ : Bicolouring cs) (e : Bool) (k : B) (hk : (Glue.toF16 χ).colour k = !e) :
    cK χ e (F16.simpleRoot k) = -F16.simpleRoot k := by
  ext l
  by_cases hl : (Glue.toF16 χ).colour l = !e
  · have h1 := HXE1Aux.cJ_coord_same (Glue.toF16 χ) (!e) (F16.simpleRoot k) l hl
    change (F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)) (F16.simpleRoot k)) l = _
    rw [h1]
    by_cases hlk : l = k
    · subst hlk
      rw [HXE1Aux.G_self]
      simp [F16.simpleRoot]
      norm_num
    · rw [HXE1Aux.G_same (Glue.toF16 χ) hlk (hl.trans hk.symm)]
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hlk, hlk]
  · have hl' : (Glue.toF16 χ).colour l = !(!e) := by
      cases h : (Glue.toF16 χ).colour l <;> cases e <;> simp_all
    have h1 := HXE1Aux.cJ_coord_other (Glue.toF16 χ) (!e) (F16.simpleRoot k) l hl'
    change (F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)) (F16.simpleRoot k)) l = _
    rw [h1]
    have hlk : l ≠ k := fun h => hl (h ▸ hk)
    simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hlk, hlk]

/-- `c_{J'}` maps a positive root other than the `α_k`, `k ∈ J'`, to a positive root. -/
theorem cK_pos (χ : Bicolouring cs) (e : Bool) (δ : B →₀ ℝ) (hδ : δ ∈ F26.positiveRoots cs)
    (hne : ∀ k : B, (Glue.toF16 χ).colour k = !e → δ ≠ F16.simpleRoot k) :
    cK χ e δ ∈ F26.positiveRoots cs := by
  have hδ' : δ ∈ F16.positiveRoots cs := by rw [← Glue.positiveRoots_eq_F16]; exact hδ
  have hnn : F16.IsNonneg δ := hδ'.2
  have haPos : δ ∈ F16.aPos cs := (F16.mem_aPos cs δ).2 (Or.inl hδ')
  have h1 := HXE3AAux.tau_mem (Glue.toF16 χ) (!e) haPos
  have hnotneg : ∀ j : B, δ ≠ -F16.simpleRoot j := by
    intro j hj
    have := hnn j
    rw [hj] at this
    simp [F16.simpleRoot] at this
    linarith
  have h2 : F49.tauC (Glue.toF16 χ) (!e) δ = cK χ e δ := by
    rw [← HXW6Aux.flab'_eq (Glue.toF16 χ) (!e)]
    unfold W6.Flab'
    rw [if_neg (by rintro ⟨j, -, hj⟩; exact hnotneg j hj)]
  rw [h2] at h1
  rcases (F16.mem_aPos cs _).1 h1 with hp | ⟨i, hi⟩
  · rw [Glue.positiveRoots_eq_F16]; exact hp
  · exfalso
    have hδ_eq : δ = -cK χ e (F16.simpleRoot i) := by
      have := congrArg (cK χ e) hi
      rw [cK_twice] at this
      rw [this]
      exact map_neg _ _
    by_cases hc : (Glue.toF16 χ).colour i = !e
    · rw [cK_alpha χ e i hc, neg_neg] at hδ_eq
      exact hne i hc hδ_eq
    · have hc' : (Glue.toF16 χ).colour i = !(!e) := by
        cases h : (Glue.toF16 χ).colour i <;> cases e <;> simp_all
      have h3 : (cK χ e (F16.simpleRoot i)) i = 1 := by
        change (F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)) (F16.simpleRoot i)) i = 1
        rw [HXE1Aux.cJ_coord_other (Glue.toF16 χ) (!e) (F16.simpleRoot i) i hc']
        simp [F16.simpleRoot]
      have h4 : δ i = -1 := by rw [hδ_eq]; simp [h3]
      have := hnn i
      linarith

/-- the general transport of basic roots along an involutive linear map that exchanges two sets of roots and preserves
positivity on them. -/
theorem basic_transport (c : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hcc : ∀ x, c (c x) = x)
    (Ψ Ψ' : Set (B →₀ ℝ)) (hΨ : ∀ δ ∈ Ψ', c δ ∈ Ψ) (hΨ' : ∀ δ ∈ Ψ, c δ ∈ Ψ')
    (hp : ∀ δ ∈ Ψ', δ ∈ F26.positiveRoots cs → c δ ∈ F26.positiveRoots cs)
    (hp' : ∀ δ ∈ Ψ, δ ∈ F26.positiveRoots cs → c δ ∈ F26.positiveRoots cs)
    (γ : B →₀ ℝ) (h : G1.IsBasic cs Ψ γ) : G1.IsBasic cs Ψ' (c γ) := by
  classical
  obtain ⟨hγΨ, hγp, hno⟩ := h
  refine ⟨hΨ' γ hγΨ, hp' γ hγΨ hγp, ?_⟩
  rintro ⟨S, cf, hS, hsum⟩
  apply hno
  have hinj : Function.Injective c := fun a b hab => by rw [← hcc a, ← hcc b, hab]
  refine ⟨S.image c, fun x => cf (c x), ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := hS β hβ
    refine ⟨hΨ β h1, hp β h1 h2, ?_, by show 0 ≤ cf (c (c β)); rw [hcc]; exact h4⟩
    intro hh
    apply h3
    rw [← hcc β, hh]
  · rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    have h5 := congrArg c hsum
    rw [hcc, map_sum] at h5
    refine h5.trans (Finset.sum_congr rfl fun β _ => ?_)
    simp only [map_smul, hcc]

theorem gamma_sub (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) :
    ∀ x ∈ S, x ∈ F16.aPos cs := by
  classical
  exact fun x hx => (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) hx

theorem gamma_compat (χ : Bicolouring cs) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → F16.Compat (Glue.toF16 χ) a b := by
  classical
  exact (Finset.mem_filter.1 hS).2

theorem alpha_root (k : B) : F16.simpleRoot k ∈ F26.roots cs := by
  rw [Glue.roots_eq_F16]
  exact ⟨1, k, F16.Glue.geometricRepresentation_one_apply cs _⟩

theorem cK_neg_alpha (χ : Bicolouring cs) (e : Bool) (k : B) (hk : (Glue.toF16 χ).colour k = !e) :
    cK χ e (-F16.simpleRoot k) = F16.simpleRoot k := by
  have h := cK_alpha χ e k hk
  conv_lhs => rw [← h]
  exact cK_twice χ e _

theorem neg_alpha_root (χ : Bicolouring cs) (e : Bool) (k : B) (hk : (Glue.toF16 χ).colour k = !e) :
    -F16.simpleRoot k ∈ F26.roots cs := by
  have h : cK χ e (F16.simpleRoot k) ∈ F26.roots cs :=
    F26.Glue.geometricRepresentation_mem_roots cs ((Glue.toF16 χ).prod (!e)) (alpha_root k)
  rw [cK_alpha χ e k hk] at h
  exact h

theorem alpha_orth (χ : Bicolouring cs) (i : B) (e' : Bool) (x : B →₀ ℝ) (hx : x i = 0) :
    E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) e' x) = 0 := by
  rw [HXE1Aux.fsymm, HXE1Aux.lamPair]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · have hxk : x k = 0 := by rw [hk]; exact hx
    simp [hxk]
  · have hk' : ¬ i = k := fun h => hk h.symm
    have : (F16.simpleRoot i) k = 0 := by simp [F16.simpleRoot, Finsupp.single_apply, hk']
    simp [this]

theorem alpha_notin_P' (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (k : B)
    (hk : (Glue.toF16 χ).colour k = !e) : F16.simpleRoot k ∉ G3.PhiS χ (!e) (Fp χ e T) := by
  intro h
  have h1 := (phi_fp χ e T hT hneg _).1 h
  rw [cK_alpha χ e k hk] at h1
  apply hα k hk
  refine ⟨alpha_root k, fun b hb => ?_⟩
  have h2 := h1.2 b hb
  rw [HXE1Aux.formP_neg] at h2
  linarith

theorem no_neg (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hH : Hyp χ T)
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (b' : B →₀ ℝ)
    (hb' : insert b' (Fp χ e T) ∈ F16.gammaC (Glue.toF16 χ)) (hnot : b' ∉ Fp χ e T) :
    ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b' = -F16.simpleRoot i := by
  rintro ⟨i, hi, rfl⟩
  have hT' := (fp_hyp χ e T hH).2.1
  have hxa : ∀ x ∈ Fp χ e T, x ∈ F16.aPos cs := gamma_sub χ _ hT'
  have hcomp : ∀ x ∈ Fp χ e T, x i = 0 := by
    intro x hx
    have hxne : x ≠ -F16.simpleRoot i := fun h => hnot (h ▸ hx)
    have hc := gamma_compat χ _ hb' (-F16.simpleRoot i) (Finset.mem_insert_self _ _) x
      (Finset.mem_insert_of_mem hx) (Ne.symm hxne)
    exact ((E3A.unitProof_E3A B W M cs (Glue.toF16 χ) e).1.2.2.2 i x (hxa x hx) hxne).1 hc
  have hmem : -F16.simpleRoot i ∈ G3.PhiS χ (!e) (Fp χ e T) := by
    refine ⟨neg_alpha_root χ e i hi, fun x hx => ?_⟩
    rw [HXE1Aux.formP_neg, alpha_orth χ i (!e) x (hcomp x hx)]
    simp
  have h1 := (phi_fp χ e T hH.2.1 hneg _).1 hmem
  rw [cK_neg_alpha χ e i hi] at h1
  exact hα i hi h1

theorem posP (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ))
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (δ : B →₀ ℝ)
    (hδ : δ ∈ G3.PhiS χ e T) (hp : δ ∈ F26.positiveRoots cs) : cK χ e δ ∈ F26.positiveRoots cs :=
  cK_pos χ e δ hp (fun k hk h => hα k hk (h ▸ hδ))

theorem posP' (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (δ : B →₀ ℝ)
    (hδ : δ ∈ G3.PhiS χ (!e) (Fp χ e T)) (hp : δ ∈ F26.positiveRoots cs) : cK χ e δ ∈ F26.positiveRoots cs :=
  cK_pos χ e δ hp (fun k hk h => alpha_notin_P' χ e T hT hneg hα k hk (h ▸ hδ))

theorem basic_fwd (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (γ : B →₀ ℝ)
    (h : G1.IsBasic cs (G3.PhiS χ e T) γ) : G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e γ) :=
  basic_transport (F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)))
    (cK_twice χ e) _ _ (fun δ hδ => (phi_fp χ e T hT hneg δ).1 hδ)
    (fun δ hδ => (phi_fp χ e T hT hneg _).2 (by rw [cK_twice]; exact hδ))
    (fun δ hδ hp => posP' χ e T hT hneg hα δ hδ hp) (fun δ hδ hp => posP χ e T hα δ hδ hp) γ h

theorem basic_bwd (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hT : T ∈ F16.gammaC (Glue.toF16 χ))
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (γ : B →₀ ℝ)
    (h : G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e γ)) : G1.IsBasic cs (G3.PhiS χ e T) γ := by
  have := basic_transport (F16.CoxeterSystem.geometricRepresentation cs ((Glue.toF16 χ).prod (!e)))
    (cK_twice χ e) (G3.PhiS χ (!e) (Fp χ e T)) (G3.PhiS χ e T)
    (fun δ hδ => (phi_fp χ e T hT hneg _).2 (by rw [cK_twice]; exact hδ))
    (fun δ hδ => (phi_fp χ e T hT hneg δ).1 hδ)
    (fun δ hδ hp => posP χ e T hα δ hδ hp) (fun δ hδ hp => posP' χ e T hT hneg hα δ hδ hp) _ h
  change G1.IsBasic cs _ (cK χ e (cK χ e γ)) at this
  rwa [cK_twice] at this

theorem cK_inj (χ : Bicolouring cs) (e : Bool) {x y : B →₀ ℝ} (h : cK χ e x = cK χ e y) : x = y := by
  rw [← cK_twice χ e x, ← cK_twice χ e y, h]

theorem mem_Fp (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (x : B →₀ ℝ) :
    x ∈ Fp χ e S ↔ ∃ y ∈ S, W6.Flab' (Glue.toF16 χ) e y = x := by
  classical
  unfold Fp
  exact Finset.mem_image

theorem fp_gamma (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) :
    Fp χ e S ∈ F16.gammaC (Glue.toF16 χ) := by
  classical
  have hSa := gamma_sub χ S hS
  have hSc := gamma_compat χ S hS
  have feq := HXW6Aux.flab'_eq (Glue.toF16 χ) e
  rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := (mem_Fp χ e S x).1 hx
    rw [feq]; exact HXE3AAux.tau_mem _ e (hSa b hb)
  · intro a ha b hb hab
    obtain ⟨a0, ha0, rfl⟩ := (mem_Fp χ e S a).1 ha
    obtain ⟨b0, hb0, rfl⟩ := (mem_Fp χ e S b).1 hb
    rw [feq, feq] at hab ⊢
    have : a0 ≠ b0 := fun h => hab (by rw [h])
    exact (HXE3AAux.tau_compat _ e (hSa a0 ha0) (hSa b0 hb0)).2 (hSc a0 ha0 b0 hb0 this)

theorem card_Fp (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ)) :
    (Fp χ e S).card = S.card := by
  classical
  have hSa := gamma_sub χ S hS
  have feq := HXW6Aux.flab'_eq (Glue.toF16 χ) e
  unfold Fp
  rw [Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [feq] at hab
  by_contra hne
  exact HXE3AAux.tau_ne _ e (hSa a (Finset.mem_coe.1 ha)) (hSa b (Finset.mem_coe.1 hb)) hne hab

/-- a cluster face `T' ∪ {b'}` over `T' = F' T` comes from a cluster face `T ∪ {b}`, `b = F' b'`, with the vector of `b`
transported by `c_{J'}`. -/
theorem liftLabel (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hH : Hyp χ T)
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T) (b' : B →₀ ℝ)
    (hb' : insert b' (Fp χ e T) ∈ F16.gammaC (Glue.toF16 χ))
    (hc : (insert b' (Fp χ e T)).card = Fintype.card B - 1) :
    ∃ b : B →₀ ℝ, insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
      ∀ γ : B →₀ ℝ, E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) =
        E1.formP M (cK χ e γ) (E1.lamP (Glue.toF16 χ) (!e) b') := by
  have hT := hH.2.1
  have hH' := fp_hyp χ e T hH
  have hTa := gamma_sub χ T hT
  have hb'a : b' ∈ F16.aPos cs := gamma_sub χ _ hb' b' (Finset.mem_insert_self _ _)
  have hnot : b' ∉ Fp χ e T := by
    intro hm
    have h1 : insert b' (Fp χ e T) = Fp χ e T := Finset.insert_eq_of_mem hm
    rw [h1, hH'.2.2] at hc
    have := hH.1
    omega
  have hnb' := no_neg χ e T hH hneg hα b' hb' hnot
  have feq := HXW6Aux.flab'_eq (Glue.toF16 χ) e
  have inv : ∀ a ∈ F16.aPos cs,
      W6.Flab' (Glue.toF16 χ) e (W6.Flab' (Glue.toF16 χ) e a) = a := by
    intro a ha
    rw [feq, feq]
    exact (F49.BaseApi.tau_eq16 cs (Glue.toF16 χ)).2.2.2 e a ha
  obtain ⟨b, hbdef⟩ : ∃ b, b = W6.Flab' (Glue.toF16 χ) e b' := ⟨_, rfl⟩
  have hba : b ∈ F16.aPos cs := by rw [hbdef, feq]; exact HXE3AAux.tau_mem _ e hb'a
  have hbb : W6.Flab' (Glue.toF16 χ) e b = b' := by rw [hbdef]; exact inv b' hb'a
  have hnb : ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b = -F16.simpleRoot i := by
    rintro ⟨i, hi, hbi⟩
    apply hnb'
    refine ⟨i, hi, ?_⟩
    have h1 : W6.Flab' (Glue.toF16 χ) e b = b := by
      unfold W6.Flab'
      rw [if_pos ⟨i, hi, hbi⟩]
    rw [← hbb, h1]
    exact hbi
  have hset : Fp χ e (insert b' (Fp χ e T)) = insert b T := by
    ext x
    rw [mem_Fp, Finset.mem_insert]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases Finset.mem_insert.1 hy with hy1 | hy2
      · left
        rw [← hyx, hy1]
        exact hbdef.symm
      · right
        obtain ⟨z, hz, hzy⟩ := (mem_Fp χ e T y).1 hy2
        rw [← hyx, ← hzy, inv z (hTa z hz)]
        exact hz
    · rintro (hx | hx)
      · exact ⟨b', Finset.mem_insert_self _ _, by rw [hx]; exact hbdef.symm⟩
      · exact ⟨W6.Flab' (Glue.toF16 χ) e x, Finset.mem_insert_of_mem ((mem_Fp χ e T _).2 ⟨x, hx, rfl⟩),
          inv x (hTa x hx)⟩
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [← hset]; exact fp_gamma χ e _ hb'
  · rw [← hset, card_Fp χ e _ hb']; exact hc
  · intro γ
    have h2 := form_fp χ e b hba hnb (cK χ e γ)
    rw [hbb, cK_twice] at h2
    exact h2.symm

theorem main (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hH : Hyp χ T)
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (hα : ∀ i : B, χ.colour i = !e → F16.simpleRoot i ∉ G3.PhiS χ e T)
    (IH : Good χ (!e) (Fp χ e T)) : Good χ e T := by
  have hT := hH.2.1
  obtain ⟨IHA, IHB⟩ := IH
  refine ⟨?_, ?_⟩
  · intro γ γm hγ hγm hne
    obtain ⟨b1', b2', h1, c1, h2, c2, f1, f2, g1, g2⟩ := IHA (cK χ e γ) (cK χ e γm)
      (basic_fwd χ e T hT hneg hα γ hγ) (basic_fwd χ e T hT hneg hα γm hγm) (fun h => hne (cK_inj χ e h))
    obtain ⟨b1, k1, d1, r1⟩ := liftLabel χ e T hH hneg hα b1' h1 c1
    obtain ⟨b2, k2, d2, r2⟩ := liftLabel χ e T hH hneg hα b2' h2 c2
    refine ⟨b1, b2, k1, d1, k2, d2, ?_, ?_, ?_, ?_⟩
    · rw [r1]; exact f1
    · rw [r2]; exact f2
    · rw [r1]; exact g1
    · rw [r2]; exact g2
  · intro γ β₁ hγ hβ
    have hγ' : G1.IsNonBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e γ) := by
      obtain ⟨h1, h2, h3⟩ := hγ
      refine ⟨(phi_fp χ e T hT hneg _).2 (by rw [cK_twice]; exact h1), posP χ e T hα γ h1 h2,
        fun hb => h3 (basic_bwd χ e T hT hneg hα γ hb)⟩
    have hβ' : G2.IsFirst χ (!e) (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e β₁) := by
      obtain ⟨hb1, β₂, hb2, hne2, hE⟩ := hβ
      refine ⟨basic_fwd χ e T hT hneg hα β₁ hb1, cK χ e β₂, basic_fwd χ e T hT hneg hα β₂ hb2,
        fun h => hne2 (cK_inj χ e h), ?_⟩
      have h1 := (HXE1Aux.Eswap (Glue.toF16 χ) e (cK χ e β₁) (cK χ e β₂)).symm
      have h2 := HXE1Aux.partD2 (Glue.toF16 χ) e β₁ β₂
      have h3 : E1.Eform (Glue.toF16 χ) (!e) (cK χ e β₂) (cK χ e β₁) = E1.Eform (Glue.toF16 χ) e β₂ β₁ := by
        rw [h1]; exact h2
      rw [h3]; exact hE
    obtain ⟨b', h1, c1, f1, g1⟩ := IHB (cK χ e γ) (cK χ e β₁) hγ' hβ'
    obtain ⟨b, k, d, r⟩ := liftLabel χ e T hH hneg hα b' h1 c1
    exact ⟨b, k, d, by rw [r]; exact f1, by rw [r]; exact g1⟩

end HXG3C3Aux

theorem G3C3.unitProof_G3C3 : G3C3.UNIT_G3C3 := by
  intro B W _ M _ _ cs χ e T hH hneg _ hα IH
  exact HXG3C3Aux.main χ e T hH hneg hα IH
