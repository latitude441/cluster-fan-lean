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
public import Library.Steps.G2
public import Library.Steps.G1
public import Library.Steps.E4ab
public import Library.Steps.E4a2
public import Library.Steps.E4c
public import Library.Steps.F1ab
public import Library.Steps.F1c
public import Library.Steps.F2a
public import Library.Steps.F2bc
public import Library.Steps.F4a
public import Library.Steps.F4b
public import Library.Steps.V3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G3C4

open F26

/-- if `T` is not empty, contains no negative simple root, and
`α_i ∈ Φ_T` for some `i ∈ J'` (the class `!e`), then (a) and (b) hold for `T`, given (a) and (b) for every finite Coxeter
system of smaller rank and for `T' = F' T` with `J` and `J'` exchanged. -/
def UNIT_G3C4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (n : ℕ),
    G3C.IHrank n → Fintype.card B = n →
      ∀ (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)), G3C.Hyp χ T →
        (∀ i : B, -F16.simpleRoot i ∉ T) → T ≠ ∅ →
        (∃ i : B, χ.colour i = !e ∧ F16.simpleRoot i ∈ G3.PhiS χ e T) →
        G3C.Good χ (!e) (G3C.Fp χ e T) →
        G3C.Good χ e T

end G3C4

namespace HXG3C4Aux

section P0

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

end P0

open F26
section Gen

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'}

/-- the data of the restriction to the nodes `k ≠ i`: an injective `ι` onto them, inherited matrix and colouring. -/
structure Pres (χ : Bicolouring cs) (i : B) (χ' : Bicolouring cs') (ι : B' → B) : Prop where
  inj : Function.Injective ι
  rng : ∀ k, k ≠ i ↔ ∃ k', ι k' = k
  hM : ∀ k l, M' k l = M (ι k) (ι l)
  hc : ∀ k, χ'.colour k = χ.colour (ι k)

/-- the labels `T = S' ∪ {-α_i}` seen in `W` -/
noncomputable abbrev TT (i : B) (ι : B' → B) (S' : Finset (B' →₀ ℝ)) : Finset (B →₀ ℝ) :=
  insert (-F16.simpleRoot i) (S'.image (Finsupp.mapDomain ι))

variable {χ : Bicolouring cs} {i : B} {χ' : Bicolouring cs'} {ι : B' → B}

theorem card_eq (hP : Pres χ i χ' ι) : Fintype.card B' + 1 = Fintype.card B := by
  classical
  have h1 : (Finset.univ.image ι).card = Fintype.card B' := by
    rw [Finset.card_image_of_injective _ hP.inj, Finset.card_univ]
  have h2 : Finset.univ.image ι = Finset.univ.erase i := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    exact (hP.rng k).symm
  have h3 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [← h2, h1, Finset.card_univ] at h3
  exact h3

theorem map_out (hP : Pres χ i χ' ι) (y : B' →₀ ℝ) : Finsupp.mapDomain ι y i = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨k', hk'⟩
  exact ((hP.rng i).2 ⟨k', hk'⟩) rfl

theorem nonneg_map (hP : Pres χ i χ' ι) {x : B' →₀ ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∀ k, 0 ≤ Finsupp.mapDomain ι x k := by
  intro k
  by_cases hk : k = i
  · subst hk; rw [map_out hP]
  · obtain ⟨k', rfl⟩ := (hP.rng k).1 hk
    rw [Finsupp.mapDomain_apply_of_injective hP.inj]; exact hx k'

theorem pos_map (hP : Pres χ i χ' ι) {β' : B' →₀ ℝ} (hβ : β' ∈ positiveRoots cs') :
    Finsupp.mapDomain ι β' ∈ positiveRoots cs := by
  obtain ⟨hAB, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc
  have ha' : β' ∈ F16.aPos cs' := (F16.mem_aPos cs' β').2 (Or.inl hβ)
  have h1 := (hAB (Finsupp.mapDomain ι β')).1 ⟨β', ha', rfl⟩
  rcases (F16.mem_aPos cs _).1 h1.1 with hp | ⟨k, hk⟩
  · exact hp
  · exfalso
    have hn := nonneg_map hP hβ.2 k
    rw [hk] at hn
    norm_num [F16.simpleRoot] at hn

theorem pos_lift (hP : Pres χ i χ' ι) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hi : β i = 0) :
    ∃ β' ∈ positiveRoots cs', Finsupp.mapDomain ι β' = β := by
  obtain ⟨hAB, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc
  have hb : β ∈ F16.aPos cs := (F16.mem_aPos cs β).2 (Or.inl hβ)
  obtain ⟨β', hβ'a, hβ'm⟩ := (hAB β).2 ⟨hb, fun k hk => by
    by_cases hki : k = i
    · subst hki; exact hi
    · obtain ⟨k', hk'⟩ := (hP.rng k).1 hki
      exact absurd hk' (hk k')⟩
  refine ⟨β', ?_, hβ'm⟩
  rcases (F16.mem_aPos cs' β').1 hβ'a with hp | ⟨k', hk'⟩
  · exact hp
  · exfalso
    have hn := hβ.2 (ι k')
    rw [← hβ'm, Finsupp.mapDomain_apply_of_injective hP.inj, hk'] at hn
    norm_num [F16.simpleRoot] at hn

theorem map_sum' {X : Type} (ι : B' → B) (s : Finset X) (f : X → B' →₀ ℝ) :
    Finsupp.mapDomain ι (∑ x ∈ s, f x) = ∑ x ∈ s, Finsupp.mapDomain ι (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]

theorem pair_neg_simple (χ : Bicolouring cs) (e : Bool) (i : B) (y : B →₀ ℝ) :
    E1.formP M y (E1.lamP (Glue.toF16 χ) e (-F16.simpleRoot i)) = 0 ↔ y i = 0 := by
  classical
  rw [HXG2Aux.pair_lam, Finset.sum_eq_single i]
  · by_cases h : χ.colour i = e <;> simp [h, F16.simpleRoot]
  · intro k _ hk
    have : i ≠ k := fun h => hk h.symm
    simp [F16.simpleRoot, Finsupp.single_apply, this]
  · simp

theorem form_lam (hP : Pres χ i χ' ι) (e : Bool) (y' b' : B' →₀ ℝ) :
    E1.formP M (Finsupp.mapDomain ι y') (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b')) =
      E1.formP M' y' (E1.lamP (Glue.toF16 χ') e b') := by
  obtain ⟨h0, -, -, h4⟩ := E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc e
  calc E1.formP M (Finsupp.mapDomain ι y') (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b'))
      = E1.formP M (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain ι b')) (Finsupp.mapDomain ι y') :=
        HXE1Aux.fsymm _ _
    _ = E1.formP M (Finsupp.mapDomain ι (E1.lamP (Glue.toF16 χ') e b')) (Finsupp.mapDomain ι y') :=
        (h4 b' y').symm
    _ = E1.formP M (Finsupp.mapDomain ι y') (Finsupp.mapDomain ι (E1.lamP (Glue.toF16 χ') e b')) :=
        HXE1Aux.fsymm _ _
    _ = E1.formP M' y' (E1.lamP (Glue.toF16 χ') e b') := (h0 _ _).symm

theorem eform_map (hP : Pres χ i χ' ι) (e : Bool) (x' y' : B' →₀ ℝ) :
    E1.Eform (Glue.toF16 χ') e x' y' = E1.Eform (Glue.toF16 χ) e (Finsupp.mapDomain ι x') (Finsupp.mapDomain ι y') := by
  obtain ⟨-, hEq, -, -⟩ := E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.hM hP.hc e
  exact hEq x' y'

theorem e4c_iff (hP : Pres χ i χ' ι) (S : Finset (B →₀ ℝ)) :
    (S ∈ F16.gammaC (Glue.toF16 χ) ∧ -F16.simpleRoot i ∈ S) ↔
      ∃ S' ∈ F16.gammaC (Glue.toF16 χ'), S = TT i ι S' := by
  classical
  have := E4C.unitProof_E4C B W M cs (Glue.toF16 χ) i B' W' M' cs' (Glue.toF16 χ') ι hP.inj hP.rng hP.hM hP.hc S
  convert this

theorem mem_Phi_iff (hP : Pres χ i χ' ι) (e : Bool) (S' : Finset (B' →₀ ℝ)) {β' : B' →₀ ℝ}
    (hβ : β' ∈ positiveRoots cs') :
    β' ∈ G3.PhiS χ' e S' ↔ Finsupp.mapDomain ι β' ∈ G3.PhiS χ e (TT i ι S') := by
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hz⟩
    refine ⟨(pos_map hP hβ).1, fun b hb => ?_⟩
    rw [Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨b', hb', rfl⟩
    · exact (pair_neg_simple χ e i _).2 (map_out hP _)
    · rw [form_lam hP]; exact hz b' hb'
  · rintro ⟨-, hz⟩
    refine ⟨hβ.1, fun b' hb' => ?_⟩
    rw [← form_lam hP]
    exact hz _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb'))

end Gen

section Lift2
open F26 G3C
variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem liftLabel2 (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hH : Hyp χ T)
    (hneg : ∀ i : B, -F16.simpleRoot i ∉ T)
    (b' : B →₀ ℝ) (hnb' : ¬ ∃ i : B, (Glue.toF16 χ).colour i = !e ∧ b' = -F16.simpleRoot i)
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

end Lift2

section Main

open F26 G3C

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem gammaC_sub (χ : Bicolouring cs) {S R : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC (Glue.toF16 χ))
    (hR : R ⊆ S) : R ∈ F16.gammaC (Glue.toF16 χ) := by
  rw [F16.CpfApi.mem_gammaC_iff] at hS ⊢
  exact ⟨hR.trans hS.1, fun a ha b hb hab => hS.2 a (hR ha) b (hR hb) hab⟩

theorem pair_alpha (χ : Bicolouring cs) (e : Bool) (i : B) (b : B →₀ ℝ) :
    E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) = if χ.colour i = e then b i else -b i := by
  rw [HXG2Aux.pair_lam, Finset.sum_eq_single i]
  · by_cases h : χ.colour i = e <;> simp [h, F16.simpleRoot]
  · intro k _ hk
    have : i ≠ k := fun h => hk h.symm
    simp [F16.simpleRoot, Finsupp.single_apply, this]
  · simp

theorem alpha_pos (i : B) : F16.simpleRoot i ∈ positiveRoots cs := by
  refine ⟨alpha_root i, ?_⟩
  intro k
  by_cases h : i = k <;> simp [F16.simpleRoot, Finsupp.single_apply, h]

theorem formP_zero_r (x : B →₀ ℝ) : E1.formP M x 0 = 0 := by
  simp [E1.formP]

theorem fp_comb_r (x y1 y2 : B →₀ ℝ) (a a' : ℝ) :
    E1.formP M x (a • y1 + a' • y2) = a * E1.formP M x y1 + a' * E1.formP M x y2 := by
  have h := HXG2Aux.formP_comb (M := M) y1 y2 x a a'
  rw [HXE1Aux.fsymm x _, h, HXE1Aux.fsymm y1 _, HXE1Aux.fsymm y2 _]

theorem formP_sum_r {X : Type} (x : B →₀ ℝ) (s : Finset X) (t : X → ℝ) (f : X → B →₀ ℝ) :
    E1.formP M x (∑ j ∈ s, t j • f j) = ∑ j ∈ s, t j * E1.formP M x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formP_zero_r]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have := fp_comb_r (M := M) x (f a) (∑ j ∈ s, t j • f j) (t a) 1
    simpa using this

theorem orth_of_span (x : B →₀ ℝ) (s : Set (B →₀ ℝ)) (h : ∀ v ∈ s, E1.formP M x v = 0)
    {y : B →₀ ℝ} (hy : y ∈ Submodule.span ℝ s) : E1.formP M x y = 0 := by
  induction hy using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact formP_zero_r x
  | add u v _ _ hu hv =>
    have := fp_comb_r (M := M) x u v 1 1
    simpa [hu, hv] using this
  | smul a u _ hu =>
    have := fp_comb_r (M := M) x u 0 a 0
    simpa [hu] using this

theorem smul_root_eq {x v : B →₀ ℝ} (hx : x ∈ roots cs) (hv : v ∈ roots cs) {c : ℝ} (hc : 0 ≤ c)
    (h : x = c • v) : x = v := by
  have h1 := HXG2Aux.form_root cs hx
  have h2 := HXG2Aux.form_root cs hv
  have h3 : E1.formP M x x = c * c * E1.formP M v v := by
    conv_lhs => rw [h]
    exact HXG2Aux.formP_smul v v c c
  rw [h1, h2] at h3
  have hcc : c * c = 1 := by linarith
  have hc1 : c = 1 := (mul_self_eq_one_iff.1 hcc).resolve_right (by intro hh; linarith)
  rw [h, hc1, one_smul]

theorem indep_pair (i : B) {β : B →₀ ℝ} (hβi : β i = 0) (hβ0 : β ≠ 0) :
    LinearIndependent ℝ ![F16.simpleRoot i, β] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun v => v i) h
  have hs : s = 0 := by simpa [F16.simpleRoot, hβi] using h1
  subst hs
  have ht : t • β = 0 := by simpa using h
  rcases smul_eq_zero.1 ht with h' | h'
  · exact ⟨rfl, h'⟩
  · exact absurd h' hβ0

theorem finrank_pair (i : B) {β : B →₀ ℝ} (hβi : β i = 0) (hβ0 : β ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {F16.simpleRoot i, β}) = 2 := by
  have h := finrank_span_eq_card (indep_pair i hβi hβ0)
  have hr : Set.range ![F16.simpleRoot i, β] = {F16.simpleRoot i, β} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp
    · intro hx
      rcases hx with hx | hx
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [Set.mem_singleton_iff.1 hx]⟩
  rw [hr] at h
  simpa using h

theorem root_ne_zero {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  intro h
  have h2 := HXG2Aux.form_root cs hβ
  rw [h] at h2
  simp [E1.formP] at h2

theorem coef_nonneg (i : B) {β δ : B →₀ ℝ} {a b : ℝ} (hβp : β ∈ positiveRoots cs) (hβi : β i = 0)
    (hδp : δ ∈ positiveRoots cs) (hab : δ = a • F16.simpleRoot i + b • β) : 0 ≤ a ∧ 0 ≤ b := by
  have hβ0 : β ≠ 0 := root_ne_zero hβp.1
  constructor
  · have h1 : δ i = a := by rw [hab]; simp [F16.simpleRoot, hβi]
    rw [← h1]; exact hδp.2 i
  · obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hβ0
      ext k
      exact hcon k
    have hkpos : 0 < β k := lt_of_le_of_ne (hβp.2 k) (Ne.symm hk)
    have hki : i ≠ k := by
      intro h; rw [← h] at hk; exact hk hβi
    have h2 : δ k = b * β k := by
      rw [hab]; simp [F16.simpleRoot, Finsupp.single_apply, hki]
    have h3 := hδp.2 k
    rw [h2] at h3
    exact (mul_nonneg_iff_of_pos_right hkpos).1 h3

theorem basic_cls (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (i : B) (β : B →₀ ℝ)
    (hiΦ : F16.simpleRoot i ∈ G3.PhiS χ e T) (hβp : β ∈ positiveRoots cs) (hβΦ : β ∈ G3.PhiS χ e T)
    (hβi : β i = 0)
    (hdec : ∀ δ ∈ G3.PhiS χ e T, ∃ a b : ℝ, δ = a • F16.simpleRoot i + b • β) (δ : B →₀ ℝ)
    (h : G1.IsBasic cs (G3.PhiS χ e T) δ) : δ = F16.simpleRoot i ∨ δ = β := by
  obtain ⟨hδΦ, hδp, hnd⟩ := h
  obtain ⟨a, b, hab⟩ := hdec δ hδΦ
  obtain ⟨ha, hb⟩ := coef_nonneg i hβp hβi hδp hab
  have hne : F16.simpleRoot i ≠ β := by
    intro h
    have := congrArg (fun v => v i) h
    simp [F16.simpleRoot, hβi] at this
  by_contra hcon
  push_neg at hcon
  refine hnd ⟨{F16.simpleRoot i, β}, fun x => if x = F16.simpleRoot i then a else b, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact ⟨hiΦ, alpha_pos i, fun h => hcon.1 h.symm, by simp [ha]⟩
    · rw [hx]
      exact ⟨hβΦ, hβp, fun h => hcon.2 h.symm, by simp [hne.symm, hb]⟩
  · rw [Finset.sum_pair hne]
    simp [hne.symm, hab]

theorem mem_Phi_iff2 {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W']
    {cs' : CoxeterSystem M' W'} {χ : Bicolouring cs} {i : B} {χ' : Bicolouring cs'} {ι : B' → B}
    (hP : Pres χ i χ' ι) (e : Bool) {T : Finset (B →₀ ℝ)} {S' : Finset (B' →₀ ℝ)}
    (hT : T = S'.image (Finsupp.mapDomain ι)) {β' : B' →₀ ℝ} (hβ : β' ∈ positiveRoots cs') :
    β' ∈ G3.PhiS χ' e S' ↔ Finsupp.mapDomain ι β' ∈ G3.PhiS χ e T := by
  subst hT
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hz⟩
    refine ⟨(pos_map hP hβ).1, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    rw [form_lam hP]; exact hz b' hb'
  · rintro ⟨-, hz⟩
    refine ⟨hβ.1, fun b' hb' => ?_⟩
    rw [← form_lam hP]
    exact hz _ (Finset.mem_image_of_mem _ hb')

theorem conc2 {B' W' : Type} [Fintype B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W']
    {cs' : CoxeterSystem M' W'} {χ : Bicolouring cs} {i : B} {χ' : Bicolouring cs'} {ι : B' → B}
    (hP : Pres χ i χ' ι) {T : Finset (B →₀ ℝ)} {S' : Finset (B' →₀ ℝ)}
    (hT : T = S'.image (Finsupp.mapDomain ι)) (hS' : S'.card + 1 = Fintype.card B')
    (b' : B' →₀ ℝ) (h1 : insert b' S' ∈ F16.gammaC (Glue.toF16 χ'))
    (h2 : (insert b' S').card = Fintype.card B') :
    insert (Finsupp.mapDomain ι b') T ∈ F16.gammaC (Glue.toF16 χ) ∧
      (insert (Finsupp.mapDomain ι b') T).card = Fintype.card B - 1 := by
  subst hT
  have hcard := card_eq hP
  have hb : b' ∉ S' := by
    intro hm
    rw [Finset.insert_eq_of_mem hm] at h2
    omega
  have hcl := ((e4c_iff hP _).2 ⟨_, h1, rfl⟩).1
  have hsub : insert (Finsupp.mapDomain ι b') (S'.image (Finsupp.mapDomain ι)) ⊆
      TT i ι (insert b' S') := by
    intro x hx
    unfold TT
    rw [Finset.image_insert]
    exact Finset.mem_insert_of_mem hx
  refine ⟨gammaC_sub χ hcl hsub, ?_⟩
  have hn : Finsupp.mapDomain ι b' ∉ S'.image (Finsupp.mapDomain ι) := by
    intro hm
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    apply hb
    rw [← Finsupp.mapDomain_injective hP.inj hxe]
    exact hx
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hP.inj)]
  omega

theorem sides (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) (hS : S ∈ F16.gammaC (Glue.toF16 χ))
    (hc : S.card + 1 = Fintype.card B) (β : B →₀ ℝ) (hβr : β ∈ roots cs)
    (hβ : ∀ c ∈ S, E1.formP M β (E1.lamP (Glue.toF16 χ) e c) = 0) :
    ∃ b b' : B →₀ ℝ, insert b S ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b S).card = Fintype.card B ∧
      insert b' S ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b' S).card = Fintype.card B ∧
      E1.formP M β (E1.lamP (Glue.toF16 χ) e b) < 0 ∧ 0 < E1.formP M β (E1.lamP (Glue.toF16 χ) e b') := by
  obtain ⟨hF1a, -⟩ := F1AB.unitProof_F1AB B W M cs (Glue.toF16 χ)
  have hfull : ∀ X, X ∈ F16.gammaC (Glue.toF16 χ) → S ⊆ X → X.card = Fintype.card B →
      ∃ b ∉ S, insert b S = X := by
    intro X _ hSX hXn
    exact Finset.exists_eq_insert_iff.2 ⟨hSX, by omega⟩
  have hnz : ∀ b ∉ S, insert b S ∈ F16.gammaC (Glue.toF16 χ) → (insert b S).card = Fintype.card B →
      E1.formP M β (E1.lamP (Glue.toF16 χ) e b) ≠ 0 := by
    intro b hb hbc hbn hp
    obtain ⟨-, -, hli⟩ := V3.unitProof_V3 B W M cs (Glue.toF16 χ) _ hbc
    have hli := hli e
    have hcardfin : Fintype.card (insert b S : Finset (B →₀ ℝ)) = Module.finrank ℝ (B →₀ ℝ) := by
      rw [Fintype.card_coe, hbn, Module.finrank_finsupp_self]
    haveI : Nonempty (insert b S : Finset (B →₀ ℝ)) := ⟨⟨b, Finset.mem_insert_self _ _⟩⟩
    have hspan := (basisOfLinearIndependentOfCardEqFinrank hli hcardfin).span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hspan
    have hall : ∀ y, E1.formP M β y = 0 := by
      intro y
      apply orth_of_span β (Set.range fun x : (insert b S : Finset (B →₀ ℝ)) =>
        E1.lamP (Glue.toF16 χ) e (x : B →₀ ℝ))
      · rintro v ⟨⟨x, hx⟩, rfl⟩
        show E1.formP M β (E1.lamP (Glue.toF16 χ) e x) = 0
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact hp
        · exact hβ x h
      · rw [hspan]; exact Submodule.mem_top
    have := hall β
    rw [HXG2Aux.form_root cs hβr] at this
    norm_num at this
  obtain ⟨hF2ex, -⟩ := F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e
  obtain ⟨-, -, hc3⟩ := F2BC.unitProof_F2BC B W M cs (Glue.toF16 χ) e
  have claim : ∀ ba : B →₀ ℝ, E1.formP M β (E1.lamP (Glue.toF16 χ) e ba) ≠ 0 →
      ∃ bj : B →₀ ℝ, bj ∉ S ∧ insert bj S ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert bj S).card = Fintype.card B ∧
        E1.formP M β (E1.lamP (Glue.toF16 χ) e bj) * E1.formP M β (E1.lamP (Glue.toF16 χ) e ba) < 0 := by
    intro ba hpa
    obtain ⟨ε, hε, hεP⟩ := hc3 (∑ b ∈ S, (1 : ℝ) • E1.lamP (Glue.toF16 χ) e b) S hS (fun _ => 1)
      (fun _ _ => one_pos) rfl
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ k, |δ * (E1.lamP (Glue.toF16 χ) e ba) k| < ε := by
      set u := E1.lamP (Glue.toF16 χ) e ba with hu
      have hm0 : 0 < 1 + ∑ k, |u k| := by
        have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => abs_nonneg (u k))
        linarith
      refine ⟨ε / (2 * (1 + ∑ k, |u k|)), by positivity, fun k => ?_⟩
      have h1 : |u k| ≤ ∑ k, |u k| :=
        Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
      have hδ0 : 0 < ε / (2 * (1 + ∑ k, |u k|)) := by positivity
      rw [abs_mul, abs_of_pos hδ0]
      have h2 : ε / (2 * (1 + ∑ k, |u k|)) * (2 * (1 + ∑ k, |u k|)) = ε := by
        field_simp
      have h3 : ε / (2 * (1 + ∑ k, |u k|)) * |u k| ≤ ε / (2 * (1 + ∑ k, |u k|)) * ∑ k, |u k| :=
        mul_le_mul_of_nonneg_left h1 hδ0.le
      nlinarith
    set u := E1.lamP (Glue.toF16 χ) e ba with hu
    set z : B →₀ ℝ := ∑ b ∈ S, (1 : ℝ) • E1.lamP (Glue.toF16 χ) e b with hz
    have hbd : ∀ k, |(z + (-δ) • u) k - z k| < ε := by
      intro k
      have : (z + (-δ) • u) k - z k = -(δ * u k) := by simp
      rw [this, abs_neg]
      exact hδb k
    obtain ⟨S2, hS2c, t, ht, hy1⟩ := hF2ex (z + (-δ) • u)
    have hSS2 : S ⊆ S2 := hεP (z + (-δ) • u) hbd S2 hS2c t ht hy1
    obtain ⟨X, hXc, hS2X, hXn⟩ := hF1a S2 hS2c
    obtain ⟨bj, hbj, hXe⟩ := hfull X hXc (hSS2.trans hS2X) hXn
    subst hXe
    have hS2 : S2 = S ∨ S2 = insert bj S := by
      by_cases hbS2 : bj ∈ S2
      · right
        exact Finset.Subset.antisymm hS2X (Finset.insert_subset hbS2 hSS2)
      · left
        apply Finset.Subset.antisymm _ hSS2
        intro x hx
        rcases Finset.mem_insert.1 (hS2X hx) with h | h
        · exact absurd (h ▸ hx) hbS2
        · exact h
    have hzS : E1.formP M β z = 0 := by
      rw [hz, formP_sum_r]
      apply Finset.sum_eq_zero
      intro b hb
      rw [hβ b hb]; ring
    have hlhs : E1.formP M β (z + (-δ) • u) = -δ * E1.formP M β u := by
      have := fp_comb_r (M := M) β z u 1 (-δ)
      simp only [one_smul, one_mul] at this
      rw [this, hzS]; ring
    have hrhs : E1.formP M β (z + (-δ) • u) = ∑ b ∈ S2, t b * E1.formP M β (E1.lamP (Glue.toF16 χ) e b) := by
      rw [hy1, formP_sum_r]
    refine ⟨bj, hbj, hXc, hXn, ?_⟩
    rcases hS2 with h | h
    · exfalso
      rw [h] at hrhs
      have : ∑ b ∈ S, t b * E1.formP M β (E1.lamP (Glue.toF16 χ) e b) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        rw [hβ b hb]; ring
      rw [this, hlhs] at hrhs
      have : δ * E1.formP M β u = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact hpa h0
    · rw [h, Finset.sum_insert hbj] at hrhs
      have : ∑ b ∈ S, t b * E1.formP M β (E1.lamP (Glue.toF16 χ) e b) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        rw [hβ b hb]; ring
      rw [this, add_zero, hlhs] at hrhs
      have htpos : 0 < t bj := ht bj (by rw [h]; exact Finset.mem_insert_self _ _)
      have h5 : 0 < E1.formP M β u * E1.formP M β u := mul_self_pos.2 hpa
      have h6 : t bj * (E1.formP M β (E1.lamP (Glue.toF16 χ) e bj) * E1.formP M β u) < 0 := by
        calc t bj * (E1.formP M β (E1.lamP (Glue.toF16 χ) e bj) * E1.formP M β u)
            = (t bj * E1.formP M β (E1.lamP (Glue.toF16 χ) e bj)) * E1.formP M β u := by ring
          _ = (-δ * E1.formP M β u) * E1.formP M β u := by rw [hrhs]
          _ = -δ * (E1.formP M β u * E1.formP M β u) := by ring
          _ < 0 := by nlinarith
      exact neg_of_mul_neg_right h6 htpos.le
  obtain ⟨T1, hT1c, hST1, hT1n⟩ := hF1a S hS
  obtain ⟨b1, hb1, hb1e⟩ := hfull T1 hT1c hST1 hT1n
  subst hb1e
  have hp1 := hnz b1 hb1 hT1c hT1n
  obtain ⟨bj, hbj, hjc, hjn, hjp⟩ := claim b1 hp1
  rcases lt_or_gt_of_ne hp1 with hneg | hpos
  · refine ⟨b1, bj, hT1c, hT1n, hjc, hjn, hneg, ?_⟩
    by_contra hcon
    push_neg at hcon
    nlinarith
  · refine ⟨bj, b1, hjc, hjn, hT1c, hT1n, ?_, hpos⟩
    by_contra hcon
    push_neg at hcon
    nlinarith

end Main

section Plane

open F26 G3C

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem withRestr (χ : Bicolouring cs) (i : B) {Q : Prop}
    (k : ∀ (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W']
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (ι : B' → B), Pres χ i χ' ι → Q) : Q := by
  classical
  let K : Set B := {k | k ≠ i}
  let cs' := F13.Para.paraSystem cs K
  have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
    intro k l hkl
    have hc := (χ.comm k.1 l.1 hkl).eq
    show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
    exact hc
  let χ' : F26.Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
  exact k K (F13.parabolic cs K) (F13.restrictMatrix M K) cs' χ' Subtype.val
    ⟨Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩,
      fun k l => rfl, fun k => rfl⟩

theorem planeAll (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ))
    (hT : T ∈ F16.gammaC (Glue.toF16 χ)) (hcard : T.card + 2 = Fintype.card B) (i : B)
    (hi : F16.simpleRoot i ∈ G3.PhiS χ e T) :
    ∃ β : B →₀ ℝ, β ∈ positiveRoots cs ∧ β ∈ G3.PhiS χ e T ∧ β i = 0 ∧
      (∀ δ ∈ G3.PhiS χ e T, ∃ a b : ℝ, δ = a • F16.simpleRoot i + b • β) ∧
      (∀ δ ∈ G3.PhiS χ e T, δ i = 0 → δ = β ∨ δ = -β) ∧
      ∃ b b' : B →₀ ℝ, insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
        insert b' T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b' T).card = Fintype.card B - 1 ∧
        E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) = 0 ∧
        E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) e b') = 0 ∧
        E1.formP M β (E1.lamP (Glue.toF16 χ) e b) < 0 ∧ 0 < E1.formP M β (E1.lamP (Glue.toF16 χ) e b') := by
  refine withRestr χ i (fun B' W' _ M' _ _ cs' χ' ι hP => ?_)
  obtain ⟨hnt, hins⟩ := F4A.unitProof_F4A B W M cs (Glue.toF16 χ) e T hT i hi
  obtain ⟨S', hS'c, hEq⟩ := (e4c_iff hP _).1 ⟨hins, Finset.mem_insert_self _ _⟩
  have hEq' : insert (-F16.simpleRoot i) T = insert (-F16.simpleRoot i) (S'.image (Finsupp.mapDomain ι)) := hEq
  have hn2 : -F16.simpleRoot i ∉ S'.image (Finsupp.mapDomain ι) := by
    intro h
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
    have := map_out hP x
    rw [hx] at this
    simp [F16.simpleRoot] at this
  have hTeq : T = S'.image (Finsupp.mapDomain ι) := by
    calc T = (insert (-F16.simpleRoot i) T).erase (-F16.simpleRoot i) := (Finset.erase_insert hnt).symm
      _ = (insert (-F16.simpleRoot i) (S'.image (Finsupp.mapDomain ι))).erase (-F16.simpleRoot i) := by
        rw [hEq']
      _ = S'.image (Finsupp.mapDomain ι) := Finset.erase_insert hn2
  have hcardB := card_eq hP
  have hS'card : S'.card + 1 = Fintype.card B' := by
    have : T.card = S'.card := by
      rw [hTeq, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hP.inj)]
    omega
  have hF1' : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ' e S')) + S'.card = Fintype.card B' :=
    F1C.unitProof_F1C B' W' M' cs' (Glue.toF16 χ') e S' hS'c
  have hfr : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ' e S')) = 1 := by omega
  obtain ⟨β0, hβ0P, hβ0ne⟩ : ∃ x ∈ G3.PhiS χ' e S', x ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : Submodule.span ℝ (G3.PhiS χ' e S') = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [this] at hfr
    simp at hfr
  obtain ⟨β', hβ'P, hβ'p⟩ : ∃ β' ∈ G3.PhiS χ' e S', β' ∈ positiveRoots cs' := by
    rcases (Glue.root_nonneg_or_nonpos cs' β0 hβ0P.1).1 with hnn | hnp
    · exact ⟨β0, hβ0P, hβ0P.1, hnn⟩
    · refine ⟨-β0, ⟨(Glue.neg_mem_roots_iff cs' β0).2 hβ0P.1, fun b hb => ?_⟩,
        (Glue.neg_mem_roots_iff cs' β0).2 hβ0P.1, ?_⟩
      · rw [HXE1Aux.formP_neg, hβ0P.2 b hb]; simp
      · intro k
        simpa using hnp k
  have hβp : Finsupp.mapDomain ι β' ∈ positiveRoots cs := pos_map hP hβ'p
  have hβΦ : Finsupp.mapDomain ι β' ∈ G3.PhiS χ e T := (mem_Phi_iff2 hP e hTeq hβ'p).1 hβ'P
  have hβi : Finsupp.mapDomain ι β' i = 0 := map_out hP β'
  have hβ0 : Finsupp.mapDomain ι β' ≠ 0 := root_ne_zero hβp.1
  have hF1 : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e T)) + T.card = Fintype.card B :=
    F1C.unitProof_F1C B W M cs (Glue.toF16 χ) e T hT
  have hspan_le : Submodule.span ℝ {F16.simpleRoot i, Finsupp.mapDomain ι β'} ≤
      Submodule.span ℝ (G3.PhiS χ e T) := by
    apply Submodule.span_le.2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Submodule.subset_span hi
    · rw [hx]; exact Submodule.subset_span hβΦ
  have hU : Submodule.span ℝ {F16.simpleRoot i, Finsupp.mapDomain ι β'} =
      Submodule.span ℝ (G3.PhiS χ e T) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_pair i hβi hβ0]; omega)
  have hdec : ∀ δ ∈ G3.PhiS χ e T, ∃ a b : ℝ, δ = a • F16.simpleRoot i + b • Finsupp.mapDomain ι β' := by
    intro δ hδ
    have : δ ∈ Submodule.span ℝ {F16.simpleRoot i, Finsupp.mapDomain ι β'} := by
      rw [hU]; exact Submodule.subset_span hδ
    obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 this
    exact ⟨a, b, h.symm⟩
  have huniq : ∀ δ ∈ G3.PhiS χ e T, δ i = 0 →
      δ = Finsupp.mapDomain ι β' ∨ δ = -Finsupp.mapDomain ι β' := by
    intro δ hδ hδi
    obtain ⟨a, b, h⟩ := hdec δ hδ
    have h1 : δ i = a := by rw [h]; simp [F16.simpleRoot, hβi]
    have ha : a = 0 := by rw [← h1]; exact hδi
    have h2 : δ = b • Finsupp.mapDomain ι β' := by rw [h, ha]; simp
    have h3 := HXG2Aux.form_root cs hδ.1
    rw [h2, HXG2Aux.formP_smul, HXG2Aux.form_root cs hβΦ.1] at h3
    have hbb : b * b = 1 := by linarith
    rcases mul_self_eq_one_iff.1 hbb with hb | hb
    · left; rw [h2, hb, one_smul]
    · right; rw [h2, hb]; simp
  refine ⟨Finsupp.mapDomain ι β', hβp, hβΦ, hβi, hdec, huniq, ?_⟩
  obtain ⟨b1, b2, h1, c1, h2, c2, p1, p2⟩ := sides χ' e S' hS'c hS'card β' hβ'P.1 hβ'P.2
  obtain ⟨k1, d1⟩ := conc2 hP hTeq hS'card b1 h1 c1
  obtain ⟨k2, d2⟩ := conc2 hP hTeq hS'card b2 h2 c2
  exact ⟨Finsupp.mapDomain ι b1, Finsupp.mapDomain ι b2, k1, d1, k2, d2,
    alpha_orth χ i e _ (map_out hP b1), alpha_orth χ i e _ (map_out hP b2),
    by rw [form_lam hP]; exact p1, by rw [form_lam hP]; exact p2⟩

theorem isPlane (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (i : B)
    (hiΦ : F16.simpleRoot i ∈ G3.PhiS χ e T) (β : B →₀ ℝ) (hβΦ : β ∈ G3.PhiS χ e T) (hβi : β i = 0)
    (hdec : ∀ δ ∈ G3.PhiS χ e T, ∃ a b : ℝ, δ = a • F16.simpleRoot i + b • β) :
    G1.IsPlane (cs := cs) (G3.PhiS χ e T) := by
  have hβ0 : β ≠ 0 := root_ne_zero hβΦ.1
  refine ⟨Submodule.span ℝ {F16.simpleRoot i, β}, finrank_pair i hβi hβ0,
    ⟨F16.simpleRoot i, alpha_root i, β, hβΦ.1, Submodule.subset_span (by simp),
      Submodule.subset_span (by simp), indep_pair i hβi hβ0⟩, ?_⟩
  ext δ
  constructor
  · intro hδ
    obtain ⟨a, b, h⟩ := hdec δ hδ
    exact ⟨hδ.1, Submodule.mem_span_pair.2 ⟨a, b, h.symm⟩⟩
  · rintro ⟨hr, hU⟩
    obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.1 hU
    refine ⟨hr, fun c hc => ?_⟩
    rw [← h, HXG2Aux.formP_comb, hiΦ.2 c hc, hβΦ.2 c hc]
    simp

end Plane

section Key

open F26 G3C

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem key (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ)) (hH : Hyp χ T)
    (hneg : ∀ j : B, -F16.simpleRoot j ∉ T) (IH' : Good χ (!e) (Fp χ e T)) (i : B)
    (hic : χ.colour i = !e) (hi : F16.simpleRoot i ∈ G3.PhiS χ e T)
    (hno : ∀ k : B, χ.colour k = !e → F16.simpleRoot k ∈ G3.PhiS χ e T → k = i)
    (γ : B →₀ ℝ) (hγ : γ ∈ G3.PhiS χ e T) (hγp : γ ∈ positiveRoots cs) (hγne : γ ≠ F16.simpleRoot i) :
    ∃ b : B →₀ ℝ, insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ (insert b T).card = Fintype.card B - 1 ∧
      E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 ∧
      E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) < 0 := by
  have hT := hH.2.1
  have hH' := fp_hyp χ e T hH
  have hT' := hH'.2.1
  have hcard' : (Fp χ e T).card + 2 = Fintype.card B := by
    have := hH'.1; have := hH'.2.2; omega
  have hi' : F16.simpleRoot i ∈ G3.PhiS χ (!e) (Fp χ e T) := by
    rw [phi_fp χ e T hT hneg, cK_alpha χ e i hic]
    refine ⟨neg_alpha_root χ e i hic, fun b hb => ?_⟩
    rw [HXE1Aux.formP_neg, hi.2 b hb]; simp
  have hγ' : cK χ e γ ∈ G3.PhiS χ (!e) (Fp χ e T) :=
    (phi_fp χ e T hT hneg _).2 (by rw [cK_twice]; exact hγ)
  have hγ'p : cK χ e γ ∈ positiveRoots cs :=
    cK_pos χ e γ hγp (fun k hk h => hγne (by
      have := hno k hk (h ▸ hγ)
      rw [h, this]))
  have hne' : cK χ e γ ≠ F16.simpleRoot i := by
    intro h
    have h2 : γ = -F16.simpleRoot i := by
      have := congrArg (cK χ e) h
      rw [cK_twice, cK_alpha χ e i hic] at this
      exact this
    have := hγp.2 i
    rw [h2] at this
    norm_num [F16.simpleRoot] at this
  obtain ⟨β', hβ'p, hβ'Φ, hβ'i, hdec', -, -⟩ := planeAll χ (!e) (Fp χ e T) hT' hcard' i hi'
  have hres : ∃ b' : B →₀ ℝ, insert b' (Fp χ e T) ∈ F16.gammaC (Glue.toF16 χ) ∧
      (insert b' (Fp χ e T)).card = Fintype.card B - 1 ∧
      E1.formP M (cK χ e γ) (E1.lamP (Glue.toF16 χ) (!e) b') = 0 ∧
      0 < E1.formP M (F16.simpleRoot i) (E1.lamP (Glue.toF16 χ) (!e) b') := by
    by_cases hbas : G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e γ)
    · have hαb : G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (F16.simpleRoot i) :=
        (F4B.unitProof_F4B B W M cs (Glue.toF16 χ) (!e) (Fp χ e T) hT' i hi').1
      obtain ⟨b1, b2, h1, c1, h2, c2, f1, f2, g1, g2⟩ :=
        IH'.1 (cK χ e γ) (F16.simpleRoot i) hbas hαb (fun h => hne' h.symm)
      exact ⟨b2, h2, c2, f2, g2⟩
    · have hnb : G1.IsNonBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (cK χ e γ) := ⟨hγ', hγ'p, hbas⟩
      have hplane := isPlane χ (!e) (Fp χ e T) i hi' β' hβ'Φ hβ'i hdec'
      obtain ⟨β₁, β₂, hne12, hB, hE, -, -, -⟩ :=
        G1.unitProof_G1 B W M cs χ (!e) _ hplane ⟨_, hnb⟩
      have h1 := basic_cls χ (!e) (Fp χ e T) i β' hi' hβ'p hβ'Φ hβ'i hdec' β₁ ((hB β₁).2 (Or.inl rfl))
      have h2 := basic_cls χ (!e) (Fp χ e T) i β' hi' hβ'p hβ'Φ hβ'i hdec' β₂ ((hB β₂).2 (Or.inr rfl))
      have hEsw : E1.Eform (Glue.toF16 χ) (!e) β' (F16.simpleRoot i) = 0 := by
        rw [HXE1Aux.Eswap (Glue.toF16 χ) (!e) β' (F16.simpleRoot i), Bool.not_not,
          HXE1Aux.partB1 (Glue.toF16 χ) e i β' hic]
        exact hβ'i
      have hfirst : G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) β' ∧
          G1.IsBasic cs (G3.PhiS χ (!e) (Fp χ e T)) (F16.simpleRoot i) ∧
          E1.Eform (Glue.toF16 χ) (!e) (F16.simpleRoot i) β' < 0 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne12
        · exfalso
          rw [h1, h2, hEsw] at hE
          exact lt_irrefl _ hE
        · refine ⟨?_, ?_, ?_⟩
          · rw [← h1]; exact (hB β₁).2 (Or.inl rfl)
          · rw [← h2]; exact (hB β₂).2 (Or.inr rfl)
          · rw [h1, h2] at hE; exact hE
        · exact absurd (h1.trans h2.symm) hne12
      obtain ⟨hbβ, hbα, hEneg⟩ := hfirst
      have hfirst' : G2.IsFirst χ (!e) (G3.PhiS χ (!e) (Fp χ e T)) β' :=
        ⟨hbβ, F16.simpleRoot i, hbα, fun h => by
          have := congrArg (fun v => v i) h
          simp [F16.simpleRoot, hβ'i] at this, hEneg⟩
      obtain ⟨b', h1', c1', f1, g1⟩ := IH'.2 (cK χ e γ) β' hnb hfirst'
      obtain ⟨a, b, hab⟩ := hdec' (cK χ e γ) hγ'
      obtain ⟨ha, hb⟩ := coef_nonneg i hβ'p hβ'i hγ'p hab
      have hapos : 0 < a := by
        rcases ha.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h] at hab
          have h3 : cK χ e γ = b • β' := by rw [hab]; simp
          have h4 := smul_root_eq hγ'.1 hβ'Φ.1 hb h3
          exact hbas (by rw [h4]; exact hbβ)
      have hbpos : 0 < b := by
        rcases hb.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h] at hab
          have h3 : cK χ e γ = a • F16.simpleRoot i := by rw [hab]; simp
          exact hne' (smul_root_eq hγ'.1 hi'.1 ha h3)
      refine ⟨b', h1', c1', f1, ?_⟩
      rw [hab, HXG2Aux.formP_comb] at f1
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_pos hbpos (neg_pos.2 g1), mul_nonneg hapos.le (neg_nonneg.2 hcon)]
  obtain ⟨b', h1, c1, f1, g1⟩ := hres
  have hnb' : ¬ ∃ j : B, (Glue.toF16 χ).colour j = !e ∧ b' = -F16.simpleRoot j := by
    rintro ⟨j, hj, rfl⟩
    rw [pair_alpha, if_pos hic] at g1
    by_cases hji : j = i <;> simp [F16.simpleRoot, hji] at g1 <;> linarith
  obtain ⟨b, hb1, hb2, hbf⟩ := liftLabel2 χ e T hH hneg b' hnb' h1 c1
  refine ⟨b, hb1, hb2, ?_, ?_⟩
  · rw [hbf]; exact f1
  · rw [hbf, cK_alpha χ e i hic, HXE1Aux.formP_neg]; linarith

end Key

end HXG3C4Aux

theorem G3C4.unitProof_G3C4 : G3C4.UNIT_G3C4 := by
  intro B W _ M _ _ cs n hIH hn χ e T hH hneg hne hα hIH'
  obtain ⟨i, hic, hiΦ⟩ := hα
  have hT := hH.2.1
  have hcard : T.card + 2 = Fintype.card B := by
    have := hH.1; have := hH.2.2; omega
  obtain ⟨hnt, hins⟩ := F4A.unitProof_F4A B W M cs (F26.Glue.toF16 χ) e T hT i hiΦ
  obtain ⟨β, hβp, hβΦ, hβi, hdec, huniq, hs⟩ := HXG3C4Aux.planeAll χ e T hT hcard i hiΦ
  have hbasic : ∀ δ, G1.IsBasic cs (G3.PhiS χ e T) δ → δ = F16.simpleRoot i ∨ δ = β :=
    fun δ h => HXG3C4Aux.basic_cls χ e T i β hiΦ hβp hβΦ hβi hdec δ h
  have hne_αβ : F16.simpleRoot i ≠ β := by
    intro h
    have := congrArg (fun v => v i) h
    simp [F16.simpleRoot, hβi] at this
  have hkeq : ∀ k, k ≠ i → F16.simpleRoot k ∈ G3.PhiS χ e T → F16.simpleRoot k = β := by
    intro k hki hkΦ
    rcases huniq _ hkΦ (by simp [F16.simpleRoot, Finsupp.single_apply, hki]) with h | h
    · exact h
    · exfalso
      have h3 := congrArg (fun v => v k) h
      simp [F16.simpleRoot] at h3
      have := hβp.2 k
      linarith
  have hce : χ.colour i ≠ e := by rw [hic]; cases e <;> simp
  refine ⟨?_, ?_⟩
  · intro γ γm hγ hγm hne'
    rcases hbasic γ hγ with h1 | h1
    · have hγm' : γm = β := by
        rcases hbasic γm hγm with h2 | h2
        · exact absurd (h2.trans h1.symm) hne'
        · exact h2
      rw [h1, hγm']
      exact hs
    · have hγm' : γm = F16.simpleRoot i := by
        rcases hbasic γm hγm with h2 | h2
        · exact h2
        · exact absurd (h2.trans h1.symm) hne'
      rw [h1, hγm']
      by_cases hk : ∃ k, χ.colour k = !e ∧ β = F16.simpleRoot k
      · obtain ⟨k, hkc, hkβ⟩ := hk
        have hki : k ≠ i := by
          intro h
          rw [h] at hkβ
          exact hne_αβ hkβ.symm
        have hkΦ : F16.simpleRoot k ∈ G3.PhiS χ e T := hkβ ▸ hβΦ
        obtain ⟨β2, hβ2p, hβ2Φ, hβ2k, -, huniq2, b, b', c1, c2, c3, c4, f1, f2, g1, g2⟩ :=
          HXG3C4Aux.planeAll χ e T hT hcard k hkΦ
        have hαβ2 : F16.simpleRoot i = β2 := by
          rcases huniq2 _ hiΦ (by simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hki]) with h | h
          · exact h
          · exfalso
            have h3 := congrArg (fun v => v i) h
            simp [F16.simpleRoot] at h3
            have := hβ2p.2 i
            linarith
        rw [hkβ]
        rw [← hαβ2] at g1 g2
        exact ⟨b, b', c1, c2, c3, c4, f1, f2, g1, g2⟩
      · push_neg at hk
        have hno : ∀ k, χ.colour k = !e → F16.simpleRoot k ∈ G3.PhiS χ e T → k = i := by
          intro k hkc hkΦ
          by_contra hki
          exact hk k hkc (hkeq k hki hkΦ).symm
        obtain ⟨b, c1, c2, f1, g1⟩ := HXG3C4Aux.key χ e T hH hneg hIH' i hic hiΦ hno β hβΦ hβp
          (fun h => hne_αβ h.symm)
        refine ⟨b, -F16.simpleRoot i, c1, c2, hins, ?_, f1, ?_, g1, ?_⟩
        · rw [Finset.card_insert_of_notMem (hneg i)]; omega
        · exact (HXG3C4Aux.pair_neg_simple χ e i β).2 hβi
        · rw [HXG3C4Aux.pair_alpha, if_neg hce]; simp [F16.simpleRoot]
  · intro γ β₁ hγ hfirst
    obtain ⟨hγΦ, hγp, hγnb⟩ := hγ
    obtain ⟨hb1, β₂, hb2, hne2, hE⟩ := hfirst
    have hβ1 : β₁ = F16.simpleRoot i ∧ β₂ = β := by
      rcases hbasic β₁ hb1 with h1 | h1
      · refine ⟨h1, ?_⟩
        rcases hbasic β₂ hb2 with h2 | h2
        · exact absurd (h2.trans h1.symm) hne2
        · exact h2
      · exfalso
        rcases hbasic β₂ hb2 with h2 | h2
        · rw [h1, h2, HXE1Aux.partB1 (F26.Glue.toF16 χ) e i β hic, hβi] at hE
          exact lt_irrefl _ hE
        · exact hne2 (h2.trans h1.symm)
    obtain ⟨hβ1a, hβ2b⟩ := hβ1
    rw [hβ2b, hβ1a] at hE
    have hno : ∀ k, χ.colour k = !e → F16.simpleRoot k ∈ G3.PhiS χ e T → k = i := by
      intro k hkc hkΦ
      by_contra hki
      have hk := hkeq k hki hkΦ
      rw [← hk, HXE1Aux.partB1 (F26.Glue.toF16 χ) e k (F16.simpleRoot i) hkc] at hE
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hki] at hE
    have hγne : γ ≠ F16.simpleRoot i := by
      intro h
      apply hγnb
      rw [h, ← hβ1a]
      exact hb1
    obtain ⟨b, c1, c2, f1, g1⟩ := HXG3C4Aux.key χ e T hH hneg hIH' i hic hiΦ hno γ hγΦ hγp hγne
    exact ⟨b, c1, c2, f1, by rw [hβ1a]; exact g1⟩
