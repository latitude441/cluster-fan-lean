/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base066.Basic
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base049.BaseApi
public import Library.Base059.BaseApi
public import Library.Base041.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F66

namespace Colour

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--  A class product is its own inverse: `(c_e)⁻¹ = c_e`. -/
theorem prod_inv [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    (χ.prod e)⁻¹ = χ.prod e :=
  inv_eq_of_mul_eq_one_right (F49.BaseApi.prod_mul_self16 cs χ e)

/-- distinct simple roots of one colour are orthogonal; -/
theorem prod_simpleRoot_of_colour [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B)
    (hk : χ.colour k = e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (F16.simpleRoot k) = -F16.simpleRoot k := by
  rw [F49.BaseApi.prod_apply16 cs χ e]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (F16.simpleRoot k)) • F16.simpleRoot j =
        (2 : ℝ) • F16.simpleRoot k := by
    rw [Finset.sum_eq_single k]
    · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
    · intro j hj hjk
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hjk
        (by rw [(Finset.mem_filter.1 hj).2, hk]), mul_zero, zero_smul]
    · intro hk'
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) hk'
  rw [hsum, two_smul]
  abel

/--
`B(α_j, ω_i) = 0` for every `j ≠ i`. -/
theorem prod_fundWt_of_colour_ne [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (e : Bool) (i : B) (hi : χ.colour i ≠ e) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [F49.BaseApi.prod_apply16 cs χ e]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e),
      (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (ω i)) • F16.simpleRoot j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hi (Finset.mem_filter.1 hj).2
    rw [hω i j, ite_eq_right hji, mul_zero, zero_smul]
  rw [hsum, sub_zero]

/-- `v = Σ v_j α_j`. -/
theorem form_fundWt_apply [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (i : B) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (ω i) v = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, Finsupp.add_apply]
  | single j r =>
    rw [F59.BaseApi.bh_single_eq_smul, map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hω i j,
      Finsupp.smul_apply, smul_eq_mul]
    unfold F16.simpleRoot
    by_cases h : j = i
    · subst h
      simp
    · rw [ite_eq_right h, Finsupp.single_eq_of_ne (Ne.symm h)]

/--  `σ(c_e)` is self-adjoint: `B(c_e u, v) = B(u, c_e v)`. -/
theorem form_prod_left [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) u) v =
      F16.CoxeterMatrix.geometricForm M u (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) v) := by
  rw [F59.BaseApi.bh_form_sigma_right cs (χ.prod e) u v, prod_inv cs χ e]

/--  For `θ i = i`: `B(ω_i, θ v) = B(ω_i, v)` (`θ` acts by
`Finsupp.mapDomain`; no involution and no `M`-hypothesis needed). -/
theorem form_fundWt_mapDomain_of_fixed [DecidableEq B] {ω : B → B →₀ ℝ} (hω : IsFundWt M ω)
    (θ : Equiv.Perm B) (i : B) (hi : θ i = i) (v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (ω i) (Finsupp.mapDomain θ v) =
      F16.CoxeterMatrix.geometricForm M (ω i) v := by
  have hs : θ.symm i = i := by
    rw [Equiv.symm_apply_eq]
    exact hi.symm
  rw [form_fundWt_apply hω, form_fundWt_apply hω, Finsupp.mapDomain_equiv_apply, hs]

/--
`σ(c_w) x_{σ(c_b) v} = -x_v`. -/
theorem cw_xv_cb16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) v)) = -F16.xv χ v :=
  F41.cw_xv_cb cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs) v

theorem xv_negSimple_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (i : B) (hi : χ.colour i = false) :
    F16.xv χ (-F16.simpleRoot i) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) :=
  ((F41.xv_simpleRoot cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs) ω hω).2 i hi).2.2

theorem xv_negSimple_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (i : B) (hi : χ.colour i = true) :
    F16.xv χ (-F16.simpleRoot i) = -((1 / 2 : ℝ) • ω i) :=
  ((F41.xv_simpleRoot cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs) ω hω).1 i hi).2

theorem xv_prod_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (F16.xv χ v)) := by
  have hb2 := F49.BaseApi.prod_mul_self16 cs χ true
  have hw2 := F49.BaseApi.prod_mul_self16 cs χ false
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod true)
        (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc, hb2, one_mul]
  have h2 := cw_xv_cb16 cs χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v)
  rw [← h1, F59.BaseApi.xv_cox cs χ v] at h2
  calc F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v)
      = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod false)
          (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v)) := by
        rw [hw2, F16.Glue.geometricRepresentation_one_apply]
    _ = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
            (F16.xv χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) v))) :=
        F16.Glue.geometricRepresentation_mul_apply cs _ _ _
    _ = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (F16.xv χ v)) := by
        rw [h2, map_neg]

/--  `-α_i` is an `(F, θ)`-A label iff `i` has the A colour
`!reflColour F` and `θ i = i`. -/
theorem isALabel_negSimple_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (θ : Equiv.Perm B)
    (i : B) :
    IsALabel χ F θ (-F16.simpleRoot i) ↔ χ.colour i = !F39.reflColour F ∧ θ i = i := by
  constructor
  · rintro ⟨j, hj, hθj, hij⟩
    have hji : j = i := F59.BaseApi.bh_simpleRoot_injective (neg_inj.1 hij).symm
    subst hji
    exact ⟨hj, hθj⟩
  · rintro ⟨hi, hθi⟩
    exact ⟨i, hi, hθi, rfl⟩

/-- `S = τ_b`, `S ∘ R = τ_w` on `Φ_{≥-1}`; `θ` preserves `Φ_{≥-1}`. -/
theorem Fp_eq_tauC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) :
    Fp χ F θ a = F49.tauC χ (F39.reflColour F) (Finsupp.mapDomain θ a) := by
  have hθa : Finsupp.mapDomain θ a ∈ F16.aPos cs :=
    F49.BaseApi.mapDomain_mem_aPos cs cs θ (fun k l => (hθM k l).symm) a ha
  cases F with
  | S => exact (F49.BaseApi.tau_eq16 cs χ).1 _
  | SR => exact (F49.BaseApi.tau_eq16 cs χ).2.2.1 _ hθa

/--  Off `-Π` of the other colour, `τ_e = σ(c_e)`. -/
theorem tauC_of_not [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (a : B →₀ ℝ)
    (h : ¬ ∃ i, χ.colour i ≠ e ∧ a = -F16.simpleRoot i) :
    F49.tauC χ e a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) a := by
  unfold F49.tauC
  exact ite_eq_right h

end Colour

end F66
