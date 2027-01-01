/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace Refl

section Internal

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W` the root set is finite: it is the image of `W × B` (the index set is finite by
`Glue.finite_index`). -/
theorem roots_finite [Finite W] (cs : CoxeterSystem M W) : (roots cs).Finite := by
  have : Finite B := Glue.finite_index cs
  have h : roots cs = Set.range (fun p : W × B =>
      CoxeterSystem.geometricRepresentation cs p.1 (simpleRoot p.2)) := by
    ext β
    constructor
    · rintro ⟨w, i, rfl⟩
      exact ⟨(w, i), rfl⟩
    · rintro ⟨⟨w, i⟩, rfl⟩
      exact ⟨w, i, rfl⟩
  rw [h]
  exact Set.finite_range _

/-- A word in letters of `J` fixes every coordinate outside `J` (each `σ(s_j)` changes only the `j`-th
coordinate). -/
theorem wordProd_apply_of_not_mem (cs : CoxeterSystem M W) {J : Set B} :
    ∀ ω : List B, (∀ i ∈ ω, i ∈ J) → ∀ (v : B →₀ ℝ) (l : B), l ∉ J →
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) v l = v l := by
  intro ω
  induction ω with
  | nil =>
    intro _ v l _
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons j ω ih =>
    intro hω v l hl
    have hj : j ∈ J := hω j List.mem_cons_self
    have hlj : l ≠ j := by
      rintro rfl
      exact hl hj
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
      Glue.simple_apply_apply_of_ne cs j _ hlj,
      ih (fun i hi => hω i (List.mem_cons_of_mem j hi)) v l hl]

/-- If `B(β, -)` vanishes on the hyperplane `γ^⊥`, then `β` is a multiple of `γ` (finite `W`). -/
theorem eq_smul_of_forall_ker [Finite W] (cs : CoxeterSystem M W) {γ β : B →₀ ℝ}
    (hBγ : 0 < CoxeterMatrix.geometricForm M γ γ)
    (h : ∀ x, CoxeterMatrix.geometricForm M γ x = 0 → CoxeterMatrix.geometricForm M β x = 0) :
    ∃ r : ℝ, β = r • γ := by
  refine ⟨CoxeterMatrix.geometricForm M γ β / CoxeterMatrix.geometricForm M γ γ, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r = CoxeterMatrix.geometricForm M γ β / CoxeterMatrix.geometricForm M γ γ := ⟨_, rfl⟩
  rw [← hr]
  have h2 : CoxeterMatrix.geometricForm M γ (β - r • γ) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hBγ.ne', sub_self]
  have h1 : CoxeterMatrix.geometricForm M β (β - r • γ) = 0 := h _ h2
  have h3 : CoxeterMatrix.geometricForm M (β - r • γ) (β - r • γ) = 0 := by
    rw [LinearMap.map_sub₂, LinearMap.map_smul₂, h1, h2, smul_zero, sub_zero]
  have h0 : β - r • γ = 0 := by
    by_contra hne
    have := Glue.geometricForm_pos cs _ hne
    linarith
  exact sub_eq_zero.mp h0

end Internal

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem refl_lines [Finite W] (cs : CoxeterSystem M W) (J : Set B) (t : W) (ht : t ∈ parabolic cs J)
    (γ : B →₀ ℝ) (hγ : γ ≠ 0)
    (hrefl : ∀ v, CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * CoxeterMatrix.geometricForm M γ v / CoxeterMatrix.geometricForm M γ γ) • γ)
    (hA : Defs.SuppAFacts cs) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ u ∈ parabolic cs J, ∃ j ∈ J,
      γ = r • CoxeterSystem.geometricRepresentation cs u (simpleRoot j) := by
  classical
  have hBγ : 0 < CoxeterMatrix.geometricForm M γ γ := Glue.geometricForm_pos cs γ hγ
  -- `σ(t) γ = -γ`
  have hneg : CoxeterSystem.geometricRepresentation cs t γ = -γ := by
    rw [hrefl γ, mul_div_assoc, div_self hBγ.ne', mul_one, two_smul]
    abel

  -- into the open chamber, is fixed by a conjugate of `t`, so `t = 1`)
  have hprop : ∃ β ∈ roots cs, ∃ r : ℝ, γ = r • β := by
    by_contra hno
    have hex : ∀ β : roots cs, ∃ x ∈ LinearMap.ker (CoxeterMatrix.geometricForm M γ),
        CoxeterMatrix.geometricForm M β.1 x ≠ 0 := by
      rintro ⟨β, hβ⟩
      by_contra hall
      have hall' : ∀ x, CoxeterMatrix.geometricForm M γ x = 0 →
          CoxeterMatrix.geometricForm M β x = 0 := by
        intro x hx
        by_contra hne
        exact hall ⟨x, LinearMap.mem_ker.mpr hx, hne⟩
      obtain ⟨r, hβr⟩ := eq_smul_of_forall_ker cs hBγ hall'
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hβr
        exact Glue.root_ne_zero cs hβ hβr
      apply hno
      refine ⟨β, hβ, r⁻¹, ?_⟩
      rw [hβr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    have : Finite (roots cs) := (roots_finite cs).to_subtype
    obtain ⟨x, hxker, hxne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
      (LinearMap.ker (CoxeterMatrix.geometricForm M γ))
      (fun β : roots cs => CoxeterMatrix.geometricForm M β.1) hex
    have hx0 : CoxeterMatrix.geometricForm M γ x = 0 := LinearMap.mem_ker.mp hxker
    have htx : CoxeterSystem.geometricRepresentation cs t x = x := by
      rw [hrefl x, hx0, mul_zero, zero_div, zero_smul, sub_zero]
    obtain ⟨w, hw⟩ := Glue.exists_mem_closedChamber cs x
    have hopen : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w x) := by
      intro i
      have hne : CoxeterMatrix.geometricForm M (simpleRoot i)
          (CoxeterSystem.geometricRepresentation cs w x) ≠ 0 := by
        rw [← Glue.geometricRepresentation_apply_inv_apply cs w (simpleRoot i),
          Glue.geometricForm_geometricRepresentation]
        exact hxne ⟨CoxeterSystem.geometricRepresentation cs w⁻¹ (simpleRoot i), w⁻¹, i, rfl⟩
      exact lt_of_le_of_ne (hw i) (Ne.symm hne)
    have hfix : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs (w * t * w⁻¹)
          (CoxeterSystem.geometricRepresentation cs w x)) := by
      intro i
      rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
        Glue.geometricRepresentation_inv_apply_apply, htx]
      exact hopen i
    have h1 : w * t * w⁻¹ = 1 := Glue.eq_one_of_mem_openChamber cs hopen hfix
    have ht1 : t = 1 := by
      rw [mul_inv_eq_one] at h1
      exact mul_left_cancel (h1.trans (mul_one w).symm)
    rw [ht1, Glue.geometricRepresentation_one_apply] at hneg
    apply hγ
    ext i
    have hi := congrArg (fun v : B →₀ ℝ => v i) hneg
    simp only [Finsupp.neg_apply] at hi
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  -- (2) the support of `γ` lies in `J`: `σ(t) γ = -γ`, and a word in letters of `J` fixes the
  -- coordinates outside `J`
  obtain ⟨β, hβ, r, hγr⟩ := hprop
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hγr
    exact hγ hγr
  obtain ⟨ω, hωJ, hωt⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp ht
  have hγJ : ∀ i, γ i ≠ 0 → i ∈ J := by
    intro i hi
    by_contra hiJ
    apply hi
    have h1 := wordProd_apply_of_not_mem cs ω hωJ γ i hiJ
    rw [hωt, hneg, Finsupp.neg_apply] at h1
    linarith
  have hβJ : ∀ i, β i ≠ 0 → i ∈ J := by
    intro i hi
    apply hγJ i
    rw [hγr, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero hr0 hi

  have hmem : β ∈ {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} := ⟨hβ, hβJ⟩
  rw [hA J] at hmem
  obtain ⟨u, hu, j, hj, hβu⟩ := hmem
  exact ⟨r, hr0, u, hu, j, hj, by rw [hβu]; exact hγr⟩

end Exports

end Refl

end F19
