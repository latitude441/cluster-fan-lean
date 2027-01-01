/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F73.Dom

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Such generators fix every y_i, so W_y is their common fixer"; for finite
`W` and a finite family `ys` of dominant vectors (`B(α_i, y) ≥ 0`), `g` fixes every `y ∈ ys` iff `g` lies in the standard
parabolic subgroup of the common zero walls. -/
theorem common_dominant_fixer [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (ys : Finset (B →₀ ℝ))
    (hdom : ∀ y ∈ ys, ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) (g : W) :
    (∀ y ∈ ys, F16.CoxeterSystem.geometricRepresentation cs g y = y) ↔
      g ∈ parabolic cs {i | ∀ y ∈ ys, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0} := by
  set y : B →₀ ℝ := ∑ y' ∈ ys, y' with hy
  have hdy : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) y := by
    intro i
    rw [hy, map_sum]
    exact Finset.sum_nonneg fun y' hy' => hdom y' hy' i
  have hset : {i | F16.CoxeterMatrix.geometricForm M (simpleRoot i) y = 0} =
      {i | ∀ y' ∈ ys, F16.CoxeterMatrix.geometricForm M (simpleRoot i) y' = 0} := by
    ext i
    simp only [Set.mem_setOf_eq]
    rw [hy, map_sum]
    exact Finset.sum_eq_zero_iff_of_nonneg fun y' hy' => hdom y' hy' i
  constructor
  · intro hg
    have hfix : F16.CoxeterSystem.geometricRepresentation cs g y = y := by
      rw [hy, map_sum]
      exact Finset.sum_congr rfl hg
    rw [← hset]
    exact (Bridge.fix_iff_mem_parabolic cs hdy g).1 hfix
  · intro hg
    change g ∈ Subgroup.closure _ at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      intro y' hy'
      rw [F16.Glue.geometricRepresentation_simple_apply, hi y' hy', mul_zero, zero_smul, sub_zero]
    | one =>
      intro y' _
      simp
    | mul a c _ _ iha ihc =>
      intro y' hy'
      rw [map_mul, Module.End.mul_apply, ihc y' hy', iha y' hy']
    | inv a _ ih =>
      intro y' hy'
      conv_lhs => rw [← ih y' hy']
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end F73.Dom
