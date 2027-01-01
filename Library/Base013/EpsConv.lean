/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.EpsConv

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- One odd edge: if `M x y = 2k + 1`, then `(s_x s_y)^k s_x (s_x s_y)^(-k) = s_y`, so `s_x` and `s_y` are conjugate. -/
theorem isConj_simple_of_odd (cs : CoxeterSystem M W) {x y : B} (h : Odd (M x y)) :
    IsConj (cs.simple x) (cs.simple y) := by
  obtain ⟨k, hk⟩ := h
  have hord : (cs.simple x * cs.simple y) ^ (2 * k + 1) = 1 := by
    rw [← hk]
    exact cs.simple_mul_simple_pow x y
  -- `(s_x s_y)^(2k) = (s_x s_y)⁻¹ = s_y s_x`
  have h2k : (cs.simple x * cs.simple y) ^ (2 * k) = cs.simple y * cs.simple x := by
    have h1 : (cs.simple x * cs.simple y) ^ (2 * k) * (cs.simple x * cs.simple y) = 1 := by
      rw [← pow_succ]
      exact hord
    rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple]
  -- `s_x (s_y s_x)^k = (s_x s_y)^k s_x`
  have hsemi : SemiconjBy (cs.simple x) ((cs.simple y * cs.simple x) ^ k) ((cs.simple x * cs.simple y) ^ k) :=
    SemiconjBy.pow_right (mul_assoc (cs.simple x) (cs.simple y) (cs.simple x)).symm k
  refine isConj_iff.mpr ⟨(cs.simple x * cs.simple y) ^ k, ?_⟩
  calc (cs.simple x * cs.simple y) ^ k * cs.simple x * ((cs.simple x * cs.simple y) ^ k)⁻¹
      = (cs.simple x * cs.simple y) ^ k * (cs.simple x * (cs.simple y * cs.simple x) ^ k) := by
        rw [← inv_pow, mul_inv_rev, CoxeterSystem.inv_simple, CoxeterSystem.inv_simple, mul_assoc]
    _ = (cs.simple x * cs.simple y) ^ k * ((cs.simple x * cs.simple y) ^ k * cs.simple x) := by
        rw [hsemi.eq]
    _ = (cs.simple x * cs.simple y) ^ (2 * k) * cs.simple x := by
        rw [← mul_assoc, ← pow_add, two_mul]
    _ = cs.simple y := by
        rw [h2k, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one]

/-- If `i` and `j` are joined by a
walk of odd-labelled edges, then `s_i` and `s_j` are conjugate. -/
theorem lemmaEpsRes_converse (cs : CoxeterSystem M W) {i j : B} (h : OddJoined M i j) :
    IsConj (cs.simple i) (cs.simple j) := by
  unfold OddJoined at h
  induction h with
  | refl => exact IsConj.refl _
  | tail _ hxy ih => exact ih.trans (isConj_simple_of_odd cs hxy)

end F13.EpsConv
