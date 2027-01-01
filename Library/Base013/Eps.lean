/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Eps

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The sign character of the odd-joined class of `i` is liftable: `ε k = -1` if `k` is odd-joined to `i`, else `1`.
A label between the class and its complement is even (an odd label would join the class), and `0` is even. -/
theorem isLiftable_sign (i : B) [DecidablePred (OddJoined M i)] :
    M.IsLiftable (fun k => if OddJoined M i k then (-1 : ℤˣ) else 1) := by
  intro k k'
  by_cases hk : OddJoined M i k <;> by_cases hk' : OddJoined M i k'
  · simp only [ite_eq_left hk, ite_eq_left hk', neg_mul, one_mul, neg_neg, one_pow]
  · have hev : Even (M k k') := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      exact hk' (Relation.ReflTransGen.tail hk hodd)
    simp only [ite_eq_left hk, ite_eq_right hk', mul_one]
    exact hev.neg_one_pow
  · have hev : Even (M k k') := by
      rw [← Nat.not_odd_iff_even]
      intro hodd
      rw [M.symmetric] at hodd
      exact hk (Relation.ReflTransGen.tail hk' hodd)
    simp only [ite_eq_right hk, ite_eq_left hk', one_mul]
    exact hev.neg_one_pow
  · simp only [ite_eq_right hk, ite_eq_right hk', mul_one, one_pow]

/-- If `s_i` and `s_j` are conjugate, then `i` and
`j` are joined by a walk of odd-labelled edges. -/
theorem lemmaEpsRes (cs : CoxeterSystem M W) {i j : B} (h : IsConj (cs.simple i) (cs.simple j)) :
    OddJoined M i j := by
  classical
  by_contra hij
  have h1 := MonoidHom.map_isConj (cs.lift ⟨_, isLiftable_sign (M := M) i⟩) h
  have hii : OddJoined M i i := Relation.ReflTransGen.refl
  rw [isConj_iff_eq, cs.lift_apply_simple, cs.lift_apply_simple, ite_eq_left hii, ite_eq_right hij] at h1
  exact absurd (Units.ext_iff.mp h1) (by norm_num)

end F13.Eps
