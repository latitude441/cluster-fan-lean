/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue
public import Library.Base027.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace ChebGF

section GFAux

variable {B : Type*}

/-- The `(t, u)` entry of `D(z) = (1 + z²) I - 2 z N` after the coercion `ℝ[z] → ℝ⟦z⟧`. -/
theorem chebPolyMat_map_apply [DecidableEq B] (N : Matrix B B ℝ) (t u : B) :
    (Defs.chebPolyMat N).map (fun p => (p : PowerSeries ℝ)) t u =
      (if t = u then 1 + PowerSeries.X ^ 2 else 0) - PowerSeries.C (2 * N t u) * PowerSeries.X := by
  rw [Matrix.map_apply, Defs.chebPolyMat, Matrix.of_apply]
  by_cases h : t = u
  · rw [ite_eq_left h, ite_eq_left h, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  · rw [ite_eq_right h, ite_eq_right h, Polynomial.coe_sub, Polynomial.coe_zero, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]

/-- The `(t, s)` entry of `D(z) G(z)`: `(1 + z²) G_ts - ∑_u 2 N_tu z G_us`. -/
theorem chebGF_entry [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) (t s : B) :
    ((Defs.chebPolyMat N).map (fun p => (p : PowerSeries ℝ)) * Defs.chebGFMat N) t s =
      (1 + PowerSeries.X ^ 2) * PowerSeries.mk (fun j => chebV N (j + 1) t s) -
        ∑ u, PowerSeries.C (2 * N t u) *
          (PowerSeries.X * PowerSeries.mk (fun j => chebV N (j + 1) u s)) := by
  rw [Matrix.mul_apply]
  simp only [chebPolyMat_map_apply, Defs.chebGFMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

/-- The shift `z G_us = ∑_j V_j(t, s) z^j` (`V_0 = 0`). -/
theorem X_mul_chebSeries [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) (u s : B) :
    PowerSeries.X * PowerSeries.mk (fun j => chebV N (j + 1) u s) =
      PowerSeries.mk (fun j => chebV N j u s) := by
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk, Glue.chebV_zero]
    rfl
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end GFAux

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- coefficient `j` of the `(t, s)` entry is `V_{j+1} + V_{j-1} - 2 (N V_j)` at `(t, s)` (`V_1 = I`
at `j = 0`; `V_2 - 2 N V_1 = 0` at `j = 1`; the recursion for `j ≥ 2`). -/
theorem chebGF [Fintype B] [DecidableEq B] (N : Matrix B B ℝ) :
    (Defs.chebPolyMat N).map (fun p => (p : PowerSeries ℝ)) * Defs.chebGFMat N = 1 := by
  ext t s n
  rw [chebGF_entry, Matrix.one_apply]
  simp only [add_mul, one_mul, pow_two, mul_assoc, X_mul_chebSeries]
  rw [map_sub, map_add, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, Glue.chebV_zero, Nat.zero_add, Glue.chebV_one]
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, Matrix.one_apply]
    by_cases h : t = s
    · rw [ite_eq_left h, ite_eq_left h, PowerSeries.coeff_one, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  · have hR : PowerSeries.coeff (n + 1) (if t = s then (1 : PowerSeries ℝ) else 0) = 0 := by
      by_cases h : t = s
      · rw [ite_eq_left h, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      · rw [ite_eq_right h, map_zero]
    have hsum : ∑ u, 2 * N t u * chebV N (n + 1) u s = 2 * ∑ u, N t u * chebV N (n + 1) u s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun u _ => mul_assoc _ _ _)
    have hrec : chebV N (n + 1 + 1) = (2 : ℝ) • N * chebV N (n + 1) - chebV N n := Glue.chebV_add_two N n
    rw [hR, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, hsum, hrec, Matrix.sub_apply,
      Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    ring

end Exports

end ChebGF

end F27
