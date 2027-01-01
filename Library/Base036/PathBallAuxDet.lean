/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace PathBallAuxDet

open Polynomial

/-! ## `Q m = 1 + z² + .. + z^(2m)` -/

section QDef

/-- `Q m = 1 + z² + .. + z^(2m)` in `ℝ[z]`. -/
noncomputable def Q (m : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1), (X : Polynomial ℝ) ^ (2 * k)

theorem Q_zero : Q 0 = 1 := by
  simp [Q]

theorem Q_succ (m : ℕ) : Q (m + 1) = Q m + X ^ (2 * (m + 1)) := by
  simp only [Q]
  rw [Finset.sum_range_succ]

theorem Q_one : Q 1 = 1 + X ^ 2 := by
  rw [Q_succ, Q_zero]

/-- The three-term recurrence `Q (m + 2) = (1 + z²) Q (m + 1) - z² Q m`. -/
theorem Q_rec (m : ℕ) : Q (m + 2) = (1 + X ^ 2) * Q (m + 1) - X ^ 2 * Q m := by
  rw [Q_succ (m + 1), Q_succ m]
  ring

/-- The split `Q (b + c + 1) = Q b + z^(2b+2) Q c`. -/
theorem Q_add (b c : ℕ) : Q (b + c + 1) = Q b + X ^ (2 * b + 2) * Q c := by
  induction c with
  | zero =>
    rw [Nat.add_zero, Q_succ, Q_zero]
    ring
  | succ c ih =>
    rw [show b + (c + 1) + 1 = (b + c + 1) + 1 by omega, Q_succ, ih, Q_succ c]
    ring

/-- The even coefficients: `[z^(2n)] Q m = 1` for `n ≤ m`, `0` otherwise. -/
theorem coeff_Q (m n : ℕ) : (Q m).coeff (2 * n) = if n ≤ m then 1 else 0 := by
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  have h : ∀ k, (if 2 * n = 2 * k then (1 : ℝ) else 0) = if n = k then 1 else 0 := by
    intro k
    by_cases hk : n = k
    · rw [ite_eq_left (by omega), ite_eq_left hk]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hn : n ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left hn]
  · rw [ite_eq_right (by omega), ite_eq_right hn]

theorem coeff_zero_Q (m : ℕ) : (Q m).coeff 0 = 1 := by
  have h := coeff_Q m 0
  rw [Nat.mul_zero, ite_eq_left (Nat.zero_le m)] at h
  exact h

end QDef

section Tri

/-- The matrix of a chain read through an index function `idx`: `1 + z²` where the indices agree, `-z` where they
are consecutive, `0` elsewhere (for an injective `idx`, `1 + z²` exactly on the diagonal). -/
noncomputable def idxMat {ι : Type*} (idx : ι → ℕ) : Matrix ι ι (Polynomial ℝ) :=
  Matrix.of fun k k' =>
    (if idx k = idx k' then 1 + X ^ 2 else 0) -
      C (if idx k + 1 = idx k' ∨ idx k' + 1 = idx k then (1 : ℝ) else 0) * X

/-- The `n × n` tridiagonal matrix: `1 + z²` on the diagonal, `-z` on the two off-diagonals. -/
noncomputable def tri (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
  idxMat fun a : Fin n => (a : ℕ)

theorem tri_apply (n : ℕ) (a b : Fin n) :
    tri n a b = (if (a : ℕ) = b then 1 + X ^ 2 else 0) -
      C (if (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a then (1 : ℝ) else 0) * X := rfl

theorem tri_submatrix_succ (n : ℕ) : (tri (n + 1)).submatrix Fin.succ Fin.succ = tri n := by
  ext a b
  simp only [Matrix.submatrix_apply, tri_apply, Fin.val_succ, Nat.add_right_cancel_iff]

theorem tri_zero_zero (n : ℕ) : tri (n + 1) 0 0 = 1 + X ^ 2 := by
  simp [tri_apply]

theorem tri_zero_one (n : ℕ) : tri (n + 2) 0 1 = -X := by
  simp [tri_apply]

theorem tri_one_zero (n : ℕ) : tri (n + 2) 1 0 = -X := by
  simp [tri_apply]

theorem tri_zero_succ_succ (n : ℕ) (k : Fin n) : tri (n + 2) 0 k.succ.succ = 0 := by
  have h1 : ¬ (((0 : Fin (n + 2)) : ℕ) = ((k.succ.succ : Fin (n + 2)) : ℕ)) := by
    rw [Fin.val_zero, Fin.val_succ, Fin.val_succ]
    omega
  have h2 : ¬ (((0 : Fin (n + 2)) : ℕ) + 1 = ((k.succ.succ : Fin (n + 2)) : ℕ) ∨
      ((k.succ.succ : Fin (n + 2)) : ℕ) + 1 = ((0 : Fin (n + 2)) : ℕ)) := by
    rw [Fin.val_zero, Fin.val_succ, Fin.val_succ]
    omega
  rw [tri_apply, ite_eq_right h1, ite_eq_right h2]
  simp

theorem tri_succ_succ_zero (n : ℕ) (k : Fin n) : tri (n + 2) k.succ.succ 0 = 0 := by
  have h1 : ¬ (((k.succ.succ : Fin (n + 2)) : ℕ) = ((0 : Fin (n + 2)) : ℕ)) := by
    rw [Fin.val_zero, Fin.val_succ, Fin.val_succ]
    omega
  have h2 : ¬ (((k.succ.succ : Fin (n + 2)) : ℕ) + 1 = ((0 : Fin (n + 2)) : ℕ) ∨
      ((0 : Fin (n + 2)) : ℕ) + 1 = ((k.succ.succ : Fin (n + 2)) : ℕ)) := by
    rw [Fin.val_zero, Fin.val_succ, Fin.val_succ]
    omega
  rw [tri_apply, ite_eq_right h1, ite_eq_right h2]
  simp

/-- The second minor of the first-row expansion: `det = -z · T n` (expand along its first column). -/
theorem det_minor_one (n : ℕ) :
    ((tri (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = -X * (tri n).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∀ k : Fin n,
      (-1 : Polynomial ℝ) ^ ((k.succ : Fin (n + 1)) : ℕ) *
          ((tri (n + 2)).submatrix Fin.succ (Fin.succAbove 1)) k.succ 0 *
        (((tri (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove k.succ) Fin.succ).det
        = 0 := by
    intro k
    rw [Matrix.submatrix_apply, Fin.one_succAbove_zero, tri_succ_succ_zero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun k _ => hrest k), add_zero]
  have hm : ((tri (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix (Fin.succAbove 0) Fin.succ =
      tri n := by
    ext a b
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.one_succAbove_succ, tri_apply,
      Fin.val_succ, Nat.add_right_cancel_iff]
  rw [hm, Matrix.submatrix_apply, Fin.one_succAbove_zero, Fin.succ_zero_eq_one, tri_one_zero]
  simp

/-- The recurrence of the tridiagonal determinants (Laplace along the first row). -/
theorem det_tri_succ_succ (n : ℕ) :
    (tri (n + 2)).det = (1 + X ^ 2) * (tri (n + 1)).det - X ^ 2 * (tri n).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ k : Fin n,
      (-1 : Polynomial ℝ) ^ ((k.succ.succ : Fin (n + 2)) : ℕ) * tri (n + 2) 0 k.succ.succ *
        ((tri (n + 2)).submatrix Fin.succ (Fin.succAbove k.succ.succ)).det = 0 := by
    intro k
    rw [tri_zero_succ_succ, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun k _ => hrest k), add_zero, Fin.succAbove_zero, tri_submatrix_succ,
    Fin.succ_zero_eq_one, det_minor_one, tri_zero_zero, tri_zero_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
  ring

/-- the determinant of a chain of `n` nodes with every label `3` is `Q n = 1 + z² + .. + z^(2n)`. -/
theorem det_tri (n : ℕ) : (tri n).det = Q n := by
  have h : ∀ m, (tri m).det = Q m ∧ (tri (m + 1)).det = Q (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [Matrix.det_fin_zero, Q_zero]
      · show (tri 1).det = Q 1
        rw [Matrix.det_fin_one, Q_one]
        exact tri_zero_zero 0
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [det_tri_succ_succ, ih.1, ih.2, Q_rec]
  exact (h n).1

/-- Two chains of `i` and `j` nodes whose indices are at distance at least `2` (`i + 1 ≤ g`): a block diagonal
matrix of two tridiagonal blocks. -/
theorem idxMat_sum (i j g : ℕ) (hg : i + 1 ≤ g) :
    idxMat (Sum.elim (fun a : Fin i => (a : ℕ)) (fun b : Fin j => g + (b : ℕ))) =
      Matrix.fromBlocks (tri i) 0 0 (tri j) := by
  refine Matrix.ext fun k k' => ?_
  rcases k with a | a <;> rcases k' with b | b
  · rfl
  · have ha := a.isLt
    have h1 : ¬ ((a : ℕ) = g + b) := by omega
    have h2 : ¬ ((a : ℕ) + 1 = g + b ∨ g + (b : ℕ) + 1 = a) := by omega
    show (if (a : ℕ) = g + b then 1 + X ^ 2 else 0) -
      C (if (a : ℕ) + 1 = g + b ∨ g + (b : ℕ) + 1 = a then (1 : ℝ) else 0) * X = 0
    rw [ite_eq_right h1, ite_eq_right h2]
    simp
  · have hb := b.isLt
    have h1 : ¬ (g + (a : ℕ) = b) := by omega
    have h2 : ¬ (g + (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = g + a) := by omega
    show (if g + (a : ℕ) = b then 1 + X ^ 2 else 0) -
      C (if g + (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = g + a then (1 : ℝ) else 0) * X = 0
    rw [ite_eq_right h1, ite_eq_right h2]
    simp
  · show (if g + (a : ℕ) = g + b then 1 + X ^ 2 else 0) -
      C (if g + (a : ℕ) + 1 = g + b ∨ g + (b : ℕ) + 1 = g + a then (1 : ℝ) else 0) * X = tri j a b
    have e1 : (g + (a : ℕ) = g + b) = ((a : ℕ) = b) := propext (by omega)
    have e2 : (g + (a : ℕ) + 1 = g + b ∨ g + (b : ℕ) + 1 = g + a) = ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :=
      propext (by omega)
    simp only [e1, e2, tri_apply]

/-- The determinant of two separated chains of `i` and `j` nodes is `Q i * Q j`. -/
theorem det_idxMat_sum (i j g : ℕ) (hg : i + 1 ≤ g) :
    (idxMat (Sum.elim (fun a : Fin i => (a : ℕ)) (fun b : Fin j => g + (b : ℕ)))).det = Q i * Q j := by
  rw [idxMat_sum i j g hg, Matrix.det_fromBlocks_zero₂₁, det_tri, det_tri]

end Tri

/-! ## The coefficients of `Q a Q b / Q (b + c + 1)` -/

section Series

/-- `[z^(2 l')] Q a Q b · Q (b + c + 1)⁻¹ = [l' ≤ a]` for `l' ≤ b` (the power series inverse exists: the constant
coefficient of `Q` is `1`). Proof: `Q a Q (b + c + 1) = Q a Q b + z^(2b+2) Q a Q c`, so the quotient is
`Q a - z^(2b+2) (..)`, whose coefficients below `z^(2b+2)` are those of `Q a`. -/
theorem coeff_ratio (a b c l' : ℕ) (hl' : l' ≤ b) :
    PowerSeries.coeff (2 * l')
        (((Q a * Q b : Polynomial ℝ) : PowerSeries ℝ) * ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ)⁻¹) =
      if l' ≤ a then 1 else 0 := by
  have h0 : PowerSeries.constantCoeff ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_Q]
    exact one_ne_zero
  have hinv := PowerSeries.mul_inv_cancel ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ) h0
  have hpoly : Q a * Q (b + c + 1) = Q a * Q b + X ^ (2 * b + 2) * (Q a * Q c) := by
    rw [Q_add]
    ring
  have hser : ((Q a : Polynomial ℝ) : PowerSeries ℝ) =
      ((Q a * Q b : Polynomial ℝ) : PowerSeries ℝ) * ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ)⁻¹ +
        PowerSeries.X ^ (2 * b + 2) *
          (((Q a * Q c : Polynomial ℝ) : PowerSeries ℝ) *
            ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ)⁻¹) := by
    have h1 : ((Q a * Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ) *
        ((Q (b + c + 1) : Polynomial ℝ) : PowerSeries ℝ)⁻¹ = ((Q a : Polynomial ℝ) : PowerSeries ℝ) := by
      rw [Polynomial.coe_mul, mul_assoc, hinv, mul_one]
    rw [← h1, hpoly, Polynomial.coe_add, Polynomial.coe_mul (X ^ (2 * b + 2)), Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hc := congrArg (PowerSeries.coeff (2 * l')) hser
  rw [map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero, Polynomial.coeff_coe,
    coeff_Q] at hc
  exact hc.symm

end Series

end PathBallAuxDet

end F36
