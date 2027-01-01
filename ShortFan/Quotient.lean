/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Quotients of a nonnegative matrix (Lemma 4.1 of the short paper on the doubled cluster fan)
-/

set_option linter.all false

namespace SHORTFAN
open Matrix

/-- an eigenvalue of a complex matrix with nonnegative real entries and a positive left subinvariant vector -/
theorem eig_bound {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (κ : ℝ) (hκ : ∀ j, ∑ i, w i * P i j ≤ κ * w j)
    (l : ℂ) (y : ι → ℂ) (hy : y ≠ 0) (h : ∀ i, ∑ j, (P i j : ℂ) * y j = l * y i) : ‖l‖ ≤ κ := by
  have hpos : 0 < ∑ i, w i * ‖y i‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (norm_nonneg _)) ⟨i, Finset.mem_univ i, mul_pos (hw i) (norm_pos_iff.2 hi)⟩
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖l‖ * ∑ i, w i * ‖y i‖ = ∑ i, w i * ‖l * y i‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [norm_mul]; ring
    _ ≤ ∑ i, w i * ∑ j, P i j * ‖y j‖ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i).le
        rw [← h i]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP i j)]
    _ = ∑ j, (∑ i, w i * P i j) * ‖y j‖ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, κ * w j * ‖y j‖ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hκ j) (norm_nonneg _)
    _ = κ * ∑ i, w i * ‖y i‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **The eigenvalues of a quotient of a nonnegative matrix.**

SOURCE: the short paper on the doubled cluster fan, Lemma 4.1 (label `lem:quotient`). It replaces the lattice and rank argument of Sections 4.2 to 4.4 of the long paper.

HAND PROOF. Let `f(x)` be the characteristic polynomial of `P`. By the theorem of Cayley and Hamilton `f(P) = 0`. From `p P = Q p` we get `f(Q) p = p f(P) = 0`, and `p` is surjective, so
`f(Q) = 0`. So each complex eigenvalue `l` of `Q` is a root of `f`: there is a complex vector `y ≠ 0` with `P y = l y`. Then `|l| |y_i| ≤ ∑_j P_ij |y_j|`. Multiply by `w_i > 0` and take the sum
over `i`: `|l| ∑ w_i |y_i| ≤ ∑_j (∑_i w_i P_ij) |y_j| ≤ κ ∑_j w_j |y_j|`. The sum `∑ w_i |y_i|` is positive. So `|l| ≤ κ`.

FIDELITY. `P` is a real square matrix with entries `≥ 0`, `p` a surjective linear map from the real space of `P` onto a real space `V`, and `Q` an operator on `V` with `p P = Q p`. `w` is a row with
positive entries and `w P ≤ κ w` entry by entry. The conclusion is for each complex eigenvalue of `Q`, that is, each eigenvalue of the complexification of `Q`. The space `V` need not be given
as finite-dimensional: the surjection gives that. -/
theorem quotient_eig {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Matrix ι ι ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (p : (ι → ℝ) →ₗ[ℝ] V) (hp : Function.Surjective p) (Q : V →ₗ[ℝ] V) (hQ : ∀ x, p (P.mulVec x) = Q (p x))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (κ : ℝ) (hκ : ∀ j, Matrix.vecMul w P j ≤ κ * w j) (l : ℂ) (hl : Module.End.HasEigenvalue (Q.baseChange ℂ) l) : ‖l‖ ≤ κ := by
  have h1 : ∀ (f : Polynomial ℝ) (x : ι → ℝ), p ((Polynomial.aeval P f).mulVec x) = Polynomial.aeval (R := ℝ) (A := Module.End ℝ V) Q f (p x) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => intro x; rw [map_add, map_add, Matrix.add_mulVec, map_add, hf, hg]; rfl
    | monomial n c =>
      induction n with
      | zero => intro x; simp [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
      | succ n ih =>
        intro x
        have e : (Polynomial.monomial (n + 1) c : Polynomial ℝ) = Polynomial.monomial n c * Polynomial.X := by rw [Polynomial.monomial_mul_X]
        rw [e, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, ih, hQ]; rfl
  have h2 : Polynomial.aeval (R := ℝ) (A := Module.End ℝ V) Q P.charpoly = 0 := by
    ext v; obtain ⟨x, rfl⟩ := hp v
    rw [← h1, Matrix.aeval_self_charpoly, Matrix.zero_mulVec, map_zero]; rfl
  have h3 : Polynomial.aeval (R := ℝ) (A := Module.End ℂ (TensorProduct ℝ ℂ V)) (Q.baseChange ℂ) P.charpoly = 0 := by
    have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) Q P.charpoly
    rw [h2, map_zero] at this
    exact this
  have h4 : (P.map (algebraMap ℝ ℂ)).charpoly.IsRoot l := by
    rw [Matrix.charpoly_map]
    obtain ⟨v, hv⟩ := hl.exists_hasEigenvector
    have h5 := Module.End.aeval_apply_of_hasEigenvector (p := P.charpoly.map (algebraMap ℝ ℂ)) hv
    rw [Polynomial.aeval_map_algebraMap, h3, LinearMap.zero_apply] at h5
    exact (smul_eq_zero.1 h5.symm).resolve_right hv.2
  have h6 : Module.End.HasEigenvalue (Matrix.toLin' (P.map (algebraMap ℝ ℂ))) l := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']; exact h4
  obtain ⟨y, hy⟩ := h6.exists_hasEigenvector
  refine eig_bound P hP w hw κ hκ l y hy.2 fun i => ?_
  have := congrFun hy.apply_eq_smul i
  rw [Matrix.toLin'_apply] at this
  exact this

end SHORTFAN
