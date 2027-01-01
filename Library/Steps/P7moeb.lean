/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7V

/-- The two identities of Proposition 4.10 are equivalent over any finite poset (Moebius inversion with the sign twist). -/
def UNIT_P7MOEB : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)] [LocallyFiniteOrder P]
    (dim : P → ℕ) (Λ a : P → ℚ),
    (∀ Y : P, (-1 : ℚ) ^ dim Y * Λ Y = ∑ X ∈ Finset.univ.filter (· ≤ Y), (-1 : ℚ) ^ dim X * a X) ↔
    (∀ Y : P, a Y = ∑ X ∈ Finset.univ.filter (· ≤ Y), (-1 : ℚ) ^ (dim Y + dim X) * IncidenceAlgebra.mu ℚ X Y * Λ X)

end P7V

namespace HXP7MOEBAux

variable {P : Type} [PartialOrder P]

-- The terms outside the interval vanish in the matrix product.
private theorem matrixOf_mul [Fintype P] [DecidableRel (α := P) (· ≤ ·)] [LocallyFiniteOrder P]
    (f g : IncidenceAlgebra ℚ P) :
    Matrix.of (fun x y => f x y) * Matrix.of (fun x y => g x y) =
      Matrix.of (fun x y => (f * g) x y) := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.of_apply, IncidenceAlgebra.mul_apply]
  have interval : Finset.Icc x y = Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [interval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hx : x ≤ z
  · by_cases hy : z ≤ y
    · simp [hx, hy]
    · simp [hx, hy, IncidenceAlgebra.apply_eq_zero_of_not_le hy g]
  · simp [hx, IncidenceAlgebra.apply_eq_zero_of_not_le hx f]

private theorem matrixOf_one [DecidableEq P] :
    Matrix.of (fun x y => (1 : IncidenceAlgebra ℚ P) x y) = 1 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.of_apply, IncidenceAlgebra.one_apply, Matrix.one_apply]

private theorem lowerSum_iff_moebiusSum [Fintype P] [DecidableEq P]
    [DecidableRel (α := P) (· ≤ ·)] [LocallyFiniteOrder P] (f g : P → ℚ) :
    (∀ y, g y = ∑ x ∈ Finset.univ.filter (· ≤ y), f x) ↔
      (∀ y, f y = ∑ x ∈ Finset.univ.filter (· ≤ y), IncidenceAlgebra.mu ℚ x y * g x) := by
  let Z : Matrix P P ℚ := Matrix.of (fun x y => IncidenceAlgebra.zeta ℚ x y)
  let M : Matrix P P ℚ := Matrix.of (fun x y => IncidenceAlgebra.mu ℚ x y)
  have hZM : Z * M = 1 := by
    calc
      Z * M = Matrix.of (fun x y =>
          (IncidenceAlgebra.zeta ℚ * IncidenceAlgebra.mu ℚ : IncidenceAlgebra ℚ P) x y) :=
        matrixOf_mul (IncidenceAlgebra.zeta ℚ) (IncidenceAlgebra.mu ℚ)
      _ = 1 := by rw [IncidenceAlgebra.zeta_mul_mu, matrixOf_one]
  have hMZ : M * Z = 1 := by
    calc
      M * Z = Matrix.of (fun x y =>
          (IncidenceAlgebra.mu ℚ * IncidenceAlgebra.zeta ℚ : IncidenceAlgebra ℚ P) x y) :=
        matrixOf_mul (IncidenceAlgebra.mu ℚ) (IncidenceAlgebra.zeta ℚ)
      _ = 1 := by rw [IncidenceAlgebra.mu_mul_zeta, matrixOf_one]
  have hZeta (v : P → ℚ) (y : P) :
      Matrix.vecMul v Z y = ∑ x ∈ Finset.univ.filter (· ≤ y), v x := by
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ≤ y <;> simp [Z, h]
  have hMu (v : P → ℚ) (y : P) :
      Matrix.vecMul v M y = ∑ x ∈ Finset.univ.filter (· ≤ y), IncidenceAlgebra.mu ℚ x y * v x := by
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x ≤ y
    · simp [M, h, mul_comm]
    · have hm : IncidenceAlgebra.mu ℚ x y = 0 :=
        IncidenceAlgebra.apply_eq_zero_of_not_le h _
      simp [M, h, hm]
  have inverse : (g = Matrix.vecMul f Z) ↔ (f = Matrix.vecMul g M) := by
    constructor
    · intro h
      rw [h, Matrix.vecMul_vecMul, hZM, Matrix.vecMul_one]
    · intro h
      rw [h, Matrix.vecMul_vecMul, hMZ, Matrix.vecMul_one]
  constructor
  · intro h
    have hg : g = Matrix.vecMul f Z := funext fun y => (h y).trans (hZeta f y).symm
    exact fun y => (congrFun (inverse.mp hg) y).trans (hMu g y)
  · intro h
    have hf : f = Matrix.vecMul g M := funext fun y => (h y).trans (hMu g y).symm
    exact fun y => (congrFun (inverse.mpr hf) y).trans (hZeta f y)

end HXP7MOEBAux

theorem P7V.unitProof_P7MOEB : P7V.UNIT_P7MOEB := by
  intro P _ _ _ _ _ dim Λ a
  let sign : P → ℚ := fun y => (-1 : ℚ) ^ dim y
  have sign_sq (y : P) : sign y * sign y = 1 := by
    change (-1 : ℚ) ^ dim y * (-1 : ℚ) ^ dim y = 1
    rw [← mul_pow]
    norm_num
  have second_iff (y : P) :
      (a y = ∑ x ∈ Finset.univ.filter (· ≤ y),
        (-1 : ℚ) ^ (dim y + dim x) * IncidenceAlgebra.mu ℚ x y * Λ x) ↔
      (sign y * a y = ∑ x ∈ Finset.univ.filter (· ≤ y),
        IncidenceAlgebra.mu ℚ x y * (sign x * Λ x)) := by
    have factored :
        (∑ x ∈ Finset.univ.filter (· ≤ y),
          (-1 : ℚ) ^ (dim y + dim x) * IncidenceAlgebra.mu ℚ x y * Λ x) =
        sign y * ∑ x ∈ Finset.univ.filter (· ≤ y),
          IncidenceAlgebra.mu ℚ x y * (sign x * Λ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [sign]
      rw [pow_add]
      ring
    rw [factored]
    constructor
    · intro h
      rw [h, ← mul_assoc, sign_sq, one_mul]
    · intro h
      rw [← h, ← mul_assoc, sign_sq, one_mul]
  exact (HXP7MOEBAux.lowerSum_iff_moebiusSum (fun x => sign x * a x) (fun x => sign x * Λ x)).trans
    ⟨fun h y => (second_iff y).mpr (h y), fun h y => (second_iff y).mp (h y)⟩
