/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP12

open RSV2
open scoped InnerProductSpace

/-- The upper triangular matrix U of Theorem 1.2: U_ii = |b_i|^2/2, U_ij = (b_i, b_j) for i < j, 0 below the diagonal. -/
noncomputable def triU {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} (b : Fin k → V) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => if i = j then ‖b i‖ ^ 2 / 2 else if i < j then ⟪b i, b j⟫_ℝ else 0

/-- Theorem 1.2 (a): 1 - u = A U⁻¹ Aᵀ, written on vectors. -/
def UNIT_CAP12A : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (k : ℕ) (b : Fin k → V),
    (∀ i, b i ≠ 0) → ∀ x : V,
      x - prodR b x = ∑ i, Matrix.mulVec (triU b)⁻¹ (fun j => ⟪b j, x⟫_ℝ) i • b i

/-- Theorem 1.2 (b): (i) ↔ (ii) and (i) ↔ (iii). -/
def UNIT_CAP12B : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) →
      ((∀ i j, i < j → eulerForm γ (b i) (b j) = 0) ↔ (∀ i j, eulerForm γ (b j) (b i) = triU b i j)) ∧
      ((∀ i j, i < j → eulerForm γ (b i) (b j) = 0) ↔
        (Module.finrank ℝ (movSp (prodR b)) = k ∧
          Module.finrank ℝ (LinearMap.range ((prodR b).toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap)) + k =
            Module.finrank ℝ V))

end CAP12

namespace HXCAP12AAux

open scoped BigOperators InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem triU_det_isUnit {k : ℕ} (b : Fin k → V) (hb : ∀ i, b i ≠ 0) :
    IsUnit (CAP12.triU b).det := by
  have htri : (CAP12.triU b).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [CAP12.triU, ne_of_gt hij, not_lt_of_ge hij.le]
  rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  have hnorm : ‖b i‖ ≠ 0 := norm_ne_zero_iff.mpr (hb i)
  simpa [CAP12.triU] using
    div_ne_zero (pow_ne_zero 2 hnorm) (by norm_num : (2 : ℝ) ≠ 0)

private theorem exists_coefficients [FiniteDimensional ℝ V] (k : ℕ) :
    ∀ (b : Fin k → V), (∀ i, b i ≠ 0) → ∀ x : V,
      ∃ c : Fin k → ℝ,
        x - RSV2.prodR b x = ∑ i, c i • b i ∧
          (CAP12.triU b).mulVec c = fun i => ⟪b i, x⟫_ℝ := by
  induction k with
  | zero =>
    intro b _ x
    refine ⟨fun _ => 0, ?_, ?_⟩
    · simp [RSV2.prodR]
    · funext i
      exact Fin.elim0 i
  | succ k ih =>
    intro b hb x
    let tail : Fin k → V := fun i => b i.succ
    let y := RSV2.prodR tail x
    let d : ℝ := 2 * ⟪b 0, y⟫_ℝ / ‖b 0‖ ^ 2
    obtain ⟨c, hsum, hsystem⟩ := ih tail (fun i => hb i.succ) x
    have hy : x - y = ∑ j, c j • tail j := hsum
    have hreflect : RSV2.prodR b x = y - d • b 0 := by
      rw [RSV2.prodR_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, RSV2.tR_apply]
    refine ⟨Fin.cons d c, ?_, ?_⟩
    · rw [hreflect, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change x - (y - d • b 0) = d • b 0 + ∑ j, c j • tail j
      rw [← hy]
      abel
    · funext i
      cases i using Fin.cases with
      | zero =>
        have hdiag : CAP12.triU b 0 0 = ‖b 0‖ ^ 2 / 2 := by
          simp [CAP12.triU]
        have hrow (j : Fin k) : CAP12.triU b 0 j.succ = ⟪b 0, tail j⟫_ℝ := by
          simp [CAP12.triU, ne_of_lt (Fin.succ_pos j), tail]
        have hd : (‖b 0‖ ^ 2 / 2) * d = ⟪b 0, y⟫_ℝ := by
          have hnorm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hb 0)
          dsimp [d]
          field_simp [hnorm]
        have hinner : ⟪b 0, x⟫_ℝ - ⟪b 0, y⟫_ℝ = ∑ j, ⟪b 0, tail j⟫_ℝ * c j := by
          simpa only [inner_sub_right, inner_sum, real_inner_smul_right, mul_comm] using
            congrArg (fun v : V => ⟪b 0, v⟫_ℝ) hy
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, hdiag, hrow, hd]
        linarith only [hinner]
      | succ i =>
        have hbelow : CAP12.triU b i.succ 0 = 0 := by
          simp [CAP12.triU]
        have htail (j : Fin k) : CAP12.triU b i.succ j.succ = CAP12.triU tail i j := by
          simp only [CAP12.triU, Fin.succ_inj, Fin.succ_lt_succ_iff, tail]
        simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, hbelow, zero_mul, zero_add, htail, tail] using congrFun hsystem i

end HXCAP12AAux

theorem CAP12.unitProof_CAP12A : CAP12.UNIT_CAP12A := by
  intro V _ _ _ k b hb x
  obtain ⟨c, hsum, hsystem⟩ := HXCAP12AAux.exists_coefficients k b hb x
  have hdet := HXCAP12AAux.triU_det_isUnit b hb
  have hinv : Matrix.mulVec (CAP12.triU b)⁻¹ (fun j => inner ℝ (b j) x) = c := by
    rw [← hsystem, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  simpa only [hinv] using hsum
