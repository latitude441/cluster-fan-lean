/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6C61

def UNIT_P6C61A : Prop :=
  ∀ (n : ℕ) (H : Type) [AddCommGroup H] [Module ℚ H] [Module.Finite ℚ H]
    (A B : H ≃ₗ[ℚ] H), IsOfFinOrder B →
    ∀ (Φ : Module.Dual ℚ H ≃ₗ[ℚ] H),
      (∀ φ : Module.Dual ℚ H, A (Φ φ) = ((-1 : ℚ) ^ n) • Φ (φ ∘ₗ (B.symm : H →ₗ[ℚ] H))) →
      LinearMap.trace ℚ H (A : H →ₗ[ℚ] H) = ((-1 : ℚ) ^ n) * LinearMap.trace ℚ H (B : H →ₗ[ℚ] H)

end P6C61

namespace HXP6C61AAux

open scoped BigOperators Matrix

/-- The sum of the Gram matrices of the powers gives an invariant positive-definite form. -/
private theorem trace_matrix_inverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (k : ℕ) (hM : M ^ (k + 1) = 1) (hMN : M * N = 1) :
    N.trace = M.trace := by
  let P : ℕ → Matrix ι ι ℝ := fun i => (M ^ i)ᵀ * M ^ i
  have hP0 : P 0 = 1 := by simp [P]
  have hPperiod : P (k + 1) = 1 := by
    simp only [P, hM, Matrix.transpose_one, one_mul]
  have hPpos (i : ℕ) : (P i).PosSemidef := by
    simpa only [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (M ^ i)
  have hsumPos (m : ℕ) : (∑ i ∈ Finset.range (m + 1), P i).PosDef := by
    induction m with
    | zero => simpa [hP0] using (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ih.add_posSemidef (hPpos (m + 1))
  let G : Matrix ι ι ℝ := ∑ i ∈ Finset.range (k + 1), P i
  have hshift (i : ℕ) : Mᵀ * P i * M = P (i + 1) := by
    simp only [P, pow_succ, Matrix.transpose_mul, mul_assoc]
  have hG : Mᵀ * G * M = G := calc
    _ = ∑ i ∈ Finset.range (k + 1), P (i + 1) := by
      simp only [G, Finset.mul_sum, Finset.sum_mul, hshift]
    _ = G := calc
      _ = (∑ i ∈ Finset.range k, P (i + 1)) + P (k + 1) :=
        Finset.sum_range_succ (fun i => P (i + 1)) k
      _ = G := by
        simpa only [G, hP0, hPperiod, add_comm] using (Finset.sum_range_succ' P k).symm
  have hconj : Mᵀ * G = G * N := calc
    _ = (Mᵀ * G) * (M * N) := by rw [hMN, mul_one]
    _ = (Mᵀ * G * M) * N := (mul_assoc _ _ _).symm
    _ = G * N := by rw [hG]
  have hunit : IsUnit G := (hsumPos k).isUnit
  obtain ⟨U, hU⟩ := hunit
  rw [← hU] at hconj
  let V : Matrix ι ι ℝ := ↑(U⁻¹)
  have hVU : V * (U : Matrix ι ι ℝ) = 1 := by simp [V]
  have hUV : (U : Matrix ι ι ℝ) * V = 1 := by simp [V]
  calc
    N.trace = (V * ((U : Matrix ι ι ℝ) * N)).trace := by
      rw [← mul_assoc, hVU, one_mul]
    _ = (V * Mᵀ * (U : Matrix ι ι ℝ)).trace := by rw [← hconj, mul_assoc]
    _ = ((U : Matrix ι ι ℝ) * (V * Mᵀ)).trace := Matrix.trace_mul_comm _ _
    _ = M.trace := by rw [← mul_assoc, hUV, one_mul, Matrix.trace_transpose]

private theorem trace_symm_finOrder {H : Type} [AddCommGroup H] [Module ℚ H]
    [Module.Finite ℚ H] (B : H ≃ₗ[ℚ] H) (hB : IsOfFinOrder B) :
    LinearMap.trace ℚ H (B.symm : H →ₗ[ℚ] H) = LinearMap.trace ℚ H (B : H →ₗ[ℚ] H) := by
  let b := Module.finBasis ℚ H
  let toEnd : (H ≃ₗ[ℚ] H) →* (H →ₗ[ℚ] H) :=
    { toFun := fun E => E.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp toEnd
  let toReal : Matrix (Fin (Module.finrank ℚ H)) (Fin (Module.finrank ℚ H)) ℚ →+*
      Matrix (Fin (Module.finrank ℚ H)) (Fin (Module.finrank ℚ H)) ℝ :=
    (algebraMap ℚ ℝ).mapMatrix
  let G := toReal.toMonoidHom.comp F
  have htrace (E : H ≃ₗ[ℚ] H) :
      (G E).trace = algebraMap ℚ ℝ (LinearMap.trace ℚ H (E : H →ₗ[ℚ] H)) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b]
    change ((LinearMap.toMatrix b b (E : H →ₗ[ℚ] H)).map (algebraMap ℚ ℝ)).trace = _
    simp [Matrix.trace, Matrix.diag, map_sum]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB.orderOf_pos)
  have hpow : (G B) ^ (k + 1) = 1 := by
    have hBpow : B ^ (k + 1) = 1 := by simpa only [hk] using pow_orderOf_eq_one B
    rw [← map_pow, hBpow, map_one]
  have hmul : G B * G B.symm = 1 := by
    have hBmul : B * B.symm = 1 := by
      ext x
      exact B.apply_symm_apply x
    rw [← map_mul, hBmul, map_one]
  apply (algebraMap ℚ ℝ).injective
  rw [← htrace, ← htrace]
  exact trace_matrix_inverse (G B) (G B.symm) k hpow hmul

end HXP6C61AAux

theorem P6C61.unitProof_P6C61A : P6C61.UNIT_P6C61A := by
  intro n H _ _ _ A B hB Φ hΦ
  let D : Module.Dual ℚ H →ₗ[ℚ] Module.Dual ℚ H :=
    Module.Dual.transpose (B.symm : H →ₗ[ℚ] H)
  have hA : (A : H →ₗ[ℚ] H) = ((-1 : ℚ) ^ n) • Φ.conj D := by
    ext x
    change A x = ((-1 : ℚ) ^ n) • Φ ((Φ.symm x) ∘ₗ (B.symm : H →ₗ[ℚ] H))
    simpa only [Φ.apply_symm_apply] using hΦ (Φ.symm x)
  have hdual : LinearMap.trace ℚ (Module.Dual ℚ H) D =
      LinearMap.trace ℚ H (B.symm : H →ₗ[ℚ] H) := by
    change ((LinearMap.trace ℚ (Module.Dual ℚ H)).comp Module.Dual.transpose)
      (B.symm : H →ₗ[ℚ] H) = _
    rw [LinearMap.trace_transpose]
  rw [hA, map_smul, smul_eq_mul, LinearMap.trace_conj', hdual,
    HXP6C61AAux.trace_symm_finOrder B hB]
