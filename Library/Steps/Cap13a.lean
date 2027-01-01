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

namespace CAP13A

open RSV2
open scoped InnerProductSpace

/-- Proposition 1.3 (a): δ(U) = det Gram(A) / det(Aᵀ B A), δ(U) the determinant of 1 - γ_U on U (given by its defining property). -/
def UNIT_CAP13A : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → LinearIndependent ℝ b →
      ∀ D : Submodule.span ℝ (Set.range b) →ₗ[ℝ] Submodule.span ℝ (Set.range b),
        (∀ y w : Submodule.span ℝ (Set.range b), eulerForm γ ((D y : V)) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) →
          LinearMap.det D =
            (Matrix.of fun i j => ⟪b i, b j⟫_ℝ).det / (Matrix.of fun i j => ⟪b i, resolvent γ (b j)⟫_ℝ).det

end CAP13A

theorem CAP13A.unitProof_CAP13A : CAP13A.UNIT_CAP13A := by
  intro V _ _ _ γ k b _ hb D hD
  let e := Module.Basis.span hb
  let P : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => inner ℝ (b i) (RSV2.resolvent γ (b j))
  let M := LinearMap.toMatrix e e D
  have he (i : Fin k) : (e i : V) = b i := Module.Basis.coe_span_apply hb i
  have hPM : P * M = Matrix.gram ℝ b := by
    apply Matrix.ext
    intro i j
    have hcol : (D (e j) : V) = Finset.sum Finset.univ (fun l => M l j • b l) := by
      have h := congrArg (fun x : Submodule.span ℝ (Set.range b) => (x : V))
        (e.sum_repr (D (e j)))
      simpa only [Submodule.coe_sum, Submodule.coe_smul, he, M, LinearMap.toMatrix_apply]
        using h.symm
    have hpair : inner ℝ (b i) (RSV2.resolvent γ (D (e j) : V)) = inner ℝ (b i) (b j) := by
      rw [real_inner_comm (RSV2.resolvent γ (D (e j) : V)) (b i),
        real_inner_comm (b j) (b i)]
      simpa only [RSV2.eulerForm, he] using hD (e j) (e i)
    simpa only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.gram_apply, hcol,
      map_sum, LinearMap.map_smul, inner_sum, real_inner_smul_right, mul_comm] using hpair
  have hdet : P.det * M.det = (Matrix.gram ℝ b).det := by
    rw [← Matrix.det_mul, hPM]
  have hgram : (Matrix.gram ℝ b).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hb
  have hP : P.det ≠ 0 := by
    intro hzero
    apply hgram
    rw [← hdet, hzero, zero_mul]
  change LinearMap.det D = (Matrix.gram ℝ b).det / P.det
  calc
    LinearMap.det D = M.det := (LinearMap.det_toMatrix e D).symm
    _ = (Matrix.gram ℝ b).det / P.det :=
      (eq_div_iff_mul_eq hP).2 ((mul_comm _ _).trans hdet)
