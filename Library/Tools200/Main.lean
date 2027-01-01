/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT200

open Matrix

/-! ## The definitions -/
section Defs

/-- `H` positive definite Hermitian on `ℂ^n`; stated without `ComplexOrder`.  `Hᴴ = H` and
`Re(vᴴ H v) > 0` for every `v ≠ 0`. -/
def HermPos {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  H.IsHermitian ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re

/-- `exp(2iβ P)`. -/
noncomputable def rot {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (β : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + (Complex.exp (2 * (β : ℂ) * Complex.I) - 1) • Matrix.vecMulVec w (star w ᵥ* H)

/-- Rellich.  If `R` is `H`-unitary, `wᴴ H w = 1`,
`β ≥ 0` and `e^(iφ_k)` are the eigenvalues of `R` (with multiplicity), then the eigenvalues of `exp(2iβP) R` are
`e^(iφ'_k)` with `φ'_k ≥ φ_k` for every `k` and `Σ φ' = Σ φ + 2β`. -/
def MonoStep : Prop :=
  ∀ (n : ℕ) (H R : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) (β : ℝ) (φ : Fin n → ℝ),
    HermPos H → Rᴴ * H * R = H → star w ⬝ᵥ (H *ᵥ w) = 1 → 0 ≤ β →
    R.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I))) →
    ∃ φ' : Fin n → ℝ,
      (rot H w β * R).charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ' k : ℂ) * Complex.I))) ∧
      (∀ k, φ k ≤ φ' k) ∧ ∑ k, φ' k = ∑ k, φ k + 2 * β

/-- the lifts extended by `α_(j+d+1) = α_j + 2π`. `α (j+1)`,
and `α 0 + 2π` for the last gap `j = d`. -/
noncomputable def gapEnd {d : ℕ} (α : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : ℝ :=
  if h : (j : ℕ) + 1 < d + 1 then α ⟨(j : ℕ) + 1, h⟩ else α 0 + 2 * Real.pi

noncomputable def secF {d : ℕ} (α p : Fin (d + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k, p k * Real.cot ((t - α k) / 2)

/--
For strictly increasing points `α` in one turn (`α_d < α_0 + 2π`), positive weights `p` and every real `y`, there is a
root `t j` of `F = y` in every gap `(α j, gapEnd α j)`. -/
def SecularInterlace : Prop :=
  ∀ (d : ℕ) (α p : Fin (d + 1) → ℝ) (y : ℝ), StrictMono α → α (Fin.last d) < α 0 + 2 * Real.pi →
    (∀ k, 0 < p k) →
    ∃ t : Fin (d + 1) → ℝ, ∀ j, α j < t j ∧ t j < gapEnd α j ∧ secF α p (t j) = y

/--  If `U` is unitary, `vᴴ v = 1`,
`γ ≥ 0` and `e^(iφ_k)` are the eigenvalues of `U` (with multiplicity), then the eigenvalues of
`(1 + (e^(iγ) - 1) v vᴴ) U` are `e^(iφ'_k)` with `φ'_k ≥ φ_k` for every `k` and `∑ φ' = ∑ φ + γ`. -/
def MonoStepUnit : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (γ : ℝ) (φ : Fin n → ℝ),
    Uᴴ * U = 1 → star v ⬝ᵥ v = 1 → 0 ≤ γ →
    U.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I))) →
    ∃ φ' : Fin n → ℝ,
      ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) * U).charpoly =
        ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ' k : ℂ) * Complex.I))) ∧
      (∀ k, φ k ≤ φ' k) ∧ ∑ k, φ' k = ∑ k, φ k + γ

end Defs

section M0

open scoped ComplexOrder MatrixOrder

lemma hermPos_posDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) : H.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hH.1
  intro v hv
  apply Complex.pos_iff.mpr
  refine ⟨hH.2 v hv, ?_⟩
  have he := congrArg Complex.im (hH.1.star_dotProduct_mulVec_comm v v)
  change -(star v ⬝ᵥ (H *ᵥ v)).im = (star v ⬝ᵥ (H *ᵥ v)).im at he
  linarith

lemma metric_factor {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : HermPos H) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ Sᴴ * S = H := by
  classical
  have hp := hermPos_posDef H hH
  obtain ⟨S, hs, _, hSS⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hp.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hp.posSemidef.nonneg)
  have hdet : S.det ≠ 0 := by
    intro hz
    have hHdet := ((Matrix.isUnit_iff_isUnit_det H).mp hp.isUnit).ne_zero
    apply hHdet
    rw [← hSS, Matrix.det_mul, hz, zero_mul]
  refine ⟨S, isUnit_iff_ne_zero.mpr hdet, ?_⟩
  change star S * S = H
  rw [hs.star_eq, hSS]

lemma charpoly_conjugate {n : ℕ} (S A : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S.det) :
    (S * A * S⁻¹).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul S hS, one_mul]

lemma conjugate_product {n : ℕ} (S A B : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S.det) :
    (S * A * S⁻¹) * (S * B * S⁻¹) = S * (A * B) * S⁻¹ := by
  calc
    _ = S * A * (S⁻¹ * S) * B * S⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul S hS]; simp only [mul_one, mul_assoc]

lemma conjugate_rotation {n : ℕ} (H S : Matrix (Fin n) (Fin n) ℂ)
    (hS : IsUnit S.det) (hSH : Sᴴ * S = H) (w : Fin n → ℂ) (β : ℝ) :
    S * rot H w β * S⁻¹ =
      1 + (Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) - 1) •
        Matrix.vecMulVec (S *ᵥ w) (star (S *ᵥ w)) := by
  have hrow : (star w ᵥ* H) ᵥ* S⁻¹ = star (S *ᵥ w) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, ← hSH, mul_assoc,
      Matrix.mul_nonsing_inv S hS, mul_one]
  have hrank : S * Matrix.vecMulVec w (star w ᵥ* H) * S⁻¹ =
      Matrix.vecMulVec (S *ᵥ w) (star (S *ᵥ w)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hrow]
  have harg : (2 * (β : ℂ) * Complex.I) = (((2 * β : ℝ) : ℂ) * Complex.I) := by
    push_cast
    rfl
  rw [rot, mul_add, mul_one, add_mul, Matrix.mul_nonsing_inv S hS,
    mul_smul_comm, smul_mul_assoc, hrank, harg]

theorem monoStep_of_unit (hU : MonoStepUnit) : MonoStep := by
  classical
  intro n H R w β φ hH hR hw hβ hφ
  obtain ⟨S, hS, hSH⟩ := metric_factor H hH
  let U := S * R * S⁻¹
  let v := S *ᵥ w
  have hSi : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hstar : (S⁻¹)ᴴ * Sᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hSi, Matrix.conjTranspose_one]
  have hunit : Uᴴ * U = 1 := by
    change (S * R * S⁻¹)ᴴ * (S * R * S⁻¹) = 1
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = (S⁻¹)ᴴ * (Rᴴ * (Sᴴ * S) * R) * S⁻¹ := by simp only [mul_assoc]
      _ = (S⁻¹)ᴴ * H * S⁻¹ := by rw [hSH, hR]
      _ = ((S⁻¹)ᴴ * Sᴴ) * (S * S⁻¹) := by rw [← hSH]; simp only [mul_assoc]
      _ = 1 := by rw [hstar, hSi, one_mul]
  have hv : star v ⬝ᵥ v = 1 := by
    change star (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = 1
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hSH]
    exact hw
  have hchar : U.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I))) := by
    rw [show U = S * R * S⁻¹ from rfl, charpoly_conjugate S R hS]
    exact hφ
  obtain ⟨φ', hφ', hmono, hsum⟩ := hU n U v (2 * β) φ hunit hv (by linarith) hchar
  refine ⟨φ', ?_, hmono, hsum⟩
  have hc : (1 + (Complex.exp (((2 * β : ℝ) : ℂ) * Complex.I) - 1) •
      Matrix.vecMulVec v (star v)) * U = S * (rot H w β * R) * S⁻¹ := by
    rw [← conjugate_rotation H S hS hSH w β]
    exact conjugate_product S (rot H w β) R hS
  rw [hc, charpoly_conjugate S (rot H w β * R) hS] at hφ'
  exact hφ'

lemma unitary_eigenbasis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (z : Fin n → ℂ),
      ∀ k, U.toEuclideanLin (b k) = z k • b k := by
  classical
  let F := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let A := F (realPart U : Matrix (Fin n) (Fin n) ℂ)
  let B := F (imaginaryPart U : Matrix (Fin n) (Fin n) ℂ)
  have hA : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (realPart U).property
  have hB : B.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (imaginaryPart U).property
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hn : IsStarNormal U := ⟨by change Uᴴ * U = U * Uᴴ; rw [hU, hU']⟩
  have hab : Commute (realPart U : Matrix (Fin n) (Fin n) ℂ)
      (imaginaryPart U : Matrix (Fin n) (Fin n) ℂ) :=
    isStarNormal_iff_commute_realPart_imaginaryPart.mp hn
  have hAB : Commute A B := hab.map F.toMonoidHom
  let J := Module.End.Eigenvalues B × Module.End.Eigenvalues A
  let V : J → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun i =>
    Module.End.eigenspace A i.2.val ⊓ Module.End.eigenspace B i.1.val
  have hinj : Function.Injective (fun i : J => (i.1.val, i.2.val)) := by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hOrth := (hA.orthogonalFamily_eigenspace_inf_eigenspace hB).comp hinj
  have htop : (⨆ i, V i) = ⊤ := by
    apply le_antisymm le_top
    rw [← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB hAB]
    refine iSup_le fun a => iSup_le fun b => ?_
    by_cases ha : Module.End.HasEigenvalue A a
    · by_cases hb : Module.End.HasEigenvalue B b
      · exact le_iSup_of_le (⟨⟨b, hb⟩, ⟨a, ha⟩⟩ : J) le_rfl
      · have hz : Module.End.eigenspace B b = ⊥ := not_not.mp hb
        simp [hz]
    · have hz : Module.End.eigenspace A a = ⊥ := not_not.mp ha
      simp [hz]
  have hInt : DirectSum.IsInternal V := hOrth.isInternal_iff.mpr (by rw [htop]; simp)
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let b := hInt.subordinateOrthonormalBasis hdim hOrth
  let idx := fun k => hInt.subordinateOrthonormalBasisIndex hdim k hOrth
  refine ⟨b, fun k => (idx k).2.val + Complex.I * (idx k).1.val, ?_⟩
  intro k
  have hk := hInt.subordinateOrthonormalBasis_subordinate hdim k hOrth
  have hAk : A (b k) = (idx k).2.val • b k := Module.End.mem_eigenspace_iff.mp hk.1
  have hBk : B (b k) = (idx k).1.val • b k := Module.End.mem_eigenspace_iff.mp hk.2
  have hdec : F U = A + Complex.I • B := by
    rw [← realPart_add_I_smul_imaginaryPart U, map_add, map_smul]
  change F U (b k) = _
  rw [hdec, LinearMap.add_apply, LinearMap.smul_apply, hAk, hBk, smul_smul, add_smul]

lemma unitary_diagonalization {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ),
      Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ Qᴴ * U * Q = Matrix.diagonal z := by
  classical
  obtain ⟨b, z, hb⟩ := unitary_eigenbasis U hU
  let Q := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis
  have hQ := (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  change Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 at hQ
  have hcols : U * Q = Q * Matrix.diagonal z := by
    ext i j
    have he := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) (hb j)
    change (U *ᵥ fun k => Q k j) i = z j * Q i j at he
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using he
  refine ⟨Q, z, hQ.1, hQ.2, ?_⟩
  rw [mul_assoc, hcols, ← mul_assoc, hQ.1, one_mul]

lemma rankOne_det {n : ℕ} (v : Fin n → ℂ) (rho : ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    (1 + (rho - 1) • Matrix.vecMulVec v (star v)).det = rho := by
  rw [← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, hv, smul_eq_mul]
  ring

lemma rankOne_eigenvector {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (v x : Fin n → ℂ) (rho z : ℂ)
    (hx : U *ᵥ x = v + z • x)
    (hsec : (rho - 1) * (star v ⬝ᵥ (U *ᵥ x)) = -1) :
    ((1 + (rho - 1) • Matrix.vecMulVec v (star v)) * U) *ᵥ x = z • x := by
  rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  have hh : (rho - 1) • MulOpposite.op (star v ⬝ᵥ (U *ᵥ x)) • v = -v := by
    ext i
    change (rho - 1) * (v i * (star v ⬝ᵥ (U *ᵥ x))) = -v i
    calc
      _ = ((rho - 1) * (star v ⬝ᵥ (U *ᵥ x))) * v i := by ring
      _ = -v i := by rw [hsec]; ring
  rw [hh, hx]
  abel

lemma diagonal_resolvent {n : ℕ} (z v : Fin n → ℂ) (mu : ℂ)
    (hz : ∀ j, z j ≠ mu) :
    Matrix.diagonal z *ᵥ (fun j => v j / (z j - mu)) =
      v + mu • (fun j => v j / (z j - mu)) := by
  ext j
  simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [sub_ne_zero.mpr (hz j)]
  ring

lemma diagonal_resolvent_weight {n : ℕ} (z v : Fin n → ℂ) (mu : ℂ) :
    star v ⬝ᵥ (Matrix.diagonal z *ᵥ (fun j => v j / (z j - mu))) =
      ∑ j, (Complex.normSq (v j) : ℂ) * (z j / (z j - mu)) := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.normSq_eq_conj_mul_self]
  change star (v j) * (z j * (v j / (z j - mu))) =
    (star (v j) * v j) * (z j / (z j - mu))
  ring

lemma phase_exp_add_int (t : ℝ) (q : ℤ) :
    Complex.exp (((t + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨q, ?_⟩
  push_cast
  ring

lemma monoStepUnit_of_shortStep
    (hshort : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
      (γ : ℝ) (φ : Fin n → ℝ), Uᴴ * U = 1 → star v ⬝ᵥ v = 1 →
      0 ≤ γ → γ < 2 * Real.pi →
      U.charpoly = ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ k : ℂ) * Complex.I))) →
      ∃ φ' : Fin n → ℝ,
        ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) * U).charpoly =
          ∏ k, (Polynomial.X - Polynomial.C (Complex.exp ((φ' k : ℂ) * Complex.I))) ∧
        (∀ k, φ k ≤ φ' k) ∧ ∑ k, φ' k = ∑ k, φ k + γ) : MonoStepUnit := by
  classical
  intro n U v γ φ hU hv hγ hφ
  cases n with
  | zero => simp [dotProduct] at hv
  | succ n =>
    let q : ℤ := ⌊γ / (2 * Real.pi)⌋
    let δ := γ - (q : ℝ) * (2 * Real.pi)
    have hp : 0 < 2 * Real.pi := by positivity
    have hq : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg hγ hp.le)
    have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
    have hδ : 0 ≤ δ := by
      have hf := (le_div_iff₀ hp).mp (Int.floor_le (γ / (2 * Real.pi)))
      dsimp [δ, q]
      linarith
    have hδ' : δ < 2 * Real.pi := by
      have hf := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (γ / (2 * Real.pi)))
      dsimp [δ, q]
      nlinarith
    obtain ⟨ψ, hψ, hmon, hsum⟩ := hshort (n + 1) U v δ φ hU hv hδ hδ' hφ
    let ψ' := Function.update ψ 0 (ψ 0 + (q : ℝ) * (2 * Real.pi))
    have hphase : ∀ k, Complex.exp ((ψ' k : ℂ) * Complex.I) =
        Complex.exp ((ψ k : ℂ) * Complex.I) := by
      intro k
      by_cases hk : k = 0
      · subst k
        exact phase_exp_add_int (ψ 0) q
      · simp [ψ', Function.update_of_ne hk]
    have hγphase : Complex.exp ((γ : ℂ) * Complex.I) =
        Complex.exp ((δ : ℂ) * Complex.I) := by
      have he : γ = δ + (q : ℝ) * (2 * Real.pi) := by dsimp [δ]; ring
      calc
        _ = Complex.exp (((δ + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by rw [he]
        _ = _ := phase_exp_add_int δ q
    refine ⟨ψ', ?_, ?_, ?_⟩
    · simpa only [hγphase, hphase] using hψ
    · intro k
      by_cases hk : k = 0
      · subst k
        change φ 0 ≤ ψ 0 + (q : ℝ) * (2 * Real.pi)
        exact le_trans (hmon 0) (le_add_of_nonneg_right (mul_nonneg hqR hp.le))
      · simpa [ψ', Function.update_of_ne hk] using hmon k
    · have hs : ∑ k, ψ' k = ∑ k, ψ k + (q : ℝ) * (2 * Real.pi) := by
        simp [Fin.sum_univ_succ, ψ', add_assoc, add_comm]
      rw [hs, hsum]
      dsimp [δ]
      ring

lemma inverse_one_sub_phase (s : ℝ) (hs : Real.sin s ≠ 0) :
    (1 - Complex.exp ((2 * (s : ℂ)) * Complex.I))⁻¹ =
      1 / 2 + Complex.I / 2 * (Real.cot s : ℂ) := by
  have hsq : (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq s
  have hsC : (Real.sin s : ℂ) ≠ 0 := by exact_mod_cast hs
  have he : Complex.exp ((2 * (s : ℂ)) * Complex.I) =
      ((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I)^2 := by
    rw [show 2 * (s : ℂ) * Complex.I = (s : ℂ) * Complex.I + (s : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_ofReal_mul_I, pow_two]
  have hm : (1 - Complex.exp ((2 * (s : ℂ)) * Complex.I)) *
      (1 / 2 + Complex.I / 2 * (Real.cot s : ℂ)) = 1 := by
    rw [he, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
    field_simp [hsC]
    linear_combination (norm := skip) ((Real.sin s : ℂ) - Complex.I * (Real.cos s : ℂ)) * hsq
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three]
    ring
  exact inv_eq_of_mul_eq_one_right hm

lemma sum_gapEnd {d : ℕ} (α : Fin (d + 1) → ℝ) :
    ∑ j, gapEnd α j = ∑ j, α j + 2 * Real.pi := by
  have hfirst : ∀ j : Fin d, gapEnd α j.castSucc = α j.succ := by
    intro j
    simp only [gapEnd, Fin.val_castSucc, dite_eq_left (show j.val + 1 < d + 1 by omega)]
    rfl
  have hlast : gapEnd α (Fin.last d) = α 0 + 2 * Real.pi := by simp [gapEnd]
  calc
    _ = (∑ j : Fin d, gapEnd α j.castSucc) + gapEnd α (Fin.last d) := Fin.sum_univ_castSucc _
    _ = (∑ j : Fin d, α j.succ) + (α 0 + 2 * Real.pi) := by simp only [hfirst, hlast]
    _ = _ := by rw [Fin.sum_univ_succ α]; ring

lemma interlace_sum_bounds {d : ℕ} (α t : Fin (d + 1) → ℝ)
    (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) :
    0 < ∑ j, (t j - α j) ∧ ∑ j, (t j - α j) < 2 * Real.pi := by
  have hlo : ∑ j, α j < ∑ j, t j := Finset.sum_lt_sum_of_nonempty
    Finset.univ_nonempty (fun j _ => (ht j).1)
  have hhi : ∑ j, t j < ∑ j, gapEnd α j := Finset.sum_lt_sum_of_nonempty
    Finset.univ_nonempty (fun j _ => (ht j).2)
  rw [sum_gapEnd] at hhi
  rw [Finset.sum_sub_distrib]
  constructor <;> linarith

lemma interlace_strictMono {d : ℕ} (α t : Fin (d + 1) → ℝ)
    (hα : StrictMono α) (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) : StrictMono t := by
  intro i j hij
  have hn : i.val + 1 < d + 1 := by have := j.isLt; change i.val < j.val at hij; omega
  have hnext : gapEnd α i = α ⟨i.val + 1, hn⟩ := dite_eq_left hn
  have hle : (⟨i.val + 1, hn⟩ : Fin (d + 1)) ≤ j := by
    change i.val + 1 ≤ j.val
    change i.val < j.val at hij
    omega
  exact (ht i).2.trans_le ((by rw [hnext]; exact hα.monotone hle) : gapEnd α i ≤ α j) |>.trans (ht j).1

lemma interlace_turn_bounds {d : ℕ} (α t : Fin (d + 1) → ℝ)
    (hα : StrictMono α) (hwrap : α (Fin.last d) < α 0 + 2 * Real.pi)
    (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) :
    ∀ j, α 0 < t j ∧ t j < α 0 + 2 * Real.pi := by
  intro j
  refine ⟨lt_of_le_of_lt (hα.monotone (Fin.zero_le j)) (ht j).1, ?_⟩
  by_cases hj : j.val + 1 < d + 1
  · have hn : gapEnd α j = α ⟨j.val + 1, hj⟩ := dite_eq_left hj
    exact (ht j).2.trans_le ((by rw [hn]; exact
      (hα.monotone (Fin.le_last _)).trans hwrap.le) : gapEnd α j ≤ α 0 + 2 * Real.pi)
  · simpa [gapEnd, hj] using (ht j).2

lemma phase_injective_in_turn {a b lo : ℝ}
    (ha : lo < a ∧ a < lo + 2 * Real.pi)
    (hb : lo < b ∧ b < lo + 2 * Real.pi)
    (he : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) : a = b := by
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hq
  norm_num [Complex.mul_im, Complex.mul_re] at hi
  have hp := Real.pi_pos
  have hqR : (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 := by constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hqZ : (-1 : ℤ) < q ∧ q < 1 := by exact_mod_cast hqR
  have hz : q = 0 := by omega
  simpa [hz] using hi

lemma interlace_phase_injective {d : ℕ} (α t : Fin (d + 1) → ℝ)
    (hα : StrictMono α) (hwrap : α (Fin.last d) < α 0 + 2 * Real.pi)
    (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) :
    Function.Injective (fun j => Complex.exp ((t j : ℂ) * Complex.I)) := by
  intro i j he
  have hb := interlace_turn_bounds α t hα hwrap ht
  exact (interlace_strictMono α t hα ht).injective (phase_injective_in_turn (hb i) (hb j) he)

lemma interlace_sum_exact {d : ℕ} (α t : Fin (d + 1) → ℝ) (γ : ℝ)
    (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) (hγ : 0 < γ ∧ γ < 2 * Real.pi)
    (he : Complex.exp (((∑ j, (t j - α j) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((γ : ℂ) * Complex.I)) : ∑ j, t j = ∑ j, α j + γ := by
  have hb := interlace_sum_bounds α t ht
  have heq := phase_injective_in_turn (lo := 0) (by simpa using hb) (by simpa using hγ) he
  rw [Finset.sum_sub_distrib] at heq
  linarith

lemma phase_div_diff (a t : ℝ) (hs : Real.sin ((t - a) / 2) ≠ 0) :
    Complex.exp ((a : ℂ) * Complex.I) /
      (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) =
      1 / 2 + Complex.I / 2 * (Real.cot ((t - a) / 2) : ℂ) := by
  have he : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp (((t - a : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, show Complex.exp ((a : ℂ) * Complex.I) -
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (((t - a : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * (1 - Complex.exp (((t - a : ℝ) : ℂ) * Complex.I)) by ring,
    div_mul_eq_div_div, div_self (Complex.exp_ne_zero _), one_div]
  convert inverse_one_sub_phase ((t - a) / 2) hs using 1 <;> push_cast <;> congr 2 <;> ring

lemma phase_sin_half_ne {a t : ℝ}
    (he : Complex.exp ((a : ℂ) * Complex.I) ≠ Complex.exp ((t : ℂ) * Complex.I)) :
    Real.sin ((t - a) / 2) ≠ 0 := by
  intro hz
  obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hz
  have ht : t = a + (q : ℝ) * (2 * Real.pi) := by linarith
  apply he
  rw [ht, phase_exp_add_int]

lemma charpoly_root_of_eigenvector {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (z : ℂ) (hx : x ≠ 0) (he : T *ᵥ x = z • x) :
    T.charpoly.IsRoot z := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x, hx, ?_⟩
  rw [Matrix.sub_mulVec, he]
  have hs : Matrix.scalar (Fin n) z *ᵥ x = z • x := by
    ext i
    simp [Matrix.scalar, Matrix.mulVec_diagonal]
  rw [hs, sub_self]

lemma charpoly_eq_prod_of_distinct_roots {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (hz : Function.Injective z) (hroot : ∀ j, T.charpoly.IsRoot (z j)) :
    T.charpoly = ∏ j, (Polynomial.X - Polynomial.C (z j)) := by
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C z Finset.univ) T.charpoly_monic
  · exact Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hz)
      (fun j => Polynomial.dvd_iff_isRoot.mpr (hroot j))
  · simp [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

lemma det_of_charpoly_eq_prod {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    (hchar : T.charpoly = ∏ j, (Polynomial.X - Polynomial.C (z j))) : T.det = ∏ j, z j := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hchar, Polynomial.coeff_zero_eq_eval_zero]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow]
  norm_num

lemma phase_prod {n : ℕ} (t : Fin n → ℝ) :
    (∏ j, Complex.exp ((t j : ℂ) * Complex.I)) =
      Complex.exp (((∑ j, t j : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_sum]
  congr 1
  simp [Finset.sum_mul]

lemma interlace_avoids_old_phases {d : ℕ} (α t : Fin (d + 1) → ℝ)
    (hα : StrictMono α) (hwrap : α (Fin.last d) < α 0 + 2 * Real.pi)
    (ht : ∀ j, α j < t j ∧ t j < gapEnd α j) :
    ∀ j k, Complex.exp ((α k : ℂ) * Complex.I) ≠ Complex.exp ((t j : ℂ) * Complex.I) := by
  intro j k he
  have hb := interlace_turn_bounds α t hα hwrap ht j
  have hkt : α k ≠ t j := by
    by_cases hk : k ≤ j
    · exact ne_of_lt ((hα.monotone hk).trans_lt (ht j).1)
    · have hjk : j < k := lt_of_not_ge hk
      have hn : j.val + 1 < d + 1 := by have := k.isLt; change j.val < k.val at hjk; omega
      have hn' : (⟨j.val + 1, hn⟩ : Fin (d + 1)) ≤ k := by
        change j.val + 1 ≤ k.val
        change j.val < k.val at hjk
        omega
      have hh : gapEnd α j ≤ α k := by rw [gapEnd, dite_eq_left hn]; exact hα.monotone hn'
      exact ne_of_gt ((ht j).2.trans_le hh)
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hq
  norm_num [Complex.mul_im, Complex.mul_re] at hi
  have hlo := hα.monotone (Fin.zero_le k)
  have hhi := (hα.monotone (Fin.le_last k)).trans_lt hwrap
  have hp := Real.pi_pos
  have hqR : (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 := by constructor <;> nlinarith [hb.1, hb.2]
  have hqZ : (-1 : ℤ) < q ∧ q < 1 := by exact_mod_cast hqR
  have hz : q = 0 := by omega
  exact hkt (by simpa [hz] using hi)

lemma normSq_sum_eq_one {n : ℕ} (v : Fin n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∑ j, Complex.normSq (v j) = 1 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← hv]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro j _
  exact Complex.normSq_eq_conj_mul_self

lemma secular_complex_sum {d : ℕ} (α p : Fin (d + 1) → ℝ) (t γ : ℝ)
    (hp : ∑ j, p j = 1) (hsin : ∀ j, Real.sin ((t - α j) / 2) ≠ 0)
    (hsec : secF α p t = Real.cot (γ / 2)) :
    (∑ j, (p j : ℂ) * (Complex.exp ((α j : ℂ) * Complex.I) /
      (Complex.exp ((α j : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)))) =
      1 / 2 + Complex.I / 2 * (Real.cot (γ / 2) : ℂ) := by
  have hpc : ∑ j, (p j : ℂ) = 1 := by exact_mod_cast hp
  have hsc : ∑ j, (p j : ℂ) * (Real.cot ((t - α j) / 2) : ℂ) = (Real.cot (γ / 2) : ℂ) := by
    exact_mod_cast hsec
  simp_rw [phase_div_diff _ _ (hsin _)]
  calc
    _ = (1 / 2 : ℂ) * (∑ j, (p j : ℂ)) + Complex.I / 2 *
        (∑ j, (p j : ℂ) * (Real.cot ((t - α j) / 2) : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hpc, hsc, mul_one]

lemma diagonal_short_step (hSI : SecularInterlace) {d : ℕ}
    (α : Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℂ) (γ : ℝ)
    (hα : StrictMono α) (hwrap : α (Fin.last d) < α 0 + 2 * Real.pi)
    (hv : star v ⬝ᵥ v = 1) (hvpos : ∀ j, v j ≠ 0)
    (hγ : 0 < γ ∧ γ < 2 * Real.pi) :
    ∃ t : Fin (d + 1) → ℝ,
      ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
        Matrix.diagonal (fun j => Complex.exp ((α j : ℂ) * Complex.I))).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((t j : ℂ) * Complex.I))) ∧
      (∀ j, α j ≤ t j) ∧ ∑ j, t j = ∑ j, α j + γ := by
  classical
  let p := fun j => Complex.normSq (v j)
  have hp : ∀ j, 0 < p j := fun j => Complex.normSq_pos.mpr (hvpos j)
  obtain ⟨t, ht⟩ := hSI d α p (Real.cot (γ / 2)) hα hwrap hp
  have hgap : ∀ j, α j < t j ∧ t j < gapEnd α j := fun j => ⟨(ht j).1, (ht j).2.1⟩
  have havoid := interlace_avoids_old_phases α t hα hwrap hgap
  let z := fun j => Complex.exp ((α j : ℂ) * Complex.I)
  let mu := fun j => Complex.exp ((t j : ℂ) * Complex.I)
  let rho := Complex.exp ((γ : ℂ) * Complex.I)
  let T := (1 + (rho - 1) • Matrix.vecMulVec v (star v)) * Matrix.diagonal z
  have hsγ : Real.sin (γ / 2) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [hγ.1]) (by linarith [hγ.2]))
  have hinv : (1 - rho)⁻¹ = 1 / 2 + Complex.I / 2 * (Real.cot (γ / 2) : ℂ) := by
    convert inverse_one_sub_phase (γ / 2) hsγ using 1 <;> dsimp [rho] <;> push_cast <;> congr 2 <;> ring
  have hrho : 1 - rho ≠ 0 := by
    intro he
    rw [he, _root_.inv_zero] at hinv
    have hr := congrArg Complex.re hinv
    generalize Real.cot (γ / 2) = c at hr
    norm_num [Complex.mul_re, Complex.div_re] at hr
  have hroot : ∀ j, T.charpoly.IsRoot (mu j) := by
    intro j
    let x := fun k => v k / (z k - mu j)
    have hx : Matrix.diagonal z *ᵥ x = v + mu j • x :=
      diagonal_resolvent z v (mu j) (fun k => havoid j k)
    have hxne : x ≠ 0 := by
      intro he
      rw [he, Matrix.mulVec_zero, smul_zero, add_zero] at hx
      have hz : v = 0 := hx.symm
      simp [hz, dotProduct] at hv
    have hsum : star v ⬝ᵥ (Matrix.diagonal z *ᵥ x) = (1 - rho)⁻¹ := by
      rw [diagonal_resolvent_weight]
      rw [secular_complex_sum α p (t j) γ (normSq_sum_eq_one v hv)
        (fun k => phase_sin_half_ne (havoid j k)) (ht j).2.2]
      exact hinv.symm
    have hsec : (rho - 1) * (star v ⬝ᵥ (Matrix.diagonal z *ᵥ x)) = -1 := by
      rw [hsum]
      calc
        _ = -((1 - rho) * (1 - rho)⁻¹) := by ring
        _ = -1 := by rw [mul_inv_cancel₀ hrho]
    exact charpoly_root_of_eigenvector T x (mu j) hxne
      (rankOne_eigenvector (Matrix.diagonal z) v x rho (mu j) hx hsec)
  have hchar : T.charpoly = ∏ j, (Polynomial.X - Polynomial.C (mu j)) :=
    charpoly_eq_prod_of_distinct_roots T mu (interlace_phase_injective α t hα hwrap hgap) hroot
  refine ⟨t, hchar, fun j => (ht j).1.le, ?_⟩
  apply interlace_sum_exact α t γ hgap hγ
  have hnew := det_of_charpoly_eq_prod T mu hchar
  have hold : T.det = rho * ∏ j, z j := by
    dsimp [T]
    rw [Matrix.det_mul, rankOne_det v rho hv, Matrix.det_diagonal]
  have hnew' : T.det = Complex.exp (((∑ j, t j : ℝ) : ℂ) * Complex.I) := hnew.trans (phase_prod t)
  have hold' : T.det = rho * Complex.exp (((∑ j, α j : ℝ) : ℂ) * Complex.I) := by
    simpa only [z, phase_prod] using hold
  rw [Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hnew', hold']
  exact mul_div_cancel_right₀ rho (Complex.exp_ne_zero _)

lemma permutation_of_equal_linear_products {n : ℕ} (z w : Fin n → ℂ)
    (h : (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      ∏ j, (Polynomial.X - Polynomial.C (w j))) :
    ∃ e : Fin n ≃ Fin n, ∀ j, w (e j) = z j := by
  classical
  have hr (f : Fin n → ℂ) : (∏ j, (Polynomial.X - Polynomial.C (f j))).roots =
      Finset.univ.val.map f := by
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
  have hm : Finset.univ.val.map z = Finset.univ.val.map w := by rw [← hr, ← hr, h]
  have hc : ∀ a, Fintype.card {j // z j = a} = Fintype.card {j // w j = a} := by
    intro a
    have hh := congrArg (Multiset.count a) hm
    simp only [Multiset.count_map, ← Finset.filter_val] at hh
    simpa only [Fintype.card_subtype, Finset.card, eq_comm] using hh
  let e := fun a => Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

lemma charpoly_unitary_conjugate {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Q * Qᴴ = 1) : (Qᴴ * A * Q).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, hQ, one_mul]

lemma rankOne_unitary_conjugate {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Qᴴ * Q = 1) (v : Fin n → ℂ) (rho : ℂ) :
    Qᴴ * (1 + (rho - 1) • Matrix.vecMulVec v (star v)) * Q =
      1 + (rho - 1) • Matrix.vecMulVec (Qᴴ *ᵥ v) (star (Qᴴ *ᵥ v)) := by
  rw [mul_add, mul_one, add_mul, hQ, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

lemma monoStepUnit_of_diagonal
    (hD : ∀ (n : ℕ) (φ : Fin n → ℝ) (v : Fin n → ℂ) (γ : ℝ),
      star v ⬝ᵥ v = 1 → 0 ≤ γ →
      ∃ φ' : Fin n → ℝ,
        ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
          Matrix.diagonal (fun j => Complex.exp ((φ j : ℂ) * Complex.I))).charpoly =
          ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I))) ∧
        (∀ j, φ j ≤ φ' j) ∧ ∑ j, φ' j = ∑ j, φ j + γ) : MonoStepUnit := by
  classical
  intro n U v γ φ hU hv hγ hφ
  obtain ⟨Q, z, hQ, hQ', hdiag⟩ := unitary_diagonalization U hU
  have hprod : (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I))) := by
    rw [← Matrix.charpoly_diagonal, ← hdiag, charpoly_unitary_conjugate Q U hQ']
    exact hφ
  obtain ⟨e, he⟩ := permutation_of_equal_linear_products z
    (fun j => Complex.exp ((φ j : ℂ) * Complex.I)) hprod
  let ψ := fun j => φ (e j)
  let w := Qᴴ *ᵥ v
  have hw : star w ⬝ᵥ w = 1 := by
    dsimp [w]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
    exact hv
  have hDz : Matrix.diagonal (fun j => Complex.exp ((ψ j : ℂ) * Complex.I)) = Matrix.diagonal z := by
    congr 1
    funext j
    exact he j
  obtain ⟨ψ', hψ', hmon, hsum⟩ := hD n ψ w γ hw hγ
  rw [hDz] at hψ'
  let φ' := fun j => ψ' (e.symm j)
  have hconj :
      (1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec w (star w)) * Matrix.diagonal z =
      Qᴴ * ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) * U) * Q := by
    rw [← rankOne_unitary_conjugate Q hQ v (Complex.exp ((γ : ℂ) * Complex.I)), ← hdiag]
    calc
      _ = Qᴴ * (1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
          (Q * Qᴴ) * U * Q := by simp only [mul_assoc]
      _ = _ := by rw [hQ']; simp only [mul_one, mul_assoc]
  rw [hconj, charpoly_unitary_conjugate Q _ hQ'] at hψ'
  refine ⟨φ', ?_, ?_, ?_⟩
  · exact hψ'.trans (e.symm.prod_comp (fun j => Polynomial.X - Polynomial.C (Complex.exp ((ψ' j : ℂ) * Complex.I)))).symm
  · intro j
    simpa [ψ, φ'] using hmon (e.symm j)
  · dsimp [φ']
    rw [e.symm.sum_comp, hsum]
    congr 1
    exact e.sum_comp φ

lemma unitary_step_of_diagonal_step (γ : ℝ)
    (hD : ∀ (n : ℕ) (φ : Fin n → ℝ) (v : Fin n → ℂ),
      star v ⬝ᵥ v = 1 →
      ∃ φ' : Fin n → ℝ,
        ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
          Matrix.diagonal (fun j => Complex.exp ((φ j : ℂ) * Complex.I))).charpoly =
          ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I))) ∧
        (∀ j, φ j ≤ φ' j) ∧ ∑ j, φ' j = ∑ j, φ j + γ) :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (φ : Fin n → ℝ),
      Uᴴ * U = 1 → star v ⬝ᵥ v = 1 →
      U.charpoly = ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I))) →
      ∃ φ' : Fin n → ℝ,
        ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) * U).charpoly =
          ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I))) ∧
        (∀ j, φ j ≤ φ' j) ∧ ∑ j, φ' j = ∑ j, φ j + γ := by
  classical
  intro n U v φ hU hv hφ
  obtain ⟨Q, z, hQ, hQ', hdiag⟩ := unitary_diagonalization U hU
  have hprod : (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I))) := by
    rw [← Matrix.charpoly_diagonal, ← hdiag, charpoly_unitary_conjugate Q U hQ']
    exact hφ
  obtain ⟨e, he⟩ := permutation_of_equal_linear_products z
    (fun j => Complex.exp ((φ j : ℂ) * Complex.I)) hprod
  let ψ := fun j => φ (e j)
  let w := Qᴴ *ᵥ v
  have hw : star w ⬝ᵥ w = 1 := by
    dsimp [w]
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
    exact hv
  have hDz : Matrix.diagonal (fun j => Complex.exp ((ψ j : ℂ) * Complex.I)) = Matrix.diagonal z := by
    congr 1
    funext j
    exact he j
  obtain ⟨ψ', hψ', hmon, hsum⟩ := hD n ψ w hw
  rw [hDz] at hψ'
  let φ' := fun j => ψ' (e.symm j)
  have hconj :
      (1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec w (star w)) * Matrix.diagonal z =
      Qᴴ * ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) * U) * Q := by
    rw [← rankOne_unitary_conjugate Q hQ v (Complex.exp ((γ : ℂ) * Complex.I)), ← hdiag]
    calc
      _ = Qᴴ * (1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
          (Q * Qᴴ) * U * Q := by simp only [mul_assoc]
      _ = _ := by rw [hQ']; simp only [mul_one, mul_assoc]
  rw [hconj, charpoly_unitary_conjugate Q _ hQ'] at hψ'
  refine ⟨φ', ?_, ?_, ?_⟩
  · exact hψ'.trans (e.symm.prod_comp (fun j => Polynomial.X - Polynomial.C (Complex.exp ((ψ' j : ℂ) * Complex.I)))).symm
  · intro j
    simpa [ψ, φ'] using hmon (e.symm j)
  · dsimp [φ']
    rw [e.symm.sum_comp, hsum]
    congr 1
    exact e.sum_comp φ

lemma phase_relabel {n : ℕ} (φ α t : Fin n → ℝ) (e : Fin n ≃ Fin n)
    (he : ∀ j, Complex.exp ((α j : ℂ) * Complex.I) = Complex.exp ((φ (e j) : ℂ) * Complex.I))
    (hmon : ∀ j, α j ≤ t j) (γ : ℝ) (hsum : ∑ j, t j = ∑ j, α j + γ) :
    ∃ φ' : Fin n → ℝ,
      (∀ j, Complex.exp ((φ' (e j) : ℂ) * Complex.I) = Complex.exp ((t j : ℂ) * Complex.I)) ∧
      (∀ j, φ j ≤ φ' j) ∧ ∑ j, φ' j = ∑ j, φ j + γ := by
  let φ' := fun j => φ j + (t (e.symm j) - α (e.symm j))
  refine ⟨φ', ?_, ?_, ?_⟩
  · intro j
    dsimp [φ']
    simp only [e.symm_apply_apply, Complex.ofReal_add, Complex.ofReal_sub, add_mul,
      sub_mul, Complex.exp_add, Complex.exp_sub]
    rw [← he j]
    field_simp [Complex.exp_ne_zero]
  · intro j
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hmon (e.symm j)))
  · dsimp [φ']
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e.symm.sum_comp,
      e.symm.sum_comp, hsum]
    ring

lemma phase_sorted_representatives {d : ℕ} (φ : Fin (d + 1) → ℝ)
    (hinj : Function.Injective (fun j => Complex.exp ((φ j : ℂ) * Complex.I))) :
    ∃ (e : Fin (d + 1) ≃ Fin (d + 1)) (α : Fin (d + 1) → ℝ),
      StrictMono α ∧ α (Fin.last d) < α 0 + 2 * Real.pi ∧
      ∀ j, Complex.exp ((α j : ℂ) * Complex.I) = Complex.exp ((φ (e j) : ℂ) * Complex.I) := by
  classical
  let f := fun j => Complex.arg (Complex.exp ((φ j : ℂ) * Complex.I))
  have hfexp : ∀ j, Complex.exp ((f j : ℂ) * Complex.I) = Complex.exp ((φ j : ℂ) * Complex.I) := by
    intro j
    have hh := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((φ j : ℂ) * Complex.I))
    simpa only [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] using hh
  have hf : Function.Injective f := by
    intro i j he
    apply hinj
    change Complex.exp ((φ i : ℂ) * Complex.I) = Complex.exp ((φ j : ℂ) * Complex.I)
    rw [← hfexp i, ← hfexp j, he]
  let e := Tuple.sort f
  let α := f ∘ e
  have hm : StrictMono α := (Tuple.monotone_sort f).strictMono_of_injective (hf.comp e.injective)
  refine ⟨e, α, hm, ?_, fun j => hfexp (e j)⟩
  have hlo := Complex.neg_pi_lt_arg (Complex.exp ((φ (e 0) : ℂ) * Complex.I))
  have hhi := Complex.arg_le_pi (Complex.exp ((φ (e (Fin.last d)) : ℂ) * Complex.I))
  change -Real.pi < α 0 at hlo
  change α (Fin.last d) ≤ Real.pi at hhi
  linarith

lemma simple_diagonal_short_step (hSI : SecularInterlace) {d : ℕ}
    (φ : Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℂ) (γ : ℝ)
    (hinj : Function.Injective (fun j => Complex.exp ((φ j : ℂ) * Complex.I)))
    (hv : star v ⬝ᵥ v = 1) (hvpos : ∀ j, v j ≠ 0) (hγ : 0 < γ ∧ γ < 2 * Real.pi) :
    ∃ φ' : Fin (d + 1) → ℝ,
      ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
        Matrix.diagonal (fun j => Complex.exp ((φ j : ℂ) * Complex.I))).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I))) ∧
      (∀ j, φ j ≤ φ' j) ∧ ∑ j, φ' j = ∑ j, φ j + γ := by
  classical
  obtain ⟨e, α, hα, hwrap, he⟩ := phase_sorted_representatives φ hinj
  let w := v ∘ e
  have hw : star w ⬝ᵥ w = 1 := by
    change (∑ j, star (v (e j)) * v (e j)) = 1
    rw [e.sum_comp (fun j => star (v j) * v j)]
    exact hv
  obtain ⟨t, ht, hmon, hsum⟩ := diagonal_short_step hSI α w γ hα hwrap hw (fun j => hvpos (e j)) hγ
  obtain ⟨φ', hphase, hmon', hsum'⟩ := phase_relabel φ α t e he hmon γ hsum
  refine ⟨φ', ?_, hmon', hsum'⟩
  let rho := Complex.exp ((γ : ℂ) * Complex.I)
  let T := (1 + (rho - 1) • Matrix.vecMulVec v (star v)) *
    Matrix.diagonal (fun j => Complex.exp ((φ j : ℂ) * Complex.I))
  have hre : T.submatrix e e =
      (1 + (rho - 1) • Matrix.vecMulVec w (star w)) *
        Matrix.diagonal (fun j => Complex.exp ((α j : ℂ) * Complex.I)) := by
    dsimp [T]
    rw [← Matrix.submatrix_mul_equiv _ _ _ e]
    congr 1
    · ext i j
      simp [Matrix.submatrix_apply, Matrix.vecMulVec, w, Matrix.one_apply, e.injective.eq_iff]
    · ext i j
      simp [Matrix.submatrix_apply, Matrix.diagonal_apply, e.injective.eq_iff, he]
  have hc : (T.submatrix e e).charpoly = T.charpoly := Matrix.charpoly_reindex e.symm T
  have hprod : (∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I)))) =
      ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((t j : ℂ) * Complex.I))) := by
    rw [← e.prod_comp (fun j => Polynomial.X - Polynomial.C (Complex.exp ((φ' j : ℂ) * Complex.I)))]
    simp only [hphase]
  change T.charpoly = _
  rw [← hc, hre]
  exact ht.trans hprod.symm

open Filter
open scoped Topology

lemma phase_increment_le {n : ℕ} (φ ψ : Fin n → ℝ) (γ : ℝ)
    (hm : ∀ j, φ j ≤ ψ j) (hs : ∑ j, ψ j = ∑ j, φ j + γ) (j : Fin n) :
    ψ j ≤ φ j + γ := by
  have hh := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (hm i))
    (Finset.mem_univ j)
  have hsum : ∑ i, (ψ i - φ i) = γ := by rw [Finset.sum_sub_distrib, hs]; ring
  rw [hsum] at hh
  linarith

lemma rankOne_eval_continuous {n : ℕ} (γ : ℝ) (z : ℂ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℂ) =>
      (((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec p.2 (star p.2)) *
        Matrix.diagonal (fun j => Complex.exp ((p.1 j : ℂ) * Complex.I))).charpoly.eval z)) := by
  simp only [Matrix.eval_charpoly]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  fun_prop

lemma diagonal_step_limit {n : ℕ} (φ : Fin n → ℝ) (v : Fin n → ℂ) (γ : ℝ)
    (φs : ℕ → Fin n → ℝ) (vs : ℕ → Fin n → ℂ) (ψs : ℕ → Fin n → ℝ)
    (hφ : Tendsto φs atTop (𝓝 φ)) (hv : Tendsto vs atTop (𝓝 v))
    (hchar : ∀ k,
      ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec (vs k) (star (vs k))) *
        Matrix.diagonal (fun j => Complex.exp ((φs k j : ℂ) * Complex.I))).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((ψs k j : ℂ) * Complex.I))))
    (hmon : ∀ k j, φs k j ≤ ψs k j)
    (hsum : ∀ k, ∑ j, ψs k j = ∑ j, φs k j + γ) :
    ∃ ψ : Fin n → ℝ,
      ((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) • Matrix.vecMulVec v (star v)) *
        Matrix.diagonal (fun j => Complex.exp ((φ j : ℂ) * Complex.I))).charpoly =
        ∏ j, (Polynomial.X - Polynomial.C (Complex.exp ((ψ j : ℂ) * Complex.I))) ∧
      (∀ j, φ j ≤ ψ j) ∧ ∑ j, ψ j = ∑ j, φ j + γ := by
  classical
  let K := Set.Icc (fun j => φ j - 1) (fun j => φ j + γ + 1)
  have hφnear : ∀ᶠ k in atTop, ∀ j, φ j - 1 < φs k j ∧ φs k j < φ j + 1 := by
    apply (eventually_all).mpr
    intro j
    exact ((tendsto_pi_nhds.mp hφ) j).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hK : ∀ᶠ k in atTop, ψs k ∈ K := by
    filter_upwards [hφnear] with k hk
    constructor
    · intro j
      exact (hk j).1.le.trans (hmon k j)
    · intro j
      have hh := phase_increment_le (φs k) (ψs k) γ (hmon k) (hsum k) j
      have := (hk j).2
      dsimp
      linarith
  obtain ⟨ψ, _, f, hf, hψ⟩ := (isCompact_Icc : IsCompact K).tendsto_subseq' hK.frequently
  have hφf := hφ.comp hf.tendsto_atTop
  have hvf := hv.comp hf.tendsto_atTop
  refine ⟨ψ, ?_, ?_, ?_⟩
  · apply Polynomial.funext
    intro z
    have hleft := (rankOne_eval_continuous γ z).continuousAt.tendsto.comp (hφf.prodMk_nhds hvf)
    have hright : Tendsto (fun k => ∏ j, (z - Complex.exp ((ψs (f k) j : ℂ) * Complex.I)))
        atTop (𝓝 (∏ j, (z - Complex.exp ((ψ j : ℂ) * Complex.I)))) := by
      apply tendsto_finsetProd _
      intro j _
      exact tendsto_const_nhds.sub
        (Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hψ) j)).mul tendsto_const_nhds))
    have heq : (fun k => (((1 + (Complex.exp ((γ : ℂ) * Complex.I) - 1) •
        Matrix.vecMulVec (vs (f k)) (star (vs (f k)))) *
        Matrix.diagonal (fun j => Complex.exp ((φs (f k) j : ℂ) * Complex.I))).charpoly.eval z)) =
        (fun k => ∏ j, (z - Complex.exp ((ψs (f k) j : ℂ) * Complex.I))) := by
      funext k
      rw [hchar (f k)]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hh := tendsto_nhds_unique hleft (heq ▸ hright)
    simpa only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hh
  · intro j
    exact le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hφf) j) ((tendsto_pi_nhds.mp hψ) j)
      (Eventually.of_forall (fun k => hmon (f k) j))
  · have hl : Tendsto (fun k => ∑ j, ψs (f k) j) atTop (𝓝 (∑ j, ψ j)) :=
      tendsto_finsetSum _ (fun j _ => (tendsto_pi_nhds.mp hψ) j)
    have hr : Tendsto (fun k => ∑ j, φs (f k) j + γ) atTop (𝓝 (∑ j, φ j + γ)) :=
      (tendsto_finsetSum _ (fun j _ => (tendsto_pi_nhds.mp hφf) j)).add tendsto_const_nhds
    exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall (fun k => (hsum (f k)).symm)))

lemma generic_diagonal_approximation {d : ℕ} (φ : Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℂ)
    (hv : star v ⬝ᵥ v = 1) :
    ∃ (φs : ℕ → Fin (d + 1) → ℝ) (vs : ℕ → Fin (d + 1) → ℂ),
      Tendsto φs atTop (𝓝 φ) ∧ Tendsto vs atTop (𝓝 v) ∧
      ∀ k, (star (vs k) ⬝ᵥ vs k = 1) ∧ (∀ j, vs k j ≠ 0) ∧
        Function.Injective (fun j => Complex.exp ((φs k j : ℂ) * Complex.I)) := by
  classical
  let badPhase : (Fin (d + 1) × Fin (d + 1) × ℤ) → ℝ := fun ijq =>
    (φ ijq.2.1 - φ ijq.1 + (ijq.2.2 : ℝ) * (2 * Real.pi)) /
      ((ijq.1.val : ℝ) - (ijq.2.1.val : ℝ))
  let S : Set ℝ := Set.range badPhase ∪ Set.range (fun j => -(v j).re)
  have hcount : S.Countable := (Set.countable_range badPhase).union (Set.countable_range _)
  obtain ⟨r, hrmem, hr⟩ := mem_closure_iff_seq_limit.mp (hcount.dense_compl ℝ 0)
  let raw := fun t : ℝ => fun j => v j + (t : ℂ)
  let N := fun t : ℝ => Real.sqrt (∑ j, Complex.normSq (raw t j))
  have hraw : ∀ k j, raw (r k) j ≠ 0 := by
    intro k j he
    have hre := congrArg Complex.re he
    have ht : r k = -(v j).re := by
      simp only [raw, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    exact hrmem k (Or.inr ⟨j, ht.symm⟩)
  have hNpos : ∀ k, 0 < N (r k) := by
    intro k
    apply Real.sqrt_pos.mpr
    exact Finset.sum_pos (fun j _ => Complex.normSq_pos.mpr (hraw k j)) Finset.univ_nonempty
  have hN0 : N 0 = 1 := by
    simp only [N, raw, Complex.ofReal_zero, add_zero, normSq_sum_eq_one v hv, Real.sqrt_one]
  have hNc : Continuous N := by dsimp [N, raw]; fun_prop
  let φs := fun k j => φ j + r k * (j.val : ℝ)
  let vs := fun k j => ((N (r k) : ℂ)⁻¹) * raw (r k) j
  have hφlim : Tendsto φs atTop (𝓝 φ) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [φs, zero_mul, add_zero] using tendsto_const_nhds.add (hr.mul (tendsto_const_nhds (x := (j.val : ℝ))))
  have hNlim : Tendsto (fun k => (N (r k) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, hN0, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp ((hNc.tendsto 0).comp hr)
  have hvlim : Tendsto vs atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have hrawlim : Tendsto (fun k => raw (r k) j) atTop (𝓝 (v j)) := by
      simpa only [raw, Function.comp_def, Complex.ofReal_zero, add_zero] using
        tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
    simpa only [_root_.inv_one, one_mul] using (hNlim.inv₀ one_ne_zero).mul hrawlim
  refine ⟨φs, vs, hφlim, hvlim, ?_⟩
  intro k
  have hNne : (N (r k) : ℂ) ≠ 0 := by exact_mod_cast (hNpos k).ne'
  have hNsq : (N (r k) : ℂ)^2 = ∑ j, (Complex.normSq (raw (r k) j) : ℂ) := by
    have hh : N (r k)^2 = ∑ j, Complex.normSq (raw (r k) j) :=
      Real.sq_sqrt (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _))
    exact_mod_cast hh
  have hunit : star (vs k) ⬝ᵥ vs k = 1 := by
    have hterm : ∀ j, star (vs k j) * vs k j =
        ((N (r k) : ℂ)⁻¹)^2 * (Complex.normSq (raw (r k) j) : ℂ) := by
      intro j
      dsimp [vs]
      rw [Complex.normSq_eq_conj_mul_self, map_mul, map_inv₀, Complex.conj_ofReal]
      ring
    change ∑ j, star (vs k j) * vs k j = 1
    simp only [hterm, ← Finset.mul_sum, ← hNsq]
    field_simp
  refine ⟨hunit, fun j => mul_ne_zero (inv_ne_zero hNne) (hraw k j), ?_⟩
  intro i j he
  by_contra hij
  have hden : (i.val : ℝ) - (j.val : ℝ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (Fin.val_ne_of_ne hij)
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hq
  norm_num [Complex.mul_im, Complex.mul_re, φs] at hi
  have hbad : r k = badPhase (i, j, q) := by
    dsimp [badPhase]
    apply (eq_div_iff hden).mpr
    linarith
  exact hrmem k (Or.inl ⟨(i, j, q), hbad.symm⟩)

/-- the unitary form from the secular equation (cyclic subspace of `v`, distinct eigenvalues with positive
weights, one new eigenvalue in each gap, the determinant fixes the sum, full turns by a cyclic shift, the matching). -/
theorem monoStepUnit_of_secular (hSI : SecularInterlace) : MonoStepUnit := by
  classical
  apply monoStepUnit_of_shortStep
  intro n U v γ φ hU hv hγ hγ' hφ
  apply unitary_step_of_diagonal_step γ ?_ n U v φ hU hv hφ
  intro m α w hw
  by_cases hz : γ = 0
  · refine ⟨α, ?_, fun _ => le_rfl, by simp [hz]⟩
    simp [hz, Matrix.charpoly_diagonal]
  have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hz)
  cases m with
  | zero => simp [dotProduct] at hw
  | succ d =>
    obtain ⟨αs, ws, hαlim, hwlim, hgood⟩ := generic_diagonal_approximation α w hw
    have hsteps := fun k => simple_diagonal_short_step hSI (αs k) (ws k) γ
      (hgood k).2.2 (hgood k).1 (hgood k).2.1 ⟨hγpos, hγ'⟩
    choose ts hts using hsteps
    exact diagonal_step_limit α w γ αs ws ts hαlim hwlim
      (fun k => (hts k).1) (fun k => (hts k).2.1) (fun k => (hts k).2.2)

theorem monoStep_of_secular (hSI : SecularInterlace) : MonoStep := by
  exact monoStep_of_unit (monoStepUnit_of_secular hSI)

end M0

end HXT200
