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

namespace CAP13B

open RSV2
open scoped InnerProductSpace

/-- An orthonormal basis of `M` followed by one of `U` (Mathlib's standard orthonormal bases), as vectors of `V`. -/
noncomputable def onbCat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (M U : Submodule ℝ V) : Fin (Module.finrank ℝ M + Module.finrank ℝ U) → V :=
  Fin.append (fun i => ((stdOrthonormalBasis ℝ M i : M) : V)) (fun i => ((stdOrthonormalBasis ℝ U i : U) : V))

/-- Proposition 1.3 (b). -/
def UNIT_CAP13B : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (M U : Submodule ℝ V),
    (∀ v : V, γ v = v → v = 0) → M ⊓ U = ⊥ → (∀ m ∈ M, ∀ u ∈ U, eulerForm γ m u = 0) →
      ∀ (DT : (M ⊔ U : Submodule ℝ V) →ₗ[ℝ] (M ⊔ U : Submodule ℝ V)) (DM : M →ₗ[ℝ] M) (DU : U →ₗ[ℝ] U),
        (∀ y w : (M ⊔ U : Submodule ℝ V), eulerForm γ ((DT y : V)) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) →
        (∀ y w : M, eulerForm γ ((DM y : V)) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) →
        (∀ y w : U, eulerForm γ ((DU y : V)) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) →
          LinearMap.det DT = LinearMap.det DM * LinearMap.det DU *
              (Matrix.of fun i j => ⟪onbCat M U i, onbCat M U j⟫_ℝ).det ∧
          LinearMap.det DT ≤ LinearMap.det DM * LinearMap.det DU ∧
          (LinearMap.det DT = LinearMap.det DM * LinearMap.det DU ↔ ∀ m ∈ M, ∀ u ∈ U, ⟪m, u⟫_ℝ = 0)

end CAP13B

namespace HXCAP13BAux

open RSV2
open scoped BigOperators InnerProductSpace

section Euler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Rows are test vectors and columns are input vectors. -/
private noncomputable def eulerBasisMatrix {ι : Type*} {X : Submodule ℝ V}
    (γ : V ≃ₗᵢ[ℝ] V) (b : Module.Basis ι ℝ X) : Matrix ι ι ℝ :=
  Matrix.of fun i j => eulerForm γ (b j : V) (b i : V)

private theorem eulerBasisMatrix_mul_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Submodule ℝ V} (γ : V ≃ₗᵢ[ℝ] V) (b : Module.Basis ι ℝ X) (D : X →ₗ[ℝ] X)
    (hD : ∀ y w : X, eulerForm γ (D y : V) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) :
    eulerBasisMatrix γ b * LinearMap.toMatrix b b D = Matrix.gram ℝ (fun i => (b i : V)) := by
  ext i j
  simp only [Matrix.mul_apply, eulerBasisMatrix, Matrix.of_apply, LinearMap.toMatrix_apply,
    Matrix.gram_apply]
  rw [real_inner_comm (b j : V) (b i : V), ← hD (b j) (b i)]
  conv_rhs => rw [← b.sum_repr (D (b j))]
  simp only [Submodule.coe_sum, Submodule.coe_smul, eulerForm, map_sum, map_smul,
    sum_inner, real_inner_smul_left, mul_comm]

private theorem onb_inner [FiniteDimensional ℝ V] (X : Submodule ℝ V)
    (i j : Fin (Module.finrank ℝ X)) :
    ⟪((stdOrthonormalBasis ℝ X) i : V), ((stdOrthonormalBasis ℝ X) j : V)⟫_ℝ =
      (1 : Matrix (Fin (Module.finrank ℝ X)) (Fin (Module.finrank ℝ X)) ℝ) i j := by
  rw [Matrix.one_apply]
  exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ X).orthonormal) i j

/-- A positive quadratic form stays positive along the segment from the identity. -/
private theorem det_pos_of_inner_pos [FiniteDimensional ℝ V] (D : V →ₗ[ℝ] V)
    (hD : ∀ x : V, x ≠ 0 → 0 < ⟪D x, x⟫_ℝ) : 0 < LinearMap.det D := by
  let b := (stdOrthonormalBasis ℝ V).toBasis
  let F (t : ℝ) : V →ₗ[ℝ] V := t • D + (1 - t) • LinearMap.id
  have hcont : Continuous (fun t => LinearMap.det (F t)) := by
    simp_rw [← LinearMap.det_toMatrix b]
    apply Continuous.matrix_det
    simp only [F, map_add, map_smul]
    exact (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  have hF0 : LinearMap.det (F 0) = 1 := by simp [F]
  have hF1 : LinearMap.det (F 1) = LinearMap.det D := by simp [F]
  by_contra! hbad
  have hmem : 0 ∈ Set.Icc (LinearMap.det (F 1)) (LinearMap.det (F 0)) := by
    rw [hF0, hF1]
    exact ⟨hbad, zero_le_one⟩
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn hmem
  have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
  apply hker
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hne
  have hval : ⟪F t x, x⟫_ℝ = 0 := by rw [LinearMap.mem_ker.mp hx, inner_zero_left]
  have hxpos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hne
  have hpos : 0 < t * ⟪D x, x⟫_ℝ + (1 - t) * ⟪x, x⟫_ℝ := by
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · simpa [← ht0] using hxpos
    · exact add_pos_of_pos_of_nonneg (mul_pos ht0 (hD x hne))
        (mul_nonneg (sub_nonneg.mpr ht.2) hxpos.le)
  simp only [F, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, real_inner_smul_left] at hval
  exact hpos.ne' hval

private theorem det_pos_of_euler [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (hγ : ∀ x : V, γ x = x → x = 0) {X : Submodule ℝ V} (D : X →ₗ[ℝ] X)
    (hD : ∀ y w : X, eulerForm γ (D y : V) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) :
    0 < LinearMap.det D := by
  apply det_pos_of_inner_pos D
  intro x hx
  have hxD : D x ≠ 0 := by
    intro hz
    have hi : ⟪x, x⟫_ℝ = 0 := by
      simpa [hz, eulerForm] using (hD x x).symm
    exact hx (inner_self_eq_zero.mp hi)
  have hquad := hD x (D x)
  rw [eulerForm, res_self γ hγ, real_inner_comm (D x : V) (x : V)] at hquad
  exact (div_pos (pow_pos (norm_pos_iff.mpr hxD) _) (by norm_num : (0 : ℝ) < 2)).trans_eq hquad

end Euler

private theorem det_le_one_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : G.PosSemidef) (hdiag : ∀ i, G i i = 1) : G.det ≤ 1 ∧ (G.det = 1 ↔ G = 1) := by
  classical
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · let _ := hempty
    have h : G = 1 := Subsingleton.elim _ _
    simp [h]
  · let _ := hnonempty
    let n : ℝ := Fintype.card ι
    have hn : 0 < n := by
      change (0 : ℝ) < (Fintype.card ι : ℝ)
      exact_mod_cast Fintype.card_pos (α := ι)
    let z := hG.isHermitian.eigenvalues
    have hz (i : ι) : 0 ≤ z i := hG.eigenvalues_nonneg i
    have hdet : G.det = ∏ i, z i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hG.isHermitian.det_eq_prod_eigenvalues
    have htrace : G.trace = ∑ i, z i := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hG.isHermitian.trace_eq_sum_eigenvalues
    have hsum : (∑ i, z i) = n := by
      rw [← htrace]
      simp [Matrix.trace, Matrix.diag, hdiag, n]
    have hw : (∑ _ : ι, n⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    have hmean : (∑ i, n⁻¹ * z i) = 1 := by
      rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hn.ne']
    have hprod : (∏ i, z i ^ n⁻¹) = G.det ^ n⁻¹ := by
      rw [hdet, Real.finsetProd_rpow _ _ (fun i _ => hz i)]
    have hinv : 0 < n⁻¹ := inv_pos.mpr hn
    have hroot := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => n⁻¹) z
      (fun _ _ => hinv.le) hw (fun i _ => hz i)
    rw [hprod, hmean] at hroot
    refine ⟨(Real.rpow_le_rpow_iff hG.det_nonneg zero_le_one hinv).mp ?_, ?_⟩
    · simpa only [Real.one_rpow] using hroot
    · constructor
      · intro hd
        have h := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
          (fun _ => n⁻¹) z (fun _ _ => hinv) hw (fun i _ => hz i)).mp
          (by rw [hprod, hd, hmean, Real.one_rpow])
        have hz1 (i : ι) : z i = 1 := by simpa only [hmean] using h i (Finset.mem_univ i)
        have hdiagonal : Matrix.diagonal (RCLike.ofReal ∘ z) = (1 : Matrix ι ι ℝ) := by
          ext i j
          simp [Matrix.diagonal_apply, Matrix.one_apply, hz1]
        exact hG.isHermitian.spectral_theorem.trans (by rw [hdiagonal, map_one])
      · intro h
        simp [h]

end HXCAP13BAux

open HXCAP13BAux RSV2 in
open scoped BigOperators InnerProductSpace in
theorem CAP13B.unitProof_CAP13B : CAP13B.UNIT_CAP13B := by
  intro V _ _ _ γ M U hγ hMeet hEuler DT DM DU hDT hDM hDU
  let f := M.subtype.coprod U.subtype
  have hRange : LinearMap.range f = M ⊔ U := by simp [f, LinearMap.range_coprod]
  have hDisj : Disjoint (LinearMap.range M.subtype) (LinearMap.range U.subtype) := by
    simpa only [Submodule.range_subtype, disjoint_iff] using hMeet
  have hInj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    dsimp only [f]
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ hDisj, Submodule.ker_subtype,
      Submodule.ker_subtype]
    ext x
    simp [Prod.ext_iff]
  let e := (LinearEquiv.ofInjective f hInj).trans (LinearEquiv.ofEq _ _ hRange)
  have he (x : M × U) : (e x : V) = (x.1 : V) + (x.2 : V) := rfl
  let bM := (stdOrthonormalBasis ℝ M).toBasis
  let bU := (stdOrthonormalBasis ℝ U).toBasis
  let bT := (bM.prod bU).map e
  have hbM (i : Fin (Module.finrank ℝ M)) : (bT (Sum.inl i) : V) = (bM i : V) := by
    simp [bT, Module.Basis.map_apply, he]
  have hbU (i : Fin (Module.finrank ℝ U)) : (bT (Sum.inr i) : V) = (bU i : V) := by
    simp [bT, Module.Basis.map_apply, he]
  let G := Matrix.gram ℝ (fun i => (bT i : V))
  have hCat (i : Fin (Module.finrank ℝ M) ⊕ Fin (Module.finrank ℝ U)) :
      (bT i : V) = CAP13B.onbCat M U (finSumFinEquiv i) := by
    cases i <;> simp [hbM, hbU, bM, bU, CAP13B.onbCat]
  have hGdet : G.det = (Matrix.gram ℝ (CAP13B.onbCat M U)).det := by
    have hG : G = (Matrix.gram ℝ (CAP13B.onbCat M U)).submatrix finSumFinEquiv finSumFinEquiv := by
      ext i j
      simp [G, hCat]
    rw [hG, Matrix.det_submatrix_equiv_self]
  have hCrossEuler (i : Fin (Module.finrank ℝ M)) (j : Fin (Module.finrank ℝ U)) :
      eulerForm γ (bM i : V) (bU j : V) = 0 :=
    hEuler _ (bM i).property _ (bU j).property
  have hBlock : eulerBasisMatrix γ bT = Matrix.fromBlocks (eulerBasisMatrix γ bM)
      (Matrix.of fun i j => eulerForm γ (bU j : V) (bM i : V)) 0 (eulerBasisMatrix γ bU) := by
    ext i j
    cases i <;> cases j <;> simp [eulerBasisMatrix, hbM, hbU, hCrossEuler]
  have hT : ((eulerBasisMatrix γ bM).det * (eulerBasisMatrix γ bU).det) * LinearMap.det DT = G.det := by
    have h := congrArg Matrix.det (eulerBasisMatrix_mul_toMatrix γ bT DT hDT)
    simpa only [hBlock, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, LinearMap.det_toMatrix] using h
  have hOnbDet (X : Submodule ℝ V) (D : X →ₗ[ℝ] X)
      (hD : ∀ y w : X, eulerForm γ (D y : V) (w : V) = ⟪(y : V), (w : V)⟫_ℝ) :
      (eulerBasisMatrix γ (stdOrthonormalBasis ℝ X).toBasis).det * LinearMap.det D = 1 := by
    have hGram : Matrix.gram ℝ (fun i => ((stdOrthonormalBasis ℝ X) i : V)) = 1 := by
      ext i j
      exact onb_inner X i j
    have h := congrArg Matrix.det (eulerBasisMatrix_mul_toMatrix γ (stdOrthonormalBasis ℝ X).toBasis D hD)
    simpa only [Matrix.det_mul, LinearMap.det_toMatrix, OrthonormalBasis.coe_toBasis, hGram,
      Matrix.det_one] using h
  let d := LinearMap.det DM * LinearMap.det DU
  have hd : 0 < d := mul_pos (det_pos_of_euler γ hγ DM hDM) (det_pos_of_euler γ hγ DU hDU)
  have hinv : ((eulerBasisMatrix γ bM).det * (eulerBasisMatrix γ bU).det) * d = 1 := by
    calc
      _ = ((eulerBasisMatrix γ bM).det * LinearMap.det DM) *
          ((eulerBasisMatrix γ bU).det * LinearMap.det DU) := by dsimp only [d]; ring
      _ = 1 := by rw [hOnbDet M DM hDM, hOnbDet U DU hDU, one_mul]
  have hDTdet : LinearMap.det DT = d * G.det := by
    calc
      _ = (((eulerBasisMatrix γ bM).det * (eulerBasisMatrix γ bU).det) * d) * LinearMap.det DT := by
        rw [hinv, one_mul]
      _ = d * (((eulerBasisMatrix γ bM).det * (eulerBasisMatrix γ bU).det) * LinearMap.det DT) := by ring
      _ = _ := by rw [hT]
  have hEntryM (i j : Fin (Module.finrank ℝ M)) :
      G (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
    simpa only [G, Matrix.gram_apply, hbM, Matrix.one_apply, bM, OrthonormalBasis.coe_toBasis]
      using onb_inner M i j
  have hEntryU (i j : Fin (Module.finrank ℝ U)) :
      G (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
    simpa only [G, Matrix.gram_apply, hbU, Matrix.one_apply, bU, OrthonormalBasis.coe_toBasis]
      using onb_inner U i j
  have hDiag (i : Fin (Module.finrank ℝ M) ⊕ Fin (Module.finrank ℝ U)) : G i i = 1 := by
    cases i with
    | inl i => simp [hEntryM]
    | inr i => simp [hEntryU]
  obtain ⟨hLe, hEq⟩ := det_le_one_and_eq (Matrix.posSemidef_gram ℝ _) hDiag
  refine ⟨hDTdet.trans (congrArg (d * ·) hGdet), ?_, ?_⟩
  · rw [hDTdet]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hLe hd.le
  have hDetEq : d * G.det = d ↔ G.det = 1 := by
    constructor
    · intro h
      exact mul_left_cancel₀ hd.ne' (h.trans (mul_one d).symm)
    · intro h
      rw [h, mul_one]
  change LinearMap.det DT = d ↔ _
  rw [hDTdet, hDetEq, hEq]
  constructor
  · intro h m hm u hu
    have hCross (i : Fin (Module.finrank ℝ M)) (j : Fin (Module.finrank ℝ U)) :
        ⟪(bM i : V), (bU j : V)⟫_ℝ = 0 := by
      simpa [G, hbM, hbU, Matrix.one_apply] using congrFun₂ h (Sum.inl i) (Sum.inr j)
    let m' : M := ⟨m, hm⟩
    let u' : U := ⟨u, hu⟩
    change ⟪(m' : V), (u' : V)⟫_ℝ = 0
    rw [← bM.sum_repr m', ← bU.sum_repr u']
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hCross, mul_zero, Finset.sum_const_zero]
  · intro h
    have hCross (i : Fin (Module.finrank ℝ M)) (j : Fin (Module.finrank ℝ U)) :
        ⟪(bM i : V), (bU j : V)⟫_ℝ = 0 := h _ (bM i).property _ (bU j).property
    change G = 1
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [Matrix.one_apply] using hEntryM i j
      | inr j => simp [G, hbM, hbU, hCross]
    | inr i =>
      cases j with
      | inl j =>
        have hs := real_inner_comm (bM j : V) (bU i : V)
        simp [G, hbM, hbU, hs, hCross]
      | inr j => simpa [Matrix.one_apply] using hEntryU i j
