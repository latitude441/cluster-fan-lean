/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace Dual

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {B : Type}

private theorem sum_coeff_smul_simpleRoot [Fintype B] (v : B →₀ ℝ) :
    ∑ j, v j • simpleRoot j = v := by
  conv_rhs => rw [← Finsupp.univ_sum_single v]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finsupp.smul_single_one j (v j)

private theorem form_simpleRoot_apply [Fintype B] (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i) v = ∑ j, gram M i j * v j := by
  conv_lhs => rw [← sum_coeff_smul_simpleRoot v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm (v j)]
  rfl

private theorem form_apply [Fintype B] (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = ∑ i, ∑ j, u i * gram M i j * v j := by
  conv_lhs => rw [← sum_coeff_smul_simpleRoot u]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, form_simpleRoot_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

private theorem gram_mul_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    ∑ k, gram M j k * ω i k = if j = i then 1 else 0 := by
  rw [← form_simpleRoot_apply]
  exact hω i j

private theorem gram_mul_omega [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : gram M * Matrix.of (fun k i => ω i k) = 1 := by
  ext j i
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  exact gram_mul_fw M hω i j

private theorem isUnit_gram_det [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : IsUnit (gram M).det :=
  Matrix.isUnit_det_of_right_inverse (gram_mul_omega M hω)

private theorem isUnit_gram_aux [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : IsUnit (gram M) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_gram_det M hω)

private theorem gram_inv_eq [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : (gram M)⁻¹ = Matrix.of (fun k i => ω i k) :=
  Matrix.inv_eq_right_inv (gram_mul_omega M hω)

private theorem omega_mul_gram [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : Matrix.of (fun k i => ω i k) * gram M = 1 := by
  rw [← gram_inv_eq M hω]
  exact Matrix.nonsing_inv_mul _ (isUnit_gram_det M hω)

private theorem omega_gram_apply [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (k j : B) :
    ∑ i, ω i k * gram M i j = if k = j then 1 else 0 := by
  have h := congrArg (fun A : Matrix B B ℝ => A k j) (omega_mul_gram M hω)
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at h
  exact h

private theorem eq_sum_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) :
    v = ∑ i, CoxeterMatrix.geometricForm M (simpleRoot i) v • ω i := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, form_simpleRoot_apply]
  calc v k = ∑ j, (if k = j then (1 : ℝ) else 0) * v j := by simp
    _ = ∑ j, (∑ i, ω i k * gram M i j) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [omega_gram_apply M hω k j]
    _ = ∑ i, (∑ j, gram M i j * v j) * ω i k := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring

private theorem eq_zero_of_forall_aux [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ)
    (h : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) : v = 0 := by
  rw [eq_sum_fw M hω v]
  simp only [h, zero_smul, Finset.sum_const_zero]

private theorem linIndep_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : LinearIndependent ℝ ω := by
  have hω' : ∀ i k, CoxeterMatrix.geometricForm M (simpleRoot k) (ω i) = if k = i then 1 else 0 :=
    hω
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (CoxeterMatrix.geometricForm M (simpleRoot j)) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, hω', smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_ite_eq] at h
  simpa using h

private theorem form_fw [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    CoxeterMatrix.geometricForm M (ω i) (ω j) = ω i j := by
  have hω' : ∀ i k, CoxeterMatrix.geometricForm M (simpleRoot k) (ω i) = if k = i then 1 else 0 :=
    hω
  conv_lhs => rw [← sum_coeff_smul_simpleRoot (ω i)]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hω', smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private theorem gram_inv_apply_aux [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) : (gram M)⁻¹ i j = ω i j := by
  rw [gram_inv_eq M hω, Matrix.of_apply, ← form_fw M hω j i, ← form_fw M hω i j]
  exact Glue.geometricForm_comm _ _

private theorem orth_eq_span_aux [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (J : Set B) :
    {v : B →₀ ℝ | ∀ m ∈ J, CoxeterMatrix.geometricForm M (simpleRoot m) v = 0} =
      (Submodule.span ℝ (ω '' Jᶜ) : Set (B →₀ ℝ)) := by
  ext v
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hv
    rw [eq_sum_fw M hω v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ J
    · rw [hv i hi, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hv m hm
    have hle : Submodule.span ℝ (ω '' Jᶜ) ≤
        LinearMap.ker (CoxeterMatrix.geometricForm M (simpleRoot m)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hω i m, ite_eq_right]
      rintro rfl
      exact hi hm
    exact LinearMap.mem_ker.mp (hle hv)

private theorem gapNS_aux [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (κ : Set B) (j : B) (L : Set B) (hκL : κ \ {j} ⊆ L) :
    LinearMap.BilinForm.orthogonal (CoxeterMatrix.geometricForm M)
        (Submodule.span ℝ {simpleRoot j} ⊔ Submodule.span ℝ (simpleRoot '' L)) =
      Submodule.span ℝ (ω '' (L ∪ {j})ᶜ) ∧ (L ∪ {j})ᶜ ⊆ κᶜ := by
  refine ⟨?_, ?_⟩
  · apply SetLike.coe_injective
    rw [← orth_eq_span_aux M hω (L ∪ {j})]
    ext v
    simp only [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff, Set.mem_ofPred_eq]
    constructor
    · intro hv m hm
      apply hv
      rcases (Set.mem_union _ _ _).mp hm with hm | hm
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, hm, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hm]
        exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    · intro hv n hn
      have hle : Submodule.span ℝ {simpleRoot j} ⊔ Submodule.span ℝ (simpleRoot '' L) ≤
          LinearMap.ker (LinearMap.flip (CoxeterMatrix.geometricForm M) v) := by
        apply sup_le
        · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
            LinearMap.flip_apply]
          exact hv j (Set.mem_union_right _ (Set.mem_singleton j))
        · rw [Submodule.span_le]
          rintro _ ⟨m, hm, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
          exact hv m (Set.mem_union_left _ hm)
      have h2 := LinearMap.mem_ker.mp (hle hn)
      rwa [LinearMap.flip_apply] at h2
  · intro x hx hxκ
    apply hx
    by_cases hxj : x = j
    · exact Set.mem_union_right _ hxj
    · exact Set.mem_union_left _ (hκL ⟨hxκ, hxj⟩)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(α_i, v) = ∑_j G i j v_j`, `G = gram M` (the coefficients of `v` in the basis
of simple roots against the Gram matrix). -/
theorem geometricForm_simpleRoot_apply [Fintype B] (M : CoxeterMatrix B) (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot i) v = ∑ j, gram M i j * v j := by
  exact form_simpleRoot_apply M i v

/-- `B(u, v) = ∑_i ∑_j u_i G i j v_j`. -/
theorem geometricForm_apply [Fintype B] (M : CoxeterMatrix B) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = ∑ i, ∑ j, u i * gram M i j * v j := by
  exact form_apply M u v

/-- `G Ω = 1`: `∑_k G j k ω_i(k) = B(α_j, ω_i) = δ_{ji}` (the coefficient vectors of
the fundamental weights are the columns of `G⁻¹`). -/
theorem gram_mul_fundamentalWeight [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) :
    ∑ k, gram M j k * ω i k = if j = i then 1 else 0 := by
  exact gram_mul_fw M hω i j

/-- a family
of fundamental weights makes the Gram matrix invertible, `G Ω = 1`. -/
theorem eq_sum_fundamentalWeights [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) :
    v = ∑ i, CoxeterMatrix.geometricForm M (simpleRoot i) v • ω i := by
  exact eq_sum_fw M hω v

/-- nondegeneracy against the simple roots: `B(α_i, v) = 0` for every `i` forces
`v = 0`. -/
theorem eq_zero_of_forall_geometricForm_simpleRoot [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ)
    (h : ∀ i, CoxeterMatrix.geometricForm M (simpleRoot i) v = 0) : v = 0 := by
  exact eq_zero_of_forall_aux M hω v h

/-- the fundamental weights are linearly independent (`B(α_j, ∑ c_i ω_i) = c_j`). -/
theorem linearIndependent_fundamentalWeights [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : LinearIndependent ℝ ω := by
  exact linIndep_fw M hω

/-- `B(ω_i, ω_j) = ω_i(j)`, the `j`-th simple-root coefficient of `ω_i` (expand `ω_i`
in the simple roots). -/
theorem geometricForm_fundamentalWeights [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i j : B) :
    CoxeterMatrix.geometricForm M (ω i) (ω j) = ω i j := by
  exact form_fw M hω i j

/-- with a family of fundamental weights the Gram matrix is invertible. -/
theorem isUnit_gram [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) : IsUnit (gram M) := by
  exact isUnit_gram_aux M hω

/-- `G⁻¹ i j = ω_i(j)` (`G⁻¹ = Ω`, `Ω k i = ω_i(k)`, and `ω_i(j) = ω_j(i)` by symmetry
of the form). -/
theorem gram_inv_apply [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (i j : B) : (gram M)⁻¹ i j = ω i j := by
  exact gram_inv_apply_aux M hω i j

/-- m not in L u {j} (dual bases)"; for every
`J ⊆ B`, the vectors orthogonal to every `α_m`, `m ∈ J`, are the span of the `ω_i`, `i ∉ J`. For every Coxeter
matrix with fundamental weights (no finiteness of `W` is needed: a family of fundamental weights makes the
Gram matrix invertible). -/
theorem orthogonal_simpleRoots_eq_span [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (J : Set B) :
    {v : B →₀ ℝ | ∀ m ∈ J, CoxeterMatrix.geometricForm M (simpleRoot m) v = 0} =
      (Submodule.span ℝ (ω '' Jᶜ) : Set (B →₀ ℝ)) := by
  exact orth_eq_span_aux M hω J

/-- m not in L u
{j}", "kappa <= L u {j}, so T n kappa = empty"; for
`κ ⊆ B`, `j ∈ B` and `L ⊆ B` with `κ \ {j} ⊆ L` (the library's "kappa <= L u {j}"), the orthogonal complement of
`ℝ α_j + span {α_m : m ∈ L}` is `span {ω_t : t ∈ T}`, `T = (L ∪ {j})ᶜ`, and `T ⊆ κᶜ` (the library's "T <= kappa'"). -/
theorem gapNonsimple_span [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (κ : Set B) (j : B) (L : Set B) (hκL : κ \ {j} ⊆ L) :
    LinearMap.BilinForm.orthogonal (CoxeterMatrix.geometricForm M)
        (Submodule.span ℝ {simpleRoot j} ⊔ Submodule.span ℝ (simpleRoot '' L)) =
      Submodule.span ℝ (ω '' (L ∪ {j})ᶜ) ∧ (L ∪ {j})ᶜ ⊆ κᶜ := by
  exact gapNS_aux M hω κ j L hκL

end Exports

end Dual

end F24
