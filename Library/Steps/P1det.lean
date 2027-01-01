/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5c43n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1DET

open F16 Classical

/-- `λ_i(a)`: `a_i` for `i ∈ J` (colour false), `-a_i` for `i ∈ K` (colour true). -/
noncomputable def lam {B : Type} (colour : B → Bool) (a : B →₀ ℝ) (i : B) : ℝ := if colour i = false then a i else -(a i)

/-- The determinant clause: for every cluster `C` and every ordering `e`, `det (λ_i(e k))_(k, i) = ± 1`. -/
def DET : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)), LFNBT.IsCluster χ C → ∀ e : B ≃ C,
      (Matrix.of fun k i : B => lam χ.colour (e k : B →₀ ℝ) i).det = 1 ∨
        (Matrix.of fun k i : B => lam χ.colour (e k : B →₀ ℝ) i).det = -1

def UNIT_P1DET : Prop := DET

end P1DET

namespace HXP1DETAux

open F16
open scoped BigOperators Matrix

/-- The matrix is lower triangular in level order, including at ties. -/
private theorem det_of_level_vanishing {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (level : ι → ℕ) (hdiag : ∀ i, A i i = 1)
    (hzero : ∀ i j, i ≠ j → level i ≤ level j → A i j = 0) : A.det = 1 := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single (1 : Equiv.Perm ι) ?_ (by simp)).trans ?_
  · intro σ _ hσ
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra! h
      exact hσ (Equiv.ext h)
    -- A nonidentity permutation cannot increase the level at every index it moves.
    obtain ⟨i, hi, hli⟩ : ∃ i, σ i ≠ i ∧ level (σ i) ≤ level i := by
      by_contra! h
      have hle (x : ι) : level x ≤ level (σ x) := by
        by_cases hx : σ x = x
        · rw [hx]
        · exact (h x hx).le
      have hlt : (∑ x, level x) < ∑ x, level (σ x) :=
        Finset.sum_lt_sum (fun x _ => hle x) ⟨k, Finset.mem_univ k, h k hk⟩
      rw [Equiv.sum_comp σ level] at hlt
      exact (lt_irrefl _) hlt
    have hprod : (∏ j, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hzero (σ i) i hi hli)
    rw [hprod, smul_zero]
  · simp [hdiag]

/-- A coordinate expansion of the bilinear form on a family of vectors. -/
private theorem bilinear_matrix_factor {B : Type} [Fintype B] [DecidableEq B]
    (E : LinearMap.BilinForm ℝ (B →₀ ℝ)) (r : B → B →₀ ℝ) :
    Matrix.of (fun i j => E (r i) (r j)) =
      Matrix.of (fun i j => r i j) *
        Matrix.of (fun i j => E (simpleRoot i) (simpleRoot j)) *
        (Matrix.of (fun i j => r i j))ᵀ := by
  classical
  have hsum (v : B →₀ ℝ) : (∑ k, v k • simpleRoot k) = v := by
    simpa only [simpleRoot, Finsupp.smul_single_one] using Finsupp.univ_sum_single v
  have hleft (v w : B →₀ ℝ) : E v w = ∑ l, v l * E (simpleRoot l) w := by
    conv_lhs => rw [← hsum v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hright (v w : B →₀ ℝ) : E v w = ∑ k, w k * E v (simpleRoot k) := by
    conv_lhs => rw [← hsum w]
    simp only [map_sum, map_smul, smul_eq_mul]
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hright (r i) (r j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hleft (r i) (simpleRoot k), mul_comm]

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The normalized Coxeter bilinear form has determinant one on a compatible family. -/
private theorem compatible_form_det (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (E : LinearMap.BilinForm ℝ (B →₀ ℝ))
    (hE : ∀ a b, E a b = 2 * F16.CoxeterMatrix.geometricForm M (xv χ b) a)
    (r : B → B →₀ ℝ) (hr : ∀ i, r i ∈ aPos cs)
    (hcompat : ∀ i j, i ≠ j → Compat χ (r i) (r j)) :
    (Matrix.of fun i j => E (r i) (r j)).det = 1 := by
  classical
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  have hC := F49.compat_c1 cs χ
  have hex : ∀ i, ∃ p, p ≤ χ.order + 1 ∧ r i ∈ lev χ p :=
    fun i => (hL.2.1 _ (hr i)).exists
  choose level hlevel using hex
  apply det_of_level_vanishing _ level
  · intro i
    rw [Matrix.of_apply, hE, F48.XApi.geometricForm_xv_self cs χ
      (F48.RootApi.mem_roots_of_mem_aPos cs (hr i))]
    norm_num
  · intro i j hij hpq
    have hz := (F48.EdgeAux.compat_iff_form cs χ hL hC hpq
      (hlevel j).1 (hlevel i).2 (hlevel j).2).mp (hcompat i j hij)
    rw [Matrix.of_apply, hE, hz, mul_zero]

/-- Compare the form on the cluster with its matrix on the simple roots. -/
private theorem coordinate_det_sq (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (r : B → B →₀ ℝ) (hr : ∀ i, r i ∈ aPos cs)
    (hcompat : ∀ i j, i ≠ j → Compat χ (r i) (r j)) :
    (Matrix.of fun i j => r i j).det ^ 2 = 1 := by
  classical
  let X : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    { toFun := xv χ
      map_add' := F48.XApi.xv_add cs χ
      map_smul' := F48.XApi.xv_smul cs χ }
  let E : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
    (2 : ℝ) • ((F16.CoxeterMatrix.geometricForm M).compl₁₂ X LinearMap.id).flip
  have hE (a b : B →₀ ℝ) : E a b = 2 * F16.CoxeterMatrix.geometricForm M (xv χ b) a := rfl
  have hCluster := compatible_form_det χ hirr E hE r hr hcompat
  have hNeg : (Matrix.of fun i j : B => E (-simpleRoot i) (-simpleRoot j)).det = 1 := by
    apply compatible_form_det χ hirr E hE (fun i => -simpleRoot i)
    · intro i
      exact (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
    · intro i j hij
      refine ⟨0, i, rfl, ?_⟩
      change (-simpleRoot j : B →₀ ℝ) i = 0
      simp [F16.simpleRoot, Ne.symm hij]
  have hSame : (Matrix.of fun i j : B => E (-simpleRoot i) (-simpleRoot j)) =
      Matrix.of (fun i j => E (simpleRoot i) (simpleRoot j)) := by
    ext i j
    simp only [Matrix.of_apply, map_neg, LinearMap.neg_apply, neg_neg]
  rw [hSame] at hNeg
  have h := congrArg Matrix.det (bilinear_matrix_factor E r)
  rw [hCluster, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hNeg,
    mul_one, ← pow_two] at h
  exact h.symm

private theorem signed_det (colour : B → Bool) (r : B → B →₀ ℝ)
    (h : (Matrix.of fun i j => r i j).det ^ 2 = 1) :
    (Matrix.of fun i j => P1DET.lam colour (r i) j).det = 1 ∨
      (Matrix.of fun i j => P1DET.lam colour (r i) j).det = -1 := by
  classical
  let sign : B → ℝ := fun j => if colour j = false then 1 else -1
  have he : Matrix.of (fun i j => P1DET.lam colour (r i) j) =
      Matrix.of (fun i j => sign j * r i j) := by
    ext i j
    by_cases hj : colour j = false <;> simp [P1DET.lam, sign, hj]
  have hs : (∏ j, sign j) ^ 2 = 1 := by
    rw [pow_two, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : colour j = false <;> simp [sign, hj]
  have hmul : (Matrix.of fun i j => sign j * r i j).det =
      (∏ j, sign j) * (Matrix.of fun i j => r i j).det := by
    simpa only [Matrix.of_apply] using Matrix.det_mul_row sign (Matrix.of fun i j => r i j)
  apply sq_eq_one_iff.mp
  rw [he, hmul, mul_pow, hs, h, mul_one]

theorem cluster_det (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (C : Finset (B →₀ ℝ)) (hC : LFNBT.IsCluster χ C) (e : B ≃ C) :
    (Matrix.of fun i j => P1DET.lam χ.colour (e i : B →₀ ℝ) j).det = 1 ∨
      (Matrix.of fun i j => P1DET.lam χ.colour (e i : B →₀ ℝ) j).det = -1 := by
  let r : B → B →₀ ℝ := fun i => (e i : B →₀ ℝ)
  obtain ⟨hroots, hcompat⟩ := (F16.CpfApi.mem_gammaC_iff χ C).mp hC.1
  apply signed_det χ.colour r
  refine coordinate_det_sq χ hirr r (fun i => hroots (e i).property) ?_
  intro i j hij
  exact hcompat _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))

end HXP1DETAux

theorem P1DET.unitProof_P1DET : P1DET.UNIT_P1DET := by
  intro B W _ _ M _ _ cs hirr χ C hC e
  exact HXP1DETAux.cluster_det χ hirr C hC e
