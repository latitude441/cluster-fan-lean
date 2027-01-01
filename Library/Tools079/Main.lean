/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT79

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

end Defs

/-! ## The rays of a facet and the determinant identity (ID) -/
section Rays

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def rayOf (θ : ℝ) (y : V) : V × V :=
  (Real.cos θ • y, Real.sin θ • y)

private lemma ite_true_of {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : P) :
    @ite α P _inst x y = x := by
  cases _inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private lemma ite_false_of_not {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : ¬ P) :
    @ite α P _inst x y = y := by
  cases _inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private noncomputable def rotMat {ι : Type*} [DecidableEq ι] (α : ι → ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun i => Real.cos (α i))
    (Matrix.diagonal fun i => Real.sin (α i))
    (Matrix.diagonal fun i => -Real.sin (α i))
    (Matrix.diagonal fun i => Real.cos (α i))

private lemma det_rotMat {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) :
    (rotMat α).det = 1 := by
  let e : (Fin 2 × ι) ≃ (ι ⊕ ι) :=
    { toFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      invFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
      left_inv := by
        rintro ⟨⟨_ | _ | k, hk⟩, i⟩
        · rfl
        · rfl
        · omega
      right_inv := by
        rintro (i | i) <;> rfl }
  let B : ι → Matrix (Fin 2) (Fin 2) ℝ := fun i r c =>
    if r = 0 then (if c = 0 then Real.cos (α i) else Real.sin (α i))
    else (if c = 0 then -Real.sin (α i) else Real.cos (α i))
  have hr : ∀ r : Fin 2, r = 0 ∨ r = 1 := by
    rintro ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have hsub : (rotMat α).submatrix e e = Matrix.blockDiagonal B := by
    ext ⟨r, i⟩ ⟨c, j⟩
    rcases hr r with rfl | rfl <;> rcases hr c with rfl | rfl <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e (rotMat α), hsub, Matrix.det_blockDiagonal]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Matrix.det_fin_two]
  calc
    B i 0 0 * B i 1 1 - B i 0 1 * B i 1 0
        = Real.cos (α i) ^ 2 + Real.sin (α i) ^ 2 := by dsimp [B]; ring
    _ = 1 := Real.cos_sq_add_sin_sq (α i)

private lemma repr_smul_basis_eq_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (f : ι → ℝ) (i j : ι) :
    b.repr (f j • b j) i = Matrix.diagonal f i j := by
  rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i), mul_one]
  · have hji : j ≠ i := fun h => hij h.symm
    rw [ite_false_of_not hji, ite_false_of_not hij, mul_zero]

private lemma finsupp_univ_sum_apply {ι : Type*} [Fintype ι] (f : ι → ι →₀ ℝ) (i : ι) :
    (∑ x, f x) i = ∑ x, f x i :=
  map_sum (Finsupp.applyAddHom i) f Finset.univ

private lemma repr_smul_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (c : ℝ) (g : ι → ℝ) (i : ι) :
    b.repr (c • ∑ k, g k • b k) i = c * g i := by
  rw [map_smul, map_sum, Finsupp.smul_apply, smul_eq_mul, finsupp_univ_sum_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
  · intro k _ hki
    rw [map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      ite_false_of_not hki, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- in the doubled basis `b ⊕ b` the determinant of the `2n` rays of a facet is the
determinant of the sine form `N[i, j] = sin(β_j - α_i) Y[i, j]` (X+ rays `e^(iα_i) b_i`, X- rays `e^(iβ_j) y_j`,
`y_j = ∑_i Y[i, j] b_i`). -/
theorem rays_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (α β : ι → ℝ) (Y : ι → ι → ℝ) :
    (b.prod b).det (Sum.elim (fun i => rayOf (α i) (b i)) (fun j => rayOf (β j) (∑ i, Y i j • b i))) =
      Matrix.det (Matrix.of fun i j => Real.sin (β j - α i) * Y i j) := by
  let F : ι ⊕ ι → V × V :=
    Sum.elim (fun i => rayOf (α i) (b i)) (fun j => rayOf (β j) (∑ i, Y i j • b i))
  have hmat : (b.prod b).toMatrix F =
      Matrix.fromBlocks
        (Matrix.diagonal fun i => Real.cos (α i))
        (Matrix.of fun i j => Real.cos (β j) * Y i j)
        (Matrix.diagonal fun i => Real.sin (α i))
        (Matrix.of fun i j => Real.sin (β j) * Y i j) := by
    ext (i | i) (j | j)
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₁]
      exact repr_smul_basis_eq_diag b (fun k => Real.cos (α k)) i j
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply]
      exact repr_smul_sum_basis b (Real.cos (β j)) (fun k => Y k j) i
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₁]
      exact repr_smul_basis_eq_diag b (fun k => Real.sin (α k)) i j
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      exact repr_smul_sum_basis b (Real.sin (β j)) (fun k => Y k j) i
  have hmul : rotMat α * (b.prod b).toMatrix F =
      Matrix.fromBlocks
        (1 : Matrix ι ι ℝ)
        (Matrix.of fun i j => Real.cos (β j - α i) * Y i j)
        (0 : Matrix ι ι ℝ)
        (Matrix.of fun i j => Real.sin (β j - α i) * Y i j) := by
    rw [rotMat, hmat, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i), ite_true_of (rfl : i = i)]
        calc
          Real.cos (α i) * Real.cos (α i) + Real.sin (α i) * Real.sin (α i)
              = Real.cos (α i) ^ 2 + Real.sin (α i) ^ 2 := by ring
          _ = 1 := Real.cos_sq_add_sin_sq (α i)
      · rw [ite_false_of_not hij, ite_false_of_not hij, ite_false_of_not hij]
        ring
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.of_apply, Real.cos_sub]
      ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, Matrix.zero_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_true_of (rfl : i = i), ite_true_of (rfl : i = i)]
        ring
      · rw [ite_false_of_not hij, ite_false_of_not hij]
        ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.of_apply, Real.sin_sub]
      ring
  change (b.prod b).det F = _
  calc
    (b.prod b).det F
        = 1 * ((b.prod b).toMatrix F).det := by rw [Module.Basis.det_apply, one_mul]
    _ = (rotMat α).det * ((b.prod b).toMatrix F).det := by rw [det_rotMat α]
    _ = (rotMat α * (b.prod b).toMatrix F).det := (Matrix.det_mul _ _).symm
    _ = (Matrix.fromBlocks
          (1 : Matrix ι ι ℝ)
          (Matrix.of fun i j => Real.cos (β j - α i) * Y i j)
          (0 : Matrix ι ι ℝ)
          (Matrix.of fun i j => Real.sin (β j - α i) * Y i j)).det := by rw [hmul]
    _ = (Matrix.of fun i j => Real.sin (β j - α i) * Y i j).det := by
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

private lemma fintype_coords_eq_iff {ι : Type*} [Fintype ι] {x : ι → V}
    (hx : LinearIndependent ℝ x) (a b : ι → ℝ) :
    ∑ i, a i • x i = ∑ i, b i • x i ↔ ∀ i, a i = b i := by
  constructor
  · intro h
    have h0 : ∑ i, (a i - b i) • x i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    intro i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hx (fun k => a k - b k) h0 i)
  · intro h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]

private lemma expand_ray_combo {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → V)
    (lam : ι → ℝ) (mu : κ → ℝ) (cA : ι → ℝ) (cB : κ → ℝ) (Y : ι → κ → ℝ) :
    ∑ i, lam i • (cA i • x i) + ∑ j, mu j • (cB j • ∑ i, Y i j • x i) =
      ∑ i, (lam i * cA i + ∑ j, mu j * (cB j * Y i j)) • x i := by
  have h1 : ∑ i, lam i • (cA i • x i) = ∑ i, (lam i * cA i) • x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have h2 : ∑ j, mu j • (cB j • ∑ i, Y i j • x i) =
      ∑ i, (∑ j, mu j * (cB j * Y i j)) • x i := by
    calc
      ∑ j, mu j • (cB j • ∑ i, Y i j • x i)
          = ∑ j, ∑ i, (mu j * (cB j * Y i j)) • x i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_smul, smul_smul, mul_assoc]
      _ = ∑ i, ∑ j, (mu j * (cB j * Y i j)) • x i := Finset.sum_comm
      _ = ∑ i, (∑ j, mu j * (cB j * Y i j)) • x i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul]

private lemma rot2_system_iff {κ : Type*} [Fintype κ] (α γ z l : ℝ) (β : κ → ℝ)
    (y mu : κ → ℝ) :
    (Real.cos γ * z = l * Real.cos α + ∑ j, mu j * (Real.cos (β j) * y j) ∧
      Real.sin γ * z = l * Real.sin α + ∑ j, mu j * (Real.sin (β j) * y j)) ↔
      (∑ j, mu j * (Real.sin (β j - α) * y j) = Real.sin (γ - α) * z ∧
        l = Real.cos (γ - α) * z - ∑ j, mu j * (Real.cos (β j - α) * y j)) := by
  have hsq : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  constructor
  · rintro ⟨hc, hs⟩
    constructor
    · calc
        ∑ j, mu j * (Real.sin (β j - α) * y j)
            = (∑ j, mu j * (Real.sin (β j) * y j)) * Real.cos α -
                (∑ j, mu j * (Real.cos (β j) * y j)) * Real.sin α := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.sin_sub]
              ring
        _ = (Real.sin γ * z - l * Real.sin α) * Real.cos α -
              (Real.cos γ * z - l * Real.cos α) * Real.sin α := by
              have hc' : ∑ j, mu j * (Real.cos (β j) * y j) = Real.cos γ * z - l * Real.cos α := by
                calc
                  ∑ j, mu j * (Real.cos (β j) * y j)
                      = (l * Real.cos α + ∑ j, mu j * (Real.cos (β j) * y j)) - l * Real.cos α := by ring
                  _ = Real.cos γ * z - l * Real.cos α := by rw [← hc]
              have hs' : ∑ j, mu j * (Real.sin (β j) * y j) = Real.sin γ * z - l * Real.sin α := by
                calc
                  ∑ j, mu j * (Real.sin (β j) * y j)
                      = (l * Real.sin α + ∑ j, mu j * (Real.sin (β j) * y j)) - l * Real.sin α := by ring
                  _ = Real.sin γ * z - l * Real.sin α := by rw [← hs]
              rw [hc', hs']
        _ = Real.sin (γ - α) * z := by
              rw [Real.sin_sub]
              ring
    · calc
        l = l * 1 := (mul_one l).symm
        _ = l * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hsq]
        _ = (l * Real.cos α + ∑ j, mu j * (Real.cos (β j) * y j)) * Real.cos α +
              (l * Real.sin α + ∑ j, mu j * (Real.sin (β j) * y j)) * Real.sin α -
              ((∑ j, mu j * (Real.cos (β j) * y j)) * Real.cos α +
                (∑ j, mu j * (Real.sin (β j) * y j)) * Real.sin α) := by ring
        _ = (Real.cos γ * z) * Real.cos α + (Real.sin γ * z) * Real.sin α -
              ((∑ j, mu j * (Real.cos (β j) * y j)) * Real.cos α +
                (∑ j, mu j * (Real.sin (β j) * y j)) * Real.sin α) := by rw [← hc, ← hs]
        _ = Real.cos (γ - α) * z - ∑ j, mu j * (Real.cos (β j - α) * y j) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Real.cos_sub]
              have hsum : ∑ j, (mu j * (Real.cos (β j) * y j) * Real.cos α +
                    mu j * (Real.sin (β j) * y j) * Real.sin α) =
                  ∑ j, mu j * (Real.cos (β j - α) * y j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Real.cos_sub]
                ring
              rw [hsum]
              ring
  · rintro ⟨hN, hl⟩
    constructor
    · calc
        Real.cos γ * z
            = Real.cos γ * z * 1 := (mul_one _).symm
        _ = Real.cos γ * z * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hsq]
        _ = (Real.cos (γ - α) * z) * Real.cos α - (Real.sin (γ - α) * z) * Real.sin α := by
              rw [Real.cos_sub, Real.sin_sub]
              ring
        _ = (l + ∑ j, mu j * (Real.cos (β j - α) * y j)) * Real.cos α -
              (∑ j, mu j * (Real.sin (β j - α) * y j)) * Real.sin α := by
              rw [← hN, hl]
              ring
        _ = l * Real.cos α + ((∑ j, mu j * (Real.cos (β j - α) * y j)) * Real.cos α -
              (∑ j, mu j * (Real.sin (β j - α) * y j)) * Real.sin α) := by ring
        _ = l * Real.cos α + ∑ j, mu j * (Real.cos (β j) * y j) := by
              congr 1
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.cos_sub, Real.sin_sub]
              calc
                mu j * ((Real.cos (β j) * Real.cos α + Real.sin (β j) * Real.sin α) * y j) * Real.cos α -
                    mu j * ((Real.sin (β j) * Real.cos α - Real.cos (β j) * Real.sin α) * y j) * Real.sin α
                    = mu j * (Real.cos (β j) * y j) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
                _ = mu j * (Real.cos (β j) * y j) * 1 := by rw [hsq]
                _ = mu j * (Real.cos (β j) * y j) := mul_one _
    · calc
        Real.sin γ * z
            = Real.sin γ * z * 1 := (mul_one _).symm
        _ = Real.sin γ * z * (Real.cos α ^ 2 + Real.sin α ^ 2) := by rw [hsq]
        _ = (Real.cos (γ - α) * z) * Real.sin α + (Real.sin (γ - α) * z) * Real.cos α := by
              rw [Real.cos_sub, Real.sin_sub]
              ring
        _ = (l + ∑ j, mu j * (Real.cos (β j - α) * y j)) * Real.sin α +
              (∑ j, mu j * (Real.sin (β j - α) * y j)) * Real.cos α := by
              rw [← hN, hl]
              ring
        _ = l * Real.sin α + ((∑ j, mu j * (Real.cos (β j - α) * y j)) * Real.sin α +
              (∑ j, mu j * (Real.sin (β j - α) * y j)) * Real.cos α) := by ring
        _ = l * Real.sin α + ∑ j, mu j * (Real.sin (β j) * y j) := by
              congr 1
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Real.cos_sub, Real.sin_sub]
              calc
                mu j * ((Real.cos (β j) * Real.cos α + Real.sin (β j) * Real.sin α) * y j) * Real.sin α +
                    mu j * ((Real.sin (β j) * Real.cos α - Real.cos (β j) * Real.sin α) * y j) * Real.cos α
                    = mu j * (Real.sin (β j) * y j) * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
                _ = mu j * (Real.sin (β j) * y j) * 1 := by rw [hsq]
                _ = mu j * (Real.sin (β j) * y j) := mul_one _

/-- for independent `x` a further ray `e^(iγ) z`, `z = ∑ Z_i x_i`, is
`∑ λ_i X+_i + ∑ μ_j X-_j` iff `μ` solves the `N`-system `∑_j μ_j N[i, j] = sin(γ - α_i) Z_i` and
`λ_i = cos(γ - α_i) Z_i - ∑_j μ_j cos(β_j - α_i) Y[i, j]`. -/
theorem rays_coords {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → V) (hx : LinearIndependent ℝ x)
    (α : ι → ℝ) (β : κ → ℝ) (Y : ι → κ → ℝ) (γ : ℝ) (Z : ι → ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    rayOf γ (∑ i, Z i • x i) =
        ∑ i, lam i • rayOf (α i) (x i) + ∑ j, mu j • rayOf (β j) (∑ i, Y i j • x i) ↔
      (∀ i, ∑ j, mu j * (Real.sin (β j - α i) * Y i j) = Real.sin (γ - α i) * Z i) ∧
        ∀ i, lam i = Real.cos (γ - α i) * Z i - ∑ j, mu j * (Real.cos (β j - α i) * Y i j) := by
  have hfst_lhs : (rayOf γ (∑ i, Z i • x i)).1 = ∑ i, (Real.cos γ * Z i) • x i := by
    simp only [rayOf, Finset.smul_sum, smul_smul]
  have hsnd_lhs : (rayOf γ (∑ i, Z i • x i)).2 = ∑ i, (Real.sin γ * Z i) • x i := by
    simp only [rayOf, Finset.smul_sum, smul_smul]
  have hfst_rhs :
      (∑ i, lam i • rayOf (α i) (x i) + ∑ j, mu j • rayOf (β j) (∑ i, Y i j • x i)).1 =
        ∑ i, (lam i * Real.cos (α i) + ∑ j, mu j * (Real.cos (β j) * Y i j)) • x i := by
    rw [← LinearMap.fst_apply (R := ℝ)]
    simp only [map_add, map_sum, map_smul, LinearMap.fst_apply, rayOf]
    exact expand_ray_combo x lam mu (fun i => Real.cos (α i)) (fun j => Real.cos (β j)) Y
  have hsnd_rhs :
      (∑ i, lam i • rayOf (α i) (x i) + ∑ j, mu j • rayOf (β j) (∑ i, Y i j • x i)).2 =
        ∑ i, (lam i * Real.sin (α i) + ∑ j, mu j * (Real.sin (β j) * Y i j)) • x i := by
    rw [← LinearMap.snd_apply (R := ℝ)]
    simp only [map_add, map_sum, map_smul, LinearMap.snd_apply, rayOf]
    exact expand_ray_combo x lam mu (fun i => Real.sin (α i)) (fun j => Real.sin (β j)) Y
  rw [Prod.ext_iff, hfst_lhs, hsnd_lhs, hfst_rhs, hsnd_rhs,
    fintype_coords_eq_iff hx, fintype_coords_eq_iff hx, ← forall_and]
  exact (forall_congr' fun i => rot2_system_iff (α i) γ (Z i) (lam i) β (fun j => Y i j) mu).trans forall_and

/-- the rays are linearly independent iff the columns of the sine form are. -/
theorem rays_linearIndependent_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → V)
    (hx : LinearIndependent ℝ x) (α : ι → ℝ) (β : κ → ℝ) (Y : ι → κ → ℝ) :
    LinearIndependent ℝ (Sum.elim (fun i => rayOf (α i) (x i)) (fun j => rayOf (β j) (∑ i, Y i j • x i))) ↔
      LinearIndependent ℝ (fun j : κ => fun i : ι => Real.sin (β j - α i) * Y i j) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  have hray0 : rayOf 0 (∑ i, (0 : ℝ) • x i) = 0 := by
    simp only [rayOf, zero_smul, Finset.sum_const_zero, smul_zero, Prod.mk_zero_zero]
  constructor
  · intro hli mu hmu
    have hmu_pt : ∀ i, ∑ j, mu j * (Real.sin (β j - α i) * Y i j) = Real.sin (0 - α i) * 0 := by
      intro i
      have hi := congrFun hmu i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero] at hi ⊢
      exact hi
    let lam : ι → ℝ := fun i => Real.cos (0 - α i) * 0 - ∑ j, mu j * (Real.cos (β j - α i) * Y i j)
    have hrel0 := (rays_coords x hx α β Y 0 (fun _ => 0) lam mu).mpr ⟨hmu_pt, fun _ => rfl⟩
    rw [hray0] at hrel0
    have hsum : ∑ s : ι ⊕ κ, Sum.elim lam mu s •
        Sum.elim (fun i => rayOf (α i) (x i)) (fun j => rayOf (β j) (∑ i, Y i j • x i)) s = 0 := by
      rw [Fintype.sum_sum_type]
      simpa only [Sum.elim_inl, Sum.elim_inr] using hrel0.symm
    intro j
    simpa only [Sum.elim_inr] using hli (Sum.elim lam mu) hsum (Sum.inr j)
  · intro hN c hc
    have hrel0 : rayOf 0 (∑ i, (0 : ℝ) • x i) =
        ∑ i, c (Sum.inl i) • rayOf (α i) (x i) +
          ∑ j, c (Sum.inr j) • rayOf (β j) (∑ i, Y i j • x i) := by
      rw [hray0]
      rw [Fintype.sum_sum_type] at hc
      exact hc.symm
    obtain ⟨hsys, hlam⟩ := (rays_coords x hx α β Y 0 (fun _ => 0) (c ∘ Sum.inl) (c ∘ Sum.inr)).mp hrel0
    have hmu_vec : (∑ j, c (Sum.inr j) • fun i => Real.sin (β j - α i) * Y i j) = 0 := by
      ext i
      have hi := hsys i
      simp only [Function.comp_apply, mul_zero] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hi
    have hmu0 : ∀ j, c (Sum.inr j) = 0 := hN (fun j => c (Sum.inr j)) hmu_vec
    rintro (i | j)
    · have hi := hlam i
      simp only [Function.comp_apply, mul_zero, hmu0, zero_mul, Finset.sum_const_zero, sub_zero] at hi
      exact hi
    · exact hmu0 j

/-- `det(g ⊕ g) = det(g)²`, so it does not change the sign of a facet determinant. -/
theorem prod_det_map {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) (g : V →ₗ[ℝ] V)
    (F : ι ⊕ ι → V × V) :
    (b.prod b).det ((LinearMap.prodMap g g) ∘ F) = LinearMap.det g ^ 2 * (b.prod b).det F := by
  rw [Module.Basis.det_comp, ← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b,
    LinearMap.toMatrix_prodMap, Matrix.det_fromBlocks_zero₂₁, sq]

/-- `det_(b ⊕ b)(b' ⊕ b') = det_b(b')²`. -/
theorem prod_det_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b b' : Module.Basis ι ℝ V) :
    (b.prod b).det (b'.prod b') = b.det b' ^ 2 := by
  have hmat : (b.prod b).toMatrix (b'.prod b') =
      Matrix.fromBlocks (b.toMatrix b') 0 0 (b.toMatrix b') := by
    ext (i | i) (j | j)
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_apply_inl_fst,
        Matrix.fromBlocks_apply₁₁, Module.Basis.toMatrix_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_apply_inr_fst,
        map_zero, Finsupp.zero_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply_inl_snd,
        map_zero, Finsupp.zero_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply_inr_snd,
        Matrix.fromBlocks_apply₂₂, Module.Basis.toMatrix_apply]
  rw [Module.Basis.det_apply, Module.Basis.det_apply, hmat, Matrix.det_fromBlocks_zero₂₁, sq]

end Rays

/-! ## Cramer's rule for one replaced vector -/
section Cramer

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- replacing `f u` by `w = ∑ c_k f_k` multiplies every determinant by `c u`. -/
theorem det_update_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
    (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k) :
    e.det (Function.update f u w) = c u * e.det f := by
  rw [hw, e.det.map_update_sum, Finset.sum_eq_single u]
  · rw [e.det.map_update_smul, Function.update_eq_self, smul_eq_mul]
  · intro k _ hku
    rw [e.det.map_update_smul, e.det.map_update_self _ hku.symm, smul_zero]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

theorem coord_neg_of_det_mul_neg {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ U) (f : κ → U) (u : κ)
    (c : κ → ℝ) (w : U) (hw : w = ∑ k, c k • f k) (hneg : e.det f * e.det (Function.update f u w) < 0) :
    c u < 0 := by
  rw [det_update_eq e f u c w hw] at hneg
  rcases lt_or_ge (c u) 0 with hlt | hge
  · exact hlt
  · have hnn : 0 ≤ e.det f * (c u * e.det f) := by
      calc
        0 ≤ c u * (e.det f * e.det f) := mul_nonneg hge (mul_self_nonneg (e.det f))
        _ = e.det f * (c u * e.det f) := by ring
    exact absurd hneg (not_lt_of_ge hnn)

end Cramer

/-! ## The cone criterion at a ridge -/
section Cone

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

private lemma coneOf_mono {ρ : ι → U} {c c' : Finset ι} (h : c ⊆ c') :
    coneOf ρ c ⊆ coneOf ρ c' := by
  rintro x ⟨f, hf, rfl⟩
  refine ⟨fun a => if a ∈ c then f a else 0, fun a _ => ?_, ?_⟩
  · dsimp only
    by_cases hac : a ∈ c
    · rw [ite_true_of hac]
      exact hf a hac
    · rw [ite_false_of_not hac]
  · have h1 : ∑ a ∈ c, f a • ρ a = ∑ a ∈ c, (if a ∈ c then f a else 0) • ρ a := by
      refine Finset.sum_congr rfl fun a hac => ?_
      rw [ite_true_of hac]
    have h2 : ∑ a ∈ c, (if a ∈ c then f a else 0) • ρ a =
        ∑ a ∈ c', (if a ∈ c then f a else 0) • ρ a := by
      refine Finset.sum_subset h fun a _ hac => ?_
      rw [ite_false_of_not hac, zero_smul]
    exact h1.trans h2

omit [LinearOrder ι] in
private lemma coeffs_unique_finset {ρ : ι → U} {S : Finset ι}
    (hli : LinearIndependent ℝ (fun a : S => ρ (a : ι)))
    {g g' : ι → ℝ} (hgg : ∑ a ∈ S, g a • ρ a = ∑ a ∈ S, g' a • ρ a) :
    ∀ a ∈ S, g a = g' a := by
  have hsub : ∑ i : S, (g (i : ι) - g' (i : ι)) • ρ (i : ι) = 0 := by
    rw [S.sum_coe_sort (fun a => (g a - g' a) • ρ a)]
    simp only [sub_smul, Finset.sum_sub_distrib, hgg, sub_self]
  intro a ha
  have h0 := Fintype.linearIndependent_iff.mp hli
    (fun i : S => g (i : ι) - g' (i : ι)) hsub ⟨a, ha⟩
  exact sub_eq_zero.mp h0

theorem cone_inter_of_neg_coord (ρ : ι → U) (R : Finset ι) (u w : ι) (hu : u ∉ R) (hw : w ∉ R) (huw : u ≠ w)
    (hli : LinearIndependent ℝ (fun a : (insert u R : Finset ι) => ρ (a : ι))) (l : ι → ℝ)
    (hρw : ρ w = ∑ a ∈ insert u R, l a • ρ a) (hneg : l u < 0) :
    coneOf ρ (insert u R) ∩ coneOf ρ (insert w R) = coneOf ρ (insert u R ∩ insert w R) := by
  have hinter : insert u R ∩ insert w R = R := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haR, hau | huR⟩
      · exact absurd hau huw
      · exact absurd huR hu
      · exact haR
      · exact haR
    · intro haR
      exact ⟨Or.inr haR, Or.inr haR⟩
  rw [hinter]
  apply Set.Subset.antisymm
  · rintro x ⟨⟨lam, hlam_nn, hx_u⟩, ⟨mu, hmu_nn, hx_w⟩⟩
    let g : ι → ℝ := fun a => mu w * l a + if a = u then 0 else mu a
    have hx_expand : x = ∑ a ∈ insert u R, g a • ρ a := by
      have hR_eq : ∑ a ∈ R, g a • ρ a =
          (∑ a ∈ R, (mu w * l a) • ρ a) + ∑ a ∈ R, mu a • ρ a := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a haR => ?_
        have hau : a ≠ u := fun h => hu (h ▸ haR)
        dsimp only [g]
        rw [ite_false_of_not hau, add_smul]
      have hu_eq : g u • ρ u = (mu w * l u) • ρ u := by
        dsimp only [g]
        rw [ite_true_of (rfl : u = u), add_zero]
      calc
        x = ∑ a ∈ insert w R, mu a • ρ a := hx_w
        _ = mu w • ρ w + ∑ a ∈ R, mu a • ρ a := Finset.sum_insert hw
        _ = mu w • (∑ a ∈ insert u R, l a • ρ a) + ∑ a ∈ R, mu a • ρ a := by rw [hρw]
        _ = (∑ a ∈ insert u R, (mu w * l a) • ρ a) + ∑ a ∈ R, mu a • ρ a := by
              congr 1
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [smul_smul]
        _ = ((mu w * l u) • ρ u + ∑ a ∈ R, (mu w * l a) • ρ a) + ∑ a ∈ R, mu a • ρ a := by
              rw [Finset.sum_insert hu]
        _ = g u • ρ u + ∑ a ∈ R, g a • ρ a := by
              rw [hu_eq, hR_eq, add_assoc]
        _ = ∑ a ∈ insert u R, g a • ρ a := by rw [Finset.sum_insert hu]
    have huniq : lam u = g u :=
      coeffs_unique_finset hli (hx_u.symm.trans hx_expand) u (Finset.mem_insert_self u R)
    dsimp only [g] at huniq
    rw [ite_true_of (rfl : u = u), add_zero] at huniq
    have hlam_u_nn : 0 ≤ lam u := hlam_nn u (Finset.mem_insert_self u R)
    have hmu_w_nn : 0 ≤ mu w := hmu_nn w (Finset.mem_insert_self w R)
    have hlam_u_np : lam u ≤ 0 := by
      rw [huniq]
      exact mul_nonpos_of_nonneg_of_nonpos hmu_w_nn (le_of_lt hneg)
    have hlam_u_zero : lam u = 0 := le_antisymm hlam_u_np hlam_u_nn
    refine ⟨lam, fun a haR => hlam_nn a (Finset.mem_insert_of_mem haR), ?_⟩
    rw [hx_u, Finset.sum_insert hu, hlam_u_zero, zero_smul, zero_add]
  · intro x hx
    exact ⟨coneOf_mono (Finset.subset_insert u R) hx, coneOf_mono (Finset.subset_insert w R) hx⟩

end Cone

end HXT79
