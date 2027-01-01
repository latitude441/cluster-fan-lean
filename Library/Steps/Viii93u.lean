/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanpoly
public import Library.Steps.Rowbase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VIII93U

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

set_option linter.unusedSectionVars false

/-- the edges of the diagram `D_n`: the nodes `0, …, n - 2` form a path, and the node `n - 1` is joined to the node `n - 3` -/
def dAdj (n i j : ℕ) : Prop := (i + 1 = j ∧ j + 1 < n) ∨ (j + 1 = i ∧ i + 1 < n) ∨ (i + 3 = n ∧ j + 1 = n) ∨ (j + 3 = n ∧ i + 1 = n)

instance (n i j : ℕ) : Decidable (dAdj n i j) := by unfold dAdj; infer_instance

/-- the Coxeter matrix of type `D_n` (`n ≥ 4`) -/
def Dn (n : ℕ) : _root_.CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j => if i = j then 1 else if dAdj n i j then 3 else 2
  isSymm := by
    ext i j
    show (if j = i then 1 else if dAdj n j i then 3 else 2) = if i = j then 1 else if dAdj n i j then 3 else 2
    have e : dAdj n j i ↔ dAdj n i j := by unfold dAdj; constructor <;> (intro h; omega)
    simp only [e, eq_comm]
  diagonal i := by show (if i = i then 1 else _) = 1; exact ite_eq_left rfl
  off_diagonal i j h := by show (if i = j then 1 else if dAdj n i j then 3 else 2) ≠ 1; rw [ite_eq_right h]; split_ifs <;> decide

/-- **The statement for the Coxeter matrix `M`.** For every finite Coxeter system with the matrix `M`, either colouring, the fundamental weights and every decoration:
(1) each convex function that is linear on each cone of the doubled cluster fan is linear; (2) there is no strictly convex function that is linear on each cone;
(3) the fan is not the fan of the faces of a convex polytope; (4) the fan is not the normal fan of a convex polytope. In (3) and (4) the set `P` is arbitrary. -/
def RigidFan {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
    (∀ f, LinearOnCones cs χ ω k f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ∧
    (¬ ∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ∧ (¬ ∃ P, IsFaceFanOf cs χ ω k P) ∧ ¬ ∃ P, IsNormalFanOf cs χ ω k P

/-- **The diagram of `M` is simply laced with one branch node `b`.** At least three arms end at `b`. The arm `i` has the nodes `p i 1, …, p i (r i) = b`, with `r i ≥ 2`.
Each node is on an arm, each node different from `b` is at one place of one arm, and the edges are the pairs of consecutive nodes of an arm, each with the label `3`. -/
def IsBranched {B : Type} (M : _root_.CoxeterMatrix B) : Prop :=
  ∃ (b : B) (κ : Type) (_ : Fintype κ) (r : κ → ℕ) (p : κ → ℕ → B), 3 ≤ Fintype.card κ ∧ (∀ i, 2 ≤ r i ∧ p i (r i) = b) ∧ (∀ x, ∃ i j, 1 ≤ j ∧ j ≤ r i ∧ x = p i j) ∧
    (∀ i j i' j', 1 ≤ j → j < r i → 1 ≤ j' → j' ≤ r i' → p i j = p i' j' → i = i' ∧ j = j') ∧
    ∀ x y, (x = y → M x y = 1) ∧ (x ≠ y → (∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) → M x y = 3) ∧
      (x ≠ y → (¬ ∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) → M x y = 2)

/-- the families `A_n` for every `n ≥ 5` and `B_n` for every `n ≥ 4`; every simply laced diagram with one branch node;
and so `D_n` for every `n ≥ 4`, `E_6`, `E_7` and `E_8`.

Source. Proposition 9.3 of an earlier version of "Cluster parking functions and the doubled cluster fan"; it is not printed in the present version. It is a step towards the negative part of Theorem 5.1 of "Convex polytopes and cluster stability spaces from doubled
cluster fans".

Hand proof. Let `f` be subadditive and linear on the cones.
(1) Reduction. Averaging over the symmetries and subtracting a linear form reduces the claim to this: a function `F` that is subadditive, linear on the cones and invariant under the symmetries is zero at all fundamental weights. If every `f` is linear, there is no
strictly convex one, and so the fan is neither a face fan nor a normal fan of a polytope.
(2) Arms. For the nodes `1, ..., r` of an arm with simple edges, a relation between ray vectors in the plane of two rotated copies, applied to `F`, gives an inequality between the heights `H_(j-1)`, `H_j`, `H_(j+1)` and the height of the end node `1`. By induction the height `H_j` is at
most an explicit trigonometric quotient times the height at the other end of the arm.
(3) The end. For `A_n` the two ends of the path are exchanged by the symmetry, so their heights are equal; for `n >= 5` the quotient of (2) over the whole path is smaller than 1, so the heights are zero. For `B_n` with `n >= 4` the inequality at half a turn at the last node of the arm takes the place of the symmetry. For `F_4` two inequalities at each end of the diagram, added over the two ends, force the sums of the heights to be zero for `h = 12`. For a diagram with one branch node `b` the heights on each arm are compared with the entries of the positive eigenvector of the diagram; the inequality at half a turn at `b`, where `b` has the largest entry, then gives a contradiction unless all heights are zero.
(4) `D_n`, `E_6`, `E_7` and `E_8` are simply laced with one branch node.

Fidelity. The list is `A_n` for `n >= 5`, `B_n` for `n >= 4`, `F_4`, and every finite irreducible simply laced diagram with one branch node and at least three arms. The cases that remain in Theorem 5.1 are in other statements. The first member repeats three cases of the others. The proof is not the one of the
present paper, which uses a matrix and its test vector. The wording of the earlier version was not compared. -/
def UNIT_VIII93U : Prop :=
  (RigidFan (_root_.CoxeterMatrix.A 5) ∧ RigidFan (_root_.CoxeterMatrix.B 4) ∧ RigidFan _root_.CoxeterMatrix.F₄) ∧
    (∀ n, 5 ≤ n → RigidFan (_root_.CoxeterMatrix.A n)) ∧ (∀ n, 4 ≤ n → RigidFan (_root_.CoxeterMatrix.B n)) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] (M : _root_.CoxeterMatrix B), IsBranched M → RigidFan M) ∧
    (∀ n, 4 ≤ n → RigidFan (Dn n)) ∧ RigidFan _root_.CoxeterMatrix.E₆ ∧ RigidFan _root_.CoxeterMatrix.E₇ ∧ RigidFan _root_.CoxeterMatrix.E₈

/-! ## The comparison of heights along an arm: real numbers only -/

section Num

/-- the solution of the homogeneous recursion that is zero at `0` -/
noncomputable def V (θ : ℝ) (j : ℕ) : ℝ := Real.cos θ * Real.sin ((j + 1 : ℝ) * θ) - (j + 1 : ℝ) * Real.sin θ * Real.cos ((j + 1 : ℝ) * θ)

/-- the bound of the height at the node `j` of an arm, times `bdK θ` -/
noncomputable def bd (θ : ℝ) (j : ℕ) : ℝ :=
  (1 + 2 * Real.cos θ) * Real.cos θ * Real.sin ((j + 1 : ℝ) * θ) - Real.sin θ * (2 * (1 + Real.cos θ) - (j + 1 : ℝ)) * Real.cos ((j + 1 : ℝ) * θ)

noncomputable def bdK (θ : ℝ) : ℝ := 2 * (1 + Real.cos θ) * Real.sin θ * Real.cos θ

theorem V_zero (θ : ℝ) : V θ 0 = 0 := by unfold V; push_cast; rw [zero_add, one_mul]; ring

theorem bd_zero (θ : ℝ) : bd θ 0 = 0 := by unfold bd; push_cast; rw [zero_add, one_mul]; ring

theorem bd_one (θ : ℝ) : bd θ 1 = bdK θ := by
  unfold bd bdK
  push_cast
  rw [show (1 + 1 : ℝ) * θ = 2 * θ by ring, Real.sin_two_mul, Real.cos_two_mul]; ring

theorem V_step (θ : ℝ) (k : ℕ) : V θ (k + 1) = Real.cos θ * V θ k + (k + 2 : ℝ) * Real.sin θ ^ 2 * Real.sin ((k + 1 : ℝ) * θ) := by
  unfold V
  push_cast
  rw [show (k + 1 + 1 : ℝ) * θ = (k + 1 : ℝ) * θ + θ by ring, Real.sin_add, Real.cos_add]; ring

theorem V_rec (θ : ℝ) (k : ℕ) : Real.sin ((k + 1 : ℝ) * θ) * V θ (k + 2) =
    2 * Real.sin ((k + 2 : ℝ) * θ) * V θ (k + 1) - Real.sin ((k + 3 : ℝ) * θ) * V θ k := by
  unfold V
  push_cast
  rw [show (k + 2 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring, show (k + 1 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ by ring, show (k + 3 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring,
    show (k + 1 : ℝ) * θ = (k + 2 : ℝ) * θ - θ by ring, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  have p := Real.sin_sq_add_cos_sq θ
  set a := Real.sin ((k + 2 : ℝ) * θ); set b := Real.cos ((k + 2 : ℝ) * θ)
  set s := Real.sin θ; set c := Real.cos θ
  linear_combination (2 * c * a ^ 2 - 2 * (k + 2) * s * a * b) * p

theorem bd_rec (θ : ℝ) (k : ℕ) : Real.sin ((k + 1 : ℝ) * θ) * bd θ (k + 2) =
    2 * Real.sin ((k + 2 : ℝ) * θ) * bd θ (k + 1) - Real.sin ((k + 3 : ℝ) * θ) * bd θ k - 2 * Real.sin θ * bdK θ := by
  unfold bd bdK
  push_cast
  rw [show (k + 2 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring, show (k + 1 + 1 : ℝ) * θ = (k + 2 : ℝ) * θ by ring, show (k + 3 : ℝ) * θ = (k + 2 : ℝ) * θ + θ by ring,
    show (k + 1 : ℝ) * θ = (k + 2 : ℝ) * θ - θ by ring, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
  have p := Real.sin_sq_add_cos_sq θ
  have q := Real.sin_sq_add_cos_sq ((k + 2 : ℝ) * θ)
  set a := Real.sin ((k + 2 : ℝ) * θ); set b := Real.cos ((k + 2 : ℝ) * θ)
  set s := Real.sin θ; set c := Real.cos θ
  linear_combination (2 * ((1 + 2 * c) * c) * a ^ 2 - 2 * s * (2 * (1 + c) - (k + 2)) * a * b) * p - 4 * s ^ 2 * c * (1 + c) * q

theorem V_pos {θ : ℝ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) (k : ℕ) (h : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → 0 < Real.sin ((j : ℝ) * θ)) : 0 < V θ (k + 1) := by
  induction k with
  | zero =>
    rw [V_step, V_zero]; push_cast; simp only [zero_add, one_mul, mul_zero]; positivity
  | succ k ih =>
    rw [V_step]
    have h1 := ih fun j h1 h2 => h j h1 (by omega)
    have h2 := h (k + 2) (by omega) (by omega)
    push_cast at h2 ⊢
    have h3 : 0 < Real.sin ((k + 1 + 1 : ℝ) * θ) := by rwa [show (k + 1 + 1 : ℝ) = k + 2 by ring]
    positivity

/-- **the comparison lemma**: heights `h` that satisfy the inequality of the arm at the nodes `1, …, r - 1` are at most `bd θ j / bdK θ` times the height of the end node -/
theorem cmp {θ : ℝ} {r : ℕ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) (hS : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → 0 < Real.sin ((j : ℝ) * θ)) (h : ℕ → ℝ) (h0 : h 0 = 0)
    (D : ∀ k : ℕ, k + 2 ≤ r → Real.sin ((k + 1 : ℝ) * θ) * h (k + 2) ≤
      2 * Real.sin ((k + 2 : ℝ) * θ) * h (k + 1) - Real.sin ((k + 3 : ℝ) * θ) * h k - 2 * Real.sin θ * h 1) (k : ℕ) (hk : k + 1 ≤ r) :
    bdK θ * h (k + 1) - bd θ (k + 1) * h 1 ≤ 0 ∧
      V θ k * (bdK θ * h (k + 1) - bd θ (k + 1) * h 1) ≤ V θ (k + 1) * (bdK θ * h k - bd θ k * h 1) := by
  have hK : 0 < bdK θ := by unfold bdK; positivity
  induction k with
  | zero => rw [zero_add, bd_one, V_zero, h0, bd_zero]; simp
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have d := mul_le_mul_of_nonneg_left (D k (by omega)) hK.le
    have r1 := V_rec θ k
    have r2 := bd_rec θ k
    have s1 := hS (k + 1) (by omega) (by omega)
    have s3 := hS (k + 3) (by omega) (by omega)
    have v1 := V_pos hc hs k fun j h1 h2 => hS j h1 (by omega)
    have v2 := V_pos hc hs (k + 1) fun j h1 h2 => hS j h1 (by omega)
    push_cast at s1 s3
    set g0 := bdK θ * h k - bd θ k * h 1 with g0d
    set g1 := bdK θ * h (k + 1) - bd θ (k + 1) * h 1 with g1d
    set g2 := bdK θ * h (k + 1 + 1) - bd θ (k + 1 + 1) * h 1 with g2d
    set S1 := Real.sin ((k + 1 : ℝ) * θ)
    set S2 := Real.sin ((k + 2 : ℝ) * θ)
    set S3 := Real.sin ((k + 3 : ℝ) * θ)
    have e : S1 * g2 ≤ 2 * S2 * g1 - S3 * g0 := by
      rw [g2d, g1d, g0d]
      have : S1 * (bd θ (k + 1 + 1) * h 1) = (2 * S2 * bd θ (k + 1) - S3 * bd θ k - 2 * Real.sin θ * bdK θ) * h 1 := by rw [← r2]; ring
      have d' : bdK θ * (S1 * h (k + 1 + 1)) ≤ bdK θ * (2 * S2 * h (k + 1) - S3 * h k - 2 * Real.sin θ * h 1) := d
      linarith [this, d']
    have f : V θ (k + 1) * g2 ≤ V θ (k + 1 + 1) * g1 := by
      have e1 := mul_le_mul_of_nonneg_left e v1.le
      have e2 := mul_le_mul_of_nonneg_left i2 s3.le
      have e3 : S1 * V θ (k + 1 + 1) * g1 = (2 * S2 * V θ (k + 1) - S3 * V θ k) * g1 := by rw [← r1]
      refine le_of_mul_le_mul_left ?_ s1
      linarith
    refine ⟨?_, f⟩
    have : V θ (k + 1) * g2 ≤ 0 := f.trans (mul_nonpos_of_nonneg_of_nonpos v2.le i1)
    by_contra hn
    exact absurd this (not_le.2 (mul_pos v1 (not_le.1 hn)))

end Num

section Fin

variable {θ : ℝ}

/-- the last step of type `A_n`: the bound at the other end is smaller than `1` exactly if `n > 1 + 4 cos θ` -/
theorem endA (n : ℕ) (hn : 5 ≤ n) (ht : (n + 3 : ℝ) * θ = Real.pi) (h : ℕ → ℝ) (hsym : h n = h 1) (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) (h2 : 0 < Real.cos (2 * θ))
    (hb : bdK θ * h n - bd θ n * h 1 ≤ 0) : h 1 ≤ 0 := by
  have e1 : bdK θ - bd θ n = Real.sin θ * Real.cos (2 * θ) * (n - 1 - 4 * Real.cos θ) := by
    unfold bdK bd
    rw [show (n + 1 : ℝ) * θ = Real.pi - 2 * θ by linarith, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_two_mul, Real.cos_two_mul]; ring
  have hc1 : Real.cos θ < 1 := by
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have e2 : 0 < bdK θ - bd θ n := by rw [e1]; exact mul_pos (mul_pos hs h2) (by linarith)
  rw [hsym] at hb
  by_contra hp
  have := mul_pos e2 (not_le.1 hp)
  linarith

set_option maxHeartbeats 1000000 in
/-- the last step of type `B_n` -/
theorem endB (n : ℕ) (hn : 4 ≤ n) (ht : (2 * n + 2 : ℝ) * θ = Real.pi) (h : ℕ → ℝ) (hc : 0.95 < Real.cos θ) (hs : 0 < Real.sin θ)
    (hb : ∀ k, k + 2 ≤ n → bdK θ * h (k + 1) - bd θ (k + 1) * h 1 ≤ 0 ∧
      V θ k * (bdK θ * h (k + 1) - bd θ (k + 1) * h 1) ≤ V θ (k + 1) * (bdK θ * h k - bd θ k * h 1))
    (hS : ∀ j : ℕ, 1 ≤ j → j ≤ n → 0 < Real.sin ((j : ℝ) * θ))
    (E1 : Real.cos θ * (h (n - 2) + h n) + Real.sin θ * h 2 ≤ 2 * h (n - 1)) (E2 : Real.cos θ * h (n - 1) + Real.sin θ * h 1 ≤ h n) : h 1 ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have p := Real.sin_sq_add_cos_sq θ
  have hc0 : 0 < Real.cos θ := by linarith
  have hc1 : Real.cos θ < 1 := by nlinarith
  have vp : ∀ k, k ≤ m + 2 → 0 < V θ (k + 1) := fun k hk => V_pos hc0 hs k fun j h1 h2 => hS j h1 (by omega)
  set g : ℕ → ℝ := fun j => bdK θ * h j - bd θ j * h 1 with hg
  have g2 : ∀ k, k ≤ m + 1 → V θ 2 * g (k + 2) ≤ V θ (k + 2) * g 2 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hb (k + 2) (by omega)).2
      have v2 := vp 1 (by omega)
      have vk := vp (k + 1) (by omega)
      have vk' := vp (k + 2) (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 v2.le
      have h4 := mul_le_mul_of_nonneg_left h1 vk'.le
      refine le_of_mul_le_mul_left ?_ vk
      show V θ (k + 1 + 1) * (V θ 2 * g (k + 2 + 1)) ≤ V θ (k + 1 + 1) * (V θ (k + 2 + 1) * g 2)
      have h3' : V θ 2 * (V θ (k + 2) * g (k + 2 + 1)) ≤ V θ 2 * (V θ (k + 2 + 1) * g (k + 2)) := h3
      have h4' : V θ (k + 2 + 1) * (V θ 2 * g (k + 2)) ≤ V θ (k + 2 + 1) * (V θ (k + 2) * g 2) := h4
      show V θ (k + 2) * (V θ 2 * g (k + 2 + 1)) ≤ V θ (k + 2) * (V θ (k + 2 + 1) * g 2)
      linarith
  set c := Real.cos θ with hcd
  set s := Real.sin θ with hsd
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega] at E1 E2
  push_cast at ht
  have t1 : (m + 4 : ℝ) * θ = Real.pi / 2 - θ := by linarith
  have t2 : (m + 3 : ℝ) * θ = Real.pi / 2 - 2 * θ := by linarith
  have a1 : Real.sin ((m + 4 : ℝ) * θ) = c := by rw [t1, Real.sin_pi_div_two_sub]
  have a2 : Real.cos ((m + 4 : ℝ) * θ) = s := by rw [t1, Real.cos_pi_div_two_sub]
  have a3 : Real.sin ((m + 3 : ℝ) * θ) = 2 * c ^ 2 - 1 := by rw [t2, Real.sin_pi_div_two_sub, Real.cos_two_mul]
  have a4 : Real.cos ((m + 3 : ℝ) * θ) = 2 * s * c := by rw [t2, Real.cos_pi_div_two_sub, Real.sin_two_mul]
  have b3 : bd θ (m + 3) = (1 + 2 * c) * c * c - s * (2 * (1 + c) - (m + 4)) * s := by
    unfold bd; push_cast; rw [show (m + 3 + 1 : ℝ) = m + 4 by ring, a1, a2]
  have b2 : bd θ (m + 2) = (1 + 2 * c) * c * (2 * c ^ 2 - 1) - s * (2 * (1 + c) - (m + 3)) * (2 * s * c) := by
    unfold bd; push_cast; rw [show (m + 2 + 1 : ℝ) = m + 3 by ring, a3, a4]
  have s3 : Real.sin (3 * θ) = 3 * s - 4 * s ^ 3 := Real.sin_three_mul θ
  have c3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul θ
  have bb : bd θ 2 = (1 + 2 * c) * c * (3 * s - 4 * s ^ 3) - s * (2 * (1 + c) - 3) * (4 * c ^ 3 - 3 * c) := by
    unfold bd; push_cast; rw [show (2 + 1 : ℝ) = 3 by norm_num, s3, c3]
  have v2 : V θ 2 = 8 * c * s ^ 3 := by
    unfold V; push_cast; rw [show (2 + 1 : ℝ) = 3 by norm_num, s3, c3, ← hcd, ← hsd]
    linear_combination (-(12 * c * s)) * p
  have v3 : V θ (m + 3) = c * V θ (m + 2) + (m + 4) * s ^ 2 * (2 * c ^ 2 - 1) := by
    rw [show m + 3 = m + 2 + 1 by omega, V_step]; push_cast; rw [show (m + 2 + 1 : ℝ) = m + 3 by ring, a3]; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the sum of the two inequalities, for the differences `g`
  have E : (s ^ 2 * (c ^ 2 - 4 * s ^ 2 * c + (3 * c ^ 2 - 2) * (m + 2 - 2 * c))) * h 1 ≤ (2 - c ^ 2) * g (m + 3) - c * g (m + 2) - s * g 2 := by
    have hK : 0 < bdK θ := by unfold bdK; positivity
    have e0 : c * h (m + 2) + s * h 2 + c * s * h 1 ≤ (2 - c ^ 2) * h (m + 3) := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left e0 hK.le
    have e2 : s ^ 2 * (c ^ 2 - 4 * s ^ 2 * c + (3 * c ^ 2 - 2) * (m + 2 - 2 * c)) = c * bd θ (m + 2) + s * bd θ 2 + c * s * bdK θ - (2 - c ^ 2) * bd θ (m + 3) := by
      rw [b2, bb, b3]; unfold bdK; rw [← hcd, ← hsd]
      linear_combination (-6 * c ^ 3 + 8 * c ^ 2 * s ^ 2 - 3 * c ^ 2) * p
    rw [e2]; simp only [hg]; linarith
  have g2n : g 2 ≤ 0 := (hb 1 (by omega)).1
  have gm : g (m + 2) ≤ 0 := (hb (m + 1) (by omega)).1
  have r1 := (hb (m + 2) (by omega)).2
  have r2 := g2 m (by omega)
  have vm := vp (m + 1) (by omega)
  have L : (2 - c ^ 2) * g (m + 3) - c * g (m + 2) - s * g 2 ≤ 0 := by
    have q1 : V θ (m + 2) * g (m + 3) ≤ V θ (m + 3) * g (m + 2) := r1
    have q2 : V θ 2 * g (m + 2) ≤ V θ (m + 2) * g 2 := r2
    have q3 : V θ (m + 2) * ((2 - c ^ 2) * g (m + 3) - c * g (m + 2) - s * g 2) ≤ ((2 - c ^ 2) * V θ (m + 3) - c * V θ (m + 2) - s * V θ 2) * g (m + 2) := by
      have := mul_le_mul_of_nonneg_left q1 (show (0 : ℝ) ≤ 2 - c ^ 2 by nlinarith)
      have := mul_le_mul_of_nonneg_left q2 hs.le
      linarith
    have q4 : 0 ≤ (2 - c ^ 2) * V θ (m + 3) - c * V θ (m + 2) - s * V θ 2 := by
      rw [v3, v2]
      have w1 : (2 - c ^ 2) * (c * V θ (m + 2) + (m + 4) * s ^ 2 * (2 * c ^ 2 - 1)) - c * V θ (m + 2) - s * (8 * c * s ^ 3) =
          c * s ^ 2 * V θ (m + 2) + s ^ 2 * ((2 - c ^ 2) * (m + 4) * (2 * c ^ 2 - 1) - 8 * c * s ^ 2) := by
        linear_combination (-(c * V θ (m + 2))) * p
      rw [w1]
      have w2 : 0 ≤ (2 - c ^ 2) * (m + 4) * (2 * c ^ 2 - 1) - 8 * c * s ^ 2 := by
        have y0 : 0.9025 < c ^ 2 := by nlinarith
        have y1 : s ^ 2 < 0.0975 := by linarith
        have y2 : (0.8 : ℝ) ≤ 2 * c ^ 2 - 1 := by linarith
        have y3 : (1 : ℝ) ≤ 2 - c ^ 2 := by nlinarith
        have y4 : (4 : ℝ) ≤ (2 - c ^ 2) * (m + 4) := le_trans (by linarith) (le_mul_of_one_le_left (by linarith) y3)
        have y5 : (4 * 0.8 : ℝ) ≤ (2 - c ^ 2) * (m + 4) * (2 * c ^ 2 - 1) := mul_le_mul y4 y2 (by norm_num) (by linarith)
        have y6 : c * s ^ 2 ≤ 1 * 0.0975 := mul_le_mul hc1.le y1.le (sq_nonneg s) (by norm_num)
        linarith
      positivity
    have q5 := q3.trans (mul_nonpos_of_nonneg_of_nonpos q4 gm)
    by_contra hn'
    exact absurd q5 (not_le.2 (mul_pos vm (not_le.1 hn')))
  have pos : 0 < s ^ 2 * (c ^ 2 - 4 * s ^ 2 * c + (3 * c ^ 2 - 2) * (m + 2 - 2 * c)) := by
    refine mul_pos (by positivity) ?_
    have y0 : 0.9025 < c ^ 2 := by nlinarith
    have y1 : s ^ 2 < 0.0975 := by linarith
    have y2 : 0 ≤ (3 * c ^ 2 - 2) * (m + 2 - 2 * c) := mul_nonneg (by linarith) (by linarith)
    have y6 : s ^ 2 * c ≤ 0.0975 * 1 := mul_le_mul y1.le hc1.le hc0.le (by norm_num)
    linarith
  by_contra hn'
  have := mul_pos pos (not_le.1 hn')
  linarith

/-- the last step of type `F_4`: `S` is the sum of the heights of the two inner nodes, `T` the sum of the heights of the two end nodes -/
theorem endF (ht : (14 : ℝ) * θ = Real.pi) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (E1 : S ≤ (4 * Real.cos θ - 2) * T)
    (E2 : Real.sqrt 2 * Real.cos θ * S + (Real.cos θ + Real.sin θ) * T ≤ 2 * S) : T = 0 ∧ S = 0 := by
  have hθ : θ = Real.pi / 14 := by linarith
  have p := Real.sin_sq_add_cos_sq θ
  have π1 := Real.pi_gt_d4
  have π2 := Real.pi_lt_d4
  have t1 : 0.22439 < θ := by rw [hθ]; linarith
  have t2 : θ < 0.2244 := by rw [hθ]; linarith
  have s1 : 0.2222 < Real.sin θ := by
    have := Real.sin_gt_sub_cube (x := θ) (by linarith)
    have h3 : θ ^ 3 ≤ 0.2244 ^ 3 := pow_le_pow_left₀ (by linarith) t2.le 3
    norm_num at h3 ⊢; linarith
  have c1 : 0.9748 < Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h3 : θ ^ 2 ≤ 0.2244 ^ 2 := pow_le_pow_left₀ (by linarith) t2.le 2
    norm_num at h3 ⊢; linarith
  have c2 : Real.cos θ < 0.97501 := by
    have h0 : 0 < Real.cos θ := by linarith
    nlinarith
  have r2 : 1.4142 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r0 : 1.37856 ≤ Real.sqrt 2 * Real.cos θ := by nlinarith
  have k1 : 1.37856 * S ≤ Real.sqrt 2 * Real.cos θ * S := mul_le_mul_of_nonneg_right r0 hS
  have k2 : 1.197 * T ≤ (Real.cos θ + Real.sin θ) * T := mul_le_mul_of_nonneg_right (by linarith) hT
  have k3 : (4 * Real.cos θ - 2) * T ≤ 1.90004 * T := mul_le_mul_of_nonneg_right (by linarith) hT
  have T0 : T = 0 := by linarith
  subst T0
  exact ⟨rfl, by linarith⟩

end Fin

/-! ## The two relations between vectors -/

section Rel
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- the angle of the fan -/
noncomputable def ang : ℝ := Real.pi / ((χ.order : ℝ) + 2)

theorem ang_mul : ((χ.order : ℝ) + 2) * ang χ = Real.pi := by unfold ang; field_simp

theorem ang_pos : 0 < ang χ := by unfold ang; positivity

/-- the map `v ↦ ζ^n v` on real vectors -/
noncomputable def zL (n : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) where
  toFun v := zpw χ n (v, 0)
  map_add' v v' := by rw [← zpw_lin]; simp
  map_smul' r v := by rw [RingHom.id_apply, ← zpw_smul]; simp

theorem zL_apply (n : ℤ) (v : B →₀ ℝ) : zL χ n v = (Real.cos (n * ang χ) • v, Real.sin (n * ang χ) • v) := by
  show zpw χ n (v, 0) = _
  unfold zpw ang; simp

/-- **the relation of the arm** -/
theorem rel_arm (e x : ℤ) (P A A' : B →₀ ℝ) {k : ℝ} (hk : k * Real.sin (x * ang χ) = Real.sin (ang χ)) :
    zL χ (e + 1) P + zL χ (e - 1) (A + A' - P) =
      (Real.cos (ang χ) + k * Real.cos (x * ang χ)) • zL χ e A + (Real.cos (ang χ) - k * Real.cos (x * ang χ)) • zL χ e A' +
        k • zL χ (e + x) (P - A) + k • zL χ (e + (χ.order + 2) - x) (P - A') := by
  simp only [zL_apply]
  push_cast
  rw [show ((e : ℝ) + 1) * ang χ = e * ang χ + ang χ by ring, show ((e : ℝ) - 1) * ang χ = e * ang χ - ang χ by ring,
    show ((e : ℝ) + x) * ang χ = e * ang χ + x * ang χ by ring,
    show ((e : ℝ) + ((χ.order : ℝ) + 2) - x) * ang χ = (e * ang χ - x * ang χ) + Real.pi by rw [← ang_mul χ]; ring, Real.cos_add_pi, Real.sin_add_pi]
  simp only [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
  · linear_combination (Real.sin (e * ang χ) * (2 * P i - A i - A' i)) * hk
  · linear_combination (-(Real.cos (e * ang χ) * (2 * P i - A i - A' i))) * hk

/-- **the relation at half a turn** -/
theorem rel_mid (e t : ℤ) (ht : 2 * (t + 1 - e) = χ.order + 2) (P Q : B →₀ ℝ) :
    zL χ t P + zL χ (t + 2) Q = Real.cos (ang χ) • zL χ (t + 1) (P + Q) + Real.sin (ang χ) • zL χ e (P - Q) := by
  have ht' : (e : ℝ) * ang χ = (t + 1) * ang χ - Real.pi / 2 := by
    have h1 : (2 : ℝ) * (t + 1 - e) = χ.order + 2 := by exact_mod_cast ht
    have := ang_mul χ
    rw [← h1] at this; linarith
  simp only [zL_apply]
  push_cast
  rw [ht', show ((t : ℝ) + 2) * ang χ = (t + 1) * ang χ + ang χ by ring, show (t : ℝ) * ang χ = (t + 1) * ang χ - ang χ by ring, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  simp only [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul] <;> ring

end Rel

/-! ## The vectors of the labels, by levels -/

section Lev
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the class product of the nodes at the levels of the parity of `l` -/
noncomputable def cl (l : ℕ) : W := χ.prod (decide (l % 2 = 1))

/-- the alternating products: `x 0 = c_false`, `x 1 = 1`, `x (l + 2) = c_true c_false x l` -/
noncomputable def xw : ℕ → W
  | 0 => χ.prod false
  | l + 1 => xw l * cl cs χ l

theorem cl_cl (l : ℕ) (v : B →₀ ℝ) : ϱ (cl cs χ l) (ϱ (cl cs χ l) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]; unfold cl
  rw [F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

theorem xw_succ (l : ℕ) (v : B →₀ ℝ) : ϱ (xw cs χ (l + 1)) v = ϱ (xw cs χ l) (ϱ (cl cs χ l) v) := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]; rfl

theorem xw_one : xw cs χ 1 = 1 := by
  show χ.prod false * χ.prod (decide (0 % 2 = 1)) = 1
  exact F44.Bridge.prod_mul_self cs χ false

theorem xw_two (l : ℕ) : xw cs χ (l + 2) = (χ.prod true * χ.prod false) * xw cs χ l := by
  induction l with
  | zero =>
    show χ.prod false * χ.prod (decide (0 % 2 = 1)) * χ.prod (decide (1 % 2 = 1)) = χ.prod true * χ.prod false * χ.prod false
    rw [show decide (0 % 2 = 1) = false from rfl, show decide (1 % 2 = 1) = true from rfl, F44.Bridge.prod_mul_self, mul_assoc, F44.Bridge.prod_mul_self, one_mul, mul_one]
  | succ l ih =>
    show xw cs χ (l + 2) * cl cs χ (l + 2) = _ * (xw cs χ l * cl cs χ l)
    rw [ih, mul_assoc]; unfold cl; rw [Nat.add_mod_right]

theorem xw_pow (m e : ℕ) : xw cs χ (2 * m + e) = (χ.prod true * χ.prod false) ^ m * xw cs χ e := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2 * (m + 1) + e = 2 * m + e + 2 by ring, xw_two, ih, pow_succ']; simp only [mul_assoc]

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

theorem col_iff (i : B) (l : ℕ) : χ.colour i = decide (l % 2 = 1) ↔ bit χ i = l % 2 := by
  unfold bit
  have : l % 2 < 2 := Nat.mod_lt _ (by norm_num)
  cases χ.colour i <;> simp <;> omega

include hω in
theorem cl_ne {i : B} {l : ℕ} (h : bit χ i ≠ l % 2) : ϱ (cl cs χ l) (ω i) = ω i :=
  F44.Orth.prod_weight_ne cs χ hω fun h1 => h ((col_iff cs χ i l).1 h1)

include hω in
theorem cl_eq {i : B} {l : ℕ} (h : bit χ i = l % 2) : ϱ (cl cs χ l) (ω i) = ω i - (2 : ℝ) • simpleRoot i :=
  F44.Orth.prod_weight_eq cs χ hω ((col_iff cs χ i l).2 h)

theorem wt_xw {i : B} {l : ℕ} (h : bit χ i = l % 2) : wt cs χ ω (l / 2) i = ϱ (xw cs χ l) (ω i) := by
  conv_rhs => rw [← Nat.div_add_mod l 2, ← h, xw_pow, F16.Glue.geometricRepresentation_mul_apply]
  unfold wt bit
  congr 1
  cases χ.colour i
  · simp only [Bool.false_eq_true, ite_false]; rfl
  · simp only [ite_true]; rw [xw_one, F16.Glue.geometricRepresentation_one_apply]

include hω in
theorem two_root {i : B} {l : ℕ} (h : bit χ i = l % 2) : (2 : ℝ) • ϱ (xw cs χ l) (simpleRoot i) = ϱ (xw cs χ l) (ω i) - ϱ (xw cs χ (l + 2)) (ω i) := by
  rw [show l + 2 = (l + 1) + 1 from rfl, xw_succ, xw_succ, cl_ne cs χ hω (i := i) (l := l + 1) (by omega), cl_eq cs χ hω h, map_sub, map_smul]; abel

include hω in
theorem lab_xw {i : B} {l : ℕ} (h : bit χ i = l % 2) : lab cs χ (l / 2) i = ϱ (xw cs χ l) (simpleRoot i) := by
  conv_rhs => rw [← Nat.div_add_mod l 2, ← h, xw_pow, F16.Glue.geometricRepresentation_mul_apply]
  unfold lab
  congr 1
  have key := two_root cs χ hω (i := i) (l := bit χ i) (by unfold bit; split_ifs <;> rfl)
  unfold bit at key ⊢
  cases hc : χ.colour i
  · simp only [hc, Bool.false_eq_true, ite_false] at key ⊢
    have h1 := cl_eq cs χ hω (i := i) (l := 0) (by unfold bit; simp [hc])
    have h2 : ϱ (xw cs χ 0) (ω i) = ω i - (2 : ℝ) • simpleRoot i := h1
    have h3 : ϱ (xw cs χ (0 + 2)) (ω i) = ω i := by
      rw [show (0 + 2) = 1 + 1 from rfl, xw_succ, xw_one, F16.Glue.geometricRepresentation_one_apply]
      exact cl_ne cs χ hω (by unfold bit; simp [hc])
    rw [h2, h3] at key
    have h4 : (2 : ℝ) • ϱ (xw cs χ 0) (simpleRoot i) = (2 : ℝ) • (-simpleRoot i) := by rw [key, smul_neg]; abel
    exact (smul_right_injective _ (two_ne_zero (α := ℝ)) h4).symm
  · simp only [ite_true]; rw [xw_one, F16.Glue.geometricRepresentation_one_apply]

variable (hM : IsIrreducible M)

include hM hω in
/-- compatibility of two labels is an orthogonality -/
theorem compat_of {i j : B} {p q : ℕ} (hp : bit χ i = p % 2) (hq : bit χ j = q % 2) (hpq : p ≤ q) (hqh : q ≤ χ.order + 1)
    (h : F16.CoxeterMatrix.geometricForm M (ϱ (xw cs χ q) (ω j)) (ϱ (xw cs χ p) (ω i) - ϱ (xw cs χ (p + 2)) (ω i)) = 0) :
    Compat χ (lab cs χ (p / 2) i) (lab cs χ (q / 2) j) := by
  have ep : 2 * (p / 2) + bit χ i = p := by omega
  have eq : 2 * (q / 2) + bit χ j = q := by omega
  have l1 := lab_lev cs χ hM (p / 2) i (by omega)
  have l2 := lab_lev cs χ hM (q / 2) j (by omega)
  rw [ep] at l1; rw [eq] at l2
  refine (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hM χ) (F49.compat_c1 cs χ) hpq hqh l1 l2).2 ?_
  rw [lab_xv cs χ hM hω (q / 2) j (by omega), wt_xw cs χ hq, lab_xw cs χ hω hp]
  rw [← two_root cs χ hω hp, map_smul, smul_eq_mul] at h
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  linarith

theorem pair_gam {a b : B →₀ ℝ} (hM : IsIrreducible M) (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Compat χ a b ∨ Compat χ b a) : ({a, b} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  refine mem_gam cs χ (by simp [ha, hb]) fun x hx y hy hxy => ?_
  have hs : a ≠ b → Compat χ a b ∧ Compat χ b a := fun hab => by
    have := F44.Bridge.compat_symm cs hM χ ha hb hab
    tauto
  rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact (hs hxy).1
  · exact (hs hxy.symm).2
  · exact absurd rfl hxy

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hω hk in
theorem mem_c (D : Finset (B →₀ ℝ)) {i : B} {e : ℕ} (he : e ≤ 1) (h : bit χ i = e) : zL χ (e : ℕ) (ϱ (xw cs χ e) (ω i)) ∈ coneOf (xiRay χ k) (joint cs χ D) := by
  have h1 := mem_c0 cs χ hM hω hk D i
  rw [h] at h1
  rwa [show (0 : ℕ) = e / 2 by omega, wt_xw cs χ (show bit χ i = e % 2 by omega)] at h1

include hM hω hk in
theorem mem_d {D : Finset (B →₀ ℝ)} {i : B} {l : ℕ} (hl : l ≤ χ.order + 1) (h : bit χ i = l % 2) (hD : lab cs χ (l / 2) i ∈ D) :
    zL χ (l + 1 : ℕ) (ϱ (xw cs χ l) (ω i)) ∈ coneOf (xiRay χ k) (joint cs χ D) := by
  have h1 := mem_cD cs χ hM hω hk (D := D) (l / 2) i (by omega) hD
  rwa [show 2 * (l / 2) + bit χ i = l by omega, wt_xw cs χ h] at h1

end Lev

/-! ## Chains: the orbit of a fundamental weight under the alternating class products -/

section Ch
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- `ε 1 = ω a`, and for `1 ≤ j < N` the class product of the colour of `a` (`j` odd) or of the other colour (`j` even) maps `ε j` to `ε (j + 1)` -/
structure Chain (ω : B → B →₀ ℝ) (a : B) (ε : ℕ → B →₀ ℝ) (N : ℕ) : Prop where
  one : ε 1 = ω a
  step : ∀ j, 1 ≤ j → j < N → ∀ l, l % 2 = (bit χ a + j + 1) % 2 → ϱ (cl cs χ l) (ε j) = ε (j + 1)

variable {cs χ} {ω : B → B →₀ ℝ} {a : B} {ε : ℕ → B →₀ ℝ} {N : ℕ}

theorem Chain.back (C : Chain cs χ ω a ε N) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < N) (l : ℕ) (h : l % 2 = (bit χ a + j + 1) % 2) : ϱ (cl cs χ l) (ε (j + 1)) = ε j := by
  rw [← C.step j h1 h2 l h, cl_cl]

theorem Chain.up (hω : IsFundamentalWeights M ω) (C : Chain cs χ ω a ε N) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ N) : ∀ q, (q + j) % 2 = bit χ a % 2 → ϱ (xw cs χ (q + j)) (ω a) = ϱ (xw cs χ q) (ε j) := by
  induction j, h1 using Nat.le_induction with
  | base => intro q hq; rw [xw_succ, cl_ne cs χ hω (by omega), C.one]
  | succ j h1 ih =>
    intro q hq
    rw [show q + (j + 1) = (q + 1) + j by ring, ih (by omega) (q + 1) (by omega), xw_succ, C.step j h1 (by omega) q (by omega)]

theorem Chain.down (C : Chain cs χ ω a ε N) (u : ℕ) (j : ℕ) (h2 : u + 1 + j ≤ N) (q : ℕ) (hq : q % 2 = (bit χ a + u) % 2) :
    ϱ (xw cs χ (q + j)) (ε (u + 1 + j)) = ϱ (xw cs χ q) (ε (u + 1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show q + (j + 1) = (q + j) + 1 by ring, xw_succ, show u + 1 + (j + 1) = (u + 1 + j) + 1 by ring, C.back (u + 1 + j) (by omega) (by omega) (q + j) (by omega), ih (by omega)]

/-- the chain backwards is the chain of the opposite node -/
theorem Chain.rev {a' : B} (C : Chain cs χ ω a ε N) (h : ω a' = -ε N) (hp : (bit χ a + bit χ a' + N) % 2 = 0) : Chain cs χ ω a' (fun j => -ε (N + 1 - j)) N := by
  refine ⟨by simp [h], fun j h1 h2 l hl => ?_⟩
  show ϱ (cl cs χ l) (-ε (N + 1 - j)) = -ε (N + 1 - (j + 1))
  rw [map_neg, show N + 1 - j = (N - j) + 1 by omega, C.back (N - j) (by omega) (by omega) l (by omega), show N + 1 - (j + 1) = N - j by omega]

end Ch

section Ineq
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
  {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

/-- the height of the node `i` -/
def ht (F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) (ω : B → B →₀ ℝ) (i : B) : ℝ := F (ω i, 0)

include hF in
theorem F_ht (n : ℤ) (g : W) (i : B) : F (zL χ n (ϱ g (ω i))) = ht F ω i := F_wt cs χ hF n g i

include hω in
theorem refl_wt (g : W) (v : B) : ϱ g (ω v - (2 : ℝ) • simpleRoot v) = ϱ (g * cs.simple v) (ω v) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, hω v v, ite_eq_left rfl, mul_one]

include hM hω hk hF in
/-- **the inequality of the arm** at the node `v`, with the neighbour vectors `t₀ ω_u` (before `v`) and `t ω_u'` (after `v`) -/
theorem arm_ineq {a a' : B} {ε : ℕ → B →₀ ℝ} (C : Chain cs χ ω a ε χ.order) (hlast : ω a' = -ε χ.order) (hpar : (bit χ a + bit χ a' + χ.order) % 2 = 0)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ χ.order) (v u u' : B) (t₀ t : ℝ) (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t)
    (hv : bit χ v = (bit χ a + i + 1) % 2) (hu : bit χ u = 1 - bit χ v) (hu' : bit χ u' = 1 - bit χ v)
    (e1 : ε i = ω v - t₀ • ω u) (e2 : ε (i + 1) = t • ω u' - ω v) (e3 : (2 : ℝ) • simpleRoot v = ε i - ε (i + 1))
    (o1 : 2 * i ≤ χ.order → i + 2 ≤ χ.order ∧ F16.CoxeterMatrix.geometricForm M (ε (i + 1)) (ε i - ε (i + 2)) = 0)
    (o2 : χ.order < 2 * i → 2 ≤ i ∧ F16.CoxeterMatrix.geometricForm M (ε i) (ε (i - 1) - ε (i + 1)) = 0) :
    Real.sin ((i + 2 : ℝ) * ang χ) * (t₀ * VIII93U.ht F ω u) + Real.sin ((i : ℝ) * ang χ) * (t * VIII93U.ht F ω u') + Real.sin (ang χ) * (VIII93U.ht F ω a + VIII93U.ht F ω a') ≤
      2 * Real.sin ((i + 1 : ℝ) * ang χ) * VIII93U.ht F ω v := by
  have hb : bit χ v ≤ 1 := by unfold bit; split_ifs <;> omega
  obtain ⟨e, he⟩ : ∃ e, e = 1 - bit χ v := ⟨_, rfl⟩
  have hθ := ang_pos χ
  have hL := ang_mul χ
  have C' := C.rev hlast hpar
  have l1 := C.up hω i h1 (by omega) e (by omega)
  have l2 := C'.up hω (χ.order - i) (by omega) (by omega) e (by omega)
  rw [show χ.order + 1 - (χ.order - i) = i + 1 by omega, map_neg] at l2
  have b1 : bit χ a = (e + i) % 2 := by have : bit χ a ≤ 1 := by unfold bit; split_ifs <;> omega
                                        omega
  have b2 : bit χ a' = (e + (χ.order - i)) % 2 := by have : bit χ a' ≤ 1 := by unfold bit; split_ifs <;> omega
                                                     omega
  -- the two labels are compatible
  have hc : Compat χ (lab cs χ ((e + i) / 2) a) (lab cs χ ((e + (χ.order - i)) / 2) a') ∨ Compat χ (lab cs χ ((e + (χ.order - i)) / 2) a') (lab cs χ ((e + i) / 2) a) := by
    rcases le_or_gt (2 * i) χ.order with h | h
    · left
      obtain ⟨h3, h4⟩ := o1 h
      have l3 := C.up hω (i + 2) (by omega) h3 e (by omega)
      refine compat_of cs χ hω hM b1 b2 (by omega) (by omega) ?_
      rw [show e + i + 2 = e + (i + 2) by ring, l1, l2, l3, ← map_sub, map_neg, LinearMap.neg_apply, F16.Glue.geometricForm_geometricRepresentation, h4, neg_zero]
    · right
      obtain ⟨h3, h4⟩ := o2 h
      have l3 := C'.up hω (χ.order - i + 2) (by omega) (by omega) e (by omega)
      rw [show χ.order + 1 - (χ.order - i + 2) = i - 1 by omega, map_neg] at l3
      refine compat_of cs χ hω hM b2 b1 (by omega) (by omega) ?_
      rw [show e + (χ.order - i) + 2 = e + (χ.order - i + 2) by ring, l1, l2, l3, neg_sub_neg, ← map_sub, F16.Glue.geometricForm_geometricRepresentation, h4]
  have hD := pair_gam cs χ hM (lab_ap cs χ hM ((e + i) / 2) a (by omega)) (lab_ap cs χ hM ((e + (χ.order - i)) / 2) a' (by omega)) hc
  -- the sines
  have hiL : ((i : ℝ) + 1) ≤ χ.order := by exact_mod_cast h2
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have hsin : ∀ x : ℝ, 0 ≤ x → x ≤ χ.order + 2 → 0 ≤ Real.sin (x * ang χ) := fun x hx hx' =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [← hL]; exact mul_le_mul_of_nonneg_right hx' hθ.le)
  have s1 : 0 < Real.sin ((i + 1 : ℝ) * ang χ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hL]; exact mul_lt_mul_of_pos_right (by linarith) hθ)
  have s0 : 0 ≤ Real.sin (ang χ) := by have := hsin 1 (by norm_num) (by linarith); rwa [one_mul] at this
  have s2 := hsin i (by linarith) (by linarith)
  have s3 := hsin (i + 2) (by linarith) (by linarith)
  set S := Real.sin ((i + 1 : ℝ) * ang χ) with hS
  have m1 : Real.cos (ang χ) + Real.sin (ang χ) / S * Real.cos ((i + 1 : ℝ) * ang χ) = Real.sin ((i + 2 : ℝ) * ang χ) / S := by
    rw [show (i + 2 : ℝ) * ang χ = (i + 1) * ang χ + ang χ by ring, Real.sin_add, ← hS]; field_simp
  have m2 : Real.cos (ang χ) - Real.sin (ang χ) / S * Real.cos ((i + 1 : ℝ) * ang χ) = Real.sin ((i : ℝ) * ang χ) / S := by
    rw [show (i : ℝ) * ang χ = (i + 1) * ang χ - ang χ by ring, Real.sin_sub, ← hS]; field_simp
  -- the relation
  have R := rel_arm χ (e : ℤ) ((i + 1 : ℕ) : ℤ) (ϱ (xw cs χ e) (ω v)) (ϱ (xw cs χ e) (t₀ • ω u)) (ϱ (xw cs χ e) (t • ω u')) (k := Real.sin (ang χ) / S)
    (by push_cast; rw [← hS]; field_simp)
  push_cast at R
  rw [m1, m2] at R
  have f1 : ϱ (xw cs χ e) (ω v) - ϱ (xw cs χ e) (t₀ • ω u) = ϱ (xw cs χ (e + i)) (ω a) := by rw [l1, e1, map_sub]
  have f2 : ϱ (xw cs χ e) (ω v) - ϱ (xw cs χ e) (t • ω u') = ϱ (xw cs χ (e + (χ.order - i))) (ω a') := by rw [l2, e2, ← map_sub, ← map_neg, neg_sub]
  have f3 : ϱ (xw cs χ e) (t₀ • ω u) + ϱ (xw cs χ e) (t • ω u') - ϱ (xw cs χ e) (ω v) = ϱ (xw cs χ e * cs.simple v) (ω v) := by
    rw [← refl_wt cs hω, e3, e1, e2, ← map_add, ← map_sub]; congr 1; abel
  rw [f1, f2, f3, map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul] at R
  have hp : ∀ j : Fin 4, 0 ≤ (![Real.sin ((i + 2 : ℝ) * ang χ) / S * t₀, Real.sin ((i : ℝ) * ang χ) / S * t, Real.sin (ang χ) / S, Real.sin (ang χ) / S] : Fin 4 → ℝ) j := by
    intro j
    fin_cases j
    · exact mul_nonneg (div_nonneg s3 s1.le) ht₀
    · exact mul_nonneg (div_nonneg s2 s1.le) ht
    · exact div_nonneg s0 s1.le
    · exact div_nonneg s0 s1.le
  have I := ineq cs χ hM hω hk hF hD Finset.univ _
    (![zL χ e (ϱ (xw cs χ e) (ω u)), zL χ e (ϱ (xw cs χ e) (ω u')), zL χ (e + (i + 1)) (ϱ (xw cs χ (e + i)) (ω a)), zL χ (e + (χ.order + 2) - (i + 1)) (ϱ (xw cs χ (e + (χ.order - i))) (ω a'))])
    (fun j _ => hp j) (by
      intro j _
      fin_cases j
      · exact mem_c cs χ hω hM hk _ (by omega) (by omega)
      · exact mem_c cs χ hω hM hk _ (by omega) (by omega)
      · have := mem_d cs χ hω hM hk (D := {lab cs χ ((e + i) / 2) a, lab cs χ ((e + (χ.order - i)) / 2) a'}) (l := e + i) (by omega) b1 (by simp)
        rw [show ((e + i + 1 : ℕ) : ℤ) = e + (i + 1) by push_cast; ring] at this
        exact this
      · have := mem_d cs χ hω hM hk (D := {lab cs χ ((e + i) / 2) a, lab cs χ ((e + (χ.order - i)) / 2) a'}) (l := e + (χ.order - i)) (by omega) b2 (by simp)
        rw [show ((e + (χ.order - i) + 1 : ℕ) : ℤ) = e + (χ.order + 2) - (i + 1) by push_cast [Nat.cast_sub (show i ≤ χ.order by omega)]; ring] at this
        exact this)
    (by rw [R, Fin.sum_univ_four]; rfl)
  rw [Fin.sum_univ_four] at I
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, F_ht cs χ hF] at I
  have J := mul_le_mul_of_nonneg_left I s1.le
  have e5 : S * (Real.sin ((i + 2 : ℝ) * ang χ) / S * t₀ * VIII93U.ht F ω u + Real.sin ((i : ℝ) * ang χ) / S * t * VIII93U.ht F ω u' + Real.sin (ang χ) / S * VIII93U.ht F ω a +
      Real.sin (ang χ) / S * VIII93U.ht F ω a') = Real.sin ((i + 2 : ℝ) * ang χ) * (t₀ * VIII93U.ht F ω u) + Real.sin ((i : ℝ) * ang χ) * (t * VIII93U.ht F ω u') +
        Real.sin (ang χ) * (VIII93U.ht F ω a + VIII93U.ht F ω a') := by field_simp; ring
  rw [e5] at J; linarith

include hF in
theorem ht_last {a a' : B} {ε : ℕ → B →₀ ℝ} (C : Chain cs χ ω a ε χ.order) (h1 : 1 ≤ χ.order) (hlast : ω a' = -ε χ.order) (hω : IsFundamentalWeights M ω) : ht F ω a' = ht F ω a := by
  have h2 := C.up hω χ.order h1 le_rfl (bit χ a + χ.order) (by omega)
  have h3 : ϱ (xw cs χ (bit χ a + χ.order)) (ω a') = ϱ (xw cs χ (bit χ a + χ.order + χ.order)) (-(ω a)) := by rw [hlast, map_neg, map_neg, h2]
  have h4 := F_ht cs χ hF 0 (xw cs χ (bit χ a + χ.order)) a'
  rw [h3, map_neg] at h4
  have h5 := F_ht cs χ hF 0 (xw cs χ (bit χ a + χ.order + χ.order)) a
  rw [← h5, ← h4]
  exact F_neg cs χ hF 0 _

include hM hω hk hF in
/-- **the inequality at half a turn**: the sum of `P` and `Q` is a combination of the vectors of labels of one level `l`, and their difference is a combination
of vectors of the initial cluster -/
theorem mid_ineq {κ κ' : Type} [Fintype κ] [Fintype κ'] (e l : ℕ) (he : e ≤ 1) (hl : 2 * (l + 1) = χ.order + 2 + 2 * e) (hh : 1 ≤ χ.order) (P Q : B →₀ ℝ)
    (b : κ → B) (c : κ → ℝ) (d : κ' → B) (m : κ' → ℝ) (hb : ∀ i, bit χ (b i) = l % 2) (hd : ∀ i, bit χ (d i) = e) (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 0 ≤ m i)
    (h1 : P + Q = ∑ i, c i • ϱ (xw cs χ l) (ω (b i))) (h2 : P - Q = ∑ i, m i • ϱ (xw cs χ e) (ω (d i))) :
    Real.cos (ang χ) * ∑ i, c i * ht F ω (b i) + Real.sin (ang χ) * ∑ i, m i * ht F ω (d i) ≤ F (zL χ l P) + F (zL χ (l + 2) Q) := by
  classical
  have hθ := ang_pos χ
  have hL := ang_mul χ
  have hh' : (1 : ℝ) ≤ χ.order := by exact_mod_cast hh
  have hsmall : ang χ ≤ Real.pi / 2 := by nlinarith
  have s0 : 0 ≤ Real.sin (ang χ) := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
  have c0 : 0 ≤ Real.cos (ang χ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hsmall⟩
  have hD : (Finset.univ.image fun i => lab cs χ (l / 2) (b i)) ∈ gammaC χ := by
    refine mem_gam cs χ (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact lab_ap cs χ hM _ _ (by have := hb i; omega)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      refine compat_of cs χ hω hM (hb i) (hb j) le_rfl (by omega) ?_
      have hne : b i ≠ b j := fun h => hxy (by rw [h])
      rw [← two_root cs χ hω (hb i), map_smul, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_comm, hω (b j) (b i), ite_eq_right hne, smul_zero]
  have R := rel_mid χ (e : ℤ) (l : ℤ) (by push_cast; omega) P Q
  rw [h1, h2, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum] at R
  have I := ineq cs χ hM hω hk hF hD (Finset.univ : Finset (κ ⊕ κ')) (Sum.elim (fun i => Real.cos (ang χ) * c i) fun i => Real.sin (ang χ) * m i)
    (Sum.elim (fun i => zL χ (l + 1) (ϱ (xw cs χ l) (ω (b i)))) fun i => zL χ e (ϱ (xw cs χ e) (ω (d i))))
    (by
      rintro (i | i) -
      · exact mul_nonneg c0 (hc i)
      · exact mul_nonneg s0 (hm i))
    (by
      rintro (i | i) -
      · have := mem_d cs χ hω hM hk (D := Finset.univ.image fun i => lab cs χ (l / 2) (b i)) (l := l) (by omega) (hb i) (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
        exact this
      · exact mem_c cs χ hω hM hk _ he (hd i))
    (by
      rw [R, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul])
  rw [Fintype.sum_sum_type] at I
  simp only [Sum.elim_inl, Sum.elim_inr, F_ht cs χ hF] at I
  simp only [Finset.mul_sum]
  simp only [mul_assoc] at I
  linarith

end Ineq

/-! ## An arm of the diagram -/

section Arm
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- an arm of the diagram: `p 1` is an end node, the nodes `p 1, …, p r` form a path of simple edges, no other edge ends at `p 1, …, p (r - 1)`, and `w (r + 1)` is the sum of the weights
of the other neighbours of `p r`, with the coefficients of the diagram -/
structure Arm (ω : B → B →₀ ℝ) (p : ℕ → B) (w : ℕ → B →₀ ℝ) (r : ℕ) : Prop where
  w0 : w 0 = 0
  wp : ∀ j, 1 ≤ j → j ≤ r → w j = ω (p j)
  rt : ∀ j, 1 ≤ j → j ≤ r → (2 : ℝ) • simpleRoot (p j) = (2 : ℝ) • w j - w (j - 1) - w (j + 1)
  bt : ∀ j, 1 ≤ j → j ≤ r → bit χ (p j) = (bit χ (p 1) + j + 1) % 2
  ne : ∀ j, 1 ≤ j → j + 1 ≤ r → p j ≠ p (j + 1)

variable {cs χ} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : ℕ → B} {w : ℕ → B →₀ ℝ} {r : ℕ}

include hω in
theorem Arm.step (A : Arm cs χ ω p w r) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ r) (l : ℕ) (hl : l % 2 = (bit χ (p 1) + j + 1) % 2) :
    ϱ (cl cs χ l) (w j - w (j - 1)) = w (j + 1) - w j := by
  have e1 : ϱ (cl cs χ l) (w (j - 1)) = w (j - 1) := by
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [show j - 1 = 0 by omega, A.w0, map_zero]
    · rw [A.wp (j - 1) (by omega) (by omega)]
      exact cl_ne cs χ hω (by rw [A.bt (j - 1) (by omega) (by omega)]; omega)
  have e2 : ϱ (cl cs χ l) (w j) = w j - ((2 : ℝ) • w j - w (j - 1) - w (j + 1)) := by
    rw [← A.rt j h1 h2, A.wp j h1 h2]
    exact cl_eq cs χ hω (by rw [A.bt j h1 h2, hl])
  rw [map_sub, e1, e2, two_smul]; abel

include hω in
theorem Arm.orth (A : Arm cs χ ω p w r) (j : ℕ) (h1 : 1 ≤ j) (h2 : j + 1 ≤ r) :
    F16.CoxeterMatrix.geometricForm M (w (j + 1) - w j) ((w j - w (j - 1)) - (w (j + 2) - w (j + 1))) = 0 := by
  have e : (w j - w (j - 1)) - (w (j + 2) - w (j + 1)) = (2 : ℝ) • simpleRoot (p j) + (2 : ℝ) • simpleRoot (p (j + 1)) := by
    rw [A.rt j h1 (by omega), A.rt (j + 1) (by omega) h2, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by ring, two_smul, two_smul]; abel
  have hne := A.ne j h1 h2
  rw [e, A.wp j h1 (by omega), A.wp (j + 1) (by omega) h2, map_add, map_smul, map_smul, F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ (simpleRoot (p (j + 1))),
    map_sub, map_sub, hω, hω, hω, hω, ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne.symm]
  norm_num

variable (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
  {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hM hω hk hF in
/-- **the bound of the heights along an arm**: with `θ = π / (h + 2)`, the height of the node `j` is at most `bd θ j / bdK θ` times the height of the end node -/
theorem Arm.bound (A : Arm cs χ ω p w r) {ε : ℕ → B →₀ ℝ} {a' : B} (C : Chain cs χ ω (p 1) ε χ.order) (hr : r + 1 ≤ χ.order) (hε : ∀ j, 1 ≤ j → j ≤ r + 1 → ε j = w j - w (j - 1))
    (hlast : ω a' = -ε χ.order) (hpar : (bit χ (p 1) + bit χ a' + χ.order) % 2 = 0) (h : ℕ → ℝ) (h0 : h 0 = 0) (hh : ∀ j, 1 ≤ j → j ≤ r → h j = ht F ω (p j))
    (hc : 0 < Real.cos (ang χ)) (hs : 0 < Real.sin (ang χ)) (hS : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → 0 < Real.sin ((j : ℝ) * ang χ)) (i : ℕ) (hi : i + 1 ≤ r) :
    bdK (ang χ) * h (i + 1) - bd (ang χ) (i + 1) * h 1 ≤ 0 ∧
      V (ang χ) i * (bdK (ang χ) * h (i + 1) - bd (ang χ) (i + 1) * h 1) ≤ V (ang χ) (i + 1) * (bdK (ang χ) * h i - bd (ang χ) i * h 1) := by
  refine cmp hc hs hS h h0 (fun q hq => ?_) i hi
  have hb : bit χ (p 1) ≤ 1 := by unfold bit; split_ifs <;> omega
  have b1 := A.bt (q + 1) (by omega) (by omega)
  have b2 := A.bt (q + 2) (by omega) (by omega)
  have e1 := hε (q + 1) (by omega) (by omega)
  have e2 := hε (q + 2) (by omega) (by omega)
  rw [show q + 1 - 1 = q by omega] at e1
  rw [show q + 2 - 1 = q + 1 by omega] at e2
  have e3 : (2 : ℝ) • simpleRoot (p (q + 1)) = ε (q + 1) - ε (q + 1 + 1) := by
    rw [A.rt (q + 1) (by omega) (by omega), show q + 1 + 1 = q + 2 by ring, e1, e2, show q + 1 - 1 = q by omega, two_smul]; abel
  have hlst := ht_last cs χ hF C (by omega) hlast hω
  have o1 : 2 * (q + 1) ≤ χ.order → q + 1 + 2 ≤ χ.order ∧ F16.CoxeterMatrix.geometricForm M (ε (q + 1 + 1)) (ε (q + 1) - ε (q + 1 + 2)) = 0 := fun _ => ⟨by omega, by
    have := A.orth hω (q + 1) (by omega) (by omega)
    rw [show q + 1 + 1 = q + 2 by ring, e2, e1, hε (q + 1 + 2) (by omega) (by omega)]
    exact this⟩
  have o2 : χ.order < 2 * (q + 1) → 2 ≤ q + 1 ∧ F16.CoxeterMatrix.geometricForm M (ε (q + 1)) (ε (q + 1 - 1) - ε (q + 1 + 1)) = 0 := fun hq' => ⟨by omega, by
    have := A.orth hω q (by omega) (by omega)
    rw [show q + 1 + 1 = q + 2 by ring, e2, e1, show q + 1 - 1 = q by omega, hε q (by omega) (by omega)]
    exact this⟩
  have hh1 := hh 1 le_rfl (by omega)
  have hhq := hh (q + 1) (by omega) (by omega)
  have hhq' := hh (q + 2) (by omega) (by omega)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have I := arm_ineq cs χ hM hω hk hF C hlast hpar (0 + 1) (by omega) (by omega) (p (0 + 1)) (p (0 + 2)) (p (0 + 2)) 0 1 le_rfl zero_le_one b1 (by omega) (by omega)
      (by rw [e1, A.w0, zero_smul, sub_zero, sub_zero, A.wp (0 + 1) (by omega) (by omega)])
      (by rw [show 0 + 1 + 1 = 0 + 2 from rfl, e2, one_smul, A.wp (0 + 1) (by omega) (by omega), A.wp (0 + 2) (by omega) (by omega)]) e3 o1 o2
    rw [hlst, ← hh1, ← hhq'] at I
    rw [h0]
    push_cast at I ⊢
    simp only [zero_add, show (1 : ℝ) + 2 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at I ⊢
    linarith
  · have hhq0 := hh q (by omega) (by omega)
    have b0 := A.bt q (by omega) (by omega)
    have I := arm_ineq cs χ hM hω hk hF C hlast hpar (q + 1) (by omega) (by omega) (p (q + 1)) (p q) (p (q + 2)) 1 1 zero_le_one zero_le_one b1 (by omega) (by omega)
      (by rw [e1, one_smul, A.wp (q + 1) (by omega) (by omega), A.wp q (by omega) (by omega)])
      (by rw [show q + 1 + 1 = q + 2 from rfl, e2, one_smul, A.wp (q + 1) (by omega) (by omega), A.wp (q + 2) (by omega) (by omega)]) e3 o1 o2
    rw [hlst, ← hh1, ← hhq, ← hhq', ← hhq0] at I
    push_cast at I
    rw [show ((q : ℝ) + 1 + 1) = q + 2 by ring, show ((q : ℝ) + 1 + 2) = q + 3 by ring] at I
    linarith

omit [DecidableEq B] [Finite W] in
theorem sin_pos_ang (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ χ.order + 1) : 0 < Real.sin ((j : ℝ) * ang χ) := by
  have hθ : 0 < ang χ := by unfold ang; positivity
  have hL : ((χ.order : ℝ) + 2) * ang χ = Real.pi := by unfold ang; field_simp
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ χ.order + 1 := by exact_mod_cast h2
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hL]; exact mul_lt_mul_of_pos_right (by linarith) hθ)

include hM hω hk hF in
/-- **the diagram is a path of `n ≥ 5` nodes with simple edges, and `h = n + 1`**: every symmetric convex function that is linear on the cones is zero at the fundamental weights -/
theorem zero_path {n : ℕ} (hn : 5 ≤ n) (ho : χ.order = n + 1) (A : Arm cs χ ω p w n) (hw : w (n + 1) = 0) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) : F (ω (p j), 0) = 0 := by
  have hL : ((n : ℝ) + 3) * ang χ = Real.pi := by
    rw [← ang_mul χ, ho]; push_cast; ring
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ := ang_pos χ
  have hs : 0 < Real.sin (ang χ) := by have := sin_pos_ang (χ := χ) 1 le_rfl (by omega); rwa [Nat.cast_one, one_mul] at this
  have hc : 0 < Real.cos (ang χ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩
  have hc2 : 0 < Real.cos (2 * ang χ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩
  have C : Chain cs χ ω (p 1) (fun j => w j - w (j - 1)) χ.order :=
    ⟨by show w 1 - w 0 = _; rw [A.w0, sub_zero, A.wp 1 le_rfl (by omega)], fun j h1 h2 l hl => A.step hω j h1 (by omega) l hl⟩
  have hlast : ω (p n) = -((fun j => w j - w (j - 1)) χ.order) := by
    show _ = -(w χ.order - w (χ.order - 1))
    rw [ho, hw, show n + 1 - 1 = n by omega, zero_sub, neg_neg, A.wp n (by omega) le_rfl]
  have hpar : (bit χ (p 1) + bit χ (p n) + χ.order) % 2 = 0 := by rw [A.bt n (by omega) le_rfl, ho]; omega
  let h : ℕ → ℝ := fun j => if j = 0 then 0 else ht F ω (p j)
  have hh : ∀ j, 1 ≤ j → j ≤ n → h j = ht F ω (p j) := fun j h1 _ => ite_eq_right (by omega)
  have bnd := A.bound hω hM hk hF C (by omega) (fun j _ _ => rfl) hlast hpar h (ite_eq_left rfl) hh hc hs fun j h1 h2 => sin_pos_ang j h1 (by omega)
  have hsym : h n = h 1 := by
    rw [hh n (by omega) le_rfl, hh 1 le_rfl (by omega)]
    exact ht_last cs χ hF C (by omega) hlast hω
  have hb : ∀ j, 1 ≤ j → j ≤ n → bdK (ang χ) * h j - bd (ang χ) j * h 1 ≤ 0 := fun j h1 h2 => by
    have := (bnd (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this
  have h10 : h 1 = 0 := le_antisymm (endA n hn hL h hsym hc hs hc2 (hb n (by omega) le_rfl)) (by rw [hh 1 le_rfl (by omega)]; exact nonneg cs χ hM hω hk hF _)
  have hK : 0 < bdK (ang χ) := by unfold bdK; positivity
  have h3 := hb j h1 h2
  rw [h10, mul_zero, sub_zero, hh j h1 h2] at h3
  refine le_antisymm ?_ (nonneg cs χ hM hω hk hF _)
  by_contra hn
  exact absurd h3 (not_le.2 (mul_pos hK (not_le.1 hn)))

include hM hω hk hF in
/-- **the diagram is an arm of `n - 1 ≥ 3` nodes with simple edges whose last node has besides the arm the neighbours `z i`, all end nodes, with `∑ τ · 2 α_(z i) = 2 w n - 2 w (n - 1)` for
`w n = ∑ τ · ω_(z i)`, and `h = 2 n`** (one node `z` and `τ = √2`: type `B_n`; two nodes `z` and `τ = 1`: type `D_(n + 1)`):
every symmetric convex function that is linear on the cones is zero at the fundamental weights -/
theorem zero_fold {n : ℕ} (hn : 4 ≤ n) (ho : χ.order = 2 * n) (A : Arm cs χ ω p w (n - 1)) {κ : Type} [Fintype κ] (z : κ → B) (τ : ℝ) (hτ : 0 < τ)
    (hz : w n = ∑ i, τ • ω (z i)) (hzr : ∑ i, τ • ((2 : ℝ) • simpleRoot (z i) : B →₀ ℝ) = (2 : ℝ) • w n - (2 : ℝ) • w (n - 1)) (hzb : ∀ i, bit χ (z i) = (bit χ (p 1) + n + 1) % 2) :
    (∀ j, 1 ≤ j → j ≤ n - 1 → F (ω (p j), 0) = 0) ∧ ∀ i, F (ω (z i), 0) = 0 := by
  have hL : ((2 : ℝ) * n + 2) * ang χ = Real.pi := by
    rw [← ang_mul χ, ho]; push_cast; ring
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ := ang_pos χ
  have hs : 0 < Real.sin (ang χ) := by have := sin_pos_ang (χ := χ) 1 le_rfl (by omega); rwa [Nat.cast_one, one_mul] at this
  have hc : 0.95 < Real.cos (ang χ) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ang χ)
    have h2 : ang χ ≤ 0.315 := by have := Real.pi_lt_d2; nlinarith
    have h3 : ang χ ^ 2 ≤ 0.315 ^ 2 := pow_le_pow_left₀ hθ.le h2 2
    norm_num at h3 ⊢; linarith
  have hc0 : 0 < Real.cos (ang χ) := by linarith
  have hb : bit χ (p 1) ≤ 1 := by unfold bit; split_ifs <;> omega
  let ε : ℕ → B →₀ ℝ := fun j => if j ≤ n then w j - w (j - 1) else -(w (2 * n + 1 - j) - w (2 * n - j))
  have ε1 : ∀ j, j ≤ n → ε j = w j - w (j - 1) := fun j h => ite_eq_left h
  have ε2 : ∀ j, n < j → ε j = -(w (2 * n + 1 - j) - w (2 * n - j)) := fun j h => ite_eq_right (not_le.2 h)
  have cz : ∀ l, l % 2 = (bit χ (p 1) + n + 1) % 2 → ϱ (cl cs χ l) (w n) = (2 : ℝ) • w (n - 1) - w n := fun l hl => by
    have h1 : ϱ (cl cs χ l) (w n) = w n - ((2 : ℝ) • w n - (2 : ℝ) • w (n - 1)) := by
      rw [← hzr, hz, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, cl_eq cs χ hω ((hzb i).trans hl.symm), smul_sub]
    rw [h1, two_smul, two_smul]; abel
  have cw : ∀ l, l % 2 = (bit χ (p 1) + n + 1) % 2 → ϱ (cl cs χ l) (w (n - 1)) = w (n - 1) := fun l hl => by
    rw [A.wp (n - 1) (by omega) le_rfl]
    exact cl_ne cs χ hω (by rw [A.bt (n - 1) (by omega) le_rfl]; omega)
  have C : Chain cs χ ω (p 1) ε χ.order := by
    refine ⟨by rw [ε1 1 (by omega), show 1 - 1 = 0 from rfl, A.w0, sub_zero, A.wp 1 le_rfl (by omega)], fun j h1 h2 l hl => ?_⟩
    rcases Nat.lt_trichotomy j n with h | rfl | h
    · rw [ε1 j h.le, ε1 (j + 1) h]; exact A.step hω j h1 (by omega) l hl
    · rw [ε1 j le_rfl, ε2 (j + 1) (by omega), map_sub, cz l hl, cw l hl, show 2 * j + 1 - (j + 1) = j by omega, show 2 * j - (j + 1) = j - 1 by omega, two_smul]; abel
    · have h3 := A.step hω (2 * n - j) (by omega) (by omega) l (by omega)
      rw [ε2 j h, ε2 (j + 1) (by omega), show 2 * n + 1 - j = (2 * n - j) + 1 by omega, show 2 * n + 1 - (j + 1) = 2 * n - j by omega, show 2 * n - (j + 1) = 2 * n - j - 1 by omega,
        ← h3, map_neg, cl_cl]
  have hlast : ω (p 1) = -ε χ.order := by
    rw [ho, ε2 (2 * n) (by omega), show 2 * n + 1 - 2 * n = 1 by omega, show 2 * n - 2 * n = 0 by omega, A.w0, sub_zero, neg_neg, A.wp 1 le_rfl (by omega)]
  have hpar : (bit χ (p 1) + bit χ (p 1) + χ.order) % 2 = 0 := by rw [ho]; omega
  let h : ℕ → ℝ := fun j => if j = 0 then 0 else if j = n then ∑ i, τ * ht F ω (z i) else ht F ω (p j)
  have hh : ∀ j, 1 ≤ j → j ≤ n - 1 → h j = ht F ω (p j) := fun j h1 h2 => by
    show (if j = 0 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hhn : h n = ∑ i, τ * ht F ω (z i) := by
    show (if n = 0 then _ else _) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have bnd := A.bound hω hM hk hF C (by omega) (fun j _ h2 => ε1 j (by omega)) hlast hpar h (ite_eq_left rfl) hh hc0 hs fun j h1 h2 => sin_pos_ang j h1 (by omega)
  have sub := hF.sub
  have hsum : ∀ (q : ℤ) (g : W), F (zL χ q (∑ i, τ • ϱ g (ω (z i)))) ≤ ∑ i, τ * ht F ω (z i) := fun q g => by
    have key : ∀ s : Finset κ, F (zL χ q (∑ i ∈ s, τ • ϱ g (ω (z i)))) ≤ ∑ i ∈ s, τ * ht F ω (z i) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, map_zero]
        have := homog cs χ hM hω hk hF (le_refl (0 : ℝ)) 0
        rw [zero_mul, zero_smul] at this; exact this.le
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, map_add, map_smul]
        refine (sub _ _).trans (add_le_add ?_ ih)
        rw [homog cs χ hM hω hk hF hτ.le, F_ht cs χ hF]
    exact key _
  -- the inequality at the folded end
  have E2 : Real.cos (ang χ) * h (n - 1) + Real.sin (ang χ) * h 1 ≤ h n := by
    obtain ⟨e, he⟩ : ∃ e, e = bit χ (p 1) := ⟨_, rfl⟩
    have d1 := C.down 0 n (by omega) e (by omega)
    rw [show 0 + 1 + n = n + 1 by ring, ε2 (n + 1) (by omega), show 2 * n + 1 - (n + 1) = n by omega, show 2 * n - (n + 1) = n - 1 by omega, zero_add, C.one] at d1
    have q1 : ϱ (xw cs χ (e + n + 1)) (w n) = (2 : ℝ) • ϱ (xw cs χ (e + n)) (w (n - 1)) - ϱ (xw cs χ (e + n)) (w n) + (ϱ (xw cs χ (e + n + 1)) (w n) - ϱ (xw cs χ (e + n)) (ϱ (cl cs χ (e + n)) (w n))) +
        (ϱ (xw cs χ (e + n)) (ϱ (cl cs χ (e + n)) (w n)) - ((2 : ℝ) • ϱ (xw cs χ (e + n)) (w (n - 1)) - ϱ (xw cs χ (e + n)) (w n))) := by abel
    obtain ⟨g, hg⟩ : ∃ g : W, g = xw cs χ (e + n) * cl cs χ (e + n + 1) := ⟨_, rfl⟩
    have g1 : ϱ g (w n) = (2 : ℝ) • ϱ (xw cs χ (e + n)) (w (n - 1)) - ϱ (xw cs χ (e + n)) (w n) := by
      rw [hg, F16.Glue.geometricRepresentation_mul_apply, cz _ (by omega), map_sub, map_smul]
    have I := mid_ineq cs χ hM hω hk hF (κ := Unit) (κ' := Unit) e (e + n) (by omega) (by omega) (by omega) (ϱ g (w n)) (ϱ (xw cs χ (e + n)) (w n))
      (fun _ => p (n - 1)) (fun _ => 2) (fun _ => p 1) (fun _ => 2) (fun _ => by rw [A.bt (n - 1) (by omega) le_rfl]; omega) (fun _ => he.symm) (fun _ => by norm_num) (fun _ => by norm_num)
      (by rw [g1, Fintype.sum_unique, A.wp (n - 1) (by omega) le_rfl]; abel)
      (by rw [g1, Fintype.sum_unique, ← d1, map_neg, map_sub, two_smul, two_smul]; abel)
    have j1 := hsum ((e + n : ℕ) : ℤ) g
    have j2 := hsum (((e + n : ℕ) : ℤ) + 2) (xw cs χ (e + n))
    rw [hz] at I
    simp only [map_sum, map_smul] at I j1 j2
    rw [Fintype.sum_unique, Fintype.sum_unique, ← hh (n - 1) (by omega) le_rfl, ← hh 1 le_rfl (by omega)] at I
    rw [hhn]
    linarith
  -- the inequality at the last node of the arm
  have E1 : Real.cos (ang χ) * (h (n - 2) + h n) + Real.sin (ang χ) * h 2 ≤ 2 * h (n - 1) := by
    obtain ⟨e, he⟩ : ∃ e, e = 1 - bit χ (p 1) := ⟨_, rfl⟩
    have d1 := C.down 1 n (by omega) e (by omega)
    have d2 := C.down 0 (n - 1) (by omega) (e + 1) (by omega)
    rw [show 1 + 1 + n = n + 2 by ring, ε2 (n + 2) (by omega), show 2 * n + 1 - (n + 2) = n - 1 by omega, show 2 * n - (n + 2) = n - 2 by omega, ε1 (1 + 1) (by omega), show 1 + 1 - 1 = 1 from rfl,
      show 1 + 1 = 2 from rfl] at d1
    rw [show 0 + 1 + (n - 1) = n by omega, show e + 1 + (n - 1) = e + n by omega, ε1 n le_rfl, zero_add, C.one, xw_succ, cl_ne cs χ hω (by omega)] at d2
    have b2 := A.bt 2 (by omega) (by omega)
    have g1 : ϱ (xw cs χ (e + n) * cs.simple (p (n - 1))) (ω (p (n - 1))) = ϱ (xw cs χ (e + n)) (w (n - 2)) + ϱ (xw cs χ (e + n)) (w n) - ϱ (xw cs χ (e + n)) (w (n - 1)) := by
      rw [← refl_wt cs hω, A.rt (n - 1) (by omega) le_rfl, ← A.wp (n - 1) (by omega) le_rfl, show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega, ← map_add, ← map_sub, two_smul]
      congr 1; abel
    have I := mid_ineq cs χ hM hω hk hF (κ := Unit ⊕ κ) (κ' := Unit) e (e + n) (by omega) (by omega) (by omega) (ϱ (xw cs χ (e + n) * cs.simple (p (n - 1))) (ω (p (n - 1)))) (ϱ (xw cs χ (e + n)) (ω (p (n - 1))))
      (Sum.elim (fun _ => p (n - 2)) z) (Sum.elim (fun _ => 1) fun _ => τ) (fun _ => p 2) (fun _ => 1)
      (by rintro (_ | i); exacts [by show bit χ (p (n - 2)) = _; rw [A.bt (n - 2) (by omega) (by omega)]; omega, by show bit χ (z i) = _; rw [hzb i]; omega]) (fun _ => by rw [b2]; omega)
      (by rintro (_ | i); exacts [zero_le_one, hτ.le]) (fun _ => zero_le_one)
      (by
        rw [g1, Fintype.sum_sum_type, Fintype.sum_unique, ← A.wp (n - 1) (by omega) le_rfl]
        simp only [Sum.elim_inl, Sum.elim_inr, one_smul]
        rw [← A.wp (n - 2) (by omega) (by omega), sub_add_cancel, hz, map_sum]
        simp only [map_smul])
      (by
        rw [g1, Fintype.sum_unique, one_smul, ← A.wp (n - 1) (by omega) le_rfl, ← A.wp 2 (by omega) (by omega), ← sub_add_cancel (w 2) (w 1), map_add, ← d1, A.wp 1 le_rfl (by omega), ← d2]
        simp only [map_neg, map_sub]; abel)
    rw [F_ht cs χ hF, F_ht cs χ hF] at I
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, one_mul] at I
    rw [hhn, hh (n - 2) (by omega) (by omega), hh 2 (by omega) (by omega), hh (n - 1) (by omega) le_rfl]
    linarith
  have h1n : 0 ≤ h 1 := by rw [hh 1 le_rfl (by omega)]; exact nonneg cs χ hM hω hk hF _
  have h10 : h 1 = 0 := le_antisymm (endB n hn hL h hc hs (fun q hq => bnd q (by omega)) (fun j h1 h2 => sin_pos_ang j h1 (by omega)) E1 E2) h1n
  have hK : 0 < bdK (ang χ) := by unfold bdK; positivity
  have hz1 : ∀ j, 1 ≤ j → j ≤ n - 1 → h j = 0 := fun j h1 h2 => by
    have h3 := (bnd (j - 1) (by omega)).1
    rw [show j - 1 + 1 = j by omega, h10, mul_zero, sub_zero] at h3
    refine le_antisymm ?_ (by rw [hh j h1 h2]; exact nonneg cs χ hM hω hk hF _)
    by_contra hn
    exact absurd h3 (not_le.2 (mul_pos hK (not_le.1 hn)))
  refine ⟨fun j h1 h2 => by have := hz1 j h1 h2; rwa [hh j h1 h2] at this, fun i => ?_⟩
  rw [hz1 (n - 1) (by omega) le_rfl, hz1 (n - 2) (by omega) (by omega), hz1 2 (by omega) (by omega)] at E1
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ τ * ht F ω (z i) := fun i _ => mul_nonneg hτ.le (nonneg cs χ hM hω hk hF _)
  have hn0 : h n = 0 := le_antisymm (by
    by_contra hc'
    have := mul_pos hc0 (not_le.1 hc')
    linarith) (by rw [hhn]; exact Finset.sum_nonneg hnn)
  rw [hhn] at hn0
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hn0 i (Finset.mem_univ _))).resolve_left hτ.ne'

end Arm

section Common
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include cs hω in
theorem vec_ext {x y : B →₀ ℝ} (h : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = F16.CoxeterMatrix.geometricForm M (simpleRoot i) y) : x = y := by
  rw [expand cs hω x, expand cs hω y]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- rigidity from the vanishing of the heights -/
theorem rigid_of_zero {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (hM : IsIrreducible M)
    (H : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ F, Good cs χ ω k F → ∀ i, F (ω i, 0) = 0) : IsRigid M := by
  intro W _ _ cs χ ω hω k hk
  have H' : ∀ f, LinearOnCones cs χ ω k f → Subadd f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z := fun f hf hs =>
    rigid_of cs χ hM hω hk (fun F hF => zero_of cs χ hM hω hk hF (H W cs χ ω hω k hk F hF)) hf hs
  exact ⟨H', corollaries cs χ hM hω hk H'⟩

variable {cs}

theorem bit_adj {i j : B} (hij : i ≠ j) (h : M i j ≠ 2) : bit χ i + bit χ j = 1 := by
  have h1 := F16.Glue.colour_ne_of_adj χ (show (coxeterGraph M).Adj i j from (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl h⟩)
  unfold bit
  revert h1
  cases χ.colour i <;> cases χ.colour j <;> simp

theorem bits_path {p : ℕ → B} {r : ℕ} (h : ∀ j, 1 ≤ j → j + 1 ≤ r → p j ≠ p (j + 1) ∧ M (p j) (p (j + 1)) ≠ 2) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ r) : bit χ (p j) = (bit χ (p 1) + j + 1) % 2 := by
  have hb : bit χ (p 1) ≤ 1 := by unfold bit; split_ifs <;> omega
  induction j, h1 using Nat.le_induction with
  | base => omega
  | succ j h1 ih =>
    have := bit_adj χ (h j h1 h2).1 (h j h1 h2).2
    have := ih (by omega)
    omega

/-- the node with the number `j`, `1 ≤ j ≤ N` -/
def nd {N : ℕ} (h0 : 0 < N) (j : ℕ) : Fin N := ⟨(j - 1) % N, Nat.mod_lt _ h0⟩

theorem nd_val {N : ℕ} (h0 : 0 < N) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ N) : (nd h0 j : ℕ) = j - 1 := Nat.mod_eq_of_lt (by omega)

theorem form2 (i j : B) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(2 * Real.cos (Real.pi / M i j)) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]; ring

end Common

/-! ## The type `A_n` -/

namespace TA

variable {n : ℕ}

theorem ent (i j : Fin n) : _root_.CoxeterMatrix.A n i j = if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl

theorem irr (hn : 5 ≤ n) : F16.IsIrreducible (_root_.CoxeterMatrix.A n) :=
  RowBase.irr_of (⟨0, by omega⟩ : Fin n) (fun i => ⟨(i : ℕ) - 1, by omega⟩) (fun i => i) fun i hi => by
    have h0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h1 : i ≠ ⟨(i : ℕ) - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp only at this; omega
    refine ⟨by show (i : ℕ) - 1 < i; omega, ?_, h1⟩
    rw [ent, ite_eq_right h1, ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega))]; decide

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.A n) W) (χ : Bicolouring cs)

theorem form (i j : Fin n) : 2 * F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n) (simpleRoot i) (simpleRoot j) =
    if i = j then 2 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -1 else 0 := by
  rw [form2, ent]
  split_ifs
  · simp
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

theorem order (hn : 5 ≤ n) : χ.order = n + 1 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have ht' : ((n : ℝ) + 1) * t = Real.pi := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; positivity
  refine RowBase.order_eq cs (irr hn) χ (n + 1) (fun i => Real.sin (((i : ℕ) + 1 : ℝ) * t)) (fun i => ?_) ?_
  · have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← ht']; exact mul_lt_mul_of_pos_right (by linarith) t0)
  · rw [← ht]
    funext i
    have key : ∀ j : Fin n, F9.cosMatrix (_root_.CoxeterMatrix.A n) i j = if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 1 / 2 else 0 := fun j => by
      rw [F9.Plane.cosMatrix_apply, ent]
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_right]; subst h; omega
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs
        · push_cast; rw [Real.cos_pi_div_three]
        · push_cast; rw [Real.cos_pi_div_two]
    have trig : ∀ x : ℝ, Real.sin ((x - 1) * t) + Real.sin ((x + 1) * t) = 2 * Real.cos t * Real.sin (x * t) := fun x => by
      rw [show (x - 1) * t = x * t - t by ring, show (x + 1) * t = x * t + t by ring, Real.sin_sub, Real.sin_add]; ring
    have T := trig ((i : ℕ) + 1)
    show ∑ j, F9.cosMatrix (_root_.CoxeterMatrix.A n) i j * Real.sin (((j : ℕ) + 1 : ℝ) * t) = Real.cos t * Real.sin (((i : ℕ) + 1 : ℝ) * t)
    simp only [key]
    have hi := i.2
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [Fintype.sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin n) (fun j hj => by
        rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [by omega, hj (Fin.ext h.symm)]), ite_eq_left (Or.inr rfl)]
      have hz : ((i : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      show 1 / 2 * Real.sin (((((i : ℕ) + 1 : ℕ) : ℝ) + 1) * t) = _
      push_cast
      rw [hz] at T ⊢
      simp only [zero_add, sub_self, zero_mul, Real.sin_zero] at T ⊢
      rw [T]; ring
    · rcases Nat.lt_or_ge ((i : ℕ) + 1) n with h1 | h1
      · rw [Fintype.sum_eq_add (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (⟨(i : ℕ) + 1, h1⟩ : Fin n) (fun h => by have := congrArg Fin.val h; simp only at this; omega) (fun j hj => by
          rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [hj.1 (Fin.ext (by show (j : ℕ) = i - 1; omega)), hj.2 (Fin.ext h.symm)]),
          ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega)), ite_eq_left (Or.inr rfl)]
        push_cast [Nat.cast_sub h0]
        rw [show ((i : ℕ) : ℝ) + 1 - 1 = (i : ℕ) - 1 + 1 by ring] at T
        linarith
      · rw [Fintype.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (fun j hj => by
          rw [ite_eq_right, zero_mul]; rintro (h | h); exacts [hj (Fin.ext (by show (j : ℕ) = i - 1; omega)), by omega]), ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega))]
        push_cast [Nat.cast_sub h0]
        rw [show ((i : ℕ) : ℝ) + 1 - 1 = (i : ℕ) - 1 + 1 by ring] at T
        have h2 : ((i : ℕ) : ℝ) + 1 = n := by exact_mod_cast (show (i : ℕ) + 1 = n by omega)
        have h3 : Real.sin ((((i : ℕ) : ℝ) + 1 + 1) * t) = 0 := by rw [h2, ht', Real.sin_pi]
        rw [h3] at T
        linarith

/-- the weight of the node with the number `j`, and `0` outside -/
noncomputable def w (hn : 0 < n) (ω : Fin n → Fin n →₀ ℝ) (j : ℕ) : Fin n →₀ ℝ := if 1 ≤ j ∧ j ≤ n then ω (nd hn j) else 0

variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.A n) ω)

include hω in
theorem gw (hn : 0 < n) (i : Fin n) (m : ℕ) : F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.A n) (simpleRoot i) (w hn ω m) = if (i : ℕ) + 1 = m then 1 else 0 := by
  unfold w
  have hi := i.2
  by_cases h : 1 ≤ m ∧ m ≤ n
  · rw [ite_eq_left h, hω]
    have := nd_val hn h.1 h.2
    by_cases h' : (i : ℕ) + 1 = m
    · rw [ite_eq_left h', ite_eq_left (Fin.ext (by omega))]
    · rw [ite_eq_right h', ite_eq_right (fun h2 => h' (by have := congrArg Fin.val h2; omega))]
  · rw [ite_eq_right h, map_zero, ite_eq_right (by omega)]

include hω in
theorem arm (hn : 0 < n) : Arm cs χ ω (nd hn) (w hn ω) n where
  w0 := ite_eq_right (by omega)
  wp j h1 h2 := ite_eq_left ⟨h1, h2⟩
  rt j h1 h2 := vec_ext cs hω fun i => by
    have hi := i.2
    have hp := nd_val hn h1 h2
    rw [map_smul, smul_eq_mul, form, map_sub, map_sub, map_smul, smul_eq_mul, gw hω hn, gw hω hn, gw hω hn]
    have e1 : i = nd hn j ↔ (i : ℕ) + 1 = j := ⟨fun h => by rw [h, hp]; omega, fun h => Fin.ext (by omega)⟩
    simp only [e1, hp]
    split_ifs <;> first | omega | norm_num
  bt := bits_path χ fun j h1 h2 => by
    have e1 := nd_val hn h1 (by omega : j ≤ n)
    have e2 := nd_val hn (by omega : 1 ≤ j + 1) h2
    have h : nd hn j ≠ nd hn (j + 1) := fun h => by have := congrArg Fin.val h; omega
    refine ⟨h, ?_⟩
    rw [ent, ite_eq_right h, ite_eq_left (Or.inr (by omega))]; decide
  ne j h1 h2 h := by
    have e1 := nd_val hn h1 (by omega : j ≤ n)
    have e2 := nd_val hn (by omega : 1 ≤ j + 1) h2
    have := congrArg Fin.val h; omega

theorem rigid (hn : 5 ≤ n) : IsRigid (_root_.CoxeterMatrix.A n) := by
  refine rigid_of_zero (irr hn) fun W _ _ cs χ ω hω k hk F hF i => ?_
  have h := zero_path hω (irr hn) hk hF hn (order cs χ hn) (arm cs χ hω (by omega)) (ite_eq_right (by omega)) ((i : ℕ) + 1) (by omega) i.2
  rwa [show nd _ ((i : ℕ) + 1) = i from Fin.ext (nd_val _ (by omega) i.2)] at h

end TA

theorem sin_trig (t x : ℝ) : Real.sin ((x - 1) * t) + Real.sin ((x + 1) * t) = 2 * Real.cos t * Real.sin (x * t) := by
  rw [show (x - 1) * t = x * t - t by ring, show (x + 1) * t = x * t + t by ring, Real.sin_sub, Real.sin_add]; ring

/-! ## The type `B_n` -/

namespace TB

variable {n : ℕ}

theorem ent (i j : Fin n) : _root_.CoxeterMatrix.B n i j = if i = j then 1 else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then 4 else
    if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl

theorem irr (hn : 4 ≤ n) : F16.IsIrreducible (_root_.CoxeterMatrix.B n) :=
  RowBase.irr_of (⟨0, by omega⟩ : Fin n) (fun i => ⟨(i : ℕ) - 1, by omega⟩) (fun i => i) fun i hi => by
    have h0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    have h1 : i ≠ ⟨(i : ℕ) - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp only at this; omega
    refine ⟨by show (i : ℕ) - 1 < i; omega, ?_, h1⟩
    rw [ent, ite_eq_right h1]
    split_ifs with h2 h3
    · decide
    · decide
    · exact absurd (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega)) h3

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (_root_.CoxeterMatrix.B n) W) (χ : Bicolouring cs)

theorem form (i j : Fin n) : 2 * F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.B n) (simpleRoot i) (simpleRoot j) =
    if i = j then 2 else if (i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2 ∨ (j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2 then -Real.sqrt 2 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then -1 else 0 := by
  rw [form2, ent]
  split_ifs
  · simp
  · push_cast; rw [Real.cos_pi_div_four]; ring
  · push_cast; rw [Real.cos_pi_div_three]; norm_num
  · push_cast; rw [Real.cos_pi_div_two]; norm_num

theorem order (hn : 4 ≤ n) : χ.order = 2 * n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have s2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
  obtain ⟨t, ht⟩ : ∃ t, t = Real.pi / ((2 * n : ℕ) : ℝ) := ⟨_, rfl⟩
  have ht' : (n : ℝ) * t = Real.pi / 2 := by rw [ht]; push_cast; field_simp
  have t0 : 0 < t := by rw [ht]; have : 0 < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
                        positivity
  have T := sin_trig t
  refine RowBase.order_eq cs (irr hn) χ (2 * n) (fun i => if (i : ℕ) + 1 = n then Real.sqrt 2 / 2 else Real.sin (((i : ℕ) + 1 : ℝ) * t)) (fun i => ?_) ?_
  · show 0 < if (i : ℕ) + 1 = n then Real.sqrt 2 / 2 else Real.sin (((i : ℕ) + 1 : ℝ) * t)
    split_ifs with h
    · positivity
    · have h1 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  · rw [← ht]
    funext i
    have hi := i.2
    have key : ∀ j : Fin n, F9.cosMatrix (_root_.CoxeterMatrix.B n) i j = if (i : ℕ) + 1 = n ∧ (j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n ∧ (i : ℕ) + 2 = n then Real.sqrt 2 / 2 else
        if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 1 / 2 else 0 := fun j => by
      have hj := j.2
      rw [F9.Plane.cosMatrix_apply, ent]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_right h]
        split_ifs <;> try omega
        · push_cast; rw [Real.cos_pi_div_four]
        · push_cast; rw [Real.cos_pi_div_three]
        · push_cast; rw [Real.cos_pi_div_two]
    show ∑ j, F9.cosMatrix (_root_.CoxeterMatrix.B n) i j * (if (j : ℕ) + 1 = n then Real.sqrt 2 / 2 else Real.sin (((j : ℕ) + 1 : ℝ) * t)) =
      Real.cos t * (if (i : ℕ) + 1 = n then Real.sqrt 2 / 2 else Real.sin (((i : ℕ) + 1 : ℝ) * t))
    have Ti := T ((i : ℕ) + 1)
    have up : ∀ h : (i : ℕ) + 1 < n, F9.cosMatrix (_root_.CoxeterMatrix.B n) i ⟨(i : ℕ) + 1, h⟩ * (if (i : ℕ) + 1 + 1 = n then Real.sqrt 2 / 2 else Real.sin ((((i : ℕ) + 1 : ℕ) + 1 : ℝ) * t)) =
        1 / 2 * Real.sin (((i : ℕ) + 1 + 1 : ℝ) * t) := fun h => by
      rw [key]
      by_cases h2 : (i : ℕ) + 1 + 1 = n
      · rw [ite_eq_left (Or.inr ⟨h2, h2⟩), ite_eq_left h2, s2, show ((i : ℕ) + 1 + 1 : ℝ) = n by exact_mod_cast h2, ht', Real.sin_pi_div_two, mul_one]
      · rw [ite_eq_right (by show ¬((i : ℕ) + 1 = n ∧ (i : ℕ) + 1 + 2 = n ∨ (i : ℕ) + 1 + 1 = n ∧ (i : ℕ) + 2 = n); omega), ite_eq_left (Or.inr rfl), ite_eq_right h2]; push_cast; rfl
    have off : ∀ j : Fin n, (j : ℕ) + 1 ≠ i → (i : ℕ) + 1 ≠ j → F9.cosMatrix (_root_.CoxeterMatrix.B n) i j * (if (j : ℕ) + 1 = n then Real.sqrt 2 / 2 else Real.sin (((j : ℕ) + 1 : ℝ) * t)) = 0 :=
      fun j h1 h2 => by rw [key, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [Fintype.sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin n) (fun j hj => off j (by omega) fun h => hj (Fin.ext h.symm)), ite_eq_right (show ¬(i : ℕ) + 1 = n by omega)]
      refine (up (by omega)).trans ?_
      have hz : ((i : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      rw [hz] at Ti ⊢
      simp only [zero_add, sub_self, zero_mul, Real.sin_zero] at Ti ⊢
      rw [Ti]; ring
    · have dn : (((i : ℕ) - 1 : ℕ) + 1 : ℝ) = (i : ℕ) := by push_cast [Nat.cast_sub h0]; ring
      rw [show ((i : ℕ) : ℝ) + 1 - 1 = (i : ℕ) by ring] at Ti
      rcases Nat.lt_or_ge ((i : ℕ) + 1) n with h1 | h1
      · rw [Fintype.sum_eq_add (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (⟨(i : ℕ) + 1, h1⟩ : Fin n) (fun h => by have := congrArg Fin.val h; simp only at this; omega) (fun j hj =>
          off j (fun h => hj.1 (Fin.ext (by show (j : ℕ) = i - 1; omega))) fun h => hj.2 (Fin.ext h.symm)), ite_eq_right (show ¬(i : ℕ) + 1 = n by omega)]
        refine (congrArg₂ (· + ·) rfl (up h1)).trans ?_
        show F9.cosMatrix (_root_.CoxeterMatrix.B n) i ⟨(i : ℕ) - 1, by omega⟩ * (if (i : ℕ) - 1 + 1 = n then Real.sqrt 2 / 2 else Real.sin ((((i : ℕ) - 1 : ℕ) + 1 : ℝ) * t)) + _ = _
        rw [key, ite_eq_right (by show ¬((i : ℕ) + 1 = n ∧ (i : ℕ) - 1 + 2 = n ∨ (i : ℕ) - 1 + 1 = n ∧ (i : ℕ) + 2 = n); omega), ite_eq_left (Or.inl (by show (i : ℕ) - 1 + 1 = i; omega)),
          ite_eq_right (by omega), dn]
        linarith
      · rw [Fintype.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin n) (fun j hj => off j (fun h => hj (Fin.ext (by show (j : ℕ) = i - 1; omega))) (by omega)), ite_eq_left (show (i : ℕ) + 1 = n by omega)]
        show F9.cosMatrix (_root_.CoxeterMatrix.B n) i ⟨(i : ℕ) - 1, by omega⟩ * (if (i : ℕ) - 1 + 1 = n then Real.sqrt 2 / 2 else Real.sin ((((i : ℕ) - 1 : ℕ) + 1 : ℝ) * t)) = _
        rw [key, ite_eq_left (Or.inl (by show (i : ℕ) + 1 = n ∧ (i : ℕ) - 1 + 2 = n; omega)), ite_eq_right (by omega), dn]
        have h2 : ((i : ℕ) : ℝ) * t = Real.pi / 2 - t := by rw [← ht', ← show ((i : ℕ) : ℝ) + 1 = n by exact_mod_cast (show (i : ℕ) + 1 = n by omega)]; ring
        rw [h2, Real.sin_pi_div_two_sub]; ring

/-- the weight of the node with the number `j`; the last one has the factor `√2` -/
noncomputable def w (hn : 0 < n) (ω : Fin n → Fin n →₀ ℝ) (j : ℕ) : Fin n →₀ ℝ := if 1 ≤ j ∧ j ≤ n then (if j = n then Real.sqrt 2 else 1) • ω (nd hn j) else 0

variable {ω : Fin n → Fin n →₀ ℝ} (hω : IsFundamentalWeights (_root_.CoxeterMatrix.B n) ω)

include hω in
theorem gw (hn : 0 < n) (i : Fin n) (m : ℕ) : F16.CoxeterMatrix.geometricForm (_root_.CoxeterMatrix.B n) (simpleRoot i) (w hn ω m) = if (i : ℕ) + 1 = m then (if m = n then Real.sqrt 2 else 1) else 0 := by
  unfold w
  have hi := i.2
  by_cases h : 1 ≤ m ∧ m ≤ n
  · rw [ite_eq_left h, map_smul, smul_eq_mul, hω]
    have := nd_val hn h.1 h.2
    by_cases h' : (i : ℕ) + 1 = m
    · rw [ite_eq_left h', ite_eq_left (Fin.ext (by omega)), mul_one]
    · have h3 : i ≠ nd hn m := fun h2 => h' (by have := congrArg Fin.val h2; omega)
      rw [ite_eq_right h', ite_eq_right h3, mul_zero]
  · rw [ite_eq_right h, map_zero, ite_eq_right (by omega)]

include hω in
theorem arm (hn : 4 ≤ n) (h0 : 0 < n) : Arm cs χ ω (nd h0) (w h0 ω) (n - 1) where
  w0 := ite_eq_right (by omega)
  wp j h1 h2 := by unfold w; rw [ite_eq_left ⟨h1, by omega⟩, ite_eq_right (by omega), one_smul]
  rt j h1 h2 := vec_ext cs hω fun i => by
    have hi := i.2
    have hp := nd_val h0 h1 (by omega : j ≤ n)
    rw [map_smul, smul_eq_mul, form, map_sub, map_sub, map_smul, smul_eq_mul, gw hω h0, gw hω h0, gw hω h0]
    have e1 : i = nd h0 j ↔ (i : ℕ) + 1 = j := ⟨fun h => by rw [h, hp]; omega, fun h => Fin.ext (by omega)⟩
    simp only [e1, hp]
    split_ifs <;> first | omega | norm_num
  bt := bits_path χ fun j h1 h2 => by
    have e1 := nd_val h0 h1 (by omega : j ≤ n)
    have e2 := nd_val h0 (by omega : 1 ≤ j + 1) (by omega)
    have h : nd h0 j ≠ nd h0 (j + 1) := fun h => by have := congrArg Fin.val h; omega
    refine ⟨h, ?_⟩
    rw [ent, ite_eq_right h, ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]; decide
  ne j h1 h2 h := by
    have e1 := nd_val h0 h1 (by omega : j ≤ n)
    have e2 := nd_val h0 (by omega : 1 ≤ j + 1) (by omega)
    have := congrArg Fin.val h; omega

theorem rigid (hn : 4 ≤ n) : IsRigid (_root_.CoxeterMatrix.B n) := by
  refine rigid_of_zero (irr hn) fun W _ _ cs χ ω hω k hk F hF i => ?_
  have h0 : 0 < n := by omega
  have A := arm cs χ hω hn h0
  have e1 := nd_val h0 (show 1 ≤ n by omega) le_rfl
  have e2 := nd_val h0 (show 1 ≤ n - 1 by omega) (by omega)
  have hw : w h0 ω n = Real.sqrt 2 • ω (nd h0 n) := by unfold w; rw [ite_eq_left ⟨by omega, le_rfl⟩, ite_eq_left rfl]
  have hb := bit_adj χ (i := nd h0 (n - 1)) (j := nd h0 n) (fun h => by have := congrArg Fin.val h; omega) (by
    rw [ent, ite_eq_right (fun h => by have := congrArg Fin.val h; omega), ite_eq_left (Or.inr (by omega))]; decide)
  have hb1 := A.bt (n - 1) (by omega) le_rfl
  have hb0 : bit χ (nd h0 1) ≤ 1 := by unfold bit; split_ifs <;> omega
  have Z := zero_fold hω (irr hn) hk hF hn (order cs χ hn) A (κ := Unit) (fun _ => nd h0 n) (Real.sqrt 2) (by positivity) (by rw [Fintype.sum_unique, hw])
    (by
      rw [Fintype.sum_unique]
      refine vec_ext cs hω fun i => ?_
      have hi := i.2
      have r2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, form, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, gw hω h0, gw hω h0]
      have e3 : i = nd h0 n ↔ (i : ℕ) + 1 = n := ⟨fun h => by rw [h, e1]; omega, fun h => Fin.ext (by omega)⟩
      simp only [e3, e1, true_and]
      split_ifs <;> first | omega | linarith)
    (fun _ => by omega)
  rcases Nat.lt_or_ge ((i : ℕ) + 1) n with h | h
  · have := Z.1 ((i : ℕ) + 1) (by omega) (by omega)
    rwa [show nd h0 ((i : ℕ) + 1) = i from Fin.ext (nd_val _ (by omega) i.2)] at this
  · have := Z.2 ()
    rwa [show nd h0 n = i from Fin.ext (by omega)] at this

end TB

/-! ## The type `F_4` -/

section Quad
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the diagram is the path `a - b = c - d` with a double edge in the middle -/
structure Quad (ω : B → B →₀ ℝ) (a b c d : B) : Prop where
  ra : (2 : ℝ) • simpleRoot a = (2 : ℝ) • ω a - ω b
  rb : (2 : ℝ) • simpleRoot b = (2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c
  rc : (2 : ℝ) • simpleRoot c = (2 : ℝ) • ω c - Real.sqrt 2 • ω b - ω d
  rd : (2 : ℝ) • simpleRoot d = (2 : ℝ) • ω d - ω c
  ab : bit χ a + bit χ b = 1
  bc : bit χ b + bit χ c = 1
  cd : bit χ c + bit χ d = 1
  nab : a ≠ b
  nac : a ≠ c
  nbc : b ≠ c

variable {cs χ} {ω : B → B →₀ ℝ} {a b c d : B}

theorem Quad.rev (Q : Quad cs χ ω a b c d) (hbd : b ≠ d) (hcd : c ≠ d) : Quad cs χ ω d c b a where
  ra := Q.rd
  rb := by rw [Q.rc]; abel
  rc := by rw [Q.rb]; abel
  rd := Q.ra
  ab := by rw [add_comm]; exact Q.cd
  bc := by rw [add_comm]; exact Q.bc
  cd := by rw [add_comm]; exact Q.ab
  nab := hcd.symm
  nac := hbd.symm
  nbc := Q.nbc.symm

/-- the first six vectors of the chain of `a` -/
noncomputable def eps (ω : B → B →₀ ℝ) (a b c d : B) : ℕ → B →₀ ℝ
  | 1 => ω a
  | 2 => ω b - ω a
  | 3 => Real.sqrt 2 • ω c - ω b
  | 4 => ω b + Real.sqrt 2 • ω d - Real.sqrt 2 • ω c
  | 5 => ω a - ω b + Real.sqrt 2 • ω c - Real.sqrt 2 • ω d
  | 6 => (2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c
  | _ => 0

/-- the chain of `a`; the second half is the negative of the first half -/
noncomputable def epsF (ω : B → B →₀ ℝ) (a b c d : B) (j : ℕ) : B →₀ ℝ := if j ≤ 6 then eps ω a b c d j else -eps ω a b c d (13 - j)

variable (hω : IsFundamentalWeights M ω)

include hω in
theorem Quad.chain (Q : Quad cs χ ω a b c d) : Chain cs χ ω a (epsF ω a b c d) 12 := by
  have hb : bit χ a ≤ 1 := by unfold bit; split_ifs <;> omega
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have q1 := Q.ab
  have q2 := Q.bc
  have q3 := Q.cd
  have a0 : ∀ l, l % 2 = bit χ a → ϱ (cl cs χ l) (ω a) = ω b - ω a := fun l h => by rw [cl_eq cs χ hω h.symm, Q.ra, two_smul]; abel
  have a1 : ∀ l, l % 2 ≠ bit χ a → ϱ (cl cs χ l) (ω a) = ω a := fun l h => cl_ne cs χ hω h.symm
  have b0 : ∀ l, l % 2 ≠ bit χ a → ϱ (cl cs χ l) (ω b) = ω a + Real.sqrt 2 • ω c - ω b := fun l h => by rw [cl_eq cs χ hω (by omega), Q.rb, two_smul]; abel
  have b1 : ∀ l, l % 2 = bit χ a → ϱ (cl cs χ l) (ω b) = ω b := fun l h => cl_ne cs χ hω (by omega)
  have c0 : ∀ l, l % 2 = bit χ a → ϱ (cl cs χ l) (ω c) = Real.sqrt 2 • ω b + ω d - ω c := fun l h => by rw [cl_eq cs χ hω (by omega), Q.rc, two_smul]; abel
  have c1 : ∀ l, l % 2 ≠ bit χ a → ϱ (cl cs χ l) (ω c) = ω c := fun l h => cl_ne cs χ hω (by omega)
  have d0 : ∀ l, l % 2 ≠ bit χ a → ϱ (cl cs χ l) (ω d) = ω c - ω d := fun l h => by rw [cl_eq cs χ hω (by omega), Q.rd, two_smul]; abel
  have d1 : ∀ l, l % 2 = bit χ a → ϱ (cl cs χ l) (ω d) = ω d := fun l h => cl_ne cs χ hω (by omega)
  -- one step in the first half
  have S : ∀ j, 1 ≤ j → j ≤ 5 → ∀ l, l % 2 = (bit χ a + j + 1) % 2 → ϱ (cl cs χ l) (eps ω a b c d j) = eps ω a b c d (j + 1) := by
    intro j h1 h2 l hl
    interval_cases j
    · show ϱ (cl cs χ l) (ω a) = ω b - ω a
      exact a0 l (by omega)
    · show ϱ (cl cs χ l) (ω b - ω a) = Real.sqrt 2 • ω c - ω b
      rw [map_sub, b0 l (by omega), a1 l (by omega)]; abel
    · show ϱ (cl cs χ l) (Real.sqrt 2 • ω c - ω b) = ω b + Real.sqrt 2 • ω d - Real.sqrt 2 • ω c
      rw [map_sub, map_smul, c0 l (by omega), b1 l (by omega), smul_sub, smul_add, smul_smul, r2, two_smul]; abel
    · show ϱ (cl cs χ l) (ω b + Real.sqrt 2 • ω d - Real.sqrt 2 • ω c) = ω a - ω b + Real.sqrt 2 • ω c - Real.sqrt 2 • ω d
      rw [map_sub, map_add, map_smul, map_smul, b0 l (by omega), c1 l (by omega), d0 l (by omega), smul_sub]; abel
    · show ϱ (cl cs χ l) (ω a - ω b + Real.sqrt 2 • ω c - Real.sqrt 2 • ω d) = (2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c
      rw [map_sub, map_add, map_sub, map_smul, map_smul, a0 l (by omega), b1 l (by omega), c0 l (by omega), d1 l (by omega), smul_sub, smul_add, smul_smul, r2, two_smul]; abel
  refine ⟨rfl, fun j h1 h2 l hl => ?_⟩
  rcases Nat.lt_trichotomy j 6 with h | rfl | h
  · unfold epsF; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact S j h1 (by omega) l hl
  · show ϱ (cl cs χ l) ((2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c) = -((2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c)
    rw [map_sub, map_sub, map_smul, map_smul, b0 l (by omega), a1 l (by omega), c1 l (by omega)]
    simp only [two_smul]; abel
  · unfold epsF
    rw [ite_eq_right (by omega), ite_eq_right (by omega), map_neg, show 13 - j = (13 - (j + 1)) + 1 by omega, ← S (13 - (j + 1)) (by omega) (by omega) l (by omega), cl_cl]

variable (hM : IsIrreducible M) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
  {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hM hω hk hF in
/-- the two inequalities at an end of the diagram -/
theorem Quad.ineqs (Q : Quad cs χ ω a b c d) (ho : χ.order = 12) :
    ht F ω b ≤ (4 * Real.cos (ang χ) - 2) * ht F ω a ∧
      Real.cos (ang χ) * (Real.sqrt 2 * ht F ω c + ht F ω a) + Real.sin (ang χ) * ht F ω a ≤ 2 * ht F ω b := by
  have hb : bit χ a ≤ 1 := by unfold bit; split_ifs <;> omega
  have q1 := Q.ab
  have q2 := Q.bc
  have C := Q.chain hω
  constructor
  · have C' : Chain cs χ ω a (epsF ω a b c d) χ.order := by rw [ho]; exact C
    have hlast : ω a = -epsF ω a b c d χ.order := by rw [ho]; show ω a = - -ω a; rw [neg_neg]
    have I := arm_ineq cs χ hM hω hk hF C' hlast (by omega) 1 le_rfl (by omega) a b b 0 1 le_rfl zero_le_one (by omega) (by omega) (by omega)
      (by show ω a = _; rw [zero_smul, sub_zero]) (by show ω b - ω a = _; rw [one_smul]) (by rw [Q.ra]; show _ = ω a - (ω b - ω a); rw [two_smul]; abel)
      (fun _ => ⟨by omega, by
        show F16.CoxeterMatrix.geometricForm M (ω b - ω a) (ω a - (Real.sqrt 2 • ω c - ω b)) = 0
        have e : ω a - (Real.sqrt 2 • ω c - ω b) = (2 : ℝ) • simpleRoot a + (2 : ℝ) • simpleRoot b := by rw [Q.ra, Q.rb]; simp only [two_smul]; abel
        rw [e, map_add, map_smul, map_smul, F16.Glue.geometricForm_comm, F16.Glue.geometricForm_comm _ (simpleRoot b), map_sub, map_sub, hω, hω, hω, hω, ite_eq_right Q.nab, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right Q.nab.symm]
        norm_num⟩) (fun h => absurd h (by omega))
    have hs : 0 < Real.sin (ang χ) := by have := sin_pos_ang (χ := χ) 1 le_rfl (by omega); rwa [Nat.cast_one, one_mul] at this
    push_cast at I
    rw [show ((1 : ℝ) + 1) * ang χ = 2 * ang χ by ring, Real.sin_two_mul, zero_mul, mul_zero, zero_add, one_mul, one_mul] at I
    have I' : Real.sin (ang χ) * ht F ω b ≤ Real.sin (ang χ) * ((4 * Real.cos (ang χ) - 2) * ht F ω a) := by linarith
    exact le_of_mul_le_mul_left I' hs
  · obtain ⟨e, he⟩ : ∃ e, e = bit χ a := ⟨_, rfl⟩
    have d1 := C.down 0 6 (by omega) e (by omega)
    have d2 : ϱ (xw cs χ (e + 6)) (-((2 : ℝ) • ω b - ω a - Real.sqrt 2 • ω c)) = ϱ (xw cs χ e) (ω a) := d1
    have I := mid_ineq cs χ hM hω hk hF (κ := Bool) (κ' := Unit) e (e + 6) (by omega) (by omega) (by omega) (ϱ (xw cs χ (e + 6) * cs.simple b) (ω b)) (ϱ (xw cs χ (e + 6)) (ω b))
      (fun i => if i then a else c) (fun i => if i then 1 else Real.sqrt 2) (fun _ => a) (fun _ => 1)
      (by rintro (_ | _); exacts [by show bit χ c = _; omega, by show bit χ a = _; omega]) (fun _ => he.symm)
      (by rintro (_ | _); exacts [Real.sqrt_nonneg _, zero_le_one]) (fun _ => zero_le_one)
      (by
        rw [← refl_wt cs hω, Q.rb, Fintype.sum_bool]
        show _ = (1 : ℝ) • ϱ (xw cs χ (e + 6)) (ω a) + Real.sqrt 2 • ϱ (xw cs χ (e + 6)) (ω c)
        rw [one_smul, ← map_smul, ← map_add, ← map_add, two_smul]; congr 1; abel)
      (by
        rw [← refl_wt cs hω, Q.rb, Fintype.sum_unique, one_smul, ← d2, ← map_sub]; congr 1; abel)
    rw [F_ht cs χ hF, F_ht cs χ hF, Fintype.sum_bool, Fintype.sum_unique] at I
    simp only [ite_true, one_mul] at I
    have I' : Real.cos (ang χ) * (ht F ω a + Real.sqrt 2 * ht F ω c) + Real.sin (ang χ) * ht F ω a ≤ ht F ω b + ht F ω b := I
    linarith

include hM hω hk hF in
/-- **the diagram is `a - b = c - d` and `h = 12`**: every symmetric convex function that is linear on the cones is zero at the fundamental weights -/
theorem zero_quad (Q : Quad cs χ ω a b c d) (hbd : b ≠ d) (hcd : c ≠ d) (ho : χ.order = 12) : F (ω a, 0) = 0 ∧ F (ω b, 0) = 0 ∧ F (ω c, 0) = 0 ∧ F (ω d, 0) = 0 := by
  have I1 := Q.ineqs hω hM hk hF ho
  have I2 := (Q.rev hbd hcd).ineqs hω hM hk hF ho
  have na := nonneg cs χ hM hω hk hF (ω a, 0)
  have nb := nonneg cs χ hM hω hk hF (ω b, 0)
  have nc := nonneg cs χ hM hω hk hF (ω c, 0)
  have nd := nonneg cs χ hM hω hk hF (ω d, 0)
  have hL : (14 : ℝ) * ang χ = Real.pi := by rw [← ang_mul χ, ho]; push_cast; ring
  unfold ht at I1 I2
  have E := endF hL (S := F (ω b, 0) + F (ω c, 0)) (T := F (ω a, 0) + F (ω d, 0)) (add_nonneg nb nc) (add_nonneg na nd) (by linarith [I1.1, I2.1]) (by linarith [I1.2, I2.2])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [E.1, E.2]

end Quad

namespace TF

theorem irr : F16.IsIrreducible CoxeterMatrix.F₄ :=
  RowBase.irr_of (0 : Fin 4) (fun i => ⟨(i : ℕ) - 1, by omega⟩) (fun i => i) fun i hi => by
    revert i; decide

theorem c12 : 4 * Real.cos (Real.pi / 12) ^ 2 = 1 + 2 * Real.sqrt 2 * Real.cos (Real.pi / 12) := by
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : Real.cos (Real.pi / 12) = Real.sqrt 2 * (1 + Real.sqrt 3) / 4 := by
    rw [show Real.pi / 12 = Real.pi / 3 - Real.pi / 4 by ring, Real.cos_sub, Real.cos_pi_div_three, Real.cos_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_four]; ring
  rw [e]
  linear_combination (1 / 4 * (1 + Real.sqrt 3) ^ 2 - 1 / 2 * (1 + Real.sqrt 3)) * r2 + 1 / 2 * r3

theorem m01 : CoxeterMatrix.F₄ 0 1 = 3 := rfl
theorem m02 : CoxeterMatrix.F₄ 0 2 = 2 := rfl
theorem m03 : CoxeterMatrix.F₄ 0 3 = 2 := rfl
theorem m10 : CoxeterMatrix.F₄ 1 0 = 3 := rfl
theorem m12 : CoxeterMatrix.F₄ 1 2 = 4 := rfl
theorem m13 : CoxeterMatrix.F₄ 1 3 = 2 := rfl
theorem m20 : CoxeterMatrix.F₄ 2 0 = 2 := rfl
theorem m21 : CoxeterMatrix.F₄ 2 1 = 4 := rfl
theorem m23 : CoxeterMatrix.F₄ 2 3 = 3 := rfl
theorem m30 : CoxeterMatrix.F₄ 3 0 = 2 := rfl
theorem m31 : CoxeterMatrix.F₄ 3 1 = 2 := rfl
theorem m32 : CoxeterMatrix.F₄ 3 2 = 3 := rfl

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.F₄ W) (χ : Bicolouring cs)

theorem order : χ.order = 12 := by
  have hπ := Real.pi_pos
  have hC : 0 < Real.cos (Real.pi / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := c12
  refine RowBase.order_eq cs irr χ 12 ![1, 2 * Real.cos (Real.pi / 12), 2 * Real.cos (Real.pi / 12), 1] (fun i => ?_) ?_
  · fin_cases i <;> simp <;> positivity
  · funext i
    show ∑ j, F9.cosMatrix CoxeterMatrix.F₄ i j * _ = Real.cos (Real.pi / ((12 : ℕ) : ℝ)) * _
    rw [Fin.sum_univ_four]
    simp only [F9.Plane.cosMatrix_apply]
    push_cast
    fin_cases i <;> simp [m01, m02, m03, m10, m12, m13, m20, m21, m23, m30, m31, m32] <;> nlinarith [h]

theorem quad {ω : Fin 4 → Fin 4 →₀ ℝ} (hω : IsFundamentalWeights CoxeterMatrix.F₄ ω) : Quad cs χ ω 0 1 2 3 where
  ra := vec_ext cs hω fun i => by
    rw [map_smul, smul_eq_mul, form2, map_sub, map_smul, smul_eq_mul, hω, hω]
    fin_cases i <;> simp [m10, m20, m30]
  rb := vec_ext cs hω fun i => by
    rw [map_smul, smul_eq_mul, form2, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hω, hω, hω]
    fin_cases i <;> simp [m01, m21, m31]; ring
  rc := vec_ext cs hω fun i => by
    rw [map_smul, smul_eq_mul, form2, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hω, hω, hω]
    fin_cases i <;> simp [m02, m12, m32]; ring
  rd := vec_ext cs hω fun i => by
    rw [map_smul, smul_eq_mul, form2, map_sub, map_smul, smul_eq_mul, hω, hω]
    fin_cases i <;> simp [m03, m13, m23]
  ab := bit_adj χ (by decide) (by rw [m01]; decide)
  bc := bit_adj χ (by decide) (by rw [m12]; decide)
  cd := bit_adj χ (by decide) (by rw [m23]; decide)
  nab := by decide
  nac := by decide
  nbc := by decide

theorem rigid : IsRigid CoxeterMatrix.F₄ := by
  refine rigid_of_zero irr fun W _ _ cs χ ω hω k hk F hF i => ?_
  have h := zero_quad hω irr hk hF (quad cs χ hω) (by decide) (by decide) (order cs χ)
  fin_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]

end TF

/-! ## The chain of every node, and the levels of the roots -/

section Gen
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {cs} in
theorem bit_le (i : B) : bit χ i ≤ 1 := by unfold bit; split_ifs <;> omega

theorem cl_mod {l l' : ℕ} (h : l % 2 = l' % 2) : cl cs χ l = cl cs χ l' := by unfold cl; rw [h]

/-- the chain of the node `a` -/
noncomputable def chn (ω : B → B →₀ ℝ) (a : B) : ℕ → B →₀ ℝ
  | 0 => ω a
  | j + 1 => ϱ (cl cs χ (bit χ a + j + 1)) (chn ω a j)

variable {cs χ} (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem chn_chain (a : B) (N : ℕ) : Chain cs χ ω a (chn cs χ ω a) N := by
  have hb := bit_le χ a
  refine ⟨cl_ne cs χ hω (i := a) (l := bit χ a + 0 + 1) (by omega), fun j h1 _ l hl => ?_⟩
  rw [cl_mod cs χ (l' := bit χ a + j + 1) hl]; rfl

theorem chn_alt (a : B) (j : ℕ) : chn cs χ ω a j = ϱ (F16.altProd (cl cs χ (bit χ a + j)) (cl cs χ (bit χ a + j + 1)) j) (ω a) := by
  induction j with
  | zero => show ω a = ϱ 1 (ω a); rw [F16.Glue.geometricRepresentation_one_apply]
  | succ j ih =>
    show ϱ (cl cs χ (bit χ a + j + 1)) (chn cs χ ω a j) = ϱ (cl cs χ (bit χ a + (j + 1)) * F16.altProd (cl cs χ (bit χ a + (j + 1) + 1)) (cl cs χ (bit χ a + (j + 1))) j) (ω a)
    rw [F16.Glue.geometricRepresentation_mul_apply, ih, cl_mod cs χ (l := bit χ a + (j + 1) + 1) (l' := bit χ a + j) (by omega)]; rfl

include hM hω in
/-- the chain of `a` ends with the negative of a fundamental weight -/
theorem chn_last (a : B) : ∃ a', ω a' = -chn cs χ ω a χ.order ∧ (bit χ a + bit χ a' + χ.order) % 2 = 0 := by
  have hb := bit_le χ a
  have aw : χ.AWWord := (F16.Glue.awWord_iff_F9 χ).2 (F9.lemmaAW_word cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ))
  have key : ∀ l, F16.altProd (cl cs χ l) (cl cs χ (l + 1)) χ.order = F16.longest cs Set.univ := fun l => by
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · rw [cl_mod cs χ (l' := 0) h, cl_mod cs χ (l := l + 1) (l' := 1) (by omega)]; exact aw.2
    · rw [cl_mod cs χ (l' := 1) h, cl_mod cs χ (l := l + 1) (l' := 0) (by omega)]; exact aw.1
  have hl := F59.BaseApi.longest_fundWt cs hω a
  have e1 : chn cs χ ω a χ.order = -ω (F16.opp cs Set.univ a) := by rw [chn_alt, key, hl]
  refine ⟨F16.opp cs Set.univ a, by rw [e1, neg_neg], ?_⟩
  -- the next class product fixes the last vector
  have e2 : ϱ (cl cs χ (bit χ a + χ.order + 1)) (chn cs χ ω a χ.order) = chn cs χ ω a χ.order := by
    show chn cs χ ω a (χ.order + 1) = _
    rw [chn_alt, chn_alt, key]
    show ϱ (F16.altProd (cl cs χ (bit χ a + (χ.order + 1))) (cl cs χ (bit χ a + (χ.order + 1) + 1)) (χ.order + 1)) (ω a) = _
    have h3 : ∀ (x y : W) (n : ℕ), F16.altProd x y (n + 1) = F16.altProd x y n * (if n % 2 = 0 then x else y) := by
      intro x y n
      induction n generalizing x y with
      | zero => show x * 1 = 1 * x; rw [mul_one, one_mul]
      | succ n ih =>
        show x * F16.altProd y x (n + 1) = (x * F16.altProd y x n) * _
        rw [ih, mul_assoc]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [ite_eq_left h, ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [h3, F16.Glue.geometricRepresentation_mul_apply, key]
    congr 1
    split_ifs
    · exact cl_ne cs χ hω (by omega)
    · exact cl_ne cs χ hω (by omega)
  rw [e1, map_neg, neg_inj] at e2
  by_contra h
  have hb' := bit_le χ (F16.opp cs Set.univ a)
  rw [cl_eq cs χ hω (by omega), sub_eq_self] at e2
  exact F16.Glue.simpleRoot_ne_zero _ ((smul_eq_zero.1 e2).resolve_left two_ne_zero)

include hM hω in
/-- each root is, up to the sign, the root of a place -/
theorem root_level (g : W) (i₀ : B) : ∃ t, t ≤ χ.order + 1 ∧ ∃ i, bit χ i = t % 2 ∧ (ϱ g (simpleRoot i₀) = ϱ (xw cs χ t) (simpleRoot i) ∨ ϱ g (simpleRoot i₀) = -ϱ (xw cs χ t) (simpleRoot i)) := by
  have lv : ∀ t, t ≤ χ.order + 1 → ∀ b ∈ lev χ t, ∃ m i, 2 * m + bit χ i = t ∧ b = lab cs χ m i := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht b hb
      rcases Nat.lt_or_ge t 2 with h | h
      · interval_cases t
        · unfold lev at hb
          simp only [Nat.zero_mod, ite_true, Nat.zero_div, Function.iterate_zero, Set.image_id] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          exact ⟨0, j, by unfold bit; simp [hj], by rw [lab_zero]; simp [hj]⟩
        · unfold lev at hb
          simp only [show 1 % 2 = 1 from rfl, one_ne_zero, ite_false, show 1 / 2 = 0 from rfl, Function.iterate_zero, Set.image_id] at hb
          obtain ⟨j, hj, rfl⟩ := hb
          exact ⟨0, j, by unfold bit; simp [hj], by rw [lab_zero]; simp [hj]⟩
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        obtain ⟨m, i, h1, h2⟩ := ih s (by omega) (by omega) _ ((HXT42.lev_add_two cs hM χ (by omega) b).1 hb)
        refine ⟨m + 1, i, by omega, ?_⟩
        rw [lab_succ, ← h2, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have pos : ∀ (g : W) (i₀ : B), IsNonneg (ϱ g (simpleRoot i₀)) → ∃ t, t ≤ χ.order + 1 ∧ ∃ i, bit χ i = t % 2 ∧ ϱ g (simpleRoot i₀) = ϱ (xw cs χ t) (simpleRoot i) := fun g i₀ h => by
    have h1 : ϱ g (simpleRoot i₀) ∈ aPos cs := (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨⟨g, i₀, rfl⟩, h⟩)
    obtain ⟨t, ⟨ht, h2⟩, -⟩ := (F44.OptApi.levelsL1_at cs hM χ).2.1 _ h1
    obtain ⟨m, i, h3, h4⟩ := lv t ht _ h2
    have hb := bit_le χ i
    refine ⟨t, ht, i, by omega, ?_⟩
    rw [h4, ← lab_xw cs χ hω (l := t) (by omega), show t / 2 = m by omega]
  rcases lt_or_ge (cs.length g) (cs.length (g * cs.simple i₀)) with h | h
  · obtain ⟨t, ht, i, h1, h2⟩ := pos g i₀ (F16.Glue.nonneg_of_length_lt cs g i₀ h)
    exact ⟨t, ht, i, h1, Or.inl h2⟩
  · have h' : cs.length (g * cs.simple i₀) < cs.length (g * cs.simple i₀ * cs.simple i₀) := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      exact lt_of_le_of_ne h (cs.length_mul_simple_ne g i₀)
    obtain ⟨t, ht, i, h1, h2⟩ := pos (g * cs.simple i₀) i₀ (F16.Glue.nonneg_of_length_lt cs _ i₀ h')
    refine ⟨t, ht, i, h1, Or.inr ?_⟩
    rw [← h2, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul, sub_add_cancel_left, map_neg, neg_neg]

/-! ## The Perron vector -/

variable (cs χ) in
include hM in
theorem perron : ∃ v : B → ℝ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i := by
  obtain ⟨v, hv, hv', -⟩ := F9.lemmaAW_perron cs ((F16.Glue.isIrreducible_iff_F9 M).mp hM) (F16.Glue.toF9 χ)
  rw [← F16.Glue.order_eq_F9] at hv'
  exact ⟨v, hv, fun i => congrFun hv' i⟩

variable {v : B → ℝ} {C : ℝ} (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = C * v i)

include hω he in
/-- a linear function with the value `v_i A` at the weights of one colour and `v_i A'` at the weights of the other colour -/
theorem per_root (L : (B →₀ ℝ) →ₗ[ℝ] ℝ) (A : ℕ → ℝ) (hL : ∀ j, L (ω j) = v j * A (bit χ j)) (i : B) :
    L ((2 : ℝ) • simpleRoot i) = 2 * v i * (A (bit χ i) - C * A (1 - bit χ i)) := by
  have e : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) ((2 : ℝ) • simpleRoot i) * L (ω j) =
      (if j = i then 2 * v i * A (bit χ i) else 0) - 2 * A (1 - bit χ i) * (F9.cosMatrix M i j * v j) := fun j => by
    rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, form2, hL, F9.Plane.cosMatrix_apply]
    by_cases h : j = i
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, M.diagonal]; simp; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      by_cases h2 : M i j = 2
      · rw [h2]; push_cast; rw [Real.cos_pi_div_two]; ring
      · have := bit_adj χ (Ne.symm h) h2
        rw [show bit χ j = 1 - bit χ i by omega]; ring
  conv_lhs => rw [expand cs hω ((2 : ℝ) • simpleRoot i), map_sum]
  simp only [map_smul L, smul_eq_mul, e]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum, he]; ring

/-- the linear function with the values `u i` at the fundamental weights -/
noncomputable def fn (M : CoxeterMatrix B) (u : B → ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ := ∑ j, u j • F16.CoxeterMatrix.geometricForm M (simpleRoot j)

include hω in
theorem fn_wt (u : B → ℝ) (i : B) : fn M u (ω i) = u i := by
  unfold fn
  rw [LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [LinearMap.smul_apply, hω, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hj; rw [LinearMap.smul_apply, hω, ite_eq_right hj, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

include hω he in
/-- **the Perron function on the orbits**: its values at the vectors of the places are `v_i a_t` with `a_(t+2) = 2 C a_(t+1) - a_t` -/
theorem fn_seq {a : ℕ → ℝ} (ha : ∀ t, a (t + 2) = 2 * C * a (t + 1) - a t) (t : ℕ) : ∀ i,
    fn M (fun j => v j * a (2 - bit χ j)) (ϱ (xw cs χ t) (ω i)) = v i * (if bit χ i = t % 2 then a t else a (t + 1)) := by
  set L := fn M (fun j => v j * a (2 - bit χ j)) with hL
  have h0 : ∀ i, L (ω i) = v i * a (2 - bit χ i) := fun i => fn_wt hω _ i
  induction t with
  | zero =>
    intro i
    have hx : xw cs χ 0 = cl cs χ 0 := by
      have h1 := xw_one cs χ
      have h2 : xw cs χ 1 = xw cs χ 0 * cl cs χ 0 := rfl
      rw [h1] at h2
      have h3 : cl cs χ 0 * cl cs χ 0 = 1 := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun x => by
        rw [F16.Glue.geometricRepresentation_mul_apply, cl_cl, F16.Glue.geometricRepresentation_one_apply])
      exact (mul_right_cancel (h3.trans h2)).symm
    rw [hx]
    have hb := bit_le χ i
    by_cases h : bit χ i = 0 % 2
    · rw [ite_eq_left h, cl_eq cs χ hω h, map_sub, h0, per_root hω he L (fun b => a (2 - b)) h0, show bit χ i = 0 from h, ha 0]; ring_nf
    · rw [ite_eq_right h, cl_ne cs χ hω h, h0, show bit χ i = 1 by omega]
  | succ t ih =>
    intro i
    have hb := bit_le χ i
    rw [xw_succ]
    by_cases h : bit χ i = t % 2
    · rw [ite_eq_right (show ¬bit χ i = (t + 1) % 2 by omega), cl_eq cs χ hω h, map_sub, map_sub, ih, ite_eq_left h]
      have := per_root hω he (L ∘ₗ ϱ (xw cs χ t)) (fun b => if b = t % 2 then a t else a (t + 1)) (fun j => ih j) i
      rw [LinearMap.comp_apply] at this
      rw [this, ite_eq_left h, ite_eq_right (by omega), ha t]; ring
    · rw [ite_eq_left (show bit χ i = (t + 1) % 2 by omega), cl_ne cs χ hω h, ih, ite_eq_right h]

end Gen

/-! ## Real numbers for the diagrams with a branch node -/

section Num2

/-- a linear recursion of the Perron vector on an arm -/
theorem arm_sin {y : ℕ → ℝ} {ψ : ℝ} {r : ℕ} (y0 : y 0 = 0) (hy : ∀ j, 1 ≤ j → j ≤ r → y (j - 1) + y (j + 1) = 2 * Real.cos ψ * y j) :
    ∀ j, j ≤ r → y j * Real.sin ψ = y 1 * Real.sin ((j : ℝ) * ψ) ∧ y (j + 1) * Real.sin ψ = y 1 * Real.sin (((j : ℝ) + 1) * ψ) := by
  intro j
  induction j with
  | zero => intro _; simp [y0]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hy (j + 1) (by omega) hj
    rw [show j + 1 - 1 = j by omega] at h2
    have h3 := sin_trig ψ ((j : ℝ) + 1)
    rw [show ((j : ℝ) + 1 - 1) = j by ring] at h3
    push_cast
    refine ⟨h1.2, ?_⟩
    linear_combination Real.sin ψ * h2 - h1.1 + 2 * Real.cos ψ * h1.2 - y 1 * h3

/-- the length of an arm: if the Perron vector still grows after the end of the arm, the arm is short -/
theorem arm_len {y : ℕ → ℝ} {h r : ℕ} (hh : 2 ≤ h) (y0 : y 0 = 0) (hy : ∀ j, 1 ≤ j → j ≤ r → y (j - 1) + y (j + 1) = 2 * Real.cos (Real.pi / h) * y j)
    (pos : ∀ j, 1 ≤ j → j ≤ r + 1 → 0 < y j) (hr : 1 ≤ r) (hlast : y r ≤ Real.cos (Real.pi / h) * y (r + 1)) : 2 * r + 2 ≤ h := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hπ := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / h := ⟨_, rfl⟩
  rw [← hψ] at hy hlast
  have hψh : (h : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have ψ0 : 0 < ψ := by rw [hψ]; positivity
  have ψ1 : ψ ≤ Real.pi / 2 := by nlinarith
  have s0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by linarith)
  have S := arm_sin y0 hy
  have y1 := pos 1 le_rfl (by omega)
  have sp : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → 0 < Real.sin ((j : ℝ) * ψ) := fun j h1 h2 => by
    have h3 := (S (j - 1) (by omega)).2
    rw [show j - 1 + 1 = j by omega, show ((j - 1 : ℕ) : ℝ) + 1 = j by push_cast [Nat.cast_sub h1]; ring] at h3
    exact (mul_pos_iff_of_pos_left y1).1 (h3 ▸ mul_pos (pos j h1 h2) s0)
  have lt : ∀ j : ℕ, j ≤ r + 1 → (j : ℝ) * ψ < Real.pi := fun j => by
    induction j with
    | zero => intro _; simpa using hπ
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := sp (j + 1) (by omega) hj
      by_contra h3
      have h4 : Real.sin (((j + 1 : ℕ) : ℝ) * ψ) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_
        · push_cast; linarith
        · linarith
      linarith
  have e1 := (S r le_rfl)
  have h1 : Real.sin ((r : ℝ) * ψ) ≤ Real.cos ψ * Real.sin (((r : ℝ) + 1) * ψ) := by
    refine le_of_mul_le_mul_left ?_ y1
    have := mul_le_mul_of_nonneg_right hlast s0.le
    rw [e1.1, mul_assoc, e1.2] at this
    linarith
  have h2 : 0 ≤ Real.cos (((r : ℝ) + 1) * ψ) := by
    rw [show (r : ℝ) * ψ = ((r : ℝ) + 1) * ψ - ψ by ring, Real.sin_sub] at h1
    by_contra h3
    have := mul_neg_of_neg_of_pos (not_le.1 h3) s0
    linarith
  have h3 := lt (r + 1) le_rfl
  push_cast at h3
  have h4 : ((r : ℝ) + 1) * ψ ≤ Real.pi / 2 := by
    by_contra h5
    exact absurd h2 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h5) (by linarith)))
  have h5 : 2 * ((r : ℝ) + 1) * ψ ≤ h * ψ := by rw [hψh]; linarith
  have h6 := le_of_mul_le_mul_right h5 ψ0
  have h7 : ((2 * r + 2 : ℕ) : ℝ) ≤ h := by push_cast; linarith
  exact_mod_cast h7

variable {h : ℕ} (hh : 6 ≤ h) {θ ψ : ℝ} (hθ : ((h : ℝ) + 2) * θ = Real.pi) (hψ : (h : ℝ) * ψ = Real.pi)

include hh hθ hψ in
theorem ang_facts : 0 < θ ∧ θ < ψ ∧ θ ≤ 0.3928 ∧ ψ = θ + 2 * θ / h ∧ 0 < Real.sin θ ∧ 0 < Real.cos θ ∧ Real.cos θ ≤ 1 := by
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d4
  have θ0 : 0 < θ := (mul_pos_iff_of_pos_left (show (0 : ℝ) < h + 2 by linarith)).1 (by rw [hθ]; linarith)
  have e : ψ = θ + 2 * θ / h := by field_simp; linarith
  have θ1 : θ ≤ 0.3928 := by nlinarith
  exact ⟨θ0, by rw [e]; have : 0 < 2 * θ / h := by positivity
                linarith, θ1, e, Real.sin_pos_of_pos_of_lt_pi θ0 (by linarith), Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, Real.cos_le_one θ⟩

include hh hθ hψ in
/-- the two cosines -/
theorem cos_facts : Real.cos θ ≤ 1 - θ ^ 2 / 2 + 5 / 96 * θ ^ 4 ∧ 1 - ψ ^ 2 / 2 ≤ Real.cos ψ ∧ 1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos ψ < Real.cos θ ∧ θ ^ 2 * (1 - θ ^ 2 / 4) ^ 2 ≤ Real.sin θ ^ 2 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have hπ := Real.pi_pos
  refine ⟨?_, Real.one_sub_sq_div_two_le_cos, Real.one_sub_sq_div_two_le_cos, ?_, ?_⟩
  · have := (abs_le.1 (Real.cos_bound (x := θ) (by rw [abs_of_pos θ0]; linarith))).2
    rw [abs_of_pos θ0] at this; linarith
  · refine Real.cos_lt_cos_of_nonneg_of_le_pi θ0.le ?_ h1
    nlinarith
  · have h7 := Real.sin_gt_sub_cube θ0
    have h8 : θ ^ 2 ≤ 1 := by nlinarith
    have h9 : 0 ≤ θ * (1 - θ ^ 2 / 4) := mul_nonneg θ0.le (by linarith)
    have := pow_le_pow_left₀ h9 (show θ * (1 - θ ^ 2 / 4) ≤ Real.sin θ by have := pow_pos θ0 3; linarith) 2
    linarith [mul_pow θ (1 - θ ^ 2 / 4) 2]

include hh hθ hψ in
/-- the first step -/
theorem num1 : (1 + Real.cos θ) * (Real.cos θ - Real.cos ψ) ≤ 0.82 * Real.sin θ ^ 2 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  obtain ⟨c1, c2, c3, c4, -⟩ := cos_facts hh hθ hψ
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have p := Real.sin_sq_add_cos_sq θ
  have e : ψ ≤ 4 / 3 * θ := by
    rw [h3]
    have : 2 * θ / h ≤ 2 * θ / 6 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hh'
    linarith
  have e2 : ψ ^ 2 ≤ 16 / 9 * θ ^ 2 := by nlinarith
  have q : θ ^ 2 ≤ 0.1543 := by nlinarith
  have q' : θ ^ 4 ≤ 0.1543 * θ ^ 2 := by nlinarith [sq_nonneg θ]
  have key : Real.cos θ - Real.cos ψ ≤ 0.82 * (1 - Real.cos θ) := by nlinarith [sq_nonneg θ]
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 + Real.cos θ by linarith)
  nlinarith

set_option maxHeartbeats 1000000 in
include hh hθ hψ in
/-- the other steps -/
theorem num2 (x : ℕ) (hx : 3 ≤ x) (hx' : 2 * x + 2 ≤ h) : (Real.cos θ - Real.cos ψ) * bd θ (x - 1) ≤ Real.sin θ ^ 2 * Real.sin ((x : ℝ) * θ) := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  obtain ⟨c1, c2, c3, c4, c5⟩ := cos_facts hh hθ hψ
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d4
  have hh8 : (8 : ℝ) ≤ h := by exact_mod_cast (by omega : 8 ≤ h)
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx2 : 2 * (x : ℝ) + 2 ≤ h := by exact_mod_cast hx'
  have xθ : (x : ℝ) * θ < Real.pi / 2 := by nlinarith
  have xθ0 : 0 < (x : ℝ) * θ := by positivity
  have S0 : 0 < Real.sin ((x : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi xθ0 (by linarith)
  have C0 : 0 < Real.cos ((x : ℝ) * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, xθ⟩
  have C1 := Real.cos_le_one ((x : ℝ) * θ)
  have mono : Real.sin θ ≤ Real.sin ((x : ℝ) * θ) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) xθ.le (by nlinarith)
  have b : bd θ (x - 1) = (1 + 2 * Real.cos θ) * Real.cos θ * Real.sin ((x : ℝ) * θ) - Real.sin θ * (2 * (1 + Real.cos θ) - x) * Real.cos ((x : ℝ) * θ) := by
    unfold bd; rw [show ((x - 1 : ℕ) : ℝ) + 1 = x by push_cast [Nat.cast_sub (show 1 ≤ x by omega)]; ring]
  have b3 : (1 + 2 * Real.cos θ) * Real.cos θ * Real.sin ((x : ℝ) * θ) ≤ 3 * Real.sin ((x : ℝ) * θ) := mul_le_mul_of_nonneg_right (by nlinarith) S0.le
  have d0 : 0 ≤ Real.cos θ - Real.cos ψ := by linarith
  have hinv : 1 / (h : ℝ) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hh8
  have hi0 : 0 < 1 / (h : ℝ) := by positivity
  have e : ψ ^ 2 / 2 - θ ^ 2 / 2 = θ ^ 2 * (2 * (1 / h) + 2 * (1 / h) ^ 2) := by rw [h3]; field_simp; ring
  have θ2 : 0 < θ ^ 2 := by positivity
  have zb : ∀ z z0 : ℝ, 0 ≤ z → z ≤ z0 → ∀ {b : ℝ}, 2 * z0 + 2 * z0 ^ 2 ≤ b → 2 * z + 2 * z ^ 2 ≤ b := fun z z0 h1 h2 b h3 => by
    have := pow_le_pow_left₀ h1 h2 2; linarith
  have t1 : θ ≤ 0.31416 := by
    have : 10 * θ ≤ ((h : ℝ) + 2) * θ := mul_le_mul_of_nonneg_right (by linarith) θ0.le
    linarith
  have q : θ ^ 2 ≤ 0.0988 := by
    have := pow_le_pow_left₀ θ0.le t1 2; norm_num at this ⊢; linarith
  have q' : θ ^ 4 ≤ 0.0988 * θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right q θ2.le; linarith [show θ ^ 4 = θ ^ 2 * θ ^ 2 by ring]
  have s1 : 0.95 * θ ^ 2 ≤ Real.sin θ ^ 2 := by
    have u : (0.95 : ℝ) ≤ (1 - θ ^ 2 / 4) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (show (0.9753 : ℝ) ≤ 1 - θ ^ 2 / 4 by linarith) 2
      norm_num at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left u θ2.le
    linarith
  rcases Nat.lt_or_ge x 5 with h7 | h7
  · have hx4 : (x : ℝ) ≤ 4 := by exact_mod_cast (by omega : x ≤ 4)
    have b4 : bd θ (x - 1) ≤ 3.1 * Real.sin ((x : ℝ) * θ) := by
      have g1 : Real.sin θ * (x - 2 * (1 + Real.cos θ)) * Real.cos ((x : ℝ) * θ) ≤ Real.sin θ * 0.0988 * Real.cos ((x : ℝ) * θ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (x : ℝ) - 2 * (1 + Real.cos θ) ≤ 0.0988 by linarith) h4.le) C0.le
      have g2 : Real.sin θ * 0.0988 * Real.cos ((x : ℝ) * θ) ≤ Real.sin θ * 0.0988 * 1 := mul_le_mul_of_nonneg_left C1 (by positivity)
      rw [b]; linarith
    have d1 : Real.cos θ - Real.cos ψ ≤ 0.2865 * θ ^ 2 := by
      have u : 2 * (1 / (h : ℝ)) + 2 * (1 / (h : ℝ)) ^ 2 ≤ 0.28125 := zb _ _ hi0.le hinv (by norm_num)
      have := mul_le_mul_of_nonneg_left u θ2.le
      linarith
    calc (Real.cos θ - Real.cos ψ) * bd θ (x - 1) ≤ (Real.cos θ - Real.cos ψ) * (3.1 * Real.sin ((x : ℝ) * θ)) := mul_le_mul_of_nonneg_left b4 d0
      _ ≤ 0.2865 * θ ^ 2 * (3.1 * Real.sin ((x : ℝ) * θ)) := mul_le_mul_of_nonneg_right d1 (by positivity)
      _ = 0.88815 * θ ^ 2 * Real.sin ((x : ℝ) * θ) := by ring
      _ ≤ Real.sin θ ^ 2 * Real.sin ((x : ℝ) * θ) := mul_le_mul_of_nonneg_right (by linarith) S0.le
  · have hh12 : (12 : ℝ) ≤ h := by exact_mod_cast (by omega : 12 ≤ h)
    have hinv' : 1 / (h : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hh12
    have b4 : bd θ (x - 1) ≤ 4 * Real.sin ((x : ℝ) * θ) := by
      have g1 : (x : ℝ) * θ * Real.cos ((x : ℝ) * θ) ≤ Real.sin ((x : ℝ) * θ) := by
        have := (Real.lt_tan xθ0 xθ).le
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ C0] at this; exact this
      have g2 : Real.sin θ * x * Real.cos ((x : ℝ) * θ) ≤ (x : ℝ) * θ * Real.cos ((x : ℝ) * θ) :=
        mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.sin_lt θ0).le (by linarith)) C0.le
      have g3 : 0 ≤ Real.sin θ * (2 * (1 + Real.cos θ)) * Real.cos ((x : ℝ) * θ) := by positivity
      rw [b]; linarith
    have d1 : Real.cos θ - Real.cos ψ ≤ 0.19 * θ ^ 2 := by
      have u : 2 * (1 / (h : ℝ)) + 2 * (1 / (h : ℝ)) ^ 2 ≤ 0.1806 := zb _ _ hi0.le hinv' (by norm_num)
      have := mul_le_mul_of_nonneg_left u θ2.le
      linarith
    calc (Real.cos θ - Real.cos ψ) * bd θ (x - 1) ≤ (Real.cos θ - Real.cos ψ) * (4 * Real.sin ((x : ℝ) * θ)) := mul_le_mul_of_nonneg_left b4 d0
      _ ≤ 0.19 * θ ^ 2 * (4 * Real.sin ((x : ℝ) * θ)) := mul_le_mul_of_nonneg_right d1 (by positivity)
      _ = 0.76 * θ ^ 2 * Real.sin ((x : ℝ) * θ) := by ring
      _ ≤ Real.sin θ ^ 2 * Real.sin ((x : ℝ) * θ) := mul_le_mul_of_nonneg_right (by linarith) S0.le

include hh hθ hψ in
/-- the last step -/
theorem num3 : 2 < 2 * Real.cos θ * Real.cos ψ + 2 * Real.sin θ * Real.sin ψ + 0.54 * Real.cos θ * Real.sin θ ^ 2 * Real.sin ψ ^ 2 := by
  obtain ⟨θ0, h1, h2, h3, h4, h5, h6⟩ := ang_facts hh hθ hψ
  obtain ⟨c1, c2, c3, c4, c5⟩ := cos_facts hh hθ hψ
  have hπ := Real.pi_pos
  have hh' : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have hi0 : 0 < 1 / (h : ℝ) := by positivity
  have hi1 : 1 / (h : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hh'
  have ψe : ψ = Real.pi * (1 / h) := by rw [← hψ]; field_simp
  -- `sin ψ ≥ 3 / h`
  have s3 : 3 * (1 / (h : ℝ)) ≤ Real.sin ψ := by
    have cc := (strictConcaveOn_sin_Icc.concaveOn).2 (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, hπ.le⟩) (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith⟩)
      (show 0 ≤ 1 - 6 * (1 / (h : ℝ)) by linarith) (show 0 ≤ 6 * (1 / (h : ℝ)) by positivity) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add, Real.sin_pi_div_six] at cc
    rw [show 6 * (1 / (h : ℝ)) * (Real.pi / 6) = ψ by rw [ψe]; ring] at cc
    linarith
  have s4 : 9 * (1 / (h : ℝ)) ^ 2 ≤ Real.sin ψ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) s3 2; nlinarith
  have d : 1 - (2 * θ * (1 / h)) ^ 2 / 2 ≤ Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ := by
    have := Real.one_sub_sq_div_two_le_cos (x := ψ - θ)
    rw [Real.cos_sub, show ψ - θ = 2 * θ * (1 / h) by rw [h3]; ring] at this
    linarith
  have q : θ ^ 2 ≤ 0.1543 := by nlinarith
  have θ2 : 0 < θ ^ 2 := by positivity
  have u1 : 0.9228 ≤ Real.cos θ := by linarith
  have u2 : 0.924 * θ ^ 2 ≤ Real.sin θ ^ 2 := by
    have u : (0.924 : ℝ) ≤ (1 - θ ^ 2 / 4) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left u θ2.le
    linarith
  have u3 : 0.9228 * (0.924 * θ ^ 2) * (9 * (1 / (h : ℝ)) ^ 2) ≤ Real.cos θ * Real.sin θ ^ 2 * Real.sin ψ ^ 2 :=
    mul_le_mul (mul_le_mul u1 u2 (by positivity) h5.le) s4 (by positivity) (by positivity)
  have u4 : 0 < θ ^ 2 * (1 / (h : ℝ)) ^ 2 := by positivity
  nlinarith

end Num2

/-! ## The heights along an arm against the Perron vector -/

/-- with the Perron vector `y` on the arm, the quotients of the heights by the entries of `y` decrease along the arm, with a gap -/
theorem cmpT {θ C : ℝ} {r : ℕ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) (hC : C ≤ Real.cos θ) (hS : ∀ j : ℕ, 1 ≤ j → j ≤ r + 1 → 0 < Real.sin ((j : ℝ) * θ))
    {y : ℕ → ℝ} (y0 : y 0 = 0) (hy : ∀ j, 1 ≤ j → j + 1 ≤ r → y (j - 1) + y (j + 1) = 2 * C * y j) (pos : ∀ j, 1 ≤ j → j ≤ r → 0 < y j)
    (h : ℕ → ℝ) (h1 : 0 ≤ h 1) (hb : ∀ k, k + 1 ≤ r → bdK θ * h (k + 1) - bd θ (k + 1) * h 1 ≤ 0 ∧
      V θ k * (bdK θ * h (k + 1) - bd θ (k + 1) * h 1) ≤ V θ (k + 1) * (bdK θ * h k - bd θ k * h 1))
    (n1 : (1 + Real.cos θ) * (Real.cos θ - C) ≤ 0.82 * Real.sin θ ^ 2) (n2 : ∀ x : ℕ, 3 ≤ x → x ≤ r → (Real.cos θ - C) * bd θ (x - 1) ≤ Real.sin θ ^ 2 * Real.sin ((x : ℝ) * θ))
    (j : ℕ) (hj : 1 ≤ j) (hj' : j + 1 ≤ r) : h (j + 1) * y j + 0.18 * Real.sin θ ^ 2 * (y 1 * h 1) ≤ h j * y (j + 1) := by
  have hK : 0 < bdK θ := by unfold bdK; positivity
  have c1 := Real.cos_le_one θ
  have vp : ∀ k, k + 1 ≤ r → 0 < V θ (k + 1) := fun k hk => V_pos hc hs k fun j h1 h2 => hS j h1 (by omega)
  -- the two sums of neighbours
  have tr : ∀ j : ℕ, Real.sin (((j + 1 : ℕ) + 1 : ℝ) * θ) + Real.sin (((j - 1 : ℕ) + 1 : ℝ) * θ) = 2 * Real.cos θ * Real.sin ((j + 1 : ℝ) * θ) ∨ j = 0 := fun j => by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inr h
    · left; have := sin_trig θ ((j : ℝ) + 1); push_cast [Nat.cast_sub h]; rw [← this]; ring_nf
  have tr' : ∀ j : ℕ, 1 ≤ j → Real.cos (((j + 1 : ℕ) + 1 : ℝ) * θ) + Real.cos (((j - 1 : ℕ) + 1 : ℝ) * θ) = 2 * Real.cos θ * Real.cos ((j + 1 : ℝ) * θ) ∧
      Real.cos (((j + 1 : ℕ) + 1 : ℝ) * θ) - Real.cos (((j - 1 : ℕ) + 1 : ℝ) * θ) = -(2 * Real.sin θ * Real.sin ((j + 1 : ℝ) * θ)) := fun j h => by
    push_cast [Nat.cast_sub h]
    rw [show ((j : ℝ) + 1 + 1) * θ = (j + 1) * θ + θ by ring, show ((j : ℝ) - 1 + 1) * θ = (j + 1) * θ - θ by ring, Real.cos_add, Real.cos_sub]
    constructor <;> ring
  have sB : ∀ j : ℕ, 1 ≤ j → bd θ (j + 1) + bd θ (j - 1) = 2 * Real.cos θ * bd θ j - 2 * Real.sin θ ^ 2 * Real.sin ((j + 1 : ℝ) * θ) := fun j h => by
    have a1 := (tr j).resolve_right (by omega)
    obtain ⟨a2, a3⟩ := tr' j h
    unfold bd
    push_cast [Nat.cast_sub h] at a1 a2 a3 ⊢
    linear_combination (1 + 2 * Real.cos θ) * Real.cos θ * a1 - Real.sin θ * (2 * (1 + Real.cos θ) - (j + 1)) * a2 + Real.sin θ * a3
  have sV : ∀ j : ℕ, 1 ≤ j → V θ (j + 1) + V θ (j - 1) = 2 * Real.cos θ * V θ j + 2 * Real.sin θ ^ 2 * Real.sin ((j + 1 : ℝ) * θ) := fun j h => by
    have a1 := (tr j).resolve_right (by omega)
    obtain ⟨a2, a3⟩ := tr' j h
    unfold V
    push_cast [Nat.cast_sub h] at a1 a2 a3 ⊢
    linear_combination Real.cos θ * a1 - (j + 1) * Real.sin θ * a2 - Real.sin θ * a3
  have sp : ∀ j : ℕ, j + 1 ≤ r → 0 ≤ Real.sin ((j + 1 : ℝ) * θ) := fun j h => by have := hS (j + 1) (by omega) (by omega); push_cast at this; exact this.le
  -- the comparison of `V` with `y`
  have U : ∀ j, j + 1 ≤ r → 0 ≤ V θ (j + 1) * y j - V θ j * y (j + 1) := by
    intro j
    induction j with
    | zero => intro _; rw [y0, V_zero]; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b1 := sV (j + 1) (by omega)
      have b2 := hy (j + 1) (by omega) hj
      rw [show j + 1 - 1 = j by omega] at b1 b2
      have p1 := pos (j + 1) (by omega) (by omega)
      have p2 := sp (j + 1) hj
      have p3 := vp j (by omega)
      have e : V θ (j + 1 + 1) * y (j + 1) - V θ (j + 1) * y (j + 1 + 1) = (V θ (j + 1) * y j - V θ j * y (j + 1)) +
          y (j + 1) * (2 * (Real.cos θ - C) * V θ (j + 1) + 2 * Real.sin θ ^ 2 * Real.sin (((j + 1 : ℕ) + 1 : ℝ) * θ)) := by
        linear_combination y (j + 1) * b1 - V θ (j + 1) * b2
      rw [e]
      have q : 0 ≤ 2 * (Real.cos θ - C) * V θ (j + 1) := mul_nonneg (by linarith) p3.le
      positivity
  -- the comparison of `bd` with `y`
  have X : ∀ j, 1 ≤ j → j + 1 ≤ r → bd θ (j + 1) * y j - bd θ j * y (j + 1) ≤ -(0.72 * Real.sin θ * Real.cos θ * Real.sin θ ^ 2) * y 1 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hr
      have b1 := sB 1 le_rfl
      have b2 := hy 1 le_rfl hr
      rw [show 1 - 1 = 0 from rfl, bd_zero] at b1
      rw [show 1 - 1 = 0 from rfl, y0] at b2
      have b3 : bd θ 1 = bdK θ := bd_one θ
      have s2 : Real.sin (((1 : ℕ) + 1 : ℝ) * θ) = 2 * Real.sin θ * Real.cos θ := by rw [← Real.sin_two_mul]; push_cast; ring_nf
      rw [s2, b3] at b1
      have p1 := pos 1 le_rfl (by omega)
      have e : bd θ (1 + 1) * y 1 - bd θ 1 * y (1 + 1) = y 1 * (4 * Real.sin θ * Real.cos θ * ((1 + Real.cos θ) * (Real.cos θ - C) - Real.sin θ ^ 2)) := by
        rw [b3]; unfold bdK at b1 ⊢
        linear_combination y 1 * b1 - 2 * (1 + Real.cos θ) * Real.sin θ * Real.cos θ * b2
      rw [e]
      have q := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 4 * Real.sin θ * Real.cos θ * y 1 by positivity)
      linarith
    | succ j hj ih =>
      intro hr
      have a := ih (by omega)
      have b1 := sB (j + 1) (by omega)
      have b2 := hy (j + 1) (by omega) hr
      rw [show j + 1 - 1 = j by omega] at b1 b2
      have p1 := pos (j + 1) (by omega) (by omega)
      have n := n2 (j + 2) (by omega) hr
      rw [show j + 2 - 1 = j + 1 by omega] at n
      have e : bd θ (j + 1 + 1) * y (j + 1) - bd θ (j + 1) * y (j + 1 + 1) = (bd θ (j + 1) * y j - bd θ j * y (j + 1)) +
          2 * y (j + 1) * ((Real.cos θ - C) * bd θ (j + 1) - Real.sin θ ^ 2 * Real.sin (((j + 1 : ℕ) + 1 : ℝ) * θ)) := by
        linear_combination y (j + 1) * b1 - bd θ (j + 1) * b2
      rw [e]
      have n' : (Real.cos θ - C) * bd θ (j + 1) - Real.sin θ ^ 2 * Real.sin (((j + 1 : ℕ) + 1 : ℝ) * θ) ≤ 0 := by
        have : (((j + 2 : ℕ)) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [this] at n; linarith
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * y (j + 1) by positivity) n'
      linarith
  have u := U j hj'
  have x := mul_le_mul_of_nonneg_right (X j hj hj') h1
  have g1 : bdK θ * h j - bd θ j * h 1 ≤ 0 := by have := (hb (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this
  have g2 := (hb j hj').2
  have vj : 0 < V θ j := by have := vp (j - 1) (by omega); rwa [show j - 1 + 1 = j by omega] at this
  have p1 := pos j hj (by omega)
  have g3 : (bdK θ * h (j + 1) - bd θ (j + 1) * h 1) * y j - (bdK θ * h j - bd θ j * h 1) * y (j + 1) ≤ 0 := by
    have e1 := mul_le_mul_of_nonneg_right g2 p1.le
    have e2 := mul_nonpos_of_nonpos_of_nonneg g1 u
    have e3 : V θ j * ((bdK θ * h (j + 1) - bd θ (j + 1) * h 1) * y j - (bdK θ * h j - bd θ j * h 1) * y (j + 1)) ≤ 0 := by linarith
    by_contra hn
    exact absurd e3 (not_le.2 (mul_pos vj (not_le.1 hn)))
  have fin : bdK θ * (h (j + 1) * y j - h j * y (j + 1)) ≤ -(0.72 * Real.sin θ * Real.cos θ * Real.sin θ ^ 2) * y 1 * h 1 := by linarith
  have y1 := pos 1 le_rfl (by omega)
  have fin2 : bdK θ * (0.18 * Real.sin θ ^ 2 * (y 1 * h 1)) ≤ 0.72 * Real.sin θ * Real.cos θ * Real.sin θ ^ 2 * y 1 * h 1 := by
    have : bdK θ ≤ 4 * Real.sin θ * Real.cos θ := by
      unfold bdK
      have := mul_le_mul_of_nonneg_right (show 2 * (1 + Real.cos θ) ≤ 4 by linarith) (show 0 ≤ Real.sin θ * Real.cos θ by positivity)
      linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 0.18 * Real.sin θ ^ 2 * (y 1 * h 1) by positivity)
    linarith
  refine le_of_mul_le_mul_left ?_ hK
  linarith

/-! ## The middle root of the node with the largest Perron entry is dominant -/

section Mid
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

variable {cs χ} (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
  {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i)

include hω in
theorem cl_root {i : B} {l : ℕ} (h : bit χ i = l % 2) : ϱ (cl cs χ l) ((2 : ℝ) • simpleRoot i) = -((2 : ℝ) • simpleRoot i) := by
  have h1 := cl_cl cs χ l (ω i)
  rw [cl_eq cs χ hω h, map_sub, cl_eq cs χ hω h] at h1
  have h2 := sub_eq_iff_eq_add.1 h1
  have h3 : ϱ (cl cs χ l) ((2 : ℝ) • simpleRoot i) = (ω i - (2 : ℝ) • simpleRoot i) - ω i := by rw [h2]; abel
  rw [h3]; abel

include hM hω hv he in
theorem mid_dom {b : B} (hmax : ∀ i, i ≠ b → v i < v b) (hh : 6 ≤ χ.order) {e l : ℕ} (he1 : e ≤ 1) (hl : 2 * l = χ.order + 2 * e) (hb : bit χ b = (l + 1) % 2) :
    ∃ m : B → ℝ, (∀ d, 0 ≤ m d) ∧ (∀ d, bit χ d ≠ e → m d = 0) ∧ -ϱ (xw cs χ l) ((2 : ℝ) • simpleRoot b) = ∑ d, m d • ϱ (xw cs χ e) (ω d) ∧
      ∑ d, m d * v d = 2 * Real.sin (Real.pi / χ.order) * v b := by
  have hπ := Real.pi_pos
  have hh' : (6 : ℝ) ≤ χ.order := by exact_mod_cast hh
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / χ.order := ⟨_, rfl⟩
  rw [← hψ] at he ⊢
  have hψh : (χ.order : ℝ) * ψ = Real.pi := by rw [hψ]; field_simp
  have ψ0 : 0 < ψ := by rw [hψ]; positivity
  have ψ1 : 6 * ψ ≤ Real.pi := by rw [← hψh]; exact mul_le_mul_of_nonneg_right hh' ψ0.le
  have s0 : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi ψ0 (by linarith)
  have hvb : ∀ i, v i ≤ v b := fun i => by
    by_cases h : i = b
    · rw [h]
    · exact (hmax i h).le
  -- the Perron function
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ t, a t = Real.cos (((t : ℝ) - e) * ψ) := ⟨_, fun _ => rfl⟩
  have hrec : ∀ t, a (t + 2) = 2 * Real.cos ψ * a (t + 1) - a t := fun t => by
    rw [ha, ha, ha]; push_cast
    rw [show ((t : ℝ) + 2 - e) * ψ = ((t : ℝ) + 1 - e) * ψ + ψ by ring, show ((t : ℝ) - e) * ψ = ((t : ℝ) + 1 - e) * ψ - ψ by ring, Real.cos_add, Real.cos_sub]; ring
  have hdif : ∀ t, a t - a (t + 2) = 2 * Real.sin ψ * Real.sin (((t : ℝ) + 1 - e) * ψ) := fun t => by
    rw [ha, ha]; push_cast
    rw [show ((t : ℝ) + 2 - e) * ψ = ((t : ℝ) + 1 - e) * ψ + ψ by ring, show ((t : ℝ) - e) * ψ = ((t : ℝ) + 1 - e) * ψ - ψ by ring, Real.cos_add, Real.cos_sub]; ring
  obtain ⟨L, hL⟩ : ∃ L, L = fn M (fun j => v j * a (2 - bit χ j)) := ⟨_, rfl⟩
  have seq : ∀ t i, L (ϱ (xw cs χ t) (ω i)) = v i * (if bit χ i = t % 2 then a t else a (t + 1)) := fun t i => by rw [hL]; exact fn_seq hω he hrec t i
  have ae : a e = 1 := by rw [ha, sub_self, zero_mul, Real.cos_zero]
  have ae1 : a (e + 1) = Real.cos ψ := by rw [ha]; push_cast; rw [show ((e : ℝ) + 1 - e) * ψ = ψ by ring]
  have root : ∀ t i, bit χ i = t % 2 → L (ϱ (xw cs χ t) ((2 : ℝ) • simpleRoot i)) = v i * (2 * Real.sin ψ * Real.sin (((t : ℝ) + 1 - e) * ψ)) := fun t i h => by
    rw [map_smul (ϱ (xw cs χ t)), two_root cs χ hω h, map_sub, seq, seq, ite_eq_left h, ite_eq_left (by omega), ← mul_sub, hdif]
  -- the middle root
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hbn : bit χ b = n % 2 := by omega
  obtain ⟨β, hβ⟩ : ∃ β, β = -ϱ (xw cs χ (n + 1)) ((2 : ℝ) • simpleRoot b) := ⟨_, rfl⟩
  have hβ' : β = ϱ (xw cs χ n) ((2 : ℝ) • simpleRoot b) := by rw [hβ, xw_succ, cl_root hω hbn, map_neg, neg_neg]
  have half : ((n : ℝ) + 1 - e) * ψ = Real.pi / 2 := by
    have : 2 * ((n : ℝ) + 1) = χ.order + 2 * e := by exact_mod_cast hl
    rw [show (n : ℝ) + 1 - e = χ.order / 2 by linarith]; linarith
  have Lβ : L β = v b * (2 * Real.sin ψ) := by rw [hβ', root n b hbn, half, Real.sin_pi_div_two, mul_one]
  -- the coefficients
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂, β₂ = ϱ (xw cs χ e)⁻¹ β := ⟨_, rfl⟩
  have back : ϱ (xw cs χ e) β₂ = β := by rw [hβ₂, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  let m : B → ℝ := fun d => F16.CoxeterMatrix.geometricForm M (simpleRoot d) β₂
  have sum : β = ∑ d, m d • ϱ (xw cs χ e) (ω d) := by
    rw [← back]
    conv_lhs => rw [expand cs hω β₂]
    rw [map_sum]; simp only [map_smul]; rfl
  -- the reflection of the middle root
  have refl : ∀ d, ∃ t i, t ≤ χ.order + 1 ∧ bit χ i = t % 2 ∧ (β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d) = ϱ (xw cs χ t) ((2 : ℝ) • simpleRoot i) ∨
      β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d) = -ϱ (xw cs χ t) ((2 : ℝ) • simpleRoot i)) := fun d => by
    obtain ⟨t, ht, i, hi, hr⟩ := root_level (cs := cs) (χ := χ) hM hω (xw cs χ e * cs.simple d * (xw cs χ e)⁻¹ * xw cs χ n) b
    have h1 : β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d) = (2 : ℝ) • ϱ (xw cs χ e * cs.simple d * (xw cs χ e)⁻¹ * xw cs χ n) (simpleRoot b) := by
      have h0 : (2 : ℝ) • ϱ (xw cs χ e * cs.simple d * (xw cs χ e)⁻¹ * xw cs χ n) (simpleRoot b) = ϱ (xw cs χ e * cs.simple d * (xw cs χ e)⁻¹ * xw cs χ n) ((2 : ℝ) • simpleRoot b) := (map_smul _ _ _).symm
      rw [h0, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, ← hβ', ← hβ₂,
        F16.Glue.geometricRepresentation_simple_apply, map_sub, back, ← map_smul (ϱ (xw cs χ e)), smul_smul, mul_comm (m d) 2]
    refine ⟨t, i, ht, hi, ?_⟩
    rw [h1, map_smul]
    rcases hr with hr | hr
    · left; rw [hr]
    · right; rw [hr, smul_neg]
  have Lr : ∀ d, L (β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d)) = v b * (2 * Real.sin ψ) - m d * L (ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d)) := fun d => by
    rw [map_sub, Lβ, map_smul, smul_eq_mul]
  have m0 : ∀ d, bit χ d = e → 0 ≤ m d := fun d hd => by
    have h1 : L (ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d)) = v d * (2 * Real.sin ψ * Real.sin ψ) := by
      rw [root e d (by omega), show ((e : ℝ) + 1 - e) * ψ = ψ by ring]
    obtain ⟨t, i, -, hi, hr⟩ := refl d
    have h2 := Lr d
    have h3 : L (β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d)) ≤ v b * (2 * Real.sin ψ) := by
      have q1 := Real.sin_le_one (((t : ℝ) + 1 - e) * ψ)
      have q2 := Real.neg_one_le_sin (((t : ℝ) + 1 - e) * ψ)
      have q3 := mul_le_mul_of_nonneg_right (hvb i) (show 0 ≤ 2 * Real.sin ψ by positivity)
      have q4 : 0 ≤ v i * (2 * Real.sin ψ) := by have := hv i; positivity
      rcases hr with hr | hr
      · rw [hr, root t i hi]
        have := mul_le_mul_of_nonneg_left q1 q4; linarith
      · rw [hr, map_neg, root t i hi]
        have := mul_le_mul_of_nonneg_left q2 q4; linarith
    rw [h2, h1] at h3
    have h4 : 0 < v d * (2 * Real.sin ψ * Real.sin ψ) := by have := hv d; positivity
    by_contra h5
    have := mul_neg_of_neg_of_pos (not_le.1 h5) h4
    linarith
  have m1 : ∀ d, bit χ d ≠ e → m d = 0 := fun d hd => by
    have h1 : L (ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d)) = 0 := by
      have := per_root hω he (L ∘ₗ ϱ (xw cs χ e)) (fun b => if b = e % 2 then a e else a (e + 1)) (fun j => seq e j) d
      have hd1 := bit_le χ d
      rw [LinearMap.comp_apply] at this
      rw [this, ite_eq_right (by omega), ite_eq_left (by omega), ae, ae1]; ring
    obtain ⟨t, i, ht, hi, hr⟩ := refl d
    have h2 := Lr d
    rw [h1, mul_zero, sub_zero] at h2
    have hte : (e : ℝ) ≤ 1 := by exact_mod_cast he1
    have ht' : (t : ℝ) ≤ χ.order + 1 := by exact_mod_cast ht
    have tn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have en : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have t0 : 0 ≤ ((t : ℝ) + 1 - e) * ψ := mul_nonneg (by linarith) ψ0.le
    have t1 : ((t : ℝ) + 1 - e) * ψ ≤ Real.pi + 2 * ψ := by
      have : ((t : ℝ) + 1 - e) * ψ ≤ ((χ.order : ℝ) + 2) * ψ := mul_le_mul_of_nonneg_right (by linarith) ψ0.le
      linarith
    have key : β - m d • ϱ (xw cs χ e) ((2 : ℝ) • simpleRoot d) = β := by
      have q1 := Real.sin_le_one (((t : ℝ) + 1 - e) * ψ)
      have q2 := Real.neg_one_le_sin (((t : ℝ) + 1 - e) * ψ)
      have hvi := hv i
      rcases hr with hr | hr
      · rw [hr, root t i hi] at h2
        have h3 : v i * Real.sin (((t : ℝ) + 1 - e) * ψ) = v b := by
          have : 2 * Real.sin ψ * (v i * Real.sin (((t : ℝ) + 1 - e) * ψ)) = 2 * Real.sin ψ * v b := by linarith
          exact mul_left_cancel₀ (by positivity) this
        have h4 : v i = v b := le_antisymm (hvb i) (by rw [← h3]; have := mul_le_mul_of_nonneg_left q1 hvi.le; linarith)
        have h5 : i = b := by
          by_contra h; exact absurd h4 (hmax i h).ne
        subst h5
        have h6 : Real.sin (((t : ℝ) + 1 - e) * ψ) = 1 := mul_left_cancel₀ hvi.ne' (h3.trans (mul_one _).symm)
        have h7 : ((t : ℝ) + 1 - e) * ψ = Real.pi / 2 := by
          obtain ⟨z, hz⟩ := Real.sin_eq_one_iff.1 h6
          have z1 : (-1 : ℝ) < z := by
            by_contra h; have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 2 * Real.pi by positivity); linarith
          have z2 : (z : ℝ) < 1 := by
            by_contra h; have := mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 2 * Real.pi by positivity); linarith
          have z3 : z = 0 := by
            have z1' : (-1 : ℤ) < z := by exact_mod_cast z1
            have z2' : z < (1 : ℤ) := by exact_mod_cast z2
            omega
          rw [z3] at hz; push_cast at hz; linarith
        have h8 : (t : ℝ) = n := by
          have := mul_right_cancel₀ ψ0.ne' (h7.trans half.symm); linarith
        have h9 : t = n := by exact_mod_cast h8
        rw [hr, h9, hβ']
      · exfalso
        rw [hr, map_neg, root t i hi] at h2
        have h3 : v i * Real.sin (((t : ℝ) + 1 - e) * ψ) = -v b := by
          have : 2 * Real.sin ψ * (v i * Real.sin (((t : ℝ) + 1 - e) * ψ)) = 2 * Real.sin ψ * -v b := by linarith
          exact mul_left_cancel₀ (by positivity) this
        have h4 : v i = v b := le_antisymm (hvb i) (by have := mul_le_mul_of_nonneg_left q2 hvi.le; linarith)
        have h6 : Real.sin (((t : ℝ) + 1 - e) * ψ) = -1 := mul_left_cancel₀ hvi.ne' (by rw [h3, h4]; ring)
        have h8 : -(1 : ℝ) < Real.sin (((t : ℝ) + 1 - e) * ψ) := by
          rcases le_or_gt (((t : ℝ) + 1 - e) * ψ) Real.pi with h | h
          · have := Real.sin_nonneg_of_nonneg_of_le_pi t0 h; linarith
          · rw [show ((t : ℝ) + 1 - e) * ψ = (((t : ℝ) + 1 - e) * ψ - Real.pi) + Real.pi by ring, Real.sin_add_pi]
            have : Real.sin (((t : ℝ) + 1 - e) * ψ - Real.pi) < 1 := by
              have q := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := ((t : ℝ) + 1 - e) * ψ - Real.pi) (y := Real.pi / 2) (by linarith) le_rfl (by linarith)
              rwa [Real.sin_pi_div_two] at q
            linarith
        linarith
    have h9 := sub_eq_self.1 key
    rcases smul_eq_zero.1 h9 with h | h
    · exact h
    · exfalso
      have h10 := (F16.Glue.geometricForm_geometricRepresentation cs (xw cs χ e) ((2 : ℝ) • simpleRoot d) (ω d)).symm
      rw [h, map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, hω, ite_eq_left rfl] at h10
      norm_num at h10
  refine ⟨m, fun d => ?_, m1, hβ ▸ sum, ?_⟩
  · by_cases h : bit χ d = e
    · exact m0 d h
    · rw [m1 d h]
  · have h1 := congrArg L sum
    rw [Lβ, map_sum] at h1
    rw [mul_comm (2 * Real.sin ψ), h1]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, smul_eq_mul, seq]
    by_cases h : bit χ d = e
    · rw [ite_eq_left (by omega), ae, mul_one]
    · rw [m1 d h, zero_mul, zero_mul]

end Mid

/-! ## The diagrams with a branch node -/

section Star
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-- **a diagram with a branch node `b`**: at least three arms, each with at least two nodes, `b` included, end at `b`; all edges are simple; each node is on an arm.
The nodes of the arm `i` are `p i 1, …, p i (r i) = b`. -/
structure Star {κ : Type} [Fintype κ] [DecidableEq κ] (ω : B → B →₀ ℝ) (b : B) (r : κ → ℕ) (p : κ → ℕ → B) (w : κ → ℕ → B →₀ ℝ) : Prop where
  card : 3 ≤ Fintype.card κ
  arm : ∀ i, Arm cs χ ω (p i) (w i) (r i)
  two : ∀ i, 2 ≤ r i
  last : ∀ i, p i (r i) = b
  out : ∀ i, w i (r i + 1) = ∑ j ∈ Finset.univ.erase i, ω (p j (r j - 1))
  cover : ∀ d, ∃ i j, 1 ≤ j ∧ j ≤ r i ∧ d = p i j

variable {cs χ} {κ : Type} [Fintype κ] [DecidableEq κ] {ω : B → B →₀ ℝ} {b : B} {r : κ → ℕ} {p : κ → ℕ → B} {w : κ → ℕ → B →₀ ℝ}

/-- the numbers of the Perron vector on the arms -/
structure StarNum (χ : Bicolouring cs) (v : B → ℝ) (b : B) (r : κ → ℕ) (p : κ → ℕ → B) (y : κ → ℕ → ℝ) : Prop where
  y0 : ∀ i, y i 0 = 0
  yp : ∀ i j, 1 ≤ j → j ≤ r i → y i j = v (p i j)
  rc : ∀ i j, 1 ≤ j → j ≤ r i → y i (j - 1) + y i (j + 1) = 2 * Real.cos (Real.pi / χ.order) * y i j
  len : ∀ i, 2 * r i + 2 ≤ χ.order
  max : ∀ d, d ≠ b → v d < v b
  sum : ∑ i, v (p i (r i - 1)) = 2 * Real.cos (Real.pi / χ.order) * v b
  one : ∀ i, Real.sin (Real.pi / χ.order) * v b ≤ y i 1

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω)

include hω in
theorem Star.num (S : Star cs χ ω b r p w) (h1 : 1 ≤ χ.order) {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) :
    StarNum χ v b r p (fun i j => fn M v (w i j)) := by
  have hπ := Real.pi_pos
  have fw : ∀ i, fn M v (ω i) = v i := fn_wt hω v
  have y0 : ∀ i, fn M v (w i 0) = 0 := fun i => by rw [(S.arm i).w0, map_zero]
  have yp : ∀ i j, 1 ≤ j → j ≤ r i → fn M v (w i j) = v (p i j) := fun i j h1 h2 => by rw [(S.arm i).wp j h1 h2, fw]
  have rc : ∀ i j, 1 ≤ j → j ≤ r i → fn M v (w i (j - 1)) + fn M v (w i (j + 1)) = 2 * Real.cos (Real.pi / χ.order) * fn M v (w i j) := fun i j h1 h2 => by
    have e := per_root (χ := χ) hω he (fn M v) (fun _ => 1) (fun j => by rw [fw, mul_one]) (p i j)
    rw [(S.arm i).rt j h1 h2, map_sub, map_sub, map_smul, smul_eq_mul, ← yp i j h1 h2] at e
    linarith
  have yl : ∀ i, fn M v (w i (r i)) = v b := fun i => by rw [yp i _ (by have := S.two i; omega) le_rfl, S.last]
  have yo : ∀ i, fn M v (w i (r i + 1)) = ∑ j ∈ Finset.univ.erase i, v (p j (r j - 1)) := fun i => by rw [S.out, map_sum]; exact Finset.sum_congr rfl fun j _ => fw _
  have vb := hv b
  obtain ⟨C, hC⟩ : ∃ C, C = Real.cos (Real.pi / χ.order) := ⟨_, rfl⟩
  -- the neighbours of `b`
  have z1 : ∀ i, v b ≤ 2 * C * v (p i (r i - 1)) := fun i => by
    have h2 := S.two i
    have e := rc i (r i - 1) (by omega) (by omega)
    rw [show r i - 1 + 1 = r i by omega, yl, yp i (r i - 1) (by omega) (by omega), ← hC] at e
    have : 0 ≤ fn M v (w i (r i - 1 - 1)) := by
      rcases Nat.eq_zero_or_pos (r i - 1 - 1) with h | h
      · rw [h, y0]
      · rw [yp i _ h (by omega)]; exact (hv _).le
    linarith
  obtain ⟨i₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by have := S.card; omega)
  have C0 : 0 < C := by
    have h2 := hv (p i₀ (r i₀ - 1))
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (show 2 * C ≤ 0 by linarith) h2.le
    linarith [z1 i₀]
  have h2 : 2 ≤ χ.order := by
    by_contra h
    have : χ.order = 1 := by omega
    rw [hC, this] at C0
    norm_num at C0
  have tail : ∀ i, v b ≤ C * fn M v (w i (r i + 1)) := fun i => by
    have h3 : (2 : ℝ) ≤ ((Finset.univ.erase i).card : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; exact_mod_cast (by have := S.card; omega)
    have h4 : ((Finset.univ.erase i).card : ℝ) * v b ≤ ∑ j ∈ Finset.univ.erase i, 2 * C * v (p j (r j - 1)) := by
      rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ fun j _ => z1 j
    rw [← Finset.mul_sum, ← yo] at h4
    have := mul_le_mul_of_nonneg_right h3 vb.le
    linarith
  have pos : ∀ i j, 1 ≤ j → j ≤ r i + 1 → 0 < fn M v (w i j) := fun i j h3 h4 => by
    rcases Nat.lt_or_ge (r i) j with h | h
    · rw [show j = r i + 1 by omega]
      have := tail i
      exact (mul_pos_iff_of_pos_left C0).1 (by linarith)
    · rw [yp i j h3 h]; exact hv _
  have len : ∀ i, 2 * r i + 2 ≤ χ.order := fun i =>
    arm_len (y := fun j => fn M v (w i j)) h2 (y0 i) (rc i) (pos i) (by have := S.two i; omega) (by rw [yl, ← hC]; exact tail i)
  -- the sine
  have hh : (0 : ℝ) < χ.order := by exact_mod_cast h1
  have ψ0 : 0 < Real.pi / χ.order := by positivity
  have ψh : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by field_simp
  have half : ∀ i j : ℕ, 2 * j ≤ χ.order → (j : ℝ) * (Real.pi / χ.order) ≤ Real.pi / 2 := fun _ j h => by
    have h' : 2 * (j : ℝ) ≤ χ.order := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' ψ0.le
    linarith
  have ψ1 : Real.pi / χ.order < Real.pi := by
    have := half 0 1 (by omega); push_cast at this; linarith
  have s0 : 0 < Real.sin (Real.pi / χ.order) := Real.sin_pos_of_pos_of_lt_pi ψ0 ψ1
  have sn : ∀ i j, j ≤ r i → fn M v (w i j) * Real.sin (Real.pi / χ.order) = fn M v (w i 1) * Real.sin ((j : ℝ) * (Real.pi / χ.order)) := fun i j h =>
    (arm_sin (y := fun j => fn M v (w i j)) (y0 i) (rc i) j h).1
  refine ⟨y0, yp, rc, len, fun d hd => ?_, ?_, fun i => ?_⟩
  · obtain ⟨i, j, h3, h4, rfl⟩ := S.cover d
    have h5 : j < r i := lt_of_le_of_ne h4 fun h => hd (by rw [h, S.last])
    have e1 := sn i j h4
    have e2 := sn i (r i) le_rfl
    rw [yp i j h3 h4] at e1
    rw [yl] at e2
    have h6 : Real.sin ((j : ℝ) * (Real.pi / χ.order)) < Real.sin ((r i : ℝ) * (Real.pi / χ.order)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by have : 0 ≤ (j : ℝ) * (Real.pi / χ.order) := by positivity
                                                 linarith) (half 0 _ (by have := len i; omega)) (mul_lt_mul_of_pos_right (by exact_mod_cast h5) ψ0)
    have h7 := mul_lt_mul_of_pos_left h6 (pos i 1 le_rfl (by omega))
    rw [← e1, ← e2] at h7
    exact lt_of_mul_lt_mul_right h7 s0.le
  · have e := rc i₀ (r i₀) (by have := S.two i₀; omega) le_rfl
    have h3 := S.two i₀
    rw [yl, yo, yp i₀ _ (by omega) (by omega)] at e
    rw [← e]; exact (Finset.add_sum_erase _ (fun j => v (p j (r j - 1))) (Finset.mem_univ i₀)).symm
  · have e2 := sn i (r i) le_rfl
    rw [yl] at e2
    have := mul_le_mul_of_nonneg_left (Real.sin_le_one ((r i : ℝ) * (Real.pi / χ.order))) (pos i 1 le_rfl (by omega)).le
    linarith

include hM hω in
/-- the node with the largest Perron entry is fixed by the opposition, and the order is even -/
theorem max_even {v : B → ℝ} (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) (hh : 6 ≤ χ.order)
    (hmax : ∀ d, d ≠ b → v d < v b) : χ.order % 2 = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨b', h1, h2⟩ := chn_last (cs := cs) (χ := χ) hM hω b
  have hb := bit_le χ b
  have hb' := bit_le χ b'
  have C := chn_chain (cs := cs) (χ := χ) hω b χ.order
  obtain ⟨q, hq, hq'⟩ : ∃ q, q ≤ 1 ∧ (q + χ.order) % 2 = bit χ b % 2 := ⟨(χ.order + bit χ b) % 2, by omega, by omega⟩
  have u := C.up hω χ.order (by omega) le_rfl q hq'
  rw [show chn cs χ ω b χ.order = -ω b' by rw [h1, neg_neg], map_neg] at u
  have hrec : ∀ t : ℕ, Real.cos (((t + 2 : ℕ) : ℝ) * (Real.pi / χ.order)) = 2 * Real.cos (Real.pi / χ.order) * Real.cos (((t + 1 : ℕ) : ℝ) * (Real.pi / χ.order)) - Real.cos ((t : ℝ) * (Real.pi / χ.order)) := fun t => by
    push_cast
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Real.pi / (χ.order : ℝ) := ⟨_, rfl⟩
    rw [← hψ, show ((t : ℝ) + 2) * ψ = ((t : ℝ) + 1) * ψ + ψ by ring, show (t : ℝ) * ψ = ((t : ℝ) + 1) * ψ - ψ by ring, Real.cos_add, Real.cos_sub]; ring
  have L := congrArg (fn M (fun j => v j * Real.cos (((2 - bit χ j : ℕ) : ℝ) * (Real.pi / χ.order)))) u
  have L1 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.cos ((t : ℝ) * (Real.pi / χ.order))) hω he hrec (q + χ.order) b
  have L2 := fn_seq (cs := cs) (χ := χ) (a := fun t : ℕ => Real.cos ((t : ℝ) * (Real.pi / χ.order))) hω he hrec q b'
  rw [ite_eq_left (by omega)] at L1 L2
  rw [map_neg] at L
  have L := L1.symm.trans (L.trans (congrArg Neg.neg L2))
  have hh' : (6 : ℝ) ≤ χ.order := by exact_mod_cast hh
  have e1 : ((q + χ.order : ℕ) : ℝ) * (Real.pi / χ.order) = (q : ℝ) * (Real.pi / χ.order) + Real.pi := by push_cast; field_simp
  rw [e1, Real.cos_add_pi] at L
  have hc : 0 < Real.cos ((q : ℝ) * (Real.pi / χ.order)) := by
    have q1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq
    have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have ψ0 : 0 < Real.pi / χ.order := by positivity
    have ψ1 : Real.pi / χ.order ≤ Real.pi / 6 := div_le_div_of_nonneg_left hπ.le (by norm_num) hh'
    have := mul_le_mul_of_nonneg_right q1 ψ0.le
    have := mul_nonneg q0 ψ0.le
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e2 : v b = v b' := mul_right_cancel₀ hc.ne' (by linarith)
  have e3 : b' = b := by
    by_contra h; exact absurd e2 (hmax b' h).ne'
  subst e3; omega

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {F : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hF : Good cs χ ω k F)

include hM hω hk hF in
/-- **the inequality at half a turn at the branch node** -/
theorem Star.mid (S : Star cs χ ω b r p w) {v : B → ℝ} (hv : ∀ i, 0 < v i) (he : ∀ i, ∑ j, F9.cosMatrix M i j * v j = Real.cos (Real.pi / χ.order) * v i) (hh : 6 ≤ χ.order)
    (hmax : ∀ d, d ≠ b → v d < v b) {q : ℝ} (hg : ∀ d, q * v d ≤ ht F ω d) :
    Real.cos (ang χ) * ∑ i, ht F ω (p i (r i - 1)) + Real.sin (ang χ) * (q * (2 * Real.sin (Real.pi / χ.order) * v b)) ≤ 2 * ht F ω b := by
  have ev := max_even hM hω he hh hmax
  have hb := bit_le χ b
  obtain ⟨e, he1, he2⟩ : ∃ e, e ≤ 1 ∧ bit χ b = (χ.order / 2 + e + 1) % 2 := ⟨(bit χ b + χ.order / 2 + 1) % 2, by omega, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, l = χ.order / 2 + e := ⟨_, rfl⟩
  obtain ⟨m, m0, m1, m2, m3⟩ := mid_dom (cs := cs) (χ := χ) hM hω hv he hmax hh he1 (l := l) (by omega) (by omega)
  obtain ⟨i₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by have := S.card; omega)
  have nb : ∀ i, bit χ (p i (r i - 1)) = l % 2 := fun i => by
    have h2 := S.two i
    have h3 := (S.arm i).bt (r i) (by omega) le_rfl
    have h4 := (S.arm i).bt (r i - 1) (by omega) (by omega)
    rw [S.last] at h3
    omega
  have rt : (2 : ℝ) • simpleRoot b = (2 : ℝ) • ω b - ∑ i, ω (p i (r i - 1)) := by
    have h2 := S.two i₀
    have h3 := (S.arm i₀).rt (r i₀) (by omega) le_rfl
    rw [S.last, (S.arm i₀).wp _ (by omega) le_rfl, S.last, (S.arm i₀).wp _ (by omega) (by omega), S.out, sub_sub] at h3
    rw [h3, Finset.add_sum_erase _ (fun j => ω (p j (r j - 1))) (Finset.mem_univ i₀)]
  have sub : ∀ {A : Type} [AddCommMonoid A] (g : B → A), (∀ d, bit χ d ≠ e → g d = 0) → ∑ d : {d // bit χ d = e}, g d = ∑ d, g d := fun g hg => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun d => bit χ d = e) (fun d => by rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) g]
    exact Finset.sum_filter_of_ne fun d _ h => by by_contra h'; exact h (hg d h')
  have I := mid_ineq cs χ hM hω hk hF (κ := κ) (κ' := {d // bit χ d = e}) e l he1 (by omega) (by omega) (ϱ (xw cs χ l * cs.simple b) (ω b)) (ϱ (xw cs χ l) (ω b))
    (fun i => p i (r i - 1)) (fun _ => 1) (fun d => d) (fun d => m d) nb (fun d => d.2) (fun _ => zero_le_one) (fun d => m0 d)
    (by
      rw [← refl_wt cs hω, ← map_add]
      simp only [one_smul]
      rw [← map_sum, rt, two_smul]; congr 1; abel)
    (by
      rw [← refl_wt cs hω, ← map_sub, sub_sub_cancel_left, map_neg, m2]
      exact (sub (fun d => m d • ϱ (xw cs χ e) (ω d)) fun d hd => by rw [m1 d hd, zero_smul]).symm)
  rw [F_ht cs χ hF, sub (fun d => m d * ht F ω d) (fun d hd => by rw [m1 d hd, zero_mul])] at I
  have e2 := F_ht cs χ hF ((l : ℤ) + 2) (xw cs χ l) b
  rw [e2] at I
  simp only [one_mul] at I
  have J : q * (2 * Real.sin (Real.pi / χ.order) * v b) ≤ ∑ d, m d * ht F ω d := by
    rw [← m3, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    have := mul_le_mul_of_nonneg_left (hg d) (m0 d); linarith
  have s0 : 0 ≤ Real.sin (ang χ) := by
    have := sin_pos_ang (χ := χ) 1 le_rfl (by omega); rw [Nat.cast_one, one_mul] at this; exact this.le
  have := mul_le_mul_of_nonneg_left J s0
  linarith

include hM hω hk hF in
/-- **the diagram has a branch node with at least three arms, each with at least two nodes, and simple edges**: every symmetric convex function that is linear on the cones
is zero at the fundamental weights. No value of `h` is used. -/
theorem zero_star (S : Star cs χ ω b r p w) (d : B) : F (ω d, 0) = 0 := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨y, N⟩ : ∃ y, StarNum χ v b r p y := ⟨_, S.num hω (by omega) hv he⟩
  obtain ⟨i₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by have := S.card; omega)
  have hh : 6 ≤ χ.order := by have := N.len i₀; have := S.two i₀; omega
  have hθ : ((χ.order : ℝ) + 2) * ang χ = Real.pi := ang_mul χ
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (0 : ℝ) < χ.order := by exact_mod_cast (by omega : 0 < χ.order)
    field_simp
  obtain ⟨-, -, -, -, s0, c0, c1⟩ := ang_facts hh hθ hψ
  obtain ⟨-, -, -, cC, -⟩ := cos_facts hh hθ hψ
  have n1 := num1 hh hθ hψ
  have n3 := num3 hh hθ hψ
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = Real.sin (Real.pi / χ.order) := ⟨_, rfl⟩
  have S0 : 0 ≤ S₀ := by
    rw [hS₀]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ χ.order)))
  have nn : ∀ d, 0 ≤ ht F ω d := fun d => nonneg cs χ hM hω hk hF _
  have vb := hv b
  -- the heights on the arms
  let h : κ → ℕ → ℝ := fun i j => if j = 0 then 0 else ht F ω (p i j)
  have hp : ∀ i j, 1 ≤ j → h i j = ht F ω (p i j) := fun i j h1 => ite_eq_right (by omega)
  have h0 : ∀ i j, 0 ≤ h i j := fun i j => by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact le_of_eq (ite_eq_left hj).symm
    · rw [hp i j hj]; exact nn _
  have hl : ∀ i, h i (r i) = ht F ω b := fun i => by rw [hp i _ (by have := S.two i; omega), S.last]
  have yl : ∀ i, y i (r i) = v b := fun i => by rw [N.yp i _ (by have := S.two i; omega) le_rfl, S.last]
  have ypos : ∀ i j, 1 ≤ j → j ≤ r i → 0 < y i j := fun i j h1 h2 => by rw [N.yp i j h1 h2]; exact hv _
  have bnd : ∀ i j, j + 1 ≤ r i → bdK (ang χ) * h i (j + 1) - bd (ang χ) (j + 1) * h i 1 ≤ 0 ∧
      V (ang χ) j * (bdK (ang χ) * h i (j + 1) - bd (ang χ) (j + 1) * h i 1) ≤ V (ang χ) (j + 1) * (bdK (ang χ) * h i j - bd (ang χ) j * h i 1) := fun i => by
    have l1 := N.len i
    have l2 := S.two i
    obtain ⟨a', ha, hpar⟩ := chn_last (cs := cs) (χ := χ) hM hω (p i 1)
    have C := chn_chain (cs := cs) (χ := χ) hω (p i 1) χ.order
    refine (S.arm i).bound hω hM hk hF C (by omega) (fun j h1 => ?_) ha hpar (h i) (ite_eq_left rfl) (fun j h1 _ => hp i j h1) c0 s0 fun j h1 h2 => sin_pos_ang j h1 (by omega)
    induction j, h1 using Nat.le_induction with
    | base => intro _; rw [C.one, show 1 - 1 = 0 from rfl, (S.arm i).w0, sub_zero, (S.arm i).wp 1 le_rfl (by omega)]
    | succ j h1 ih =>
      intro h3
      rw [← C.step j h1 (by omega) (bit χ (p i 1) + j + 1) rfl, ih (by omega), (S.arm i).step hω j h1 (by omega) _ rfl]; rfl
  have T : ∀ i j, 1 ≤ j → j + 1 ≤ r i → h i (j + 1) * y i j + 0.18 * Real.sin (ang χ) ^ 2 * (y i 1 * h i 1) ≤ h i j * y i (j + 1) := fun i j h1 h2 => by
    have l1 := N.len i
    exact cmpT (C := Real.cos (Real.pi / χ.order)) c0 s0 cC.le (fun j h1 h2 => sin_pos_ang j h1 (by omega)) (N.y0 i) (fun j h1 h2 => N.rc i j h1 (by omega)) (ypos i) (h i) (h0 i 1)
      (bnd i) n1 (fun x h1 h2 => num2 hh hθ hψ x h1 (by omega)) j h1 h2
  -- the quotients
  have Q : ∀ i m j, 1 ≤ j → j + m = r i → ht F ω b * y i j ≤ h i j * v b := fun i m => by
    induction m with
    | zero => intro j _ h2; rw [add_zero] at h2; rw [h2, hl, yl]
    | succ m ih =>
      intro j h1 h2
      have a := ih (j + 1) (by omega) (by omega)
      have t := T i j h1 (by omega)
      have t' : 0 ≤ 0.18 * Real.sin (ang χ) ^ 2 * (y i 1 * h i 1) := by
        have := ypos i 1 le_rfl (by omega); have := h0 i 1; positivity
      have y1 := ypos i (j + 1) (by omega) (by omega)
      have y2 := ypos i j h1 (by omega)
      have e1 := mul_le_mul_of_nonneg_right a y2.le
      have e2 := mul_le_mul_of_nonneg_right (show h i (j + 1) * y i j ≤ h i j * y i (j + 1) by linarith) vb.le
      refine le_of_mul_le_mul_right ?_ y1
      linarith
  have Qb : ∀ i, ht F ω b * v (p i (r i - 1)) + 0.18 * Real.sin (ang χ) ^ 2 * S₀ ^ 2 * v b * ht F ω b ≤ ht F ω (p i (r i - 1)) * v b := fun i => by
    have l2 := S.two i
    have t := T i (r i - 1) (by omega) (by omega)
    rw [show r i - 1 + 1 = r i by omega, hl, yl, hp i (r i - 1) (by omega), N.yp i (r i - 1) (by omega) (by omega)] at t
    have q := Q i (r i - 1) 1 le_rfl (by omega)
    have o : S₀ * v b ≤ y i 1 := by rw [hS₀]; exact N.one i
    have hb0 := nn b
    have y1 := ypos i 1 le_rfl (by omega)
    have o1 : (S₀ * v b) * (S₀ * v b) ≤ y i 1 * y i 1 := mul_le_mul o o (by positivity) y1.le
    have o2 := mul_le_mul_of_nonneg_right o1 hb0
    have o3 := mul_le_mul_of_nonneg_left q y1.le
    have o4 : S₀ ^ 2 * v b * ht F ω b ≤ y i 1 * h i 1 := by
      refine le_of_mul_le_mul_right ?_ vb
      linarith
    have := mul_le_mul_of_nonneg_left o4 (show 0 ≤ 0.18 * Real.sin (ang χ) ^ 2 by positivity)
    linarith
  -- half a turn
  have G : ∀ d, ht F ω b / v b * v d ≤ ht F ω d := fun d => by
    obtain ⟨i, j, h1, h2, rfl⟩ := S.cover d
    have := Q i (r i - j) j h1 (by omega)
    rw [N.yp i j h1 h2, hp i j h1] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ vb]; exact this
  have I := S.mid hM hω hk hF hv he hh N.max G
  rw [← hS₀] at I n3
  have I' : ht F ω b / v b * (2 * S₀ * v b) = 2 * S₀ * ht F ω b := by field_simp
  rw [I'] at I
  have hb0 : ht F ω b = 0 := by
    by_contra hne
    have hpos : 0 < ht F ω b := lt_of_le_of_ne (nn b) (Ne.symm hne)
    have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Qb i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, N.sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul] at s1
    have s2 : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast S.card
    have s3 := mul_le_mul_of_nonneg_right s2 (show 0 ≤ 0.18 * Real.sin (ang χ) ^ 2 * S₀ ^ 2 * v b * ht F ω b by positivity)
    have s4 : ht F ω b * (2 * Real.cos (Real.pi / χ.order) + 0.54 * Real.sin (ang χ) ^ 2 * S₀ ^ 2) ≤ ∑ i, ht F ω (p i (r i - 1)) := by
      refine le_of_mul_le_mul_right ?_ vb
      linarith
    have s5 := mul_le_mul_of_nonneg_left s4 c0.le
    have s6 := mul_lt_mul_of_pos_right n3 hpos
    linarith
  rw [hb0, mul_zero, mul_zero, mul_zero, add_zero] at I
  have nb0 : ∀ i, ht F ω (p i (r i - 1)) = 0 := fun i => by
    have e1 : ∑ i, ht F ω (p i (r i - 1)) = 0 := le_antisymm (by
      by_contra h; exact absurd I (not_le.2 (mul_pos c0 (not_le.1 h)))) (Finset.sum_nonneg fun i _ => nn _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn _).1 e1 i (Finset.mem_univ i)
  obtain ⟨i, j, h1, h3, rfl⟩ := S.cover d
  have l2 := S.two i
  have t := T i (r i - 1) (by omega) (by omega)
  rw [show r i - 1 + 1 = r i by omega, hl, hb0, hp i (r i - 1) (by omega), nb0, zero_mul, zero_mul, zero_add] at t
  have y1 := ypos i 1 le_rfl (by omega)
  have h10 : h i 1 = 0 := le_antisymm (by
    by_contra h; have h := not_le.1 h
    exact absurd t (not_le.2 (by positivity))) (h0 i 1)
  have b1 := (bnd i (j - 1) (by omega)).1
  rw [show j - 1 + 1 = j by omega, h10, mul_zero, sub_zero, hp i j h1] at b1
  have hK : 0 < bdK (ang χ) := by unfold bdK; positivity
  refine le_antisymm ?_ (nn _)
  by_contra hn
  exact absurd b1 (not_le.2 (mul_pos hK (not_le.1 hn)))

end Star

/-! ## Convex functions -/

/-- a convex function that is linear on the cones is subadditive: it is positively homogeneous, because the cones cover the space -/
theorem subadd_of_convex {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)
    {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hc : ConvexOn ℝ Set.univ f) : Subadd f := by
  have hfan : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hpos : ∀ (r : ℝ) z, 0 ≤ r → f (r • z) = r * f z := fun r z hr => by
    obtain ⟨c, hc, l, hl, hz⟩ := hfan.2.2.2.2 z trivial
    obtain ⟨L, hL⟩ := hf _ ⟨c, hc, rfl⟩
    rw [hL z ⟨l, hl, hz⟩, hL (r • z) ⟨fun a => r * l a, fun a ha => mul_nonneg hr (hl a ha), by rw [hz, Finset.smul_sum]; simp only [smul_smul]⟩, map_smul, smul_eq_mul]
  intro z z'
  have h := hc.2 (Set.mem_univ ((2 : ℝ) • z)) (Set.mem_univ ((2 : ℝ) • z')) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [smul_smul, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul, hpos 2 z (by norm_num), hpos 2 z' (by norm_num), smul_eq_mul, smul_eq_mul] at h
  linarith

theorem rigidFan_of {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (hM : IsIrreducible M) (H : IsRigid M) : RigidFan M := by
  intro W _ _ cs χ ω hω k hk
  have h := H W cs χ ω hω k hk
  exact ⟨fun f hf hc => h.1 f hf (subadd_of_convex cs χ hM hω hk hf hc), h.2⟩

/-- a diagram in which each node but one has a neighbour of smaller depth is connected -/
theorem irr_of' {B : Type} {M : _root_.CoxeterMatrix B} (o : B) (par : B → B) (dep : B → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i) : F16.IsIrreducible M := by
  have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · rw [hio]
      · obtain ⟨h1, h2, h3⟩ := hpar i hio
        exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
  exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

section Branch
variable {B : Type} [Fintype B] [DecidableEq B] {M : _root_.CoxeterMatrix B} {b : B} {κ : Type} [Fintype κ] {r : κ → ℕ} {p : κ → ℕ → B}
  (h2 : ∀ i, 2 ≤ r i ∧ p i (r i) = b) (hc : ∀ x, ∃ i j, 1 ≤ j ∧ j ≤ r i ∧ x = p i j)
  (hi : ∀ i j i' j', 1 ≤ j → j < r i → 1 ≤ j' → j' ≤ r i' → p i j = p i' j' → i = i' ∧ j = j')
  (he : ∀ x y, (x = y → M x y = 1) ∧ (x ≠ y → (∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) → M x y = 3) ∧
      (x ≠ y → (¬ ∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1))) → M x y = 2))

include h2 hi in
theorem ne_b (i : κ) (j : ℕ) (h1 : 1 ≤ j) (h3 : j < r i) : p i j ≠ b := fun h => by
  have := hi i j i (r i) h1 h3 (by omega) le_rfl (h.trans (h2 i).2.symm)
  omega

include h2 hi in
theorem ne_succ (i : κ) (j : ℕ) (h1 : 1 ≤ j) (h3 : j < r i) : p i j ≠ p i (j + 1) := fun h => by
  have := hi i j i (j + 1) h1 h3 (by omega) (by omega) h
  omega

include h2 hc hi he in
theorem branch_irr : F16.IsIrreducible M := by
  choose I J hJ1 hJ2 hJ using hc
  refine irr_of' b (fun x => p (I x) (J x + 1)) (fun x => r (I x) - J x) fun x hx => ?_
  have h3 : J x < r (I x) := lt_of_le_of_ne (hJ2 x) fun h => hx (by rw [hJ x, h, (h2 _).2])
  have h4 : x ≠ p (I x) (J x + 1) := fun h => ne_succ h2 hi (I x) (J x) (hJ1 x) h3 ((hJ x).symm.trans h)
  refine ⟨?_, ?_, h4⟩
  · generalize hy : p (I x) (J x + 1) = y
    rcases Nat.lt_or_ge (J x + 1) (r (I x)) with h | h
    · obtain ⟨e1, e2⟩ := hi (I x) (J x + 1) (I y) (J y) (by omega) h (hJ1 y) (hJ2 y) (hy.trans (hJ y))
      rw [← e1, ← e2]; omega
    · have hyb : y = b := by rw [← hy, show J x + 1 = r (I x) by omega, (h2 _).2]
      have : J y = r (I y) := by
        by_contra h'
        exact ne_b h2 hi (I y) (J y) (hJ1 y) (lt_of_le_of_ne (hJ2 y) h') ((hJ y).symm.trans hyb)
      omega
  · rw [(he x _).2.1 h4 ⟨I x, J x, hJ1 x, h3, Or.inl ⟨hJ x, rfl⟩⟩]; decide

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include he in
theorem branch_form (x y : B) : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot x) (simpleRoot y) = if x = y then 2 else
    haveI := Classical.dec (∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1)))
    if ∃ i j, 1 ≤ j ∧ j < r i ∧ (x = p i j ∧ y = p i (j + 1) ∨ y = p i j ∧ x = p i (j + 1)) then -1 else 0 := by
  rw [form2]
  split_ifs with h1 h3
  · rw [(he x y).1 h1]; simp
  · rw [(he x y).2.1 h1 h3]; push_cast; rw [Real.cos_pi_div_three]; norm_num
  · rw [(he x y).2.2 h1 h3]; push_cast; rw [Real.cos_pi_div_two]; norm_num

variable [DecidableEq κ]

/-- the weights along the arms -/
noncomputable def bw (ω : B → B →₀ ℝ) (r : κ → ℕ) (p : κ → ℕ → B) (i : κ) (j : ℕ) : B →₀ ℝ :=
  if j = 0 then 0 else if j ≤ r i then ω (p i j) else ∑ i' ∈ Finset.univ.erase i, ω (p i' (r i' - 1))

include h2 hc hi he hω in
theorem branch_star (h3 : 3 ≤ Fintype.card κ) : Star cs χ ω b r p (bw ω r p) where
  card := h3
  two i := (h2 i).1
  last i := (h2 i).2
  cover := hc
  out i := by unfold bw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  arm i := by
    have w1 : ∀ j, 1 ≤ j → j ≤ r i → bw ω r p i j = ω (p i j) := fun j h1 h4 => by unfold bw; rw [ite_eq_right (by omega), ite_eq_left h4]
    have w0 : bw ω r p i 0 = 0 := ite_eq_left rfl
    refine ⟨w0, w1, fun j h1 h4 => ?_, bits_path χ fun j h1 h4 => ⟨ne_succ h2 hi i j h1 h4, ?_⟩, fun j h1 h4 => ne_succ h2 hi i j h1 h4⟩
    · refine vec_ext cs hω fun x => ?_
      rw [map_smul, smul_eq_mul, branch_form he, map_sub, map_sub, map_smul, smul_eq_mul, w1 j h1 h4, hω]
      -- the neighbour before the node
      have q0 : F16.CoxeterMatrix.geometricForm M (simpleRoot x) (bw ω r p i (j - 1)) = if 2 ≤ j ∧ x = p i (j - 1) then 1 else 0 := by
        rcases Nat.lt_or_ge j 2 with h | h
        · rw [show j - 1 = 0 by omega, w0, map_zero, ite_eq_right (by omega)]
        · rw [w1 _ (by omega) (by omega), hω]; simp only [h, true_and]
      rw [q0]
      rcases Nat.lt_or_ge j (r i) with h | h
      · -- a node before the branch node
        rw [w1 _ (by omega) h, hω]
        have e : (∃ i' j', 1 ≤ j' ∧ j' < r i' ∧ (x = p i' j' ∧ p i j = p i' (j' + 1) ∨ p i j = p i' j' ∧ x = p i' (j' + 1))) ↔ (2 ≤ j ∧ x = p i (j - 1)) ∨ x = p i (j + 1) := by
          constructor
          · rintro ⟨i', j', a1, a2, ⟨a3, a4⟩ | ⟨a3, a4⟩⟩
            · obtain ⟨rfl, rfl⟩ := hi i j i' (j' + 1) h1 h (by omega) (by omega) a4
              left; exact ⟨by omega, a3⟩
            · obtain ⟨rfl, rfl⟩ := hi i j i' j' h1 h a1 a2.le a3
              right; exact a4
          · rintro (⟨a1, a2⟩ | a1)
            · exact ⟨i, j - 1, by omega, by omega, Or.inl ⟨a2, by rw [show j - 1 + 1 = j by omega]⟩⟩
            · exact ⟨i, j, h1, h, Or.inr ⟨rfl, a1⟩⟩
        have d1 : x = p i j → x ≠ p i (j + 1) := fun h5 h6 => ne_succ h2 hi i j h1 h (h5.symm.trans h6)
        have d2 : 2 ≤ j → x = p i (j - 1) → x ≠ p i j := fun h5 h6 h7 => by
          have := hi i (j - 1) i j (by omega) (by omega) h1 h4 (h6.symm.trans h7); omega
        have d3 : 2 ≤ j → x = p i (j - 1) → x ≠ p i (j + 1) := fun h5 h6 h7 => by
          have := hi i (j - 1) i (j + 1) (by omega) (by omega) (by omega) h (h6.symm.trans h7); omega
        by_cases a1 : x = p i j
        · rw [ite_eq_left a1, ite_eq_left a1, ite_eq_right (d1 a1), ite_eq_right (fun h => d2 h.1 h.2 a1)]; norm_num
        · rw [ite_eq_right a1, ite_eq_right a1]
          by_cases a2 : 2 ≤ j ∧ x = p i (j - 1)
          · rw [ite_eq_left (e.2 (Or.inl a2)), ite_eq_left a2, ite_eq_right (d3 a2.1 a2.2)]; norm_num
          · rw [ite_eq_right a2]
            by_cases a3 : x = p i (j + 1)
            · rw [ite_eq_left (e.2 (Or.inr a3)), ite_eq_left a3]; norm_num
            · rw [ite_eq_right (fun h => (e.1 h).elim a2 a3), ite_eq_right a3]; norm_num
      · -- the branch node
        obtain rfl : j = r i := by omega
        have hb := (h2 i).2
        have hsum : F16.CoxeterMatrix.geometricForm M (simpleRoot x) (bw ω r p i (r i + 1)) = ∑ i' ∈ Finset.univ.erase i, if x = p i' (r i' - 1) then (1 : ℝ) else 0 := by
          unfold bw; rw [ite_eq_right (by omega), ite_eq_right (by omega), map_sum]
          exact Finset.sum_congr rfl fun i' _ => hω _ _
        have q1 : (if 2 ≤ r i ∧ x = p i (r i - 1) then (1 : ℝ) else 0) = if x = p i (r i - 1) then 1 else 0 := by simp only [(h2 i).1, true_and]
        rw [hsum, q1, hb, sub_sub, Finset.add_sum_erase _ (fun i' => if x = p i' (r i' - 1) then (1 : ℝ) else 0) (Finset.mem_univ i)]
        have e : (∃ i' j', 1 ≤ j' ∧ j' < r i' ∧ (x = p i' j' ∧ b = p i' (j' + 1) ∨ b = p i' j' ∧ x = p i' (j' + 1))) ↔ ∃ i', x = p i' (r i' - 1) := by
          constructor
          · rintro ⟨i', j', a1, a2, ⟨a3, a4⟩ | ⟨a3, -⟩⟩
            · have : j' + 1 = r i' := by
                by_contra h'
                exact ne_b h2 hi i' (j' + 1) (by omega) (by omega) a4.symm
              exact ⟨i', by rw [show r i' - 1 = j' by omega]; exact a3⟩
            · exact absurd a3.symm (ne_b h2 hi i' j' a1 a2)
          · rintro ⟨i', a⟩
            have := (h2 i').1
            exact ⟨i', r i' - 1, by omega, by omega, Or.inl ⟨a, by rw [show r i' - 1 + 1 = r i' by omega, (h2 i').2]⟩⟩
        have nb : ∀ i', p i' (r i' - 1) ≠ b := fun i' => ne_b h2 hi i' _ (by have := (h2 i').1; omega) (by have := (h2 i').1; omega)
        by_cases a1 : x = b
        · rw [ite_eq_left a1, ite_eq_left a1, Finset.sum_eq_zero fun i' _ => ite_eq_right fun h => nb i' (h.symm.trans a1)]; norm_num
        · rw [ite_eq_right a1, ite_eq_right a1]
          by_cases a2 : ∃ i', x = p i' (r i' - 1)
          · obtain ⟨i', a3⟩ := a2
            rw [ite_eq_left (e.2 ⟨i', a3⟩), Finset.sum_eq_single i' (fun i'' _ hne => ite_eq_right fun h => hne ?_) (fun h => absurd (Finset.mem_univ i') h), ite_eq_left a3]
            · norm_num
            · have := (h2 i').1
              have := (h2 i'').1
              exact (hi i'' (r i'' - 1) i' (r i' - 1) (by omega) (by omega) (by omega) (by omega) (h.symm.trans a3)).1
          · rw [ite_eq_right (fun h => a2 (e.1 h)), Finset.sum_eq_zero fun i' _ => ite_eq_right fun h => a2 ⟨i', h⟩]; norm_num
    · rw [(he _ _).2.1 (ne_succ h2 hi i j h1 h4) ⟨i, j, h1, h4, Or.inl ⟨rfl, rfl⟩⟩]; decide

end Branch

/-- **the whole family**: the doubled cluster fan of every simply laced diagram with one branch node is not polytopal -/
theorem rigidFan_branched {B : Type} [Fintype B] [DecidableEq B] {M : _root_.CoxeterMatrix B} (h : IsBranched M) : RigidFan M := by
  classical
  obtain ⟨b, κ, _, r, p, h3, h2, hc, hi, he⟩ := h
  have hM := branch_irr h2 hc hi he
  exact rigidFan_of hM (rigid_of_zero hM fun W _ _ cs χ ω hω k hk F hF i => zero_star hM hω hk hF (branch_star h2 hc hi he cs χ hω h3) i)

/-! ## The named diagrams -/

/-- a branched diagram on the nodes `0, …, n - 1` with three arms, given by numbers -/
theorem branched_of {n : ℕ} {M : _root_.CoxeterMatrix (Fin n)} (adj : ℕ → ℕ → Prop) (e1 : ∀ x : Fin n, M x x = 1) (e2 : ∀ x y : Fin n, x ≠ y → adj x y → M x y = 3)
    (e3 : ∀ x y : Fin n, x ≠ y → ¬ adj x y → M x y = 2) (b : ℕ) (r : Fin 3 → ℕ) (P : Fin 3 → ℕ → ℕ) (hP : ∀ i j, 1 ≤ j → j ≤ r i → P i j < n) (h2 : ∀ i, 2 ≤ r i ∧ P i (r i) = b)
    (hc : ∀ x, x < n → ∃ i j, 1 ≤ j ∧ j ≤ r i ∧ x = P i j) (hi : ∀ i j i' j', 1 ≤ j → j < r i → 1 ≤ j' → j' ≤ r i' → P i j = P i' j' → i = i' ∧ j = j')
    (he : ∀ x y, x < n → y < n → (adj x y ↔ ∃ i j, 1 ≤ j ∧ j < r i ∧ (x = P i j ∧ y = P i (j + 1) ∨ y = P i j ∧ x = P i (j + 1)))) : IsBranched M := by
  have h0 : 0 < n := by have := hP 0 1 le_rfl (by have := (h2 0).1; omega); omega
  let q : ℕ → Fin n := fun m => ⟨m % n, Nat.mod_lt _ h0⟩
  have qv : ∀ m, m < n → (q m : ℕ) = m := fun m hm => Nat.mod_eq_of_lt hm
  have qe : ∀ (x : Fin n) m, m < n → (x = q m ↔ (x : ℕ) = m) := fun x m hm => ⟨fun h => by rw [h, qv m hm], fun h => Fin.ext (by rw [qv m hm, h])⟩
  have key : ∀ x y : Fin n, adj x y ↔ ∃ i j, 1 ≤ j ∧ j < r i ∧ (x = q (P i j) ∧ y = q (P i (j + 1)) ∨ y = q (P i j) ∧ x = q (P i (j + 1))) := fun x y => by
    rw [he x y x.2 y.2]
    refine exists_congr fun i => exists_congr fun j => and_congr_right fun h1 => and_congr_right fun h3 => ?_
    rw [qe x _ (hP i j h1 h3.le), qe y _ (hP i j h1 h3.le), qe x _ (hP i (j + 1) (by omega) h3), qe y _ (hP i (j + 1) (by omega) h3)]
  refine ⟨q b, Fin 3, inferInstance, r, fun i j => q (P i j), by simp, fun i => ⟨(h2 i).1, by show q (P i (r i)) = q b; rw [(h2 i).2]⟩, fun x => ?_, fun i j i' j' h1 h3 h4 h5 h => ?_, fun x y => ⟨fun h => h ▸ e1 x, fun h h' => e2 x y h ((key x y).2 h'), fun h h' => e3 x y h fun h3 => h' ((key x y).1 h3)⟩⟩
  · obtain ⟨i, j, h1, h3, h4⟩ := hc x x.2
    exact ⟨i, j, h1, h3, (qe _ _ (hP i j h1 h3)).2 h4⟩
  · exact hi i j i' j' h1 h3 h4 h5 (by have := congrArg Fin.val h; rwa [qv _ (hP i j h1 h3.le), qv _ (hP i' j' h4 h5)] at this)

theorem branched_D {n : ℕ} (hn : 4 ≤ n) : IsBranched (Dn n) := by
  have ent : ∀ i j : Fin n, Dn n i j = if i = j then 1 else if dAdj n i j then 3 else 2 := fun _ _ => rfl
  refine branched_of (dAdj n) (fun x => by rw [ent, ite_eq_left rfl]) (fun x y h h' => by rw [ent, ite_eq_right h, ite_eq_left h']) (fun x y h h' => by rw [ent, ite_eq_right h, ite_eq_right h'])
    (n - 3) (fun i => if (i : ℕ) = 0 then n - 2 else 2) (fun i j => if (i : ℕ) = 0 then j - 1 else if j = 1 then (if (i : ℕ) = 1 then n - 2 else n - 1) else n - 3) ?_ ?_ ?_ ?_ ?_
  · intro i j h1 h2; split_ifs at h2 ⊢ <;> omega
  · intro i; split_ifs <;> omega
  · intro x hx
    rcases Nat.lt_or_ge x (n - 2) with h | h
    · exact ⟨0, x + 1, by omega, by show x + 1 ≤ n - 2; omega, rfl⟩
    · rcases Nat.lt_or_ge x (n - 1) with h' | h'
      · exact ⟨1, 1, le_rfl, by show 1 ≤ 2; omega, by show x = n - 2; omega⟩
      · exact ⟨2, 1, le_rfl, by show 1 ≤ 2; omega, by show x = n - 1; omega⟩
  · intro i j i' j' h1 h2 h3 h4 h
    have := i.2; have := i'.2
    rw [Fin.ext_iff]
    split_ifs at h2 h4 h <;> omega
  · intro x y hx hy
    constructor
    · rintro (⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩)
      · rcases Nat.lt_or_ge y (n - 2) with h | h
        · exact ⟨0, x + 1, by omega, by show x + 1 < n - 2; omega, Or.inl ⟨rfl, a.symm⟩⟩
        · exact ⟨1, 1, le_rfl, by show 1 < 2; omega, Or.inr ⟨by show y = n - 2; omega, by show x = n - 3; omega⟩⟩
      · rcases Nat.lt_or_ge x (n - 2) with h | h
        · exact ⟨0, y + 1, by omega, by show y + 1 < n - 2; omega, Or.inr ⟨rfl, a.symm⟩⟩
        · exact ⟨1, 1, le_rfl, by show 1 < 2; omega, Or.inl ⟨by show x = n - 2; omega, by show y = n - 3; omega⟩⟩
      · exact ⟨2, 1, le_rfl, by show 1 < 2; omega, Or.inr ⟨by show y = n - 1; omega, by show x = n - 3; omega⟩⟩
      · exact ⟨2, 1, le_rfl, by show 1 < 2; omega, Or.inl ⟨by show x = n - 1; omega, by show y = n - 3; omega⟩⟩
    · rintro ⟨i, j, h1, h2, h⟩
      have := i.2
      unfold dAdj
      split_ifs at h2 h <;> omega

/-- the edges of the diagrams `E_n`: the nodes `0, 2, 3, …, n - 1` form a path, and the node `1` is joined to the node `3` -/
def eAdj (i j : ℕ) : Prop := (i = 0 ∧ j = 2) ∨ (j = 0 ∧ i = 2) ∨ (i = 1 ∧ j = 3) ∨ (j = 1 ∧ i = 3) ∨ (2 ≤ i ∧ i + 1 = j) ∨ (2 ≤ j ∧ j + 1 = i)

instance (i j : ℕ) : Decidable (eAdj i j) := by unfold eAdj; infer_instance

theorem branched_E {n : ℕ} (hn : 6 ≤ n) {M : _root_.CoxeterMatrix (Fin n)} (ent : ∀ i j : Fin n, M i j = if i = j then 1 else if eAdj i j then 3 else 2) : IsBranched M := by
  refine branched_of eAdj (fun x => by rw [ent, ite_eq_left rfl]) (fun x y h h' => by rw [ent, ite_eq_right h, ite_eq_left h']) (fun x y h h' => by rw [ent, ite_eq_right h, ite_eq_right h'])
    3 (fun i => if (i : ℕ) = 0 then 3 else if (i : ℕ) = 1 then 2 else n - 3)
    (fun i j => if (i : ℕ) = 0 then (if j = 1 then 0 else j) else if (i : ℕ) = 1 then (if j = 1 then 1 else 3) else n - j) ?_ ?_ ?_ ?_ ?_
  · intro i j h1 h2; split_ifs at h2 ⊢ <;> omega
  · intro i; split_ifs <;> omega
  · intro x hx
    rcases Nat.lt_or_ge x 3 with h | h
    · interval_cases x
      · exact ⟨0, 1, le_rfl, by show 1 ≤ 3; omega, rfl⟩
      · exact ⟨1, 1, le_rfl, by show 1 ≤ 2; omega, rfl⟩
      · exact ⟨0, 2, by omega, by show 2 ≤ 3; omega, rfl⟩
    · exact ⟨2, n - x, by omega, by show n - x ≤ n - 3; omega, by show x = n - (n - x); omega⟩
  · intro i j i' j' h1 h2 h3 h4 h
    have := i.2; have := i'.2
    rw [Fin.ext_iff]
    split_ifs at h2 h4 h <;> omega
  · intro x y hx hy
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, a'⟩ | ⟨a, a'⟩)
      · exact ⟨0, 1, le_rfl, by show 1 < 3; omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, 1, le_rfl, by show 1 < 3; omega, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨1, 1, le_rfl, by show 1 < 2; omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, 1, le_rfl, by show 1 < 2; omega, Or.inr ⟨rfl, rfl⟩⟩
      · rcases Nat.lt_or_ge x 3 with h | h
        · exact ⟨0, 2, by omega, by show 2 < 3; omega, Or.inl ⟨by show x = 2; omega, by show y = 3; omega⟩⟩
        · exact ⟨2, n - y, by omega, by show n - y < n - 3; omega, Or.inr ⟨by show y = n - (n - y); omega, by show x = n - (n - y + 1); omega⟩⟩
      · rcases Nat.lt_or_ge y 3 with h | h
        · exact ⟨0, 2, by omega, by show 2 < 3; omega, Or.inr ⟨by show y = 2; omega, by show x = 3; omega⟩⟩
        · exact ⟨2, n - x, by omega, by show n - x < n - 3; omega, Or.inl ⟨by show x = n - (n - x); omega, by show y = n - (n - x + 1); omega⟩⟩
    · rintro ⟨i, j, h1, h2, h⟩
      have := i.2
      unfold eAdj
      split_ifs at h2 h <;> omega

theorem branched_E6 : IsBranched _root_.CoxeterMatrix.E₆ := branched_E le_rfl fun i j => by fin_cases i <;> fin_cases j <;> rfl
theorem branched_E7 : IsBranched _root_.CoxeterMatrix.E₇ := branched_E (by omega) fun i j => by fin_cases i <;> fin_cases j <;> rfl
theorem branched_E8 : IsBranched _root_.CoxeterMatrix.E₈ := branched_E (by omega) fun i j => by fin_cases i <;> fin_cases j <;> rfl

theorem unitProof_VIII93U : UNIT_VIII93U :=
  have hA : ∀ n, 5 ≤ n → RigidFan (_root_.CoxeterMatrix.A n) := fun _ hn => rigidFan_of (TA.irr hn) (TA.rigid hn)
  have hB : ∀ n, 4 ≤ n → RigidFan (_root_.CoxeterMatrix.B n) := fun _ hn => rigidFan_of (TB.irr hn) (TB.rigid hn)
  ⟨⟨hA 5 le_rfl, hB 4 le_rfl, rigidFan_of TF.irr TF.rigid⟩, hA, hB, fun _ _ _ _ h => rigidFan_branched h, fun _ hn => rigidFan_branched (branched_D hn),
    rigidFan_branched branched_E6, rigidFan_branched branched_E7, rigidFan_branched branched_E8⟩

end VIII93U
