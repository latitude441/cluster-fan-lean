/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFP2L5

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] [PartialOrder ι] [DecidableLE ι]
  (J : ι → Type*) [∀ Y, Fintype (J Y)] (hc : ∀ Y, J Y → R) (d : ∀ Y, J Y → ι → ℕ)

/-- The zeta function of the poset of flats: `e(Y, X) = 1` for `Y ⊆ X`, else `0`. -/
def e (Y X : ι) : R := if Y ≤ X then 1 else 0

/-- The zeta matrix `E`. -/
def E : Matrix ι ι R := Matrix.of (e (R := R))

/-- `B_m(Y, X) = ∏_j (m h_j)^(dim X_j)` for `Y ⊆ X` (the `j` running over the irreducible components of `W_Y`,
`h_j = hc Y j`, `dim X_j = d Y j X`), else `0`. -/
def bm (m : R) (Y X : ι) : R := if Y ≤ X then ∏ j, (m * hc Y j) ^ (d Y j X) else 0

/-- The matrix `B_m`. -/
def Bm (m : R) : Matrix ι ι R := Matrix.of (bm J hc d m)

/-- `T(m) = E B_m M`. -/
def T (M : Matrix ι ι R) (m : R) : Matrix ι ι R := (E : Matrix ι ι R) * Bm J hc d m * M

/-- **(PN) the identity of the projected normals, multiplied over the components** (the first display of Step 5 of
the proof of Lemma 5): for flats `Y ⊆ X`, scalars `t_j` (one per component of `W_Y`) and `m`,
`∏_j (t_j + m h_j)^(dim X_j) = ∑_{Y ⊆ Z ⊆ X} (∏_j t_j^(dim Z_j)) B_m(Z, X)`. -/
def PN : Prop :=
  ∀ Y X : ι, Y ≤ X → ∀ (t : J Y → R) (m : R),
    ∏ j, (t j + m * hc Y j) ^ (d Y j X) =
      ∑ Z ∈ Finset.univ.filter (fun Z => Y ≤ Z ∧ Z ≤ X), (∏ j, t j ^ (d Y j Z)) * bm J hc d m Z X

omit [DecidableEq ι] in
theorem sum_split (Y X : ι) (f : ι → R) (g : ι → R) (hg : ∀ Z, ¬ Z ≤ X → g Z = 0) :
    ∑ Z, (if Y ≤ Z then f Z else 0) * g Z =
      ∑ Z ∈ Finset.univ.filter (fun Z => Y ≤ Z ∧ Z ≤ X), f Z * g Z := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h1 : Y ≤ Z <;> by_cases h2 : Z ≤ X <;> simp [h1, h2, hg Z]

omit [DecidableEq ι] in
theorem filter_empty (Y X : ι) (hYX : ¬ Y ≤ X) :
    Finset.univ.filter (fun Z => Y ≤ Z ∧ Z ≤ X) = ∅ := by
  ext Z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h1, h2⟩
  exact hYX (le_trans h1 h2)

omit [DecidableEq ι] in
theorem bm_zero (m : R) (Z X : ι) (hZ : ¬ Z ≤ X) : bm J hc d m Z X = 0 := by
  unfold bm; rw [if_neg hZ]

/-- **Step 5, first consequence: `B_(a+b) = B_b B_a`.** -/
theorem B_semigroup (hPN : PN J hc d) (a b : R) : Bm J hc d (a + b) = Bm J hc d b * Bm J hc d a := by
  ext Y X
  rw [mul_apply]
  show bm J hc d (a + b) Y X = ∑ Z, bm J hc d b Y Z * bm J hc d a Z X
  have hrw : ∀ Z, bm J hc d b Y Z * bm J hc d a Z X =
      (if Y ≤ Z then ∏ j, (b * hc Y j) ^ (d Y j Z) else 0) * bm J hc d a Z X := fun Z => rfl
  rw [Finset.sum_congr rfl (fun Z _ => hrw Z)]
  rw [sum_split Y X _ _ (bm_zero J hc d a · X)]
  by_cases hYX : Y ≤ X
  · rw [← hPN Y X hYX (fun j => b * hc Y j) a]
    unfold bm
    rw [if_pos hYX]
    apply Finset.prod_congr rfl
    intro j _
    rw [show (a + b) * hc Y j = b * hc Y j + a * hc Y j by ring]
  · rw [filter_empty Y X hYX, Finset.sum_empty]
    exact bm_zero J hc d (a + b) Y X hYX

/-- **Step 5, second consequence: `(E B_m)(Y, X) = ∏_j (1 + m h_j)^(dim X_j)`** for `Y ⊆ X` (and `0` otherwise). -/
theorem EB_apply (hPN : PN J hc d) (m : R) (Y X : ι) :
    ((E : Matrix ι ι R) * Bm J hc d m) Y X = if Y ≤ X then ∏ j, (1 + m * hc Y j) ^ (d Y j X) else 0 := by
  rw [mul_apply]
  show ∑ Z, e Y Z * bm J hc d m Z X = _
  have hrw : ∀ Z, (e Y Z : R) * bm J hc d m Z X =
      (if Y ≤ Z then (1 : R) else 0) * bm J hc d m Z X := fun Z => rfl
  rw [Finset.sum_congr rfl (fun Z _ => hrw Z)]
  rw [sum_split Y X (fun _ => (1 : R)) _ (bm_zero J hc d m · X)]
  by_cases hYX : Y ≤ X
  · rw [if_pos hYX]
    have h := hPN Y X hYX (fun _ => 1) m
    rw [h]
    apply Finset.sum_congr rfl
    intro Z _
    simp only [one_pow, Finset.prod_const_one, one_mul]
  · rw [filter_empty Y X hYX, Finset.sum_empty, if_neg hYX]

/-- The case of one component (`W_Y` irreducible, e.g. `Y = 0`): `(E B_m)(Y, X) = (1 + m h)^(dim X_1)`. -/
theorem EB_apply_unique (hPN : PN J hc d) (m : R) (Y X : ι) [Unique (J Y)] (hYX : Y ≤ X) :
    ((E : Matrix ι ι R) * Bm J hc d m) Y X = (1 + m * hc Y default) ^ (d Y default X) := by
  rw [EB_apply J hc d hPN m Y X, if_pos hYX, Fintype.prod_unique]

/-- `(E B_m M)(Y, X) = ∑_Z [Y ⊆ Z] ∏_j (1 + m h_j)^(d Y j Z) M(Z, X)`. -/
theorem T_apply (hPN : PN J hc d) (M : Matrix ι ι R) (m : R) (Y X : ι) :
    T J hc d M m Y X = ∑ Z, (if Y ≤ Z then ∏ j, (1 + m * hc Y j) ^ (d Y j Z) else 0) * M Z X := by
  unfold T
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro Z _
  rw [EB_apply J hc d hPN m Y Z]

/-- **Lemma 5, the semigroup identity `T(a + b) = T(b) T(a)`**, for any `M` with `M E = 1` (the Möbius matrix). -/
theorem T_semigroup (hPN : PN J hc d) (M : Matrix ι ι R) (hME : M * (E : Matrix ι ι R) = 1) (a b : R) :
    T J hc d M (a + b) = T J hc d M b * T J hc d M a := by
  unfold T
  rw [B_semigroup J hc d hPN a b]
  have h : (E : Matrix ι ι R) * Bm J hc d b * M * ((E : Matrix ι ι R) * Bm J hc d a * M) =
      (E : Matrix ι ι R) * Bm J hc d b * (M * (E : Matrix ι ι R)) * Bm J hc d a * M := by
    simp only [Matrix.mul_assoc]
  rw [h, hME, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end LFP2L5
