/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.O2a

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L35B

/-- Lemma 3.5 (ii) of the earlier paper on shellings. -/
def UNIT_P1L35B : Prop := P1O2A.L35II

end P1L35B

namespace HXP1L35BAux

open F16
open Real

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

-- proofs, specialized to those same definitions.
namespace Bridge

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
private theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
private theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

/-- `B(α_i, α_i) = 1`. -/
private theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
private theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

/-! ### The geometric representation -/

/-- `σ (s i)` is the `i`-th geometric reflection. -/
private theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
private theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

/-- `σ (s i) α_i = -α_i`. -/
private theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

/-- `σ` preserves `B`. -/
private theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
private theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

private theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

private theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  rw [← geometricRepresentation_mul_apply, inv_mul_cancel, geometricRepresentation_one_apply]

/-- `σ (w s_i) α_i = -σ w α_i`. -/
private theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_simpleRoot, map_neg]

/-- Every root has `B(β, β) = 1`. -/
private theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 := by
  rw [geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]

/-! ### Roots -/

private theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

private theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

private theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, geometricRepresentation_one_apply cs _⟩

/-- `0` is not a root. -/
private theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

/-- `W` permutes the roots. -/
private theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hβ
  exact ⟨w * u, i, geometricRepresentation_mul_apply cs w u _⟩

end Bridge

private def IsNonpos (v : B →₀ ℝ) : Prop := ∀ i, v i ≤ 0

/-- The descent criterion and the sign dichotomy for the geometric representation. -/
private def TitsFacts (cs : CoxeterSystem M W) : Prop :=
  (∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
    IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) ∧
  (∀ β ∈ roots cs, (IsNonneg β ∨ IsNonpos β) ∧ ¬ (IsNonneg β ∧ IsNonpos β))

/-- The dihedral coefficients: `x 0 = 0`, `x 1 = 1`, `x (n + 2) = 2 c x (n + 1) - x n`. For
`c = cos θ` this is `x n = sin (n θ) / sin θ` (`dihCoeff_mul_sin`); for `c = 1` it is `x n = n`. -/
private noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

private theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

private theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

private theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

/-- For `c = 1` (the case `M i j = 0`, read as `∞`), `x n = n`. -/
private theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

/-- `x n · sin θ = sin (n θ)` for `c = cos θ`. -/
private theorem dihCoeff_mul_sin (θ : ℝ) (n : ℕ) :
    dihCoeff (cos θ) n * sin θ = sin ((n : ℝ) * θ) ∧
      dihCoeff (cos θ) (n + 1) * sin θ = sin (((n + 1 : ℕ) : ℝ) * θ) := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have key : sin (((n + 1 + 1 : ℕ) : ℝ) * θ) =
        2 * cos θ * sin (((n + 1 : ℕ) : ℝ) * θ) - sin ((n : ℝ) * θ) := by
      have e1 : (((n + 1 + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
      have e2 : (((n + 1 : ℕ) : ℝ)) * θ = ((n : ℝ) + 1) * θ := by push_cast; ring
      have e3 : (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ := by ring
      rw [e1, e2, e3, sin_add, sin_sub]
      ring
    rw [key, dihCoeff_add_two, ← ih.1, ← ih.2]
    ring

/-- `x n ≥ 0` when `m = 0` (read as `∞`), or `m ≥ 2` and `n ≤ m`, for `c = cos (π / m)`. -/
private theorem dihCoeff_nonneg {m : ℕ} (hm : m ≠ 1) {n : ℕ} (h : m = 0 ∨ n ≤ m) :
    0 ≤ dihCoeff (cos (π / (m : ℝ))) n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, div_zero, cos_zero]
    rw [(dihCoeff_cos_zero n).1]
    positivity
  · have hn : n ≤ m := h.resolve_left (by omega)
    have hm2' : 2 ≤ m := by omega
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2'
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hθ0 : 0 < π / (m : ℝ) := div_pos pi_pos hmpos
    have hθπ : π / (m : ℝ) < π := by
      rw [div_lt_iff₀ hmpos]
      nlinarith [pi_pos]
    have hsin : 0 < sin (π / (m : ℝ)) := sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hnθ : (n : ℝ) * (π / (m : ℝ)) ≤ π := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
      calc (n : ℝ) * (π / (m : ℝ)) ≤ (m : ℝ) * (π / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hnm hθ0.le
        _ = π := by field_simp
    have hs : 0 ≤ sin ((n : ℝ) * (π / (m : ℝ))) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) hnθ
    have hx := (dihCoeff_mul_sin (π / (m : ℝ)) n).1
    by_contra hneg
    rw [not_le] at hneg
    have : dihCoeff (cos (π / (m : ℝ))) n * sin (π / (m : ℝ)) < 0 := mul_neg_of_neg_of_pos hneg hsin
    linarith

/-! ### Rank two: the action of an alternating word on `α_i` -/

/-- `s_j (p α_i + q α_j) = p α_i + (2 c p - q) α_j`, `c = cos (π / M i j)`. -/
private theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) j i,
    Bridge.geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

/-- `s_i (p α_i + q α_j) = (2 c q - p) α_i + q α_j`, `c = cos (π / M i j)`. -/
private theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j,
    Bridge.geometricForm_simpleRoot_self (M := M) i]
  simp only [smul_eq_mul]
  module

private theorem alternatingWord_apply (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd (CoxeterSystem.alternatingWord i j k))
        (simpleRoot i) =
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) (k + 1)
        else dihCoeff (cos (π / (M i j : ℝ))) k) • simpleRoot i +
      (if Even k then dihCoeff (cos (π / (M i j : ℝ))) k
        else dihCoeff (cos (π / (M i j : ℝ))) (k + 1)) • simpleRoot j := by
  induction k with
  | zero =>
    simp [CoxeterSystem.alternatingWord, dihCoeff_zero, dihCoeff_one]
  | succ k ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons,
      Bridge.geometricRepresentation_mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hk)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_right hk1, ite_eq_right hk1,
        simple_apply_pair_right, dihCoeff_add_two]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_left hk1, ite_eq_left hk1,
        simple_apply_pair_left, dihCoeff_add_two]

/-! ### Tits' key lemma -/

/-- Coordinates of a nonnegative combination of two nonnegative vectors. -/
private theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

/-- Peel a maximal alternating suffix. At its left endpoint both letters
    are ascents, so induction applies to both simple-root images. -/
private theorem alternatingSuffix (cs : CoxeterSystem M W) (i j : B) (w v : W) (k : ℕ)
    (hw : w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k))
    (hk : cs.length w = cs.length v + k)
    (hb : cs.length v < cs.length (v * cs.simple (if Even k then i else j))) :
    ∃ (u : W) (l : ℕ), k ≤ l ∧ w = u * cs.wordProd (CoxeterSystem.alternatingWord i j l) ∧
      cs.length w = cs.length u + l ∧
      cs.length u < cs.length (u * cs.simple i) ∧ cs.length u < cs.length (u * cs.simple j) := by
  let a := if Even k then j else i
  rcases cs.length_mul_simple v a with ha | ha
  · refine ⟨v, k, le_rfl, hw, hk, ?_⟩
    by_cases h : Even k <;> simp [a, h] at hb ha <;> omega
  · have hp : (if Even (k + 1) then i else j) = a := by
      by_cases h : Even k <;> simp [a, Nat.even_add_one, h]
    obtain ⟨u, l, hl, hwl, hul, hi, hj⟩ := alternatingSuffix cs i j w
      (v * cs.simple a) (k+1) (by
        rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, ← mul_assoc,
          cs.simple_mul_simple_cancel_right]
        exact hw) (by omega) (by rw [hp, cs.simple_mul_simple_cancel_right]; omega)
    exact ⟨u, l, by omega, hwl, hul, hi, hj⟩
termination_by cs.length v
decreasing_by
  change cs.length (v * cs.simple a) < cs.length v
  omega

private theorem nonnegOfAscent (cs : CoxeterSystem M W) (w : W) (i : B)
    (hw : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  by_cases h1 : w = 1
  · subst w
    rw [Bridge.geometricRepresentation_one_apply]
    classical
    intro l
    simp only [simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h1
  change cs.length (w * cs.simple j) < cs.length w at hj
  have hij : i ≠ j := by rintro rfl; omega
  have hjl := cs.length_mul_simple w j
  obtain ⟨u, k, hk, hwu, hul, hui, huj⟩ := alternatingSuffix cs i j w
    (w * cs.simple j) 1 (by simp [CoxeterSystem.alternatingWord])
    (by omega) (by simpa using hj)
  have hlt : cs.length u < cs.length w := by omega
  have hi := nonnegOfAscent cs u i hui
  have hj' := nonnegOfAscent cs u j huj
  have hprod : w * cs.simple i = u * cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)) := by
    rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← mul_assoc, ← hwu]
  have hle := cs.length_mul_le u (cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)))
  rw [← hprod] at hle
  have hul' := cs.length_wordProd_le (CoxeterSystem.alternatingWord j i (k+1))
  rw [CoxeterSystem.length_alternatingWord] at hul'
  have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (k+1)) := by
    unfold CoxeterSystem.IsReduced
    rw [CoxeterSystem.length_alternatingWord]
    omega
  have hM : M i j = 0 ∨ k+1 ≤ M i j := by
    rw [M.symmetric i j]
    by_cases h : M j i = 0
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hh => cs.not_isReduced_alternatingWord j i h hh hred)
  have ha := dihCoeff_nonneg (M.off_diagonal i j hij) hM
  have hb := dihCoeff_nonneg (n := k) (M.off_diagonal i j hij) (hM.imp id (fun h => by omega))
  rw [hwu, Bridge.geometricRepresentation_mul_apply, alternatingWord_apply, map_add, map_smul, map_smul]
  apply isNonneg_add_smul _ _ hi hj' <;> split_ifs <;> assumption
termination_by cs.length w

private theorem titsFacts' (cs : CoxeterSystem M W) : TitsFacts cs := by
  have h1 : ∀ (w : W) (i : B), cs.length w < cs.length (w * cs.simple i) →
      IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
    nonnegOfAscent cs
  have h2 : ∀ (w : W) (i : B), cs.length (w * cs.simple i) < cs.length w →
      IsNonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
    intro w i h
    have h' : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; exact h
    have hn := h1 _ _ h'
    rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
    intro l
    have hl := hn l
    rw [Finsupp.neg_apply] at hl
    linarith
  refine ⟨h1, h2, ?_⟩
  rintro β ⟨w, i, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases cs.length_mul_simple w i with h | h
    · exact Or.inl (h1 w i (by omega))
    · exact Or.inr (h2 w i (by omega))
  · rintro ⟨hn, hp⟩
    apply Bridge.root_ne_zero cs ⟨w, i, rfl⟩
    ext l
    rw [Finsupp.zero_apply]
    exact le_antisymm (hp l) (hn l)

private theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

private theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := by
  intro l
  by_cases h : l = i
  · subst h
    rw [Bridge.simpleRoot_apply_self]
    exact zero_le_one
  · rw [simpleRoot_apply_of_ne h]

private theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Bridge.simpleRoot_mem_roots cs i, isNonneg_simpleRoot i⟩

private theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have := h i
  rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_self] at this
  linarith

/-- `-cos (π / M i i) = 1` (from `B(α_i, α_i) = 1`). -/
private theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [Bridge.geometricForm_simpleRoot_self] at h
  exact h.symm

/-- Step (0): a nonnegative root supported on `{i}` is `α_i`. -/
private theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
    (hnn : IsNonneg β) (i : B) (hsupp : ∀ l, l ≠ i → β l = 0) : β = simpleRoot i := by
  have hβeq : β = Finsupp.single i (β i) := by
    ext l
    by_cases h : l = i
    · subst h
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, hsupp l h]
  have hform : CoxeterMatrix.geometricForm M β β = 1 := by
    obtain ⟨w, j, hw⟩ := hβ
    rw [← hw]
    exact Bridge.geometricForm_root_self cs w j
  rw [hβeq, Bridge.geometricForm_single_single, neg_cos_diag, mul_one] at hform
  have h0 : 0 ≤ β i := hnn i
  have h1 : β i = 1 := by nlinarith
  rw [hβeq, h1]
  rfl

/-- `σ(s_i)` is an involution. -/
private theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v := by
  rw [← Bridge.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Bridge.geometricRepresentation_one_apply]

/-- The coordinates of `σ(s_i) v` away from `i` are those of `v`. -/
private theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

/-- Step (2), third bullet: `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
private theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (hT : TitsFacts cs) (i : B)
    {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i := by
  obtain ⟨hroot, hnn⟩ := hβ
  -- some coordinate `l ≠ i` of `β` is positive
  have hex : ∃ l, l ≠ i ∧ β l ≠ 0 := by
    by_contra hcon
    refine hne (eq_simpleRoot_of_support cs hroot hnn i fun l hl => ?_)
    by_contra hl0
    exact hcon ⟨l, hl, hl0⟩
  obtain ⟨l, hli, hl0⟩ := hex
  have hlpos : 0 < β l := lt_of_le_of_ne (hnn l) (Ne.symm hl0)
  have hroot' := Bridge.geometricRepresentation_mem_roots cs (cs.simple i) hroot
  have hcoord : 0 < CoxeterSystem.geometricRepresentation cs (cs.simple i) β l := by
    rw [simple_apply_apply_of_ne cs i β hli]
    exact hlpos
  have hnn' : IsNonneg (CoxeterSystem.geometricRepresentation cs (cs.simple i) β) := by
    rcases (hT.2.2 _ hroot').1 with h | h
    · exact h
    · exact absurd (h l) (not_le.mpr hcoord)
  refine ⟨⟨hroot', hnn'⟩, ?_⟩
  intro heq
  have hβ' : β = -simpleRoot i := by
    have := congrArg (CoxeterSystem.geometricRepresentation cs (cs.simple i)) heq
    rw [simple_apply_simple_apply, Bridge.geometricRepresentation_simple_simpleRoot] at this
    exact this
  rw [hβ'] at hnn
  exact not_isNonneg_neg_simpleRoot i hnn

/-- Expansion of the canonical form in its first argument along the simple roots. -/
private theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul, simpleRoot]

section Stabiliser

variable (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "V" => B →₀ ℝ

/-- A single linear combination of the marked vectors detects all their
    common orthogonalities on the specified finite set of roots. -/
private theorem genericPoint (R Y : Finset V) :
    ∃ x : V, (∀ g : W, (∀ v ∈ Y, σ g v = v) → σ g x = x) ∧
      ∀ r ∈ R, G r x = 0 → ∀ v ∈ Y, G r v = 0 := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert v Y _ ih =>
    obtain ⟨x, hfix, horth⟩ := ih
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (R.image fun r => -(G r x) / G r v)
    refine ⟨x + c • v, ?_, ?_⟩
    · intro g hg
      rw [map_add, map_smul, hg v (Finset.mem_insert_self _ _),
        hfix g (fun u hu => hg u (Finset.mem_insert_of_mem hu))]
    · intro r hr hz
      rw [map_add, map_smul, smul_eq_mul] at hz
      have hv : G r v = 0 := by
        by_contra hn
        apply hc
        apply Finset.mem_image.mpr
        refine ⟨r, hr, ?_⟩
        apply (div_eq_iff hn).2
        linarith
      have hx : G r x = 0 := by simpa [hv] using hz
      simpa only [Finset.forall_mem_insert] using And.intro hv (horth r hr hx)

private def PositiveAt (x : V) (z : W) : Prop :=
  ∀ r ∈ positiveRoots cs, G r x = 0 → σ z r ∈ positiveRoots cs

private theorem pairing_image (w : W) (r x : V) (hr : G r x = 0) :
    G (σ w r) (σ w x) = 0 := (Bridge.geometricForm_geometricRepresentation cs w r x).trans hr

/-- Crossing a mirror which does not contain the point preserves positivity
    of the roots orthogonal to the point. -/
private theorem crossPositive (x : V) (i : B) (hi : G (simpleRoot i) x ≠ 0)
    {r : V} (hr : r ∈ positiveRoots cs) (ho : G r x = 0) :
    σ (cs.simple i) r ∈ positiveRoots cs :=
  (simple_apply_mem_positiveRoots cs (titsFacts' cs) i hr
    (fun e => hi (e ▸ ho))).1

private theorem pairing_after_simple (i : B) (x : V) :
    G (simpleRoot i) (σ (cs.simple i) x) = -G (simpleRoot i) x := by
  have h := Bridge.geometricForm_geometricRepresentation cs (cs.simple i) (simpleRoot i) x
  rw [Bridge.geometricRepresentation_simple_simpleRoot, map_neg, LinearMap.neg_apply] at h
  linarith

private theorem conjugatePositive (x : V) (g : W) (hg : σ g x = x)
    (hp : PositiveAt cs x g) (i : B) (hi : G (simpleRoot i) x ≠ 0) :
    PositiveAt cs (σ (cs.simple i) x) (cs.simple i * g * cs.simple i) := by
  intro r hr ho
  have hi' : G (simpleRoot i) (σ (cs.simple i) x) ≠ 0 := by
    rw [pairing_after_simple]
    exact neg_ne_zero.mpr hi
  have hsr := crossPositive cs _ i hi' hr ho
  have hso := pairing_image cs (cs.simple i) r _ ho
  rw [simple_apply_simple_apply] at hso
  have hgo := pairing_image cs g _ x hso
  rw [hg] at hgo
  simpa only [Bridge.geometricRepresentation_mul_apply] using
    crossPositive cs x i hi (hp _ hsr hso) hgo

/-- A point fixer which preserves its perpendicular positive roots is trivial. -/
private theorem fixer_eq_one [Fintype B] [Finite W] (x : V) (g : W)
    (hg : σ g x = x) (hp : PositiveAt cs x g) : g = 1 := by
  classical
  let _ := Fintype.ofFinite W
  let S := (Finset.univ : Finset W).filter fun w =>
    PositiveAt cs (σ w x) (w * g * w⁻¹)
  have h1 : (1 : W) ∈ S := by simpa [S] using hp
  let height (v : V) : ℝ := ∑ j : B, v j
  obtain ⟨w, hw, hmax⟩ := S.exists_max_image (fun w => height (σ w x)) ⟨1, h1⟩
  let q := σ w x
  let u := w * g * w⁻¹
  have hfix : σ u q = q := by
    simp only [u, q, Bridge.geometricRepresentation_mul_apply,
      Bridge.geometricRepresentation_inv_apply_apply, hg]
  have hpos : PositiveAt cs q u := (Finset.mem_filter.mp hw).2
  have hdom : ∀ i, 0 ≤ G (simpleRoot i) q := by
    intro i
    by_contra! hneg
    have hnext := conjugatePositive cs q u hfix hpos i hneg.ne
    have hmem : cs.simple i * w ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [q, u, Bridge.geometricRepresentation_mul_apply, mul_inv_rev, cs.inv_simple,
        mul_assoc] using hnext
    have hm := hmax (cs.simple i * w) hmem
    change height (σ (cs.simple i * w) x) ≤ height q at hm
    rw [Bridge.geometricRepresentation_mul_apply] at hm
    change height (σ (cs.simple i) q) ≤ height q at hm
    simp only [height, Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      simpleRoot, Finsupp.single_apply] at hm
    simp at hm
    exact (not_lt_of_ge (by linarith : 0 ≤ G (Finsupp.single i 1) q)) hneg
  have hu : u = 1 := by
    by_contra hu
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hu
    let r := σ u (simpleRoot i)
    have hnon : IsNonpos r := (titsFacts' cs).2.1 u i hi
    have hle : G r q ≤ 0 := by
      rw [form_eq_sum]
      exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hnon k) (hdom k)
    have heq := Bridge.geometricForm_geometricRepresentation cs u (simpleRoot i) q
    rw [hfix] at heq
    change G r q = G (simpleRoot i) q at heq
    have hzero := le_antisymm (heq ▸ hle) (hdom i)
    have hr := hpos _ (simpleRoot_mem_positiveRoots cs i) hzero
    exact ((titsFacts' cs).2.2 r hr.1).2 ⟨hr.2, hnon⟩
  change w * g * w⁻¹ = 1 at hu
  exact (mul_left_cancel (a := w) (show w * g = w * 1 by
    simpa [mul_assoc] using congrArg (fun t => t * w) hu))

/-- Induct down a reduced word for a competing transporter. A simple
    reflection either fixes its endpoint or transports the positivity
    condition across a mirror disjoint from that endpoint. -/
private theorem shortestToPoint [Fintype B] [Finite W] (x : V) (w z : W)
    (hp : PositiveAt cs x z) (he : σ z x = σ w x) :
    z = w ∨ cs.length z < cs.length w := by
  by_cases hw : w = 1
  · subst w
    exact Or.inl (fixer_eq_one cs x z (by simpa using he) hp)
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
  have hd := cs.isLeftDescent_iff.mp hi
  by_cases hwall : G (simpleRoot i) (σ w x) = 0
  · have he' : σ z x = σ (cs.simple i * w) x := by
      rw [Bridge.geometricRepresentation_mul_apply, Bridge.geometricRepresentation_simple_apply,
        hwall, mul_zero, zero_smul, sub_zero, he]
    rcases shortestToPoint x (cs.simple i * w) z hp he' with h | h
    · exact Or.inr (h ▸ hi)
    · exact Or.inr (lt_trans h hi)
  · have hp' : PositiveAt cs x (cs.simple i * z) := by
      intro r hr hor
      have ho := pairing_image cs z r x hor
      rw [he] at ho
      rw [Bridge.geometricRepresentation_mul_apply]
      exact crossPositive cs _ i hwall (hp r hr hor) ho
    have he' : σ (cs.simple i * z) x = σ (cs.simple i * w) x := by
      simp only [Bridge.geometricRepresentation_mul_apply, he]
    rcases shortestToPoint x (cs.simple i * w) (cs.simple i * z) hp' he' with h | h
    · exact Or.inl (mul_left_cancel h)
    · have := cs.length_simple_mul z i
      exact Or.inr (by omega)
termination_by cs.length w

theorem shortestInStabiliserCoset [Fintype B] [Finite W]
    (y : V → V) (f : Finset V) (z g : W)
    (hp : ∀ r ∈ P1OD3.PhiY cs y f, σ z r ∈ positiveRoots cs)
    (hg : g ∈ P1OD3.WY cs y f) (hne : g ≠ 1) :
    cs.length z < cs.length (z * g) := by
  classical
  let _ := Fintype.ofFinite W
  let R := (Finset.univ : Finset (W × B)).image fun p => σ p.1 (simpleRoot p.2)
  obtain ⟨x, hfix, horth⟩ := genericPoint cs R (f.image y)
  have hgp : ∀ a ∈ f, σ g (y a) = y a := (Finset.mem_filter.mp hg).2
  have hx : σ g x = x := hfix g (by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact hgp a ha)
  have hz : PositiveAt cs x z := by
    intro r hr hor
    have hR : r ∈ R := by
      obtain ⟨w, i, hi⟩ := hr.1
      exact Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, hi⟩
    exact hp r ⟨hr, fun a ha => horth r hR hor (y a) (Finset.mem_image_of_mem y ha)⟩
  apply (shortestToPoint cs x (z * g) z hz (by rw [Bridge.geometricRepresentation_mul_apply, hx])).resolve_left
  intro h
  exact hne (mul_left_cancel (a := z) (by simpa only [mul_one] using h.symm))

end Stabiliser

end HXP1L35BAux

theorem P1L35B.unitProof_P1L35B : P1L35B.UNIT_P1L35B := by
  intro B W _ _ M _ _ cs χ b f z hp g hg hne
  exact HXP1L35BAux.shortestInStabiliserCoset cs (P1OD3.yM χ b) f z g hp hg hne
