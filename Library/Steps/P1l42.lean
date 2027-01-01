/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1fc1p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L42

open F1 F16 FUSS P1OF

/-- The form `E(a, b) = (a, c_K λ(b))` of Section 4.2. -/
noncomputable def E {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  F16.CoxeterMatrix.geometricForm M a (CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWU.lamV χ b))

/-- **Lemma 4.2 of the earlier paper on shellings**. -/
def L42 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ a ∈ positiveRoots cs, ∀ b ∈ positiveRoots cs, ∀ k l : ℕ, 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m → (a, k) ≠ (b, l) →
        (k < l → (CompatP χ m (a, k) (b, l) ↔ E χ a b = 0)) ∧
        (k = l → (CompatP χ m (a, k) (b, l) ↔ 0 ≤ E χ a b ∧ 0 ≤ E χ b a))

/-- Lemma 4.2 of the earlier paper on shellings. -/
def UNIT_P1L42 : Prop := L42

end P1L42

namespace HXP1L42Aux

open F16 Real

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

namespace Bridge
/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

/-! ### The geometric representation -/

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v := by
  rw [← geometricRepresentation_mul_apply, inv_mul_cancel, geometricRepresentation_one_apply]

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) := fun u v h => by
  rw [← geometricRepresentation_inv_apply_apply cs w u, h, geometricRepresentation_inv_apply_apply]

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_simpleRoot, map_neg]

/-- Every root has `B(β, β) = 1`. -/
theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 := by
  rw [geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]

/-! ### Roots -/

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot] at this

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, geometricRepresentation_one_apply cs _⟩

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  intro h
  apply simpleRoot_ne_zero i
  have := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) h
  rwa [geometricRepresentation_inv_apply_apply, map_zero] at this

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hβ
  exact ⟨w * u, i, geometricRepresentation_mul_apply cs w u _⟩

theorem orderOf_simple_mul_simple (cs : CoxeterSystem M W) (i j : B) :
    orderOf (cs.simple i * cs.simple j) = M i j :=
  F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j

end Bridge

/-- The dihedral coefficients: `x 0 = 0`, `x 1 = 1`, `x (n + 2) = 2 c x (n + 1) - x n`. For
`c = cos θ` this is `x n = sin (n θ) / sin θ` (`dihCoeff_mul_sin`); for `c = 1` it is `x n = n`. -/
noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

/-- For `c = 1` (the case `M i j = 0`, read as `∞`), `x n = n`. -/
theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

/-- `x n · sin θ = sin (n θ)` for `c = cos θ`. -/
theorem dihCoeff_mul_sin (θ : ℝ) (n : ℕ) :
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
theorem dihCoeff_nonneg {m : ℕ} (hm : m ≠ 1) {n : ℕ} (h : m = 0 ∨ n ≤ m) :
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
theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) j i,
    Bridge.geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

/-- `s_i (p α_i + q α_j) = (2 c q - p) α_i + q α_j`, `c = cos (π / M i j)`. -/
theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [Bridge.geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i j,
    Bridge.geometricForm_simpleRoot_self (M := M) i]
  simp only [smul_eq_mul]
  module

theorem alternatingWord_apply (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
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
theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

/-- Strip a longest alternating suffix ending in a descent. The remaining element has both ascents. -/
private theorem alternating_suffix (cs : CoxeterSystem M W) (w : W) (i j : B)
    (hj : cs.IsRightDescent w j) :
    ∃ (v : W) (k : ℕ), 0 < k ∧ w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) ∧
      cs.length w = cs.length v + k ∧ cs.length v < cs.length (v * cs.simple i) ∧
      cs.length v < cs.length (v * cs.simple j) := by
  classical
  let P (n : ℕ) := ∃ (v : W) (k : ℕ), cs.length v = n ∧ 0 < k ∧
      w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) ∧ cs.length w = n + k
  have hj' : cs.length (w * cs.simple j) < cs.length w := hj
  have ex : ∃ n, P n := by
    refine ⟨_, w * cs.simple j, 1, rfl, by decide, ?_, ?_⟩
    · simp [CoxeterSystem.alternatingWord]
    · rcases cs.length_mul_simple w j with h | h <;> omega
  obtain ⟨v, k, hn, hk, he, hl⟩ := Nat.find_spec ex
  let e := if Even k then j else i
  let f := if Even k then i else j
  have hnext : cs.length v < cs.length (v * cs.simple e) := by
    by_contra! hh
    rcases cs.length_mul_simple v e with hu | hu
    · omega
    · apply Nat.find_min ex (m := cs.length (v * cs.simple e)) (by omega)
      refine ⟨v * cs.simple e, k + 1, rfl, by omega, ?_, by omega⟩
      rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, ← mul_assoc]
      change w = v * cs.simple e * cs.simple e * _
      rwa [cs.simple_mul_simple_cancel_right]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hprev : cs.length v < cs.length (v * cs.simple f) := by
    have hsplit : w = (v * cs.simple f) * cs.wordProd (CoxeterSystem.alternatingWord i j d) := by
      rw [he, CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, ← mul_assoc]
      congr 3
      dsimp [f]
      by_cases h : Even d <;> simp [Nat.even_add_one, h]
    have h1 := cs.length_mul_le (v * cs.simple f) (cs.wordProd (CoxeterSystem.alternatingWord i j d))
    have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j d)
    rw [← hsplit] at h1
    rw [CoxeterSystem.length_alternatingWord] at h2
    omega
  refine ⟨v, d+1, hk, he, by omega, ?_⟩
  by_cases h : Even (d+1) <;> simp [e, f, h] at hnext hprev <;> exact ⟨by assumption, by assumption⟩

theorem nonneg_of_ascent (cs : CoxeterSystem M W) (w : W) (i : B)
    (hi : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  classical
  induction n : cs.length w using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    by_cases hw : w = 1
    · subst w
      intro j
      simp [simpleRoot, Finsupp.single_apply]
      split <;> norm_num
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    have hji : i ≠ j := by
      intro he
      subst j
      exact (not_lt_of_gt hi) hj
    obtain ⟨v, k, hk, he, hl, hvi, hvj⟩ := alternating_suffix cs w i j hj
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (k+1)) := by
      change cs.length _ = _
      rw [CoxeterSystem.length_alternatingWord]
      have hlen := cs.length_wordProd_le (CoxeterSystem.alternatingWord j i (k+1))
      rw [CoxeterSystem.length_alternatingWord] at hlen
      have h' := cs.length_mul_le v (cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)))
      have he' : v * cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)) = w * cs.simple i := by
        rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← mul_assoc, ← he]
      rw [he'] at h'
      omega
    have hM : M i j = 0 ∨ k+1 ≤ M i j := by
      rw [M.symmetric]
      by_contra! h
      exact cs.not_isReduced_alternatingWord j i h.1 h.2 hred
    have hp := dihCoeff_nonneg (M.off_diagonal i j hji) (n := k) (hM.imp_right (by omega))
    have hq := dihCoeff_nonneg (M.off_diagonal i j hji) hM
    have hv1 := ih (cs.length v) (by omega) v i hvi rfl
    have hv2 := ih (cs.length v) (by omega) v j hvj rfl
    rw [he, Bridge.geometricRepresentation_mul_apply, alternatingWord_apply, map_add, map_smul, map_smul]
    exact isNonneg_add_smul (by split <;> assumption) (by split <;> assumption) hv1 hv2

theorem root_sign (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) :
    IsNonneg a ∨ IsNonneg (-a) := by
  obtain ⟨w, i, rfl⟩ := ha
  rcases cs.length_mul_simple w i with h | h
  · exact Or.inl (nonneg_of_ascent cs w i (by omega))
  · right
    have h' : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; omega
    simpa only [Bridge.geometricRepresentation_mul_simple_simpleRoot] using nonneg_of_ascent cs _ i h'

section Form
variable [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

omit [Fintype B] in
private theorem form_nondegenerate [Finite W] (cs : CoxeterSystem M W) (x : B →₀ ℝ)
    (hx : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) x = 0) : x = 0 := by
  classical
  let _ := Fintype.ofFinite W
  let R := CoxeterSystem.geometricRepresentation cs
  have hfix (g : W) : R g x = x := by
    induction g using cs.simple_induction_left with
    | one => simp [R]
    | mul_simple_left g i ih =>
      rw [map_mul, Module.End.mul_apply, ih]
      simp [R, Bridge.geometricRepresentation_simple_apply, hx]
  -- The orbit sum vanishes on each simple root, whereas it multiplies a fixed vector by |W|.
  let S (v : B →₀ ℝ) := ∑ g : W, R g v
  have hS (v : B →₀ ℝ) : S v = 0 := by
    induction v using Finsupp.induction_linear with
    | zero => simp [S]
    | add a b ha hb => simpa [S, Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb
    | single i t =>
      have hs : S (simpleRoot i) = -S (simpleRoot i) := calc
        _ = ∑ g : W, R (g * cs.simple i) (simpleRoot i) :=
          Fintype.sum_equiv (Equiv.mulRight (cs.simple i)) _ _ (fun _ => rfl) |>.symm
        _ = _ := by simp only [S, R, Bridge.geometricRepresentation_mul_simple_simpleRoot,
          Finset.sum_neg_distrib]
      have hz : S (simpleRoot i) = 0 := by
        ext j
        have h := congrArg (fun v : B →₀ ℝ => v j) hs
        simp only [Finsupp.neg_apply] at h
        change _ = (0 : ℝ)
        linarith
      have ht : Finsupp.single i t = t • simpleRoot i := by simp [simpleRoot]
      simpa [S, ht, ← Finset.smul_sum] using congrArg (t • ·) hz
  have he := hS x
  simp only [S, hfix, Finset.sum_const, Finset.card_univ] at he
  exact (smul_eq_zero.mp he).resolve_left Fintype.card_ne_zero

open Classical in
theorem weight_spec [Finite W] (cs : CoxeterSystem M W) (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap.comp
      (LinearMap.pi fun k => F16.CoxeterMatrix.geometricForm M (simpleRoot k))
  have hT (x : B →₀ ℝ) (k : B) : T x k = F16.CoxeterMatrix.geometricForm M (simpleRoot k) x :=
    rfl
  have hi : Function.Injective T := (LinearMap.ker_eq_bot.mp) (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    apply form_nondegenerate cs x
    intro k
    simp only [← hT, hx, Finsupp.zero_apply]))
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi (Finsupp.single i (1/2 : ℝ))
  have spec : ∃ v : B →₀ ℝ, ∀ k, TWM.corootPair M v k = if k = i then 1 else 0 := by
    refine ⟨v, fun k => ?_⟩
    rw [TWM.corootPair, Bridge.geometricForm_simpleRoot_self, div_one,
      Bridge.geometricForm_comm, ← hT, hv, Finsupp.single_apply]
    by_cases h : i = k <;> simp [Ne.symm, *]
  have hj := Classical.epsilon_spec spec j
  change TWM.corootPair M (TWM.fundW M i) j = _ at hj
  rwa [TWM.corootPair, Bridge.geometricForm_simpleRoot_self, div_one, Bridge.geometricForm_comm] at hj

omit [Fintype B] in
theorem simple_action (cs : CoxeterSystem M W) (i : B) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x =
      x - (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x) • F16.simpleRoot i := by
  unfold F16.CoxeterSystem.geometricRepresentation
  rw [cs.lift_apply_simple]
  simp [F16.CoxeterMatrix.geometricReflection, F16.simpleRoot, two_mul]

theorem lam_pair [Finite W] (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWU.lamV χ x) =
      x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (F16.simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

omit [Fintype B] in
theorem parabolic_outside (cs : CoxeterSystem M W) {L : Finset B} {z : W} (hz : z ∈ F16.parabolic cs ↑L) (h : B)
    (hh : h ∉ L) (x : B →₀ ℝ) : (F16.CoxeterSystem.geometricRepresentation cs z x) h = x h := by
  classical
  revert x
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    intro x
    have hne : i ≠ h := fun e => hh (e ▸ hi)
    simp [simple_action, F16.simpleRoot, Ne.symm hne]
  | one => simp
  | mul u w _ _ hu hw =>
    intro x
    simpa [map_mul, Module.End.mul_apply] using (hu _).trans (hw x)
  | inv u _ hu =>
    intro x
    have hh' := hu (F16.CoxeterSystem.geometricRepresentation cs u⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hh'
    exact hh'.symm

omit [Fintype B] in
private theorem prod_mem (cs : CoxeterSystem M W) (A : Finset B) (hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    A.noncommProd cs.simple hc ∈ F16.parabolic cs ↑A :=
  Finset.noncommProd_induction A _ hc _ (fun _ _ => Subgroup.mul_mem _) (Subgroup.one_mem _)
    fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem colour_action_coord (b : Bool) (x : B →₀ ℝ) (i : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) i =
      x i - (if χ.colour i = b then
        2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x else 0) := by
  classical
  let A := Finset.univ.filter fun k => χ.colour k = b
  have hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro j hj k hk _
    exact χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  change (F16.CoxeterSystem.geometricRepresentation cs (A.noncommProd cs.simple hc) x) i = _
  by_cases hi : χ.colour i = b
  · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hc' : (↑(A.erase i) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      hc.mono (Finset.erase_subset i A)
    rw [← A.noncommProd_erase_mul hiA cs.simple hc hc', map_mul, Module.End.mul_apply]
    trans (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) i
    · exact parabolic_outside cs (prod_mem cs (A.erase i) hc') i (Finset.notMem_erase i A) _
    · simp [simple_action, F16.simpleRoot, hi]
  · rw [ite_eq_right hi, sub_zero]
    exact parabolic_outside cs (prod_mem cs A hc) i (by simpa [A] using hi) x

theorem prod_mul_self (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  have key : ∀ (S : Finset B) (hS : (↑S : Set B).Pairwise (Function.onFun Commute cs.simple)),
      (∀ x ∈ S, χ.colour x = b) → S.noncommProd cs.simple hS * S.noncommProd cs.simple hS = 1 := by
    intro S hS hSb
    rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hS hS
      (fun x hx y hy _ => χ.comm x y ((hSb x (Finset.mem_coe.1 hx)).trans (hSb y (Finset.mem_coe.1 hy)).symm))]
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x _ => by rw [Pi.mul_apply, cs.simple_mul_simple_self]),
      one_pow]
  exact key _ _ (fun x hx => (Finset.mem_filter.1 hx).2)

private noncomputable abbrev act (b : Bool) := σ (χ.prod b)
private noncomputable abbrev gam := σ (χ.prod false * χ.prod true)

private theorem twice (b : Bool) (x : B →₀ ℝ) : act χ b (act χ b x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, prod_mul_self, map_one]; rfl

private theorem adj (b : Bool) (x y : B →₀ ℝ) : G (act χ b x) y = G x (act χ b y) := by
  conv_lhs => rhs; rw [← twice χ b y]
  exact Bridge.geometricForm_geometricRepresentation cs _ _ _

private theorem lam_inverse [Finite W] (v : B →₀ ℝ) :
    (act χ false - act χ true) (TWU.lamV χ v) = v := by
  ext i
  change (act χ false (TWU.lamV χ v)) i - (act χ true (TWU.lamV χ v)) i = _
  simp only [act, colour_action_coord, lam_pair]
  cases h : χ.colour i <;> simp [TWU.epsCol, h]

private theorem diff_inj [Finite W] : Function.Injective (act χ false - act χ true) :=
  LinearMap.injective_iff_surjective.mpr fun v => ⟨_, lam_inverse χ v⟩

private theorem lam_reflect [Finite W] (x : B →₀ ℝ) :
    TWU.lamV χ (act χ true x) = -act χ false (TWU.lamV χ x) := by
  apply diff_inj χ
  rw [lam_inverse]
  conv_lhs => arg 2; rw [← lam_inverse χ x]
  simp [LinearMap.sub_apply, twice, sub_eq_add_neg, add_comm]

private theorem lam_symmetric [Finite W] (x y : B →₀ ℝ) :
    G x (TWU.lamV χ y) = G y (TWU.lamV χ x) := by
  have exp (v w : B →₀ ℝ) : 2 * G v (TWU.lamV χ w) = ∑ i, v i * (w i * TWU.epsCol χ i) := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, add_mul, mul_add, ha, hb, Finset.sum_add_distrib]
    | single i t =>
      have he : Finsupp.single i t = t • simpleRoot i := by simp [simpleRoot]
      conv_lhs => rw [he, LinearMap.BilinForm.smul_left, mul_left_comm, lam_pair]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
  have hh : 2 * G x (TWU.lamV χ y) = 2 * G y (TWU.lamV χ x) := by
    rw [exp, exp]; apply Finset.sum_congr rfl; intro i hi; ring
  linarith

theorem E_twist [Finite W] (x y : B →₀ ℝ) : P1L42.E χ (gam χ x) y = -P1L42.E χ y x := by
  change G (σ (χ.prod false * χ.prod true) x) (act χ false (TWU.lamV χ y)) = -_
  rw [Bridge.geometricRepresentation_mul_apply, Bridge.geometricForm_geometricRepresentation,
    lam_symmetric χ, lam_reflect χ, map_neg]
  rfl

omit [Fintype B] in
private theorem same_orth {i j : B} (hne : i ≠ j) (hc : χ.colour i = χ.colour j) :
    G (simpleRoot i) (simpleRoot j) = 0 := by
  have hp : (cs.simple i * cs.simple j)^2 = 1 := by
    rw [(χ.comm i j hc).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [Bridge.orderOf_simple_mul_simple] at hd
  have he := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (M.off_diagonal i j hne)
  rw [Bridge.geometricForm_simpleRoot_simpleRoot, he]
  simp

private theorem own (i : B) (b : Bool) (hi : χ.colour i = b) : act χ b (simpleRoot i) = -simpleRoot i := by
  classical
  ext j
  change (σ (χ.prod b) (simpleRoot i)) j = _
  rw [colour_action_coord]
  by_cases hij : j = i
  · subst j; rw [Bridge.geometricForm_simpleRoot_self]; norm_num [hi, simpleRoot]
  · by_cases hj : χ.colour j = b
    · rw [ite_eq_left hj, same_orth χ hij (hj.trans hi.symm)]
      simp [simpleRoot, Ne.symm hij]
    · simp [hj, simpleRoot, Ne.symm hij]

private theorem coeff_other (b : Bool) (x : B →₀ ℝ) {i : B} (hi : χ.colour i ≠ b) :
    (act χ b x) i = x i := by simp [act, colour_action_coord, hi]

omit [Fintype B] in
private theorem simple_pos (i : B) : simpleRoot i ∈ positiveRoots cs := by
  refine ⟨Bridge.simpleRoot_mem_roots cs i, fun j => ?_⟩
  classical
  simp [simpleRoot, Finsupp.single_apply]; split <;> norm_num

omit [Fintype B] in
private theorem neg_not_pos (i : B) : -simpleRoot i ∉ positiveRoots cs := by
  intro hp
  have h := hp.2 i
  norm_num [simpleRoot] at h

private theorem step_pos (b : Bool) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (he : ¬∃ i, χ.colour i = b ∧ x = simpleRoot i) : act χ b x ∈ positiveRoots cs := by
  classical
  have hr := Bridge.geometricRepresentation_mem_roots cs (χ.prod b) hx.1
  refine ⟨hr, (root_sign cs hr).resolve_right (fun hn => ?_)⟩
  have hz (i : B) (hi : χ.colour i ≠ b) : x i = 0 := by
    have h := hn i
    change 0 ≤ -(act χ b x) i at h
    rw [coeff_other χ b x hi] at h
    linarith [hx.2 i]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h; apply Bridge.root_ne_zero cs hx.1; ext i; exact h i
  have hic : χ.colour i = b := by by_contra h; exact hi (hz i h)
  have hg : G (simpleRoot i) x = x i := by
    conv_lhs => arg 2; rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single i]
    · have h : Finsupp.single i (x i) = x i • simpleRoot i := by simp [simpleRoot]
      simp [h, Bridge.geometricForm_simpleRoot_self]
    · intro j hj hji
      have hjc : χ.colour j = b := by by_contra hc; exact (Finsupp.mem_support_iff.mp hj) (hz j hc)
      have h : Finsupp.single j (x j) = x j • simpleRoot j := by simp [simpleRoot]
      simp [h, same_orth χ (Ne.symm hji) (hic.trans hjc.symm)]
    · intro hn; exact (hn (Finsupp.mem_support_iff.mpr hi)).elim
  have hsi := root_sign cs (Bridge.geometricRepresentation_mem_roots cs (cs.simple i) hx.1)
  rw [Bridge.geometricRepresentation_simple_apply, hg] at hsi
  have hneg := hsi.resolve_left (fun h => by
    have h' := h i
    simp [simpleRoot] at h'
    linarith [lt_of_le_of_ne (hx.2 i) (Ne.symm hi)])
  have heq : x = (x i) • simpleRoot i := by
    ext j
    by_cases hj : i = j
    · subst j; simp [simpleRoot]
    · have hh := hneg j
      simp [simpleRoot, hj] at hh ⊢
      linarith [hx.2 j]
  have hnorm : G x x = 1 := by obtain ⟨w,j,h⟩ := hx.1; rw [← h]; exact Bridge.geometricForm_root_self cs w j
  conv at hnorm => lhs; rw [heq, LinearMap.BilinForm.smul_left, map_smul,
    smul_eq_mul, Bridge.geometricForm_simpleRoot_self, mul_one]
  have h1 : x i = 1 := by nlinarith [hx.2 i]
  exact he ⟨i, hic, by simpa [h1] using heq⟩

/-- First positive root after the negative simple label at a node. -/
private noncomputable def entry (i : B) : B →₀ ℝ :=
  if χ.colour i then act χ false (simpleRoot i) else simpleRoot i

/-- Last positive root before the negative simple label at a node. -/
private noncomputable def exitRoot (i : B) : B →₀ ℝ :=
  if χ.colour i then simpleRoot i else act χ true (simpleRoot i)

omit [Fintype B] in
private theorem simple_inj : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  classical
  intro i j h
  by_contra hn
  have h' := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot, hn] at h'

private theorem entry_pos (i : B) : entry χ i ∈ positiveRoots cs := by
  unfold entry; split
  · rename_i hc
    apply step_pos χ _ (simple_pos i)
    rintro ⟨j,hj,he⟩; rw [← simple_inj he] at hj; simp_all
  · exact simple_pos i

private theorem exit_pos (i : B) : exitRoot χ i ∈ positiveRoots cs := by
  unfold exitRoot; split
  · exact simple_pos i
  · rename_i hc
    apply step_pos χ _ (simple_pos i)
    rintro ⟨j,hj,he⟩; rw [← simple_inj he] at hj; simp_all

private theorem gam_exit (i : B) : gam χ (exitRoot χ i) = -entry χ i := by
  rw [gam, Bridge.geometricRepresentation_mul_apply]
  change act χ false (act χ true _) = _
  cases h : χ.colour i <;> simp [exitRoot, entry, h, twice, own χ i _ h]

private theorem entry_E [Finite W] (i : B) (x : B →₀ ℝ) :
    2 * P1L42.E χ (entry χ i) x = x i := by
  cases h : χ.colour i with
  | true =>
    simp only [P1L42.E, entry, h, ite_true, act, Bridge.geometricForm_geometricRepresentation]
    rw [lam_pair]; simp [TWU.epsCol,h]
  | false =>
    change 2 * G (entry χ i) (act χ false (TWU.lamV χ x)) = _
    rw [entry, h]; simp only [Bool.false_eq_true, ite_false]
    rw [← adj, own χ i _ h, map_neg, LinearMap.neg_apply]
    linarith [show 2 * G (simpleRoot i) (TWU.lamV χ x) = -(x i) by
      simpa [TWU.epsCol,h] using lam_pair χ x i]

private theorem exit_E [Finite W] (x : B →₀ ℝ) (i : B) :
    2 * P1L42.E χ x (exitRoot χ i) = x i := by
  have h := E_twist χ (exitRoot χ i) x
  rw [gam_exit] at h
  simp only [P1L42.E, map_neg, LinearMap.neg_apply, neg_inj] at h
  exact (congrArg (2 * ·) h).symm.trans (entry_E χ i x)

private theorem entry_inj [Finite W] : Function.Injective (entry χ) := by
  classical
  intro i j h
  by_contra hn
  have h1 := entry_E χ i (simpleRoot i)
  rw [h, entry_E] at h1
  simp [simpleRoot, hn] at h1

private theorem exit_inj [Finite W] : Function.Injective (exitRoot χ) := by
  intro i j h
  apply entry_inj χ
  have h' := congrArg (gam χ) h
  simpa only [gam_exit, neg_inj] using h'

private theorem gamma_inj : Function.Injective (gam χ) :=
  Bridge.geometricRepresentation_apply_injective cs _

private theorem ordinary_pos {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (he : ∀ i, x ≠ exitRoot χ i) : gam χ x ∈ positiveRoots cs := by
  have hJ := step_pos χ true hx (fun ⟨i,hi,hi'⟩ => he i (by simpa [exitRoot, hi] using hi'))
  rw [gam, Bridge.geometricRepresentation_mul_apply]
  apply step_pos χ false hJ
  rintro ⟨i,hi,hi'⟩
  apply he i
  rw [exitRoot, hi]; simp only [Bool.false_eq_true, ite_false]
  rw [← hi', twice]

private theorem gam_twist_both [Finite W] (x y : B →₀ ℝ) :
    P1L42.E χ (gam χ x) (gam χ y) = P1L42.E χ x y := by rw [E_twist, E_twist, neg_neg]

private inductive Label (B : Type)
  | neg (i : B)
  | pos (x : B →₀ ℝ) (k : ℕ)

private noncomputable def pair : Label B → (B →₀ ℝ) × ℕ
  | .neg i => (-simpleRoot i, 1)
  | .pos x k => (x,k)

private def Valid (m : ℕ) : Label B → Prop
  | .neg _ => True
  | .pos x k => x ∈ positiveRoots cs ∧ 1 ≤ k ∧ k ≤ m

private inductive Move (m : ℕ) : Label B → Label B → Prop
  | inc (x : B →₀ ℝ) (k : ℕ) (hx : x ∈ positiveRoots cs) (hk : 1 ≤ k) (hlt : k < m) :
      Move m (.pos x k) (.pos x (k+1))
  | ord (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) (he : ∀ i, x ≠ exitRoot χ i) :
      Move m (.pos x m) (.pos (gam χ x) 1)
  | leave (i : B) : Move m (.pos (exitRoot χ i) m) (.neg i)
  | enter (i : B) : Move m (.neg i) (.pos (entry χ i) 1)

private theorem exists_move (m : ℕ) (a : Label B) (ha : Valid (cs := cs) m a) :
    ∃ a', Move χ m a a' := by
  classical
  cases a with
  | neg i => exact ⟨_, .enter i⟩
  | pos x k =>
    obtain ⟨hx,hk,hm⟩ := ha
    rcases lt_or_eq_of_le hm with hl | rfl
    · exact ⟨_,.inc x k hx hk hl⟩
    · by_cases h : ∃ i, x = exitRoot χ i
      · obtain ⟨i,rfl⟩ := h; exact ⟨_,.leave i⟩
      · exact ⟨_,.ord x hx (not_exists.mp h)⟩

private theorem move_valid {m : ℕ} (hm : 1 ≤ m) {a a' : Label B} (h : Move χ m a a') :
    Valid (cs := cs) m a' := by
  cases h with
  | inc x k hx hk hl => exact ⟨hx, by omega, by omega⟩
  | ord x hx he => exact ⟨ordinary_pos χ hx he, by decide, hm⟩
  | leave => trivial
  | enter i => exact ⟨entry_pos χ i, by decide, hm⟩

omit [Fintype B] in
private theorem pos_not_neg {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    ¬∃ i, χ.colour i = false ∧ x = -simpleRoot i := by
  rintro ⟨i,_,rfl⟩; exact neg_not_pos i hx

private theorem move_rot [Finite W] {m : ℕ} {a a' : Label B} (h : Move χ m a a') :
    P1OF.rotP χ m (pair a) = pair a' := by
  classical
  cases h with
  | inc x k hx hk hl => simp [P1OF.rotP,pair,hx,hl]
  | ord x hx he =>
    have hJ : ¬ ∃ j, χ.colour j = true ∧ x = simpleRoot j := by
      rintro ⟨j,hj,heq⟩; apply he j; simpa [exitRoot,hj] using heq
    simp [P1OF.rotP, pair, P1OF.RP, hJ, pos_not_neg χ hx, gam]
  | leave i =>
    have hpos := exit_pos χ i
    simp only [pair, P1OF.rotP, lt_self_iff_false, and_false, ite_false, Prod.mk.injEq, and_true]
    cases hi : χ.colour i with
    | true =>
      have he : exitRoot χ i = simpleRoot i := by simp [exitRoot,hi]
      rw [P1OF.RP, ite_eq_left ⟨i,hi,he⟩, he]
    | false =>
      have hn : ¬ ∃ j, χ.colour j = true ∧ exitRoot χ i = simpleRoot j := by
        rintro ⟨j,hj,he⟩
        have eq : i = j := exit_inj χ (by simpa [exitRoot,hj] using he : exitRoot χ i = exitRoot χ j)
        simp_all
      rw [P1OF.RP, ite_eq_right hn, ite_eq_right (pos_not_neg χ hpos)]
      simpa only [entry,hi,Bool.false_eq_true,ite_false] using gam_exit χ i
  | enter i =>
    simp only [pair, P1OF.rotP, neg_not_pos (cs := cs) i, false_and, ite_false, Prod.mk.injEq, and_true]
    have hn : ¬ ∃ j, χ.colour j = true ∧ -simpleRoot i = simpleRoot j := by
      rintro ⟨j,_,he⟩; exact neg_not_pos i (he ▸ simple_pos (cs := cs) j)
    rw [P1OF.RP, ite_eq_right hn]
    cases hi : χ.colour i with
    | false => rw [ite_eq_left ⟨i,hi,rfl⟩, neg_neg]; simp [entry,hi]
    | true =>
      have hn' : ¬ ∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j := by
        rintro ⟨j,hj,he⟩; have := simple_inj (neg_inj.mp he); simp_all
      rw [ite_eq_right hn',map_neg,neg_eq_iff_eq_neg]
      simpa [exitRoot,hi] using gam_exit χ i

/-- Extend the two tests from the statement to negative labels using their coefficient test. -/
private def Test : Label B → Label B → Prop
  | .neg i, .neg j => i ≠ j
  | .neg i, .pos y _ => y i = 0
  | .pos x _, .neg j => x j = 0
  | .pos x k, .pos y l =>
    if k < l then P1L42.E χ x y = 0 else if l < k then P1L42.E χ y x = 0 else
      x ≠ y ∧ 0 ≤ P1L42.E χ x y ∧ 0 ≤ P1L42.E χ y x

private theorem ordinary_ne_entry {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (i : B) :
    gam χ x ≠ entry χ i := by
  intro he
  have heq : x = -exitRoot χ i := gamma_inj χ (by rw [map_neg, gam_exit, neg_neg, he])
  have hz (j : B) := hx.2 j
  have hp (j : B) := (exit_pos χ i).2 j
  apply Bridge.root_ne_zero cs hx.1
  ext j; have h := congrArg (fun v : B →₀ ℝ => v j) heq
  simp only [Finsupp.neg_apply] at h
  change x j = 0; linarith [hz j, hp j]

private theorem test_move [Finite W] {m : ℕ} {a b a' b' : Label B}
    (ha : Move χ m a a') (hb : Move χ m b b') : Test χ a b ↔ Test χ a' b' := by
  have incOrd (x y : B →₀ ℝ) : P1L42.E χ x y = 0 ↔ P1L42.E χ (gam χ y) x = 0 := by
    rw [E_twist]; simp
  have incLeave (x : B →₀ ℝ) (i : B) : P1L42.E χ x (exitRoot χ i) = 0 ↔ x i = 0 := by
    have := exit_E χ x i; constructor <;> intro h <;> linarith
  have incEnter (x : B →₀ ℝ) (i : B) : x i = 0 ↔ P1L42.E χ (entry χ i) x = 0 := by
    have := entry_E χ i x; constructor <;> intro h <;> linarith
  have ordLeave (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) (he : ∀ j, x ≠ exitRoot χ j) (i : B) :
      (x ≠ exitRoot χ i ∧ 0 ≤ P1L42.E χ x (exitRoot χ i) ∧ 0 ≤ P1L42.E χ (exitRoot χ i) x) ↔
      (gam χ x) i = 0 := by
    have h1 := exit_E χ x i
    have h2 := exit_E χ (gam χ x) i
    rw [E_twist] at h2
    have h3 := (ordinary_pos χ hx he).2 i
    constructor
    · rintro ⟨_,_,h⟩; linarith
    · intro h; refine ⟨he i, ?_, ?_⟩ <;> linarith [hx.2 i]
  have ordEnter (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) (he : ∀ j, x ≠ exitRoot χ j) (i : B) :
      x i = 0 ↔ (gam χ x ≠ entry χ i ∧ 0 ≤ P1L42.E χ (gam χ x) (entry χ i) ∧
        0 ≤ P1L42.E χ (entry χ i) (gam χ x)) := by
    rw [E_twist]
    have h1 := entry_E χ i x
    have h2 := entry_E χ i (gam χ x)
    constructor
    · intro h; refine ⟨ordinary_ne_entry χ hx i, ?_, ?_⟩ <;> linarith [(ordinary_pos χ hx he).2 i]
    · rintro ⟨_,h,_⟩; linarith [hx.2 i]
  have leaveEnter (i j : B) : (exitRoot χ i) j = 0 ↔ (entry χ j) i = 0 := by
    rw [← entry_E χ j (exitRoot χ i), exit_E]
  have ll (i j : B) : 0 ≤ P1L42.E χ (exitRoot χ i) (exitRoot χ j) := by
    linarith [exit_E χ (exitRoot χ i) j, (exit_pos χ i).2 j]
  have ee (i j : B) : 0 ≤ P1L42.E χ (entry χ i) (entry χ j) := by
    linarith [entry_E χ i (entry χ j), (entry_pos χ j).2 i]
  cases ha <;> cases hb <;> simp only [Test, Nat.add_lt_add_iff_right, lt_self_iff_false, ite_false,
    gam_twist_both, (gamma_inj χ).ne_iff, (exit_inj χ).ne_iff, (entry_inj χ).ne_iff,
    ll, ee, and_true]
  case leave.ord i x hx he =>
    simpa only [ne_comm (a := exitRoot χ i), and_comm (a := 0 ≤ P1L42.E χ (exitRoot χ i) x)] using
      ordLeave x hx he i
  case enter.ord i x hx he =>
    simpa only [ne_comm (a := entry χ i), and_comm (a := 0 ≤ P1L42.E χ (entry χ i) (gam χ x))] using
      ordEnter x hx he i
  all_goals (try split_ifs) <;> first | omega | solve_by_elim [incOrd, incLeave, incEnter,
    ordLeave, ordEnter, leaveEnter]

private theorem gamma_fixed_zero [Finite W] {z : B →₀ ℝ} (h : gam χ z = z) : z = 0 := by
  rw [gam,Bridge.geometricRepresentation_mul_apply] at h
  have h' := congrArg (act χ false) h
  change act χ false (act χ false (act χ true z)) = act χ false z at h'
  rw [twice] at h'
  apply diff_inj χ
  rw [map_zero,LinearMap.sub_apply,h',sub_self]

/-- The sum over a full Coxeter orbit is fixed and hence zero. An orbit of a positive root
cannot therefore remain inside the nonnegative cone. -/
private theorem some_nonpositive_coordinate [Finite W] {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    ∃ r : ℕ, ¬IsNonneg ((gam χ)^[r] x) := by
  classical
  let g := χ.prod false * χ.prod true
  let h := orderOf g
  have hh : 0 < h := orderOf_pos g
  let v (k : ℕ) := (gam χ)^[k] x
  have hv (k : ℕ) : v k = σ (g^k) x := by
    induction k with
    | zero => simp [v]
    | succ k ih =>
      change (gam χ)^[k+1] x = _
      rw [Function.iterate_succ_apply', show (gam χ)^[k] x = _ from ih,
        pow_succ', map_mul, Module.End.mul_apply]
  have hper : v h = x := by rw [hv, pow_orderOf_eq_one]; simp
  have hmap (k : ℕ) : gam χ (v k) = v (k+1) := (Function.iterate_succ_apply' _ _ _).symm
  let s := ∑ k ∈ Finset.range h, v k
  have hs : s = 0 := by
    apply gamma_fixed_zero χ
    change gam χ (∑ k ∈ Finset.range h, v k) = _
    rw [map_sum, Finset.sum_congr rfl (fun k _ => hmap k)]
    have eq := Finset.sum_range_succ' v h
    rw [Finset.sum_range_succ, hper] at eq
    change ∑ k ∈ Finset.range h, v (k+1) = ∑ k ∈ Finset.range h, v k
    exact add_right_cancel (show (∑ k ∈ Finset.range h, v (k+1)) + x = _ from eq.symm)
  by_contra! hall
  apply Bridge.root_ne_zero cs hx.1
  ext i
  have ha : x i ≤ ∑ k ∈ Finset.range h, (v k) i :=
    Finset.single_le_sum (f := fun k => v k i) (fun k _ => hall k i) (Finset.mem_range.mpr hh)
  have hs' := congrArg (fun z : B →₀ ℝ => z i) hs
  change (∑ k ∈ Finset.range h, v k) i = 0 at hs'
  rw [Finsupp.finsetSum_apply] at hs'
  change x i = 0
  linarith [hx.2 i]

private theorem advance (m k d : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hk : k + d ≤ m) :
    (P1OF.rotP χ m)^[d] (x,k) = (x,k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hl : k+d < m := by omega
    simp [P1OF.rotP,hx,hl,Nat.add_assoc]

private theorem reaches_negative [Finite W] (m : ℕ) (hm : 1 ≤ m) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ (n : ℕ) (i : B), (P1OF.rotP χ m)^[n] (x,k) = (-simpleRoot i,1) := by
  classical
  obtain ⟨r,hr⟩ := some_nonpositive_coordinate χ hx
  induction r generalizing x k with
  | zero => exact (hr hx.2).elim
  | succ r ih =>
    have hfirst : (P1OF.rotP χ m)^[m-k] (x,k) = (x,m) := by
      simpa [Nat.add_sub_of_le hkm] using advance χ m k (m-k) hx (by omega)
    by_cases he : ∃ i, x = exitRoot χ i
    · obtain ⟨i,rfl⟩ := he
      refine ⟨(m-k)+1,i,?_⟩
      rw [Function.iterate_succ_apply', hfirst]
      exact move_rot χ (.leave i)
    · have hn := not_exists.mp he
      obtain ⟨n,i,hn'⟩ := ih (ordinary_pos χ hx hn) 1 (by decide) hm
        (by simpa only [Function.iterate_succ_apply] using hr)
      refine ⟨n+((m-k)+1),i,?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply', hfirst]
      have hh := move_rot χ (m := m) (.ord x hx hn)
      change P1OF.rotP χ m (x,m) = (gam χ x,1) at hh
      rwa [hh]

private theorem along_orbit [Finite W] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (a b : Label B)
    (ha : Valid (cs := cs) m a) (hb : Valid (cs := cs) m b) :
    ∃ c d : Label B, Valid (cs := cs) m c ∧ Valid (cs := cs) m d ∧
      (P1OF.rotP χ m)^[n] (pair a) = pair c ∧ (P1OF.rotP χ m)^[n] (pair b) = pair d ∧
      (Test χ a b ↔ Test χ c d) := by
  induction n with
  | zero => exact ⟨a,b,ha,hb,rfl,rfl,Iff.rfl⟩
  | succ n ih =>
    obtain ⟨c,d,hc,hd,he,hf,ht⟩ := ih
    obtain ⟨c',hc'⟩ := exists_move χ m c hc
    obtain ⟨d',hd'⟩ := exists_move χ m d hd
    refine ⟨c',d',move_valid χ hm hc',move_valid χ hm hd',?_,?_,ht.trans (test_move χ hc' hd')⟩
    · rw [Function.iterate_succ_apply',he,move_rot χ hc']
    · rw [Function.iterate_succ_apply',hf,move_rot χ hd']

omit [Fintype B] in
private theorem eq_neg_of_pair {m : ℕ} {c : Label B} (hc : Valid (cs := cs) m c) {i : B}
    (he : pair c = (-simpleRoot i,1)) : c = .neg i := by
  cases c with
  | neg j =>
    have h := congrArg Prod.fst he
    change -simpleRoot j = -simpleRoot i at h
    rw [simple_inj (neg_inj.mp h)]
  | pos x k =>
    have h := congrArg Prod.fst he
    change x = -simpleRoot i at h
    exact (neg_not_pos i (h ▸ hc.1)).elim

private theorem test_neg (i : B) (d : Label B) : Test χ (.neg i) d ↔ (pair d).1 i = 0 := by
  cases d with
  | neg j =>
    classical
    by_cases h : i = j
    · subst j; norm_num [Test,pair,simpleRoot]
    · simp [Test,pair,simpleRoot,h]
  | pos => rfl

theorem compat_iff_test [Finite W] (m : ℕ) (hm : 1 ≤ m) {x y : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs) {k l : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m) :
    P1OF.CompatP χ m (x,k) (y,l) ↔ Test χ (.pos x k) (.pos y l) := by
  have at_neg (n : ℕ) (i : B) (hi : (P1OF.rotP χ m)^[n] (x,k) = (-simpleRoot i,1)) :
      Test χ (.pos x k) (.pos y l) ↔ ((P1OF.rotP χ m)^[n] (y,l)).1 i = 0 := by
    obtain ⟨c,d,hc,_,he,hf,ht⟩ := along_orbit χ hm n (.pos x k) (.pos y l) ⟨hx,hk,hkm⟩ ⟨hy,hl,hlm⟩
    have he' := eq_neg_of_pair hc (he.symm.trans hi)
    subst c
    change (P1OF.rotP χ m)^[n] (y,l) = pair d at hf
    rw [hf]; exact ht.trans (test_neg χ i d)
  constructor
  · rintro ⟨n,i,hi,h⟩; exact (at_neg n i hi).mpr h
  · intro h
    obtain ⟨n,i,hi⟩ := reaches_negative χ m hm hx k hk hkm
    exact ⟨n,i,hi,(at_neg n i hi).mp h⟩

end Form

end HXP1L42Aux

theorem P1L42.unitProof_P1L42 : P1L42.UNIT_P1L42 := by
  intro B W _ _ M _ _ cs _ χ m hm a ha b hb k l hk hkm hl hlm hne
  rw [HXP1L42Aux.compat_iff_test χ m hm ha hb hk hkm hl hlm]
  constructor
  · intro h; simp [HXP1L42Aux.Test, h]
  · rintro rfl
    have hab : a ≠ b := fun e => hne (by rw [e])
    simp [HXP1L42Aux.Test, hab]
