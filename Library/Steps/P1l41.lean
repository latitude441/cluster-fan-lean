/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base049.Basic
public import Library.Steps.P1fc1p
public import Library.Steps.P1l41c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L41

open F1 F16 FUSS P1OF

/-- The colouring `(K, J)`: the colours exchanged. -/
def swapC {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

open Classical in

noncomputable def H {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then a
  else if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then (-a.1, m)
  else if ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j then (if a.2 = 1 then (-a.1, 1) else (a.1, a.2 - 1))
  else (CoxeterSystem.geometricRepresentation cs (χ.prod true) a.1, a.2)

/-- **Lemma 4.1 (a), (b) of the earlier paper on shellings**. -/
def L41 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∀ a ∈ labelsM cs m, H χ m a ∈ labelsM cs m) ∧
      (∀ a ∈ labelsM cs m, 1 ≤ pos χ m a → pos (swapC χ) m (H χ m a) = pos χ m a - 1) ∧
      (∀ a ∈ labelsM cs m, pos χ m a = 0 → pos (swapC χ) m (H χ m a) = m * χ.order + 1) ∧
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b →
        (CompatP (swapC χ) m (H χ m a) (H χ m b) ↔ CompatP χ m a b))

/-- Lemma 4.1 (a), (b) of the earlier paper on shellings. -/
def UNIT_P1L41 : Prop := L41

end P1L41

namespace HXP1L41Aux

open F16 FUSS P1OF P1L41

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem label_iff [Fintype B] [Finite W] (m : ℕ) (x : B →₀ ℝ) (k : ℕ) :
    (x, k) ∈ labelsM cs m ↔ 1 ≤ k ∧ k ≤ m ∧
      (x ∈ positiveRoots cs ∨ (∃ i, x = -simpleRoot i) ∧ k = 1) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  have hapos : x ∈ aPos cs ↔ x ∈ positiveRoots cs ∨ ∃ i, x = -simpleRoot i := by
    simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists, positiveRoots, roots, Set.mem_setOf_eq]
    aesop
  simp only [labelsM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hapos]
  tauto

namespace Bridge
open Real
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

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v := by
  rw [← geometricRepresentation_mul_apply, mul_inv_cancel, geometricRepresentation_one_apply]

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

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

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
end Bridge

open Real

/-! ### Rank two: the dihedral coefficients (own three-term recursion, no ported text) -/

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

/-- Strip a longest alternating suffix ending in a descent. At its left endpoint
both simple directions are ascents. -/
theorem maximal_suffix (cs : CoxeterSystem M W) (w : W) (i j : B)
    (hj : cs.length (w * cs.simple j) < cs.length w) :
    ∃ v k, 0 < k ∧ w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) ∧
      cs.length v + k = cs.length w ∧
      cs.length v < cs.length (v * cs.simple i) ∧
      cs.length v < cs.length (v * cs.simple j) := by
  classical
  let P (k : ℕ) := ∃ v, w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) ∧
    cs.length v + k = cs.length w
  have h1 : P 1 := by
    refine ⟨w * cs.simple j, ?_, (cs.length_mul_simple w j).resolve_left (by omega)⟩
    simp [CoxeterSystem.alternatingWord]
  let k := Nat.findGreatest P (cs.length w)
  have hk : 1 ≤ k := Nat.le_findGreatest (by omega) h1
  obtain ⟨v, hw, hv⟩ := Nat.findGreatest_spec (P := P) (by omega : 1 ≤ cs.length w) h1
  change w = v * cs.wordProd (CoxeterSystem.alternatingWord i j k) at hw
  change cs.length v + k = cs.length w at hv
  let next := if Even k then j else i
  have hn : cs.length v < cs.length (v * cs.simple next) := by
    by_contra h
    have hlen := (cs.length_mul_simple v next).resolve_left (by omega)
    have hP : P (k + 1) := by
      refine ⟨v * cs.simple next, ?_, by omega⟩
      rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, ← mul_assoc,
        cs.simple_mul_simple_cancel_right]
      exact hw
    have : k + 1 ≤ k := Nat.le_findGreatest (by omega) hP
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let prev := if Even d then j else i
  have hp : cs.length v < cs.length (v * cs.simple prev) := by
    have hw' : w = (v * cs.simple prev) * cs.wordProd (CoxeterSystem.alternatingWord i j d) := by
      rw [hw, hd, CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, mul_assoc]
    have hsub := cs.length_mul_le (v * cs.simple prev) (cs.wordProd (CoxeterSystem.alternatingWord i j d))
    have hb := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j d)
    rw [← hw'] at hsub
    rw [CoxeterSystem.length_alternatingWord] at hb
    omega
  refine ⟨v, k, hk, hw, hv, ?_⟩
  dsimp [next] at hn
  dsimp [prev] at hp
  rw [hd] at hn
  by_cases he : Even d <;> simp [he, Nat.even_add_one] at hn hp <;> exact ⟨by assumption, by assumption⟩

theorem nonneg_ascent (cs : CoxeterSystem M W) (w : W) (i : B)
    (hi : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  classical
  induction n : cs.length w using Nat.strong_induction_on generalizing w i with
  | _ n ih =>
    by_cases h : w = 1
    · subst w
      rw [Bridge.geometricRepresentation_one_apply]
      intro l
      simp only [simpleRoot, Finsupp.single_apply]
      split_ifs <;> norm_num
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h
    change cs.length (w * cs.simple j) < cs.length w at hj
    have hij : i ≠ j := by rintro rfl; omega
    obtain ⟨v, k, hk, hw, hv, hvi, hvj⟩ := maximal_suffix cs w i j hj
    have hred : cs.IsReduced (CoxeterSystem.alternatingWord j i (k + 1)) := by
      change cs.length _ = _
      have hle := cs.length_wordProd_le (CoxeterSystem.alternatingWord j i (k+1))
      have hadd := cs.length_mul_le v (cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)))
      have heq : v * cs.wordProd (CoxeterSystem.alternatingWord j i (k+1)) = w * cs.simple i := by
        rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat, ← mul_assoc, ← hw]
      rw [heq] at hadd
      rw [CoxeterSystem.length_alternatingWord] at hle ⊢
      omega
    have hM : M j i = 0 ∨ k + 1 ≤ M j i := by
      by_contra! hh
      exact cs.not_isReduced_alternatingWord j i hh.1 hh.2 hred
    rw [M.symmetric j i] at hM
    have hx := dihCoeff_nonneg (M.off_diagonal i j hij) hM
    have hy := dihCoeff_nonneg (n := k) (M.off_diagonal i j hij) (hM.imp id (fun _ => by omega))
    rw [hw, Bridge.geometricRepresentation_mul_apply, alternatingWord_apply, map_add, map_smul, map_smul]
    apply isNonneg_add_smul _ _ (ih _ (by omega) v i hvi rfl) (ih _ (by omega) v j hvj rfl)
    all_goals split_ifs <;> assumption

theorem root_sign (cs : CoxeterSystem M W) {x : B →₀ ℝ} (hx : x ∈ roots cs) :
    IsNonneg x ∨ ∀ l, x l ≤ 0 := by
  obtain ⟨w, i, rfl⟩ := hx
  rcases cs.length_mul_simple w i with h | h
  · exact Or.inl (nonneg_ascent cs w i (by omega))
  · have ha : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [cs.simple_mul_simple_cancel_right]; omega
    have hn := nonneg_ascent cs _ i ha
    rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
    exact Or.inr fun l => neg_nonneg.mp (hn l)

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) := by
  intro l
  by_cases h : l = i
  · subst h
    rw [Bridge.simpleRoot_apply_self]
    exact zero_le_one
  · rw [simpleRoot_apply_of_ne h]

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  ⟨Bridge.simpleRoot_mem_roots cs i, isNonneg_simpleRoot i⟩

theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) := by
  intro h
  have := h i
  rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_self] at this
  linarith

/-- `-cos (π / M i i) = 1` (from `B(α_i, α_i) = 1`). -/
theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := Bridge.geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [Bridge.geometricForm_simpleRoot_self] at h
  exact h.symm

/-- Step (0): a nonnegative root supported on `{i}` is `α_i`. -/
theorem eq_simpleRoot_of_support (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs)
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
theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v := by
  rw [← Bridge.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
    Bridge.geometricRepresentation_one_apply]

/-- The coordinates of `σ(s_i) v` away from `i` are those of `v`. -/
theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [Bridge.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

/-- Step (2), third bullet: `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B)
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
    rcases root_sign cs hroot' with h | h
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

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

/-- Distinct simple roots of one colour are orthogonal: `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [Bridge.geometricForm_simpleRoot_simpleRoot, coxeterMatrix_eq_two_of_colour_eq χ hij h]
  simp [Real.cos_pi_div_two]

noncomputable def classList [Fintype B] (χ : Bicolouring cs) (e : Bool) :=
  (Finset.univ.filter (fun i => χ.colour i = e)).toList

theorem wordProd_classList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    cs.wordProd (classList χ e) = χ.prod e := by
  have key : ∀ (X : Multiset W) (l : List W) (hX : X = (l : Multiset W))
      (comm : {x | x ∈ X}.Pairwise Commute), X.noncommProd comm = l.prod := by
    intro X l hX comm
    subst hX
    exact Multiset.noncommProd_coe l comm
  unfold classList Bicolouring.prod Finset.noncommProd
  exact (key _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm

theorem simple_apply_simpleRoot_of_orth (cs : CoxeterSystem M W) {a i : B}
    (h : CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot i) = 0) :
    CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) = simpleRoot i := by
  rw [Bridge.geometricRepresentation_simple_apply, h, mul_zero, zero_smul, sub_zero]

/-- A word in letters of one colour `e` maps a positive root `β ≠ α_i` (`i` of colour `e`) to a positive root
`≠ α_i` (`i` of colour `e`): distinct simple roots of one colour
are orthogonal. -/
theorem wordProd_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (l : List B) (hl : ∀ a ∈ l, χ.colour a = e) (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs)
    (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ∈ positiveRoots cs ∧
      ∀ i, χ.colour i = e → CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β ≠ simpleRoot i := by
  induction l with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Bridge.geometricRepresentation_one_apply]
    exact ⟨hβ, hne⟩
  | cons a l ih =>
    have ha : χ.colour a = e := hl a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨hδ, hδne⟩ := ih (fun x hx => hl x (List.mem_cons.2 (Or.inr hx)))
    rw [CoxeterSystem.wordProd_cons, Bridge.geometricRepresentation_mul_apply]
    obtain ⟨h1, h2⟩ := simple_apply_mem_positiveRoots cs a hδ (hδne a ha)
    refine ⟨h1, fun i hi heq => ?_⟩
    by_cases hia : i = a
    · subst hia
      exact h2 heq
    · apply hδne i hi
      have h3 : CoxeterSystem.geometricRepresentation cs (cs.simple a)
          (CoxeterSystem.geometricRepresentation cs (cs.simple a)
            (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) β)) =
          CoxeterSystem.geometricRepresentation cs (cs.simple a) (simpleRoot i) := by
        rw [heq]
      rw [simple_apply_simple_apply, simple_apply_simpleRoot_of_orth cs
        (geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm hia) (ha.trans hi.symm))] at h3
      exact h3

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs := by
  rw [← wordProd_classList cs χ e]
  refine (wordProd_mem_positiveRoots cs χ e (classList χ e) (fun a ha => ?_) β hβ hne).1
  unfold classList at ha
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2

theorem halfStep_mem_labels [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ)
    (hm : 1 ≤ m) (a : (B →₀ ℝ) × ℕ) (ha : a ∈ labelsM cs m) :
    H χ m a ∈ labelsM cs m := by
  classical
  obtain ⟨x, k⟩ := a
  obtain ⟨hk, hkm, hx⟩ := (label_iff m x k).1 ha
  unfold H
  dsimp only
  split_ifs with hw hb hs h1
  · exact ha
  · obtain ⟨j, _, rfl⟩ := hb
    exact (label_iff m _ _).2 ⟨hm, le_rfl, Or.inl (by simpa using simpleRoot_mem_positiveRoots cs j)⟩
  · obtain ⟨j, _, rfl⟩ := hs
    exact (label_iff m _ _).2 ⟨le_rfl, hm, Or.inr ⟨⟨j, rfl⟩, rfl⟩⟩
  · obtain ⟨j, _, rfl⟩ := hs
    exact (label_iff m _ _).2 ⟨by omega, by omega, Or.inl (simpleRoot_mem_positiveRoots cs j)⟩
  · have hp : x ∈ positiveRoots cs := by
      rcases hx with hp | ⟨⟨j, hj⟩, _⟩
      · exact hp
      · cases hc : χ.colour j
        · exact (hw ⟨j, hc, hj⟩).elim
        · exact (hb ⟨j, hc, hj⟩).elim
    exact (label_iff m _ _).2 ⟨hk, hkm, Or.inl
      (prod_mem_positiveRoots cs χ true x hp fun i hi h => hs ⟨i, hi, h⟩)⟩

theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib f f comm comm comm,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x hx => by simpa using hf x hx), one_pow]

/-- a colour-class product is an involution. -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Bridge.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = b := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
          CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, Bridge.geometricRepresentation_mul_apply,
      ih hS', Bridge.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

theorem prod_apply' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold Bicolouring.prod
  exact noncommProd_apply cs χ b v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

theorem prod_apply_of_colour_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) {j : B} (hj : χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j = v j := by
  rw [prod_apply', Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hie : χ.colour i = e := (Finset.mem_filter.mp hi).2
  have hji : j ≠ i := by
    rintro rfl
    exact hj hie
  rw [Finsupp.smul_apply, simpleRoot_apply_of_ne hji, smul_zero]

theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t := by
  subst ht
  rw [prod_apply', Finset.sum_eq_single t]
  · rw [Bridge.geometricForm_simpleRoot_self]
    module
  · intro i hi hit
    rw [geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

section Positions
variable [Fintype B] (χ : Bicolouring cs)

theorem swap_prod (e : Bool) : (swapC χ).prod e = χ.prod (!e) := by
  classical
  unfold Bicolouring.prod
  have hs : (Finset.univ.filter fun i => (swapC χ).colour i = e) =
      (Finset.univ.filter fun i => χ.colour i = !e) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((!χ.colour i) = e) ↔ χ.colour i = !e
    cases χ.colour i <;> cases e <;> decide
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

theorem swap_order : (swapC χ).order = χ.order := by
  unfold Bicolouring.order
  simp only [swap_prod, Bool.not_true, Bool.not_false]
  have h : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (prod_mul_self χ true),
      inv_eq_of_mul_eq_one_left (prod_mul_self χ false)]
  rw [h, orderOf_inv]

theorem simple_expansion (v : B →₀ ℝ) : ∑ i, v i • simpleRoot i = v := by
  classical
  ext j
  simp [Finsupp.finsetSum_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]

def Supported (e : Bool) (v : B →₀ ℝ) := ∀ i, χ.colour i ≠ e → v i = 0

local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "T" => fun e : Bool => σ (χ.prod e)

theorem flip_supported {e : Bool} {v : B →₀ ℝ} (hv : Supported χ e v) :
    T e v = -v := by
  classical
  conv_lhs => rw [← simple_expansion v]
  conv_rhs => rw [← simple_expansion v]
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : χ.colour i = e
  · rw [map_smul, prod_simpleRoot_self cs χ h, smul_neg]
  · simp [hv i h]

noncomputable def adjacency : Module.End ℝ (B →₀ ℝ) := T true + T false

theorem adjacency_apply (e : Bool) (v : B →₀ ℝ) :
    adjacency χ v = T e v + T (!e) v := by
  cases e <;> simp [adjacency, add_comm]

theorem adjacency_support {e : Bool} {v : B →₀ ℝ} (hv : Supported χ e v) :
    Supported χ (!e) (adjacency χ v) := by
  intro i hi
  have h : χ.colour i = e := by cases he : χ.colour i <;> cases e <;> simp_all
  rw [adjacency_apply χ e, Finsupp.add_apply, flip_supported χ hv, Finsupp.neg_apply,
    prod_apply_of_colour_ne cs χ (!e) v hi, neg_add_cancel]

def phase (b : Bool) (k : ℕ) : Bool := if Even k then b else !b

@[simp] theorem phase_zero (b : Bool) : phase b 0 = b := by simp [phase]
@[simp] theorem phase_succ (b : Bool) (k : ℕ) : phase b (k+1) = !(phase b k) := by
  by_cases hk : Even k <;> simp [phase, Nat.even_add_one, hk]

noncomputable def block (e : Bool) (k : ℕ) : W := altProd (χ.prod e) (χ.prod (!e)) k

@[simp] theorem block_zero (e : Bool) : block χ e 0 = 1 := rfl
theorem block_succ (e : Bool) (k : ℕ) :
    block χ e (k+1) = χ.prod e * block χ (!e) k := by simp [block, altProd]

noncomputable def walkRoot (i : B) (n : ℕ) :=
  σ (block χ (phase (χ.colour i) n) n) (simpleRoot i)

@[simp] theorem walk_zero (i : B) : walkRoot χ i 0 = simpleRoot i := by
  simp [walkRoot, Bridge.geometricRepresentation_one_apply]
theorem walk_succ (i : B) (n : ℕ) :
    walkRoot χ i (n+1) = T (!(phase (χ.colour i) n)) (walkRoot χ i n) := by
  simp [walkRoot, block_succ, Bridge.geometricRepresentation_mul_apply]

/-- The two colour components of the alternating root walk are consecutive
values of the same polynomial in the weighted adjacency operator. -/
noncomputable def wave : ℕ → Module.End ℝ (B →₀ ℝ)
  | 0 => 0
  | 1 => 1
  | n+2 => adjacency χ * wave (n+1) - wave n

theorem wave_rec (n : ℕ) (v : B →₀ ℝ) :
    wave χ (n+2) v = adjacency χ (wave χ (n+1) v) - wave χ n v := rfl

theorem wave_walk (i : B) (n : ℕ) :
    Supported χ (phase (χ.colour i) n) (wave χ (n+1) (simpleRoot i)) ∧
    Supported χ (!(phase (χ.colour i) n)) (wave χ n (simpleRoot i)) ∧
    walkRoot χ i n = wave χ (n+1) (simpleRoot i) + wave χ n (simpleRoot i) := by
  induction n with
  | zero =>
    simp only [phase_zero, wave, Module.End.one_apply, LinearMap.zero_apply, walk_zero, add_zero, and_true]
    refine ⟨fun j hj => simpleRoot_apply_of_ne (fun h => hj (h ▸ rfl)), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hx, hy, hw⟩ := ih
    rw [phase_succ, Bool.not_not, wave_rec]
    refine ⟨fun j hj => ?_, hx, ?_⟩
    · simp [Finsupp.sub_apply, adjacency_support χ hx j hj, hy j hj]
    · rw [walk_succ, hw, map_add, flip_supported χ hy, adjacency_apply χ (phase (χ.colour i) n),
        flip_supported χ hx]
      abel

theorem wave_commutes (n : ℕ) (v : B →₀ ℝ) :
    wave χ n (adjacency χ v) = adjacency χ (wave χ n v) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one => simp [wave]
  | more n ih ih' => rw [wave_rec, wave_rec, ih, ih', map_sub]

theorem prod_coord (e : Bool) (v : B →₀ ℝ) {j : B} (hj : χ.colour j = e) :
    T e v j = v j - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) v := by
  classical
  rw [prod_apply', Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp [simpleRoot, Finsupp.smul_apply, Finsupp.single_apply, hj]

theorem adj_nonneg (i : B) : IsNonneg (adjacency χ (simpleRoot i)) := by
  intro j
  by_cases hji : j = i
  · subst j
    exact le_of_eq (adjacency_support χ (wave_walk χ i 0).1 i (by simp)).symm
  · rw [adjacency_apply χ (χ.colour i), prod_simpleRoot_self cs χ rfl, Finsupp.add_apply,
        Finsupp.neg_apply, simpleRoot_apply_of_ne hji, neg_zero, zero_add]
    apply (prod_mem_positiveRoots cs χ (!(χ.colour i)) _ (simpleRoot_mem_positiveRoots cs i) ?_).2
    intro l hl heq
    have hil : i = l := by
      by_contra h
      have hh := congrArg (fun z : B →₀ ℝ => z i) heq
      simpa [simpleRoot, Finsupp.single_apply, Ne.symm h] using hh
    subst l
    cases χ.colour i <;> simp_all

theorem adj_positive [Finite W] {i j : B} (h : (coxeterGraph M).Adj i j) :
    0 < adjacency χ (simpleRoot i) j := by
  have hij := (coxeterGraph M).ne_of_adj h
  have hm : M j i ≠ 2 := by
    rcases (SimpleGraph.fromRel_adj _ i j).mp h with ⟨_, h | h⟩
    · rwa [M.symmetric]
    · exact h
  have hc : χ.colour j ≠ χ.colour i :=
    fun he => hm (coxeterMatrix_eq_two_of_colour_eq χ hij.symm he)
  have hc' : χ.colour j = !(χ.colour i) := by cases hj : χ.colour j <;> cases hi : χ.colour i <;> simp_all
  rw [adjacency_apply χ (χ.colour i), prod_simpleRoot_self cs χ rfl, Finsupp.add_apply,
    Finsupp.neg_apply, prod_coord χ _ _ hc', simpleRoot_apply_of_ne hij.symm,
    Bridge.geometricForm_simpleRoot_simpleRoot]
  have h0 : M j i ≠ 0 := by
    rw [← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs]
    exact (orderOf_pos _).ne'
  have h1 := M.off_diagonal j i hij.symm
  have h3 : (3 : ℝ) ≤ M j i := by exact_mod_cast (show 3 ≤ M j i by omega)
  have hcos : 0 < cos (π / (M j i : ℝ)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have := div_pos pi_pos (by linarith : 0 < (M j i : ℝ))
      linarith [pi_pos]
    · rw [div_lt_div_iff₀ (by linarith : 0 < (M j i : ℝ)) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [pi_pos]
  linarith

theorem wave_vanishes [Finite W] (hirr : IsIrreducible M) (n : ℕ)
    (hn : ∀ i, IsNonneg (wave χ n (simpleRoot i))) {i : B}
    (hi : wave χ n (simpleRoot i) = 0) : ∀ j, wave χ n (simpleRoot j) = 0 := by
  have step {u v : B} (he : (coxeterGraph M).Adj u v) (hu : wave χ n (simpleRoot u) = 0) :
      wave χ n (simpleRoot v) = 0 := by
    have hs := wave_commutes χ n (simpleRoot u)
    rw [hu, map_zero] at hs
    conv_lhs at hs => arg 2; rw [← simple_expansion (adjacency χ (simpleRoot u))]
    rw [map_sum] at hs
    ext k
    have hsum := congrArg (fun x : B →₀ ℝ => x k) hs
    simp only [map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.zero_apply] at hsum
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l (_ : l ∈ (Finset.univ : Finset B)) => mul_nonneg (adj_nonneg χ u l) (hn l k))).1 hsum v (Finset.mem_univ v)
    exact (mul_eq_zero.mp hzero).resolve_left (adj_positive χ he).ne'
  intro j
  have hr := hirr.2.preconnected i j
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact hi
  | tail _ h ih => exact step h ih

theorem walk_parts (i j : B) (n : ℕ) :
    (wave χ (n+1) (simpleRoot i)) j =
      (if χ.colour j = phase (χ.colour i) n then (walkRoot χ i n) j else 0) ∧
    (wave χ n (simpleRoot i)) j =
      (if χ.colour j = phase (χ.colour i) n then 0 else (walkRoot χ i n) j) := by
  obtain ⟨ha, hb, hw⟩ := wave_walk χ i n
  by_cases h : χ.colour j = phase (χ.colour i) n
  · have h' : χ.colour j ≠ !(phase (χ.colour i) n) := by rw [h]; cases phase (χ.colour i) n <;> decide
    simp [h, hw, Finsupp.add_apply, hb j h']
  · simp [h, hw, Finsupp.add_apply, ha j h]

theorem walk_is_root (i : B) (n : ℕ) : walkRoot χ i n ∈ roots cs := ⟨_, i, rfl⟩

theorem block_right (e : Bool) (k : ℕ) :
    block χ e (k+1) = block χ e k * χ.prod (phase e k) := by
  induction k generalizing e with
  | zero => simp [block_succ]
  | succ k ih =>
    rw [block_succ, ih, ← mul_assoc, ← block_succ, phase_succ]
    congr 2
    cases e <;> by_cases h : Even k <;> simp [phase, h]

theorem block_ratio (e : Bool) (n : ℕ) :
    block χ e n * (block χ (!e) n)⁻¹ = (χ.prod e * χ.prod (!e)) ^ n := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    rw [block_succ, block_succ, mul_inv_rev, inv_eq_of_mul_eq_one_left (prod_mul_self χ (!e)),
      Bool.not_not]
    calc
      _ = χ.prod e * (block χ (!e) n * (block χ e n)⁻¹) * χ.prod (!e) := by simp only [mul_assoc]
      _ = _ := by
        have cycle (a b : W) (k : ℕ) : a * (b*a)^k = (a*b)^k * a := by
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ, pow_succ, ← mul_assoc, ihk]; simp [mul_assoc]
        have hh := ih (!e)
        simp only [Bool.not_not] at hh
        rw [hh, cycle, pow_succ, mul_assoc]

theorem blocks_at_order (e : Bool) :
    block χ e χ.order = block χ (!e) χ.order := by
  have h : block χ true χ.order = block χ false χ.order := by
    apply mul_inv_eq_one.mp
    simpa [Bicolouring.order] using block_ratio χ true χ.order
  cases e
  · exact h.symm
  · exact h

theorem walk_opposite (i : B) (n : ℕ) :
    σ (block χ (!(phase (χ.colour i) (n+1))) (n+1)) (simpleRoot i) = -walkRoot χ i n := by
  rw [block_right, Bridge.geometricRepresentation_mul_apply, phase_succ, Bool.not_not]
  have h : phase (phase (χ.colour i) n) n = χ.colour i := by
    by_cases hn : Even n <;> simp [phase, hn]
  rw [h, prod_simpleRoot_self cs χ rfl, map_neg]
  rfl

theorem bad_walk_exists [Finite W] (hirr : IsIrreducible M) :
    ∃ n, n ≤ χ.order ∧ ∃ i, ¬ IsNonneg (walkRoot χ i n) := by
  have ho : 0 < χ.order := orderOf_pos _
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero ho.ne'
  obtain ⟨i⟩ := hirr.1
  have h : walkRoot χ i (q+1) = -walkRoot χ i q := by
    have hb := blocks_at_order χ (phase (χ.colour i) (q+1))
    change χ.order = q + 1 at hq
    rw [hq] at hb
    exact (congrArg (fun w : W => σ w (simpleRoot i)) hb).trans (walk_opposite χ i q)
  by_contra! hn
  apply Bridge.root_ne_zero cs (walk_is_root χ i q)
  ext j
  have h₁ := hn q (by omega) i j
  have h₂ := hn (q+1) (by omega) i j
  rw [h, Finsupp.neg_apply] at h₂
  simp only [Finsupp.zero_apply]
  linarith

theorem sign_change [Finite W] (hirr : IsIrreducible M) :
    ∃ q, q+1 ≤ χ.order ∧ (∀ n ≤ q, ∀ i, IsNonneg (walkRoot χ i n)) ∧
      (∀ i, wave χ (q+1) (simpleRoot i) = 0) := by
  classical
  let hex := bad_walk_exists χ hirr
  have hs := Nat.find_spec hex
  have hd : ∀ n < Nat.find hex, ∀ i, IsNonneg (walkRoot χ i n) := by
    intro n hn i
    by_contra h
    exact Nat.find_min hex hn ⟨by omega, i, h⟩
  obtain ⟨hbound, i, hi⟩ := hs
  have hp : Nat.find hex ≠ 0 := by
    rintro he
    rw [he, walk_zero] at hi
    exact hi (isNonneg_simpleRoot i)
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp
  change Nat.find hex = q+1 at hq
  rw [hq] at hd hi hbound
  have hg : ∀ n ≤ q, ∀ j, IsNonneg (walkRoot χ j n) := fun n hn j => hd n (by omega) j
  have hnp := (root_sign cs (walk_is_root χ i (q+1))).resolve_left hi
  have hall : ∀ j, IsNonneg (wave χ (q+1) (simpleRoot j)) := by
    intro j l
    rw [(walk_parts χ j l q).1]; split <;> first | exact hg q le_rfl j l | rfl
  refine ⟨q, hbound, hg, wave_vanishes χ hirr (q+1) hall (i := i) ?_⟩
  ext j
  apply le_antisymm _ (hall i j)
  rw [(walk_parts χ i j (q+1)).2]
  split <;> first | rfl | exact hnp j

theorem action_cone {w : W} (h : ∀ i, IsNonneg (-(σ w (simpleRoot i)))) {x : B →₀ ℝ}
    (hx : IsNonneg x) : IsNonneg (-(σ w x)) := by
  intro j
  have he := congrArg (fun v : B →₀ ℝ => (-(σ w v)) j) (simple_expansion x)
  rw [← he]
  simp only [map_sum, map_smul, ← Finset.sum_neg_distrib, Finsupp.finsetSum_apply, Finsupp.neg_apply,
    Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_nonneg
  intro i _
  have hi := h i j
  rw [Finsupp.neg_apply] at hi
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hx i) (neg_nonneg.mp hi))

theorem trivial_of_nonneg (w : W) (h : ∀ i, IsNonneg (σ w (simpleRoot i))) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  have hn := (nonneg_ascent cs (w * cs.simple i) i
    (by rw [cs.simple_mul_simple_cancel_right]; exact hi))
  rw [Bridge.geometricRepresentation_mul_simple_simpleRoot] at hn
  apply Bridge.root_ne_zero cs (show σ w (simpleRoot i) ∈ roots cs from ⟨w, i, rfl⟩)
  ext j
  exact le_antisymm (neg_nonneg.mp (hn j)) (h i j)

theorem block_add (e : Bool) (n k : ℕ) :
    block χ e (n+k) = block χ e n * block χ (phase e n) k := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, block_succ, ih, block_succ, mul_assoc, phase_succ]
    have h : phase (!e) n = !(phase e n) := by by_cases he : Even n <;> simp [phase, he]
    rw [h]

theorem block_double (e : Bool) (n : ℕ) :
    block χ e (2*n) = (χ.prod e * χ.prod (!e)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, block_succ, block_succ, Bool.not_not, ih, pow_succ', mul_assoc]

theorem walk_to_order [Finite W] (hirr : IsIrreducible M) :
    (∀ n < χ.order, ∀ i, IsNonneg (walkRoot χ i n)) ∧
    (∀ e i, IsNonneg (-(σ (block χ e χ.order) (simpleRoot i)))) := by
  obtain ⟨q, hle, hg, hz⟩ := sign_change χ hirr
  have hw : ∀ i, walkRoot χ i (q+1) = -walkRoot χ i q := by
    intro i
    rw [(wave_walk χ i (q+1)).2.2, (wave_walk χ i q).2.2, wave_rec, hz, map_zero]
    abel
  have hn : ∀ e i, IsNonneg (-(σ (block χ e (q+1)) (simpleRoot i))) := by
    intro e i
    by_cases he : e = phase (χ.colour i) (q+1)
    · rw [he]; change IsNonneg (-walkRoot χ i (q+1))
      rw [hw, neg_neg]; exact hg q le_rfl i
    · have h : e = !(phase (χ.colour i) (q+1)) := by
        generalize phase (χ.colour i) (q+1) = b at he ⊢
        cases e <;> cases b <;> simp_all
      rw [h, walk_opposite, neg_neg]
      exact hg q le_rfl i
  have hid : block χ true (2*(q+1)) = 1 := by
    apply trivial_of_nonneg (cs := cs)
    intro i
    rw [two_mul, block_add, Bridge.geometricRepresentation_mul_apply]
    simpa using action_cone (hn true) (hn (phase true (q+1)) i)
  rw [block_double] at hid
  have hd : χ.order ∣ q+1 := orderOf_dvd_of_pow_eq_one hid
  have he := le_antisymm hle (Nat.le_of_dvd (by omega) hd)
  rw [← he]
  exact ⟨fun n h => hg n (by omega), hn⟩

def Layer (e : Bool) (n : ℕ) (x : B →₀ ℝ) : Prop :=
  ∃ i, χ.colour i = phase e n ∧ σ (block χ e n) (simpleRoot i) = x

theorem cancel_class (e : Bool) (x : B →₀ ℝ) : T e (T e x) = x := by
  rw [← Bridge.geometricRepresentation_mul_apply, prod_mul_self, Bridge.geometricRepresentation_one_apply]

theorem layer_zero (e : Bool) (x : B →₀ ℝ) :
    Layer χ e 0 x ↔ ∃ i, χ.colour i = e ∧ x = simpleRoot i := by
  simp [Layer, eq_comm]

theorem layer_succ (e : Bool) (n : ℕ) (x : B →₀ ℝ) :
    Layer χ e (n+1) x ↔ Layer χ (!e) n (T e x) := by
  have hp : phase e (n+1) = phase (!e) n := by rw [phase_succ]; by_cases h : Even n <;> simp [phase, h]
  simp only [Layer, hp, block_succ, Bridge.geometricRepresentation_mul_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (cancel_class χ _ _).symm⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, by rw [hx, cancel_class]⟩

theorem layer_nonneg [Finite W] (hirr : IsIrreducible M) {e n x}
    (hn : n < χ.order) (hx : Layer χ e n x) : IsNonneg x := by
  obtain ⟨i, hi, rfl⟩ := hx
  have hp : phase (χ.colour i) n = e := by rw [hi]; by_cases h : Even n <;> simp [phase, h]
  simpa only [walkRoot, hp] using (walk_to_order χ hirr).1 n hn i

theorem layers_or_remainder (e : Bool) (k : ℕ) (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) :
    (∃ n < k, Layer χ e n x) ∨ ∃ y ∈ positiveRoots cs, σ (block χ e k) y = x := by
  classical
  induction k generalizing e x with
  | zero => exact Or.inr ⟨x, hx, by simp⟩
  | succ k ih =>
    by_cases h : Layer χ e 0 x
    · exact Or.inl ⟨0, by omega, h⟩
    have hy : T e x ∈ positiveRoots cs := prod_mem_positiveRoots cs χ e x hx
      (fun i hi he => h ((layer_zero χ _ _).2 ⟨i, hi, he⟩))
    rcases ih (!e) _ hy with ⟨n, hn, hl⟩ | ⟨y, hy', he⟩
    · exact Or.inl ⟨n+1, by omega, (layer_succ χ e n x).2 hl⟩
    · exact Or.inr ⟨y, hy', by rw [block_succ, Bridge.geometricRepresentation_mul_apply, he, cancel_class]⟩

theorem layer_exists [Finite W] (hirr : IsIrreducible M) (e : Bool) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) : ∃ n < χ.order, Layer χ e n x := by
  rcases layers_or_remainder χ e χ.order x hx with h | ⟨y, hy, he⟩
  · exact h
  exfalso
  have hn := action_cone ((walk_to_order χ hirr).2 e) hy.2
  rw [he] at hn
  apply Bridge.root_ne_zero cs hx.1
  ext j
  exact le_antisymm (neg_nonneg.mp (hn j)) (hx.2 j)

theorem layer_unique [Finite W] (hirr : IsIrreducible M) (e : Bool) (n k : ℕ)
    {x : B →₀ ℝ} (hn : n < χ.order) (hk : k < χ.order)
    (hx : Layer χ e n x) (hy : Layer χ e k x) : n = k := by
  have zero_case (c : Bool) (d : ℕ) (v : B →₀ ℝ) (hd : d < χ.order)
      (h0 : Layer χ c 0 v) (hs : Layer χ c (d+1) v) : False := by
    obtain ⟨i, hi, rfl⟩ := (layer_zero χ _ _).1 h0
    have hpos := layer_nonneg χ hirr hd ((layer_succ χ _ _ _).1 hs)
    rw [prod_simpleRoot_self cs χ hi] at hpos
    exact not_isNonneg_neg_simpleRoot i hpos
  induction n generalizing e k x with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact (zero_case e k x (by omega) hx hy).elim
  | succ n ih =>
    cases k with
    | zero => exact (zero_case e n x (by omega) hy hx).elim
    | succ k => exact congrArg Nat.succ (ih (!e) k (by omega) (by omega) ((layer_succ χ _ _ _).1 hx)
        ((layer_succ χ _ _ _).1 hy))

theorem inSlice_succ (n : ℕ) (x : B →₀ ℝ) :
    InSlice χ (n+1) x ↔ n < χ.order ∧ Layer χ true n x := by
  have hp : decide ((n+1)%2 = 1) = phase true n := by
    by_cases he : Even n
    · rw [phase, if_pos he]; simp only [decide_eq_true_eq]; rw [Nat.even_iff] at he; omega
    · rw [phase, if_neg he]; simp only [Bool.not_true, decide_eq_false_iff_not]; rw [Nat.even_iff] at he; omega
  simp [InSlice, Layer, hp, block]

theorem swap_layer (e : Bool) (k : ℕ) (x : B →₀ ℝ) :
    Layer (swapC χ) e k x ↔ Layer χ (!e) k x := by
  have he (i : B) : (swapC χ).colour i = phase e k ↔ χ.colour i = phase (!e) k := by
    change ((!χ.colour i) = phase e k) ↔ _
    cases hi : χ.colour i <;> cases e <;> by_cases hn : Even k <;> simp [phase, hn]
  simp only [Layer, he, block, swap_prod, Bool.not_not]

theorem slice_value [Finite W] (hirr : IsIrreducible M) {n x}
    (hn : n < χ.order) (hx : Layer χ true n x) : sliceOf χ x = n+1 := by
  have hm : InSlice χ (n+1) x := (inSlice_succ χ n x).2 ⟨hn, hx⟩
  have hh := Nat.sInf_mem (s := {s | InSlice χ s x}) ⟨_, hm⟩
  change InSlice χ (sliceOf χ x) x at hh
  generalize hd : sliceOf χ x = d at hh ⊢
  cases d with
  | zero => exact (by have := hh.1; omega : False).elim
  | succ d =>
    obtain ⟨hd', hh'⟩ := (inSlice_succ χ _ _).1 hh
    exact congrArg Nat.succ (layer_unique χ hirr _ d n hd' hn hh' hx)

theorem layer_last [Finite W] (hirr : IsIrreducible M) (e : Bool) (i : B)
    (hi : χ.colour i = !e) : Layer χ e (χ.order-1) (simpleRoot i) := by
  obtain ⟨n, hn, hl⟩ := layer_exists χ hirr e (simpleRoot_mem_positiveRoots cs i)
  suffices n = χ.order-1 by simpa [← this] using hl
  by_contra he
  have hn' : n+1 < χ.order := by omega
  have hneg : Layer χ (!e) (n+1) (-simpleRoot i) := by
    apply (layer_succ χ _ _ _).2
    simpa [map_neg, prod_simpleRoot_self cs χ hi] using hl
  exact not_isNonneg_neg_simpleRoot i (layer_nonneg χ hirr hn' hneg)

theorem simple_inj {i j : B} (h : simpleRoot i = simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun x : B →₀ ℝ => x i) h
  simp [simpleRoot, Finsupp.single_apply, Ne.symm hij] at hh

theorem simple_test (i : B) (e : Bool) :
    (∃ j, χ.colour j = e ∧ simpleRoot i = simpleRoot j) ↔ χ.colour i = e := by
  constructor
  · rintro ⟨j,hj,h⟩; rwa [simple_inj h]
  · exact fun h => ⟨i,h,rfl⟩

theorem neg_test (i : B) (e : Bool) :
    (∃ j, χ.colour j = e ∧ -simpleRoot i = -simpleRoot j) ↔ χ.colour i = e := by
  simpa using simple_test χ i e

theorem nonneg_no_neg {x : B →₀ ℝ} (hx : IsNonneg x) (e : Bool) :
    ¬ ∃ j, χ.colour j = e ∧ x = -simpleRoot j := by
  rintro ⟨j, _, rfl⟩
  exact not_isNonneg_neg_simpleRoot j hx

theorem H_neg (m : ℕ) (i : B) (k : ℕ) :
    H χ m (-simpleRoot i,k) =
      (if χ.colour i = false then (-simpleRoot i,k) else (simpleRoot i,m)) := by
  classical
  simp only [H, neg_test]
  cases χ.colour i <;> simp

theorem H_simple (m : ℕ) (i : B) (hi : χ.colour i = true) (k : ℕ) :
    H χ m (simpleRoot i,k) =
      (if k=1 then (-simpleRoot i,1) else (simpleRoot i,k-1)) := by
  classical
  simp [H, nonneg_no_neg χ (isNonneg_simpleRoot i), simple_test, hi]

theorem H_ord (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (ho : ¬ ∃ j, χ.colour j = true ∧ x = simpleRoot j) (k : ℕ) :
    H χ m (x,k) = (T true x,k) := by
  classical
  simp [H, nonneg_no_neg χ hx.2, ho]

theorem pos_neg (m : ℕ) (i : B) (k : ℕ) :
    pos χ m (-simpleRoot i,k) = if χ.colour i = false then 0 else m * χ.order + 1 := by
  classical
  simp only [pos, neg_test]
  cases χ.colour i <;> simp

theorem pos_pos (m : ℕ) {x : B →₀ ℝ} (hx : IsNonneg x) (k : ℕ) :
    pos χ m (x,k) = sliceOf χ x + (k-1)*χ.order := by
  classical
  simp [pos, nonneg_no_neg χ hx]

theorem simple_slice [Finite W] (hirr : IsIrreducible M) (i : B) :
    sliceOf χ (simpleRoot i) = if χ.colour i = true then 1 else χ.order := by
  have hpos : 0 < χ.order := orderOf_pos _
  cases hi : χ.colour i with
  | false =>
    have h := slice_value χ hirr (n := χ.order-1) (by omega)
      (layer_last χ hirr true i hi)
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ χ.order)] using h
  | true =>
    simpa using slice_value χ hirr (n := 0) hpos ((layer_zero χ true _).2 ⟨i,hi,rfl⟩)

theorem ordinary_slice [Finite W] (hirr : IsIrreducible M) {x : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (ho : ¬ ∃ j, χ.colour j = true ∧ x = simpleRoot j) :
    sliceOf χ x = sliceOf (swapC χ) (T true x) + 1 := by
  obtain ⟨n, hn, hl⟩ := layer_exists χ hirr true hx
  cases n with
  | zero => exact (ho ((layer_zero χ true _).1 hl)).elim
  | succ n =>
    rw [slice_value χ hirr hn hl, slice_value (swapC χ) hirr (n := n) (by rw [swap_order]; omega)
      ((swap_layer χ true _ _).2 ((layer_succ χ true _ _).1 hl))]

theorem halfStep_pos_pred [Finite W] (hirr : IsIrreducible M) (m : ℕ) (hm : 1 ≤ m)
    (a : (B →₀ ℝ) × ℕ) (ha : a ∈ labelsM cs m) (hpos : 1 ≤ pos χ m a) :
    pos (swapC χ) m (H χ m a) = pos χ m a - 1 := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨hk, hkm, hx | ⟨⟨i,rfl⟩, rfl⟩⟩ := (label_iff m x k).1 ha
  · rw [pos_pos χ m hx.2]
    by_cases h : ∃ i, χ.colour i = true ∧ x = simpleRoot i
    · obtain ⟨i,hi,rfl⟩ := h
      rw [H_simple χ m i hi, simple_slice χ hirr i, if_pos hi]
      have hs : (swapC χ).colour i = false := by simp [swapC,hi]
      split_ifs with h1
      · simp [pos_neg, hs, h1]
      · have h' : 1+(k-1-1)=k-1 := by omega
        rw [pos_pos (swapC χ) m (isNonneg_simpleRoot i), simple_slice (swapC χ) hirr i, hs, swap_order,
          ← h', Nat.add_mul]
        simp
    · rw [H_ord χ m hx h, pos_pos (swapC χ) m
        (prod_mem_positiveRoots cs χ true x hx (fun i hi he => h ⟨i,hi,he⟩)).2,
        swap_order, ordinary_slice χ hirr hx h]
      dsimp only
      omega
  · rw [pos_neg] at hpos
    rw [pos_neg, H_neg]
    cases hi : χ.colour i with
    | false => simp [hi] at hpos
    | true =>
      have hs : (swapC χ).colour i = false := by simp [swapC,hi]
      simp only [Bool.true_eq_false, ite_false]
      rw [pos_pos (swapC χ) m (isNonneg_simpleRoot i), simple_slice (swapC χ) hirr i, hs, swap_order]
      have he : 1 + (m-1) = m := by omega
      simpa [Nat.add_mul] using congrArg (fun t : ℕ => t*χ.order) he

theorem halfStep_pos_zero [Finite W] (hirr : IsIrreducible M) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) (ha : a ∈ labelsM cs m) (hz : pos χ m a = 0) :
    pos (swapC χ) m (H χ m a) = m * χ.order + 1 := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨_, _, hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · obtain ⟨n,hn,hl⟩ := layer_exists χ hirr true hx
    rw [pos_pos χ m hx.2, slice_value χ hirr hn hl] at hz
    omega
  · rw [pos_neg] at hz
    cases hi : χ.colour i with
    | true => simp [hi] at hz
    | false =>
      have hs : (swapC χ).colour i = true := by simp [swapC,hi]
      simp [H_neg, hi, pos_neg, hs, swap_order]

end Positions

section Compatibility
variable [Fintype B] (χ : Bicolouring cs)
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "T" => fun e : Bool => σ (χ.prod e)

def Ordinary (e : Bool) (x : B →₀ ℝ) : Prop := ¬ ∃ i, χ.colour i = e ∧ x = simpleRoot i

theorem swap_ordinary (e : Bool) (x : B →₀ ℝ) :
    Ordinary (swapC χ) e x ↔ Ordinary χ (!e) x := by
  unfold Ordinary
  have hi (i : B) : (swapC χ).colour i = e ↔ χ.colour i = !e := by
    change ((!χ.colour i) = e) ↔ _
    cases χ.colour i <;> cases e <;> decide
  simp only [hi]

@[simp] theorem swap_swap : swapC (swapC χ) = χ := by
  cases χ with
  | mk col h => simp [swapC]

theorem class_ordinary {e : Bool} {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (ho : Ordinary χ e x) : T e x ∈ positiveRoots cs ∧ Ordinary χ e (T e x) := by
  refine ⟨prod_mem_positiveRoots cs χ e _ hx (fun i hi h => ho ⟨i, hi, h⟩), ?_⟩
  rintro ⟨i, hi, h⟩
  have he := congrArg (T e) h
  rw [cancel_class, prod_simpleRoot_self cs χ hi] at he
  exact nonneg_no_neg χ hx.2 e ⟨i,hi,he⟩

theorem H_pos_one (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    H χ m (x,1) = (T true x,1) := by
  classical
  by_cases h : Ordinary χ true x
  · exact H_ord χ m hx h 1
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp h
    rw [H_simple χ m i hi, prod_simpleRoot_self cs χ hi]; simp

theorem RP_ord {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (ho : Ordinary χ true x) :
    RP χ x = T false (T true x) := by
  classical
  simp only [RP, ite_eq_right ho, ite_eq_right (nonneg_no_neg χ hx.2 false),
    Bridge.geometricRepresentation_mul_apply]

theorem RP_black (i : B) (h : χ.colour i = true) : RP χ (simpleRoot i) = -simpleRoot i := by
  simp [RP, simple_test, h]

theorem RP_neg (i : B) : RP χ (-simpleRoot i) =
    if χ.colour i = false then simpleRoot i else T false (simpleRoot i) := by
  classical
  have hn : ¬ ∃ j, χ.colour j = true ∧ -simpleRoot i = simpleRoot j := by
    rintro ⟨j,_,he⟩
    exact not_isNonneg_neg_simpleRoot i (he ▸ isNonneg_simpleRoot j)
  simp only [RP, ite_eq_right hn, neg_test, neg_neg, Bridge.geometricRepresentation_mul_apply, map_neg]
  cases hc : χ.colour i <;> simp [prod_simpleRoot_self cs χ hc]

theorem RP_neg_positive (i : B) : RP χ (-simpleRoot i) ∈ positiveRoots cs := by
  rw [RP_neg]
  split_ifs with h
  · exact simpleRoot_mem_positiveRoots cs i
  · exact (class_ordinary χ (simpleRoot_mem_positiveRoots cs i)
      (show Ordinary χ false (simpleRoot i) from fun hh => h ((simple_test χ i false).mp hh))).1

theorem rot_neg (m : ℕ) (i : B) : rotP χ m (-simpleRoot i,1) = (RP χ (-simpleRoot i),1) := by
  have hn : -simpleRoot i ∉ positiveRoots cs := fun h => not_isNonneg_neg_simpleRoot i h.2
  simp [rotP, hn]

theorem rot_mem [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : rotP χ m a ∈ labelsM cs m := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases hk' : k < m
    · simp only [rotP, hx, hk', and_self, ite_true]
      exact (label_iff m _ _).2 ⟨by omega,by omega,Or.inl hx⟩
    simp only [rotP,hk',and_false,ite_false]
    apply (label_iff m _ _).2
    refine ⟨le_rfl,hm,?_⟩
    by_cases ho : Ordinary χ true x
    · rw [RP_ord χ hx ho]
      have hy := (class_ordinary χ hx ho).1
      by_cases h' : Ordinary χ false (T true x)
      · exact Or.inl (class_ordinary χ hy h').1
      · obtain ⟨i,hi,he⟩ := Classical.not_not.mp h'
        exact Or.inr ⟨⟨i,by rw [he, prod_simpleRoot_self cs χ hi]⟩,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
      exact Or.inr ⟨⟨i,RP_black χ i hi⟩,rfl⟩
  · rw [rot_neg]
    exact (label_iff m _ _).2 ⟨le_rfl,hm,Or.inl (RP_neg_positive χ i)⟩

theorem rot_colours (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (k t : ℕ) (ht : k+t ≤ m) :
    (rotP χ m)^[t] (x,k) = (x,k+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [rotP, hx, show k+t < m by omega, Nat.add_assoc]

theorem rot_full_pos (m : ℕ) (hm : 1 ≤ m) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    (rotP χ m)^[m] (x,1) = (RP χ x,1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply', rot_colours χ _ hx 1 t (by omega)]
  simp [rotP, Nat.add_comm]

theorem rot_full_neg (m : ℕ) (hm : 1 ≤ m) (i : B) :
    (rotP χ m)^[m] (-simpleRoot i,1) = (RP χ (-simpleRoot i),m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply, rot_neg, rot_colours χ _ (RP_neg_positive χ i) 1 t (by omega)]
  simp [Nat.add_comm]

theorem H_string (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    H χ m (x,k) = (rotP (swapC χ) m)^[k-1] (H χ m (x,1)) := by
  classical
  by_cases ho : Ordinary χ true x
  · rw [H_ord χ m hx ho, H_ord χ m hx ho, rot_colours _ _ (class_ordinary χ hx ho).1 1 _ (by omega)]
    congr 1; omega
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    rw [H_simple χ m i hi, H_simple χ m i hi, if_pos rfl]
    split_ifs with h
    · subst k; rfl
    have h' : k-1 = (k-2)+1 := by omega
    rw [h', Function.iterate_succ_apply, rot_neg, RP_neg]
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    rw [if_pos hs, rot_colours _ _ (simpleRoot_mem_positiveRoots cs i) 1 _ (by omega)]
    congr 1; omega

theorem H_exit (m : ℕ) (hm : 1 ≤ m) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    H χ m (RP χ x,1) = (rotP (swapC χ) m)^[m] (H χ m (x,1)) := by
  classical
  by_cases ho : Ordinary χ true x
  · have hy := (class_ordinary χ hx ho).1
    rw [H_ord χ m hx ho, rot_full_pos _ m hm hy, RP_ord χ hx ho]
    by_cases hz : Ordinary χ false (T true x)
    · rw [H_pos_one χ m (class_ordinary χ hy hz).1,
        RP_ord (swapC χ) hy ((swap_ordinary χ true _).2 hz)]
      simp [swap_prod]
    · obtain ⟨i, hi, he⟩ := Classical.not_not.mp hz
      have hs : (swapC χ).colour i = true := by simp [swapC,hi]
      rw [he, prod_simpleRoot_self cs χ hi, H_neg, if_pos hi, RP_black _ i hs]
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    rw [RP_black χ i hi, H_neg, H_simple χ m i hi, if_pos rfl,
      rot_full_neg _ m hm, RP_neg, if_pos hs]
    simp [hi]

theorem H_rot_neg (m : ℕ) (i : B) :
    H χ m (rotP χ m (-simpleRoot i,1)) = rotP (swapC χ) m (H χ m (-simpleRoot i,1)) := by
  classical
  rw [rot_neg, H_pos_one χ m (RP_neg_positive χ i), RP_neg, H_neg]
  cases hi : χ.colour i with
  | false =>
    have hs : (swapC χ).colour i = true := by simp [swapC,hi]
    simp [rot_neg, RP_neg, hs, swap_prod]
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    have ho : Ordinary (swapC χ) true (simpleRoot i) := by
      unfold Ordinary; simp [simple_test,hs]
    simp [rotP, RP_ord (swapC χ) (simpleRoot_mem_positiveRoots cs i) ho, swap_prod]

theorem H_rot [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : H χ m (rotP χ m a) = rotP (swapC χ) m (H χ m a) := by
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases h : k < m
    · rw [show rotP χ m (x,k) = (x,k+1) by simp [rotP,hx,h],
        H_string χ m hx (k+1) (by omega) (by omega), H_string χ m hx k hk hkm,
        ← Function.iterate_succ_apply' (rotP (swapC χ) m) (k-1)]
      congr 2 <;> omega
    · have he : k = m := by omega
      subst k
      rw [show rotP χ m (x,m) = (RP χ x,1) by simp [rotP],
        H_exit χ m hm hx, H_string χ m hx m hm le_rfl, ← Function.iterate_succ_apply' (rotP (swapC χ) m) (m-1)]
      congr 2 <;> omega
  · exact H_rot_neg χ m i

theorem H_rot_iter [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (n : ℕ) :
    H χ m ((rotP χ m)^[n] a) = (rotP (swapC χ) m)^[n] (H χ m a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (rot_mem χ m hm ha), H_rot χ m hm ha]

theorem HH_base (m : ℕ) (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) :
    H (swapC χ) m (H χ m (x,1)) = (RP χ x,1) := by
  classical
  by_cases ho : Ordinary χ true x
  · rw [H_ord χ m hx ho, H_pos_one (swapC χ) m (class_ordinary χ hx ho).1, RP_ord χ hx ho]
    simp [swap_prod]
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    simp [H_simple χ m i hi, H_neg, hs, RP_black χ i hi]

theorem HH_neg (m : ℕ) (i : B) :
    H (swapC χ) m (H χ m (-simpleRoot i,1)) = (RP χ (-simpleRoot i),m) := by
  rw [H_neg, RP_neg]
  cases hi : χ.colour i with
  | false =>
    have hs : (swapC χ).colour i = true := by simp [swapC,hi]
    simp [H_neg, hs]
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    have ho : Ordinary (swapC χ) true (simpleRoot i) := by
      unfold Ordinary; simp [simple_test,hs]
    simp [H_ord (swapC χ) m (simpleRoot_mem_positiveRoots cs i) ho, swap_prod]

theorem halfStep_twice [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) :
    H (swapC χ) m (H χ m a) = (rotP χ m)^[m] a := by
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · have h1 := (label_iff m x 1).2 ⟨le_rfl,hm,Or.inl hx⟩
    have hiter := H_rot_iter (swapC χ) m hm (halfStep_mem_labels χ m hm _ h1) (k-1)
    rw [swap_swap, HH_base χ m x hx, ← rot_full_pos χ m hm hx] at hiter
    rw [H_string χ m hx k hk hkm, hiter, ← Function.iterate_add_apply, Nat.add_comm,
      Function.iterate_add_apply, rot_colours χ m hx 1 _ (by omega), show 1+(k-1)=k by omega]
  · rw [HH_neg, rot_full_neg χ m hm]

theorem halfStep_onto [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : ∃ b ∈ labelsM cs m, H χ m b = a := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases ho : Ordinary χ true x
    · obtain ⟨hy,hy'⟩ := class_ordinary χ hx ho
      exact ⟨(T true x,k), (label_iff m _ _).2 ⟨hk,hkm,Or.inl hy⟩,
        by rw [H_ord χ m hy hy', cancel_class]⟩
    · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
      by_cases h : k = m
      · subst k
        exact ⟨(-simpleRoot i,1), (label_iff m _ _).2 ⟨le_rfl,hm,Or.inr ⟨⟨i,rfl⟩,rfl⟩⟩,
          by simp [H_neg,hi]⟩
      · exact ⟨(simpleRoot i,k+1), (label_iff m _ _).2 ⟨by omega,by omega,Or.inl hx⟩,
          by rw [H_simple χ m i hi, if_neg (by omega)]; simp⟩
  · cases hi : χ.colour i with
    | false => exact ⟨_,ha,by simp [H_neg,hi]⟩
    | true => exact ⟨(simpleRoot i,1), (label_iff m _ _).2 ⟨le_rfl,hm,Or.inl (simpleRoot_mem_positiveRoots cs i)⟩,
        by simp [H_simple χ m i hi]⟩

/-- A common forward time undoes an m-fold rotation for every label. -/
theorem undo_full [Finite W] (m : ℕ) (hm : 1 ≤ m) : ∃ t, ∀ a ∈ labelsM cs m,
    (rotP χ m)^[t] ((rotP χ m)^[m] a) = a := by
  classical
  let L := ↥(labelsM cs m)
  let f : L → L := fun a => ⟨H (swapC χ) m (H χ m a.val),
    halfStep_mem_labels (swapC χ) m hm _ (halfStep_mem_labels χ m hm _ a.property)⟩
  have ho : Function.Surjective f := by
    intro a
    obtain ⟨u,hu,he⟩ := halfStep_onto (swapC χ) m hm a.property
    obtain ⟨v,hv,hv'⟩ := halfStep_onto χ m hm hu
    exact ⟨⟨v,hv⟩, Subtype.ext (by change H _ _ (H _ _ v) = a.val; rw [hv', he])⟩
  let p : Equiv.Perm L := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr ho,ho⟩
  have hsem : Function.Semiconj (fun a : L => a.val) p ((rotP χ m)^[m]) :=
    fun a => halfStep_twice χ m hm a.property
  let d := orderOf p
  have hd : 0 < d := orderOf_pos _
  refine ⟨m * (d-1), fun a ha => ?_⟩
  have hh := (hsem.iterate_right d) (⟨a,ha⟩ : L)
  change ((p ^ d) (⟨a,ha⟩ : L)).val = ((rotP χ m)^[m])^[d] a at hh
  rw [show p ^ d = 1 from pow_orderOf_eq_one _, Equiv.Perm.one_apply] at hh
  rw [← Function.iterate_add_apply, show m * (d-1) + m = m*d by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.mul_add]
    simp, Function.iterate_mul]
  exact hh.symm

theorem H_white_coeff (m : ℕ) (i : B) (hi : χ.colour i = false) (a : (B →₀ ℝ) × ℕ) :
    (H χ m a).1 i = 0 ↔ a.1 i = 0 := by
  classical
  unfold H
  split_ifs <;> simp [Finsupp.neg_apply, prod_apply_of_colour_ne cs χ true _ (by simp [hi] : χ.colour i ≠ true)]

theorem negative_transfer [Finite W] (m : ℕ) (hm : 1 ≤ m) (i : B) {b : (B →₀ ℝ) × ℕ}
    (hb : b ∈ labelsM cs m) (hz : b.1 i = 0) :
    CompatP (swapC χ) m (H χ m (-simpleRoot i,1)) (H χ m b) := by
  classical
  cases hi : χ.colour i with
  | false =>
    exact ⟨0,i,by simp [H_neg,hi],(H_white_coeff χ m i hi b).2 hz⟩
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC, hi]
    obtain ⟨v,hv,he⟩ := halfStep_onto (swapC χ) m hm hb
    have hv0 := (H_white_coeff (swapC χ) m i hs v).1 (by simpa [he] using hz)
    have hneg : (-simpleRoot i,1) ∈ labelsM cs m := (label_iff _ _ _).2
      ⟨le_rfl,hm, Or.inr ⟨⟨i,rfl⟩,rfl⟩⟩
    have h1 := halfStep_twice (swapC χ) m hm hneg
    rw [swap_swap, H_neg, if_pos hs] at h1
    have h2 := halfStep_twice (swapC χ) m hm hv
    rw [swap_swap, he] at h2
    obtain ⟨t,ht⟩ := undo_full (swapC χ) m hm
    exact ⟨t,i,by rw [h1, ht _ hneg], by rw [h2,ht _ hv]; exact hv0⟩

theorem rot_iter_mem [Finite W] (m : ℕ) (hm : 1 ≤ m) (n : ℕ) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : (rotP χ m)^[n] a ∈ labelsM cs m := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact rot_mem χ m hm ih

theorem compat_forward [Finite W] (m : ℕ) (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) (h : CompatP χ m a b) :
    CompatP (swapC χ) m (H χ m a) (H χ m b) := by
  obtain ⟨n,i,hn,hz⟩ := h
  have ht := negative_transfer χ m hm i (rot_iter_mem χ m hm n hb) hz
  rw [← hn, H_rot_iter χ m hm ha, H_rot_iter χ m hm hb] at ht
  obtain ⟨k,j,he,hj⟩ := ht
  exact ⟨k+n,j,by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩

theorem halfStep_compat [Finite W] (m : ℕ) (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) :
    CompatP (swapC χ) m (H χ m a) (H χ m b) ↔ CompatP χ m a b := by
  refine ⟨?_, compat_forward χ m hm ha hb⟩
  intro h
  have ht := compat_forward (swapC χ) m hm (halfStep_mem_labels χ m hm _ ha)
    (halfStep_mem_labels χ m hm _ hb) h
  rw [swap_swap, halfStep_twice χ m hm ha, halfStep_twice χ m hm hb] at ht
  obtain ⟨k,j,he,hj⟩ := ht
  exact ⟨k+m,j,by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩

end Compatibility

end HXP1L41Aux

theorem P1L41.swapC_bridge : @P1L41.swapC = @P1L41C.swapC := rfl
theorem P1L41.H_bridge : @P1L41.H = @P1L41C.H := rfl

theorem P1L41.unitProof_P1L41 : P1L41.UNIT_P1L41 := by
  intro B W _ _ M _ _ cs hirr χ m hm
  exact ⟨HXP1L41Aux.halfStep_mem_labels χ m hm,
    HXP1L41Aux.halfStep_pos_pred χ hirr m hm,
    HXP1L41Aux.halfStep_pos_zero χ hirr m,
    fun _ ha _ hb _ => HXP1L41Aux.halfStep_compat χ m hm ha hb⟩
