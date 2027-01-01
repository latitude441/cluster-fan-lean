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

namespace P1L35A

/-- Lemma 3.5 (i) of the earlier paper on shellings (with the reflection t_r). -/
def UNIT_P1L35A : Prop := P1O2A.L35I

end P1L35A

namespace HXP1L35AAux

open F16 Real

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

private theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

private theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

private theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

private theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

private theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

private theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_self]
  module

private theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w u v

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

private theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v := by
  rw [← geometricRepresentation_mul_apply, mul_inv_cancel, geometricRepresentation_one_apply]

private theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  rw [geometricRepresentation_mul_apply, geometricRepresentation_simple_simpleRoot, map_neg]

private theorem geometricForm_root_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
        (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) = 1 := by
  rw [geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]

private theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := by
  simp [simpleRoot]

private noncomputable def dihCoeff (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * c * dihCoeff c (n + 1) - dihCoeff c n

private theorem dihCoeff_zero (c : ℝ) : dihCoeff c 0 = 0 := rfl

private theorem dihCoeff_one (c : ℝ) : dihCoeff c 1 = 1 := rfl

private theorem dihCoeff_add_two (c : ℝ) (n : ℕ) :
    dihCoeff c (n + 1 + 1) = 2 * c * dihCoeff c (n + 1) - dihCoeff c n := rfl

private theorem dihCoeff_cos_zero (n : ℕ) :
    dihCoeff 1 n = n ∧ dihCoeff 1 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [dihCoeff_zero, dihCoeff_one]
  | succ n ih =>
    refine ⟨by rw [ih.2, Nat.cast_succ], ?_⟩
    rw [dihCoeff_add_two, ih.1, ih.2, Nat.cast_succ]
    ring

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

private theorem simple_apply_pair_right (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (p • simpleRoot i + q • simpleRoot j) =
      p • simpleRoot i + (2 * cos (π / (M i j : ℝ)) * p - q) • simpleRoot j := by
  rw [geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    geometricForm_simpleRoot_simpleRoot (M := M) j i,
    geometricForm_simpleRoot_self (M := M) j, M.symmetric j i]
  simp only [smul_eq_mul]
  module

private theorem simple_apply_pair_left (cs : CoxeterSystem M W) (i j : B) (p q : ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (p • simpleRoot i + q • simpleRoot j) =
      (2 * cos (π / (M i j : ℝ)) * q - p) • simpleRoot i + q • simpleRoot j := by
  rw [geometricRepresentation_simple_apply, map_add, map_smul, map_smul,
    geometricForm_simpleRoot_simpleRoot (M := M) i j,
    geometricForm_simpleRoot_self (M := M) i]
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
      geometricRepresentation_mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr hk)
      rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_right hk1, ite_eq_right hk1,
        simple_apply_pair_right, dihCoeff_add_two]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, ite_eq_left hk1, ite_eq_left hk1,
        simple_apply_pair_left, dihCoeff_add_two]

private theorem isNonneg_add_smul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x y : B →₀ ℝ} (hx : IsNonneg x)
    (hy : IsNonneg y) : IsNonneg (a • x + b • y) := by
  intro l
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))

/-- Extend an alternating suffix through descents until both of its letters are ascents. -/
private theorem alternating_suffix (cs : CoxeterSystem M W) (i j : B) (v : W) (k : ℕ)
    (hkeep : cs.length v < cs.length (v * cs.simple (if Even k then i else j))) :
    ∃ u d, k ≤ d ∧
      v * cs.wordProd (CoxeterSystem.alternatingWord i j k) =
        u * cs.wordProd (CoxeterSystem.alternatingWord i j d) ∧
      cs.length v + k = cs.length u + d ∧
      cs.length u < cs.length (u * cs.simple i) ∧
      cs.length u < cs.length (u * cs.simple j) := by
  classical
  let next := if Even k then j else i
  rcases cs.length_mul_simple v next with ha | hd
  · refine ⟨v, k, le_rfl, rfl, rfl, ?_⟩
    by_cases hk : Even k <;> simp [next, hk] at hkeep ha <;> constructor <;> omega
  · have hswitch : (if Even (k + 1) then i else j) = next := by
      by_cases hk : Even k <;> simp [Nat.even_add_one, next, hk]
    have hkeep' : cs.length (v * cs.simple next) <
        cs.length (v * cs.simple next * cs.simple (if Even (k + 1) then i else j)) := by
      rw [hswitch, cs.simple_mul_simple_cancel_right]
      omega
    obtain ⟨u, d, hkd, hprod, hlen, hui, huj⟩ :=
      alternating_suffix cs i j (v * cs.simple next) (k + 1) hkeep'
    refine ⟨u, d, by omega, ?_, by omega, hui, huj⟩
    rw [← hprod, CoxeterSystem.alternatingWord_succ', cs.wordProd_cons,
      ← mul_assoc, cs.simple_mul_simple_cancel_right]
termination_by cs.length v
decreasing_by exact Nat.lt_of_succ_le hd.le

/-- An ascent sends the corresponding simple root into the nonnegative cone. -/
private theorem nonneg_of_ascent (cs : CoxeterSystem M W) (w : W) (i : B)
    (ha : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  classical
  induction hn : cs.length w using Nat.strong_induction_on generalizing w i with
  | h n ih =>
    by_cases hw : w = 1
    · subst w
      rw [geometricRepresentation_one_apply]
      intro l
      rw [simpleRoot, Finsupp.single_apply]
      split_ifs <;> norm_num
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
    change cs.length (w * cs.simple j) < cs.length w at hj
    have hij : i ≠ j := by rintro rfl; omega
    have ha0 : cs.length w < cs.length (w * cs.simple (if Even 0 then i else j)) := by
      simpa using ha
    obtain ⟨u, d, _, hprod, hlen, hui, huj⟩ := alternating_suffix cs i j w 0 ha0
    simp only [CoxeterSystem.alternatingWord, cs.wordProd_nil, mul_one] at hprod
    simp only [Nat.add_zero] at hlen
    have hd : 0 < d := by
      by_contra! h
      obtain rfl : d = 0 := by omega
      simp only [CoxeterSystem.alternatingWord, cs.wordProd_nil, mul_one] at hprod
      rw [hprod] at hj
      omega
    have hshort : cs.length u < n := by omega
    have hi : IsNonneg (CoxeterSystem.geometricRepresentation cs u (simpleRoot i)) := by
      apply ih _ hshort u i <;> first | exact hui | rfl
    have hj' : IsNonneg (CoxeterSystem.geometricRepresentation cs u (simpleRoot j)) := by
      apply ih _ hshort u j <;> first | exact huj | rfl
    let ω := CoxeterSystem.alternatingWord j i (d + 1)
    have hnext : w * cs.simple i = u * cs.wordProd ω := by
      rw [hprod, mul_assoc]
      simp only [ω, CoxeterSystem.alternatingWord_succ, cs.wordProd_concat]
    have hred : cs.IsReduced ω := by
      have h1 := cs.length_mul_le u (cs.wordProd ω)
      have h2 := cs.length_wordProd_le ω
      have h3 : ω.length = d + 1 := CoxeterSystem.length_alternatingWord _ _ _
      rw [← hnext] at h1
      change cs.length (cs.wordProd ω) = ω.length
      omega
    have hm : M i j = 0 ∨ d + 1 ≤ M i j := by
      by_cases hm0 : M i j = 0
      · exact Or.inl hm0
      · right
        by_contra! h
        rw [M.symmetric i j] at hm0 h
        exact cs.not_isReduced_alternatingWord j i hm0 h hred
    have h0 := dihCoeff_nonneg (M.off_diagonal i j hij) (n := d) (hm.imp id (fun h => by omega))
    have h1 := dihCoeff_nonneg (M.off_diagonal i j hij) hm
    rw [hprod, geometricRepresentation_mul_apply, alternatingWord_apply, map_add, map_smul, map_smul]
    apply isNonneg_add_smul _ _ hi hj'
    · split_ifs <;> assumption
    · split_ifs <;> assumption

private abbrev Nonpos (v : B →₀ ℝ) := ∀ j, v j ≤ 0

private theorem nonpos_of_descent (cs : CoxeterSystem M W) (w : W) (i : B)
    (hd : cs.length (w * cs.simple i) < cs.length w) :
    Nonpos (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
  have ha : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
    rwa [cs.simple_mul_simple_cancel_right]
  have hn := nonneg_of_ascent cs _ i ha
  rw [geometricRepresentation_mul_simple_simpleRoot] at hn
  intro j
  simpa using hn j

private theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  Finsupp.single_eq_of_ne h

private theorem neg_cos_diag (i : B) : -Real.cos (Real.pi / M i i) = 1 := by
  have h := geometricForm_simpleRoot_simpleRoot (M := M) i i
  rw [geometricForm_simpleRoot_self] at h
  exact h.symm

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
    exact geometricForm_root_self cs w j
  rw [hβeq, geometricForm_single_single, neg_cos_diag, mul_one] at hform
  have h0 : 0 ≤ β i := hnn i
  have h1 : β i = 1 := by nlinarith
  rw [hβeq, h1]
  rfl

private theorem simple_apply_apply_of_ne (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) {l : B}
    (h : l ≠ i) : CoxeterSystem.geometricRepresentation cs (cs.simple i) v l = v l := by
  rw [geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply,
    simpleRoot_apply_of_ne h, smul_eq_mul, mul_zero, sub_zero]

theorem conj_apply (cs : CoxeterSystem M W) (w : W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) v =
      v - (2 * CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v) •
        CoxeterSystem.geometricRepresentation cs w (simpleRoot i) := by
  have hB : CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs w⁻¹ v) =
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) v := by
    rw [← geometricForm_geometricRepresentation cs w (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w⁻¹ v), geometricRepresentation_apply_inv_apply]
  rw [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
    geometricRepresentation_simple_apply, map_sub, map_smul,
    geometricRepresentation_apply_inv_apply, hB]

private theorem injective (cs : CoxeterSystem M W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have h1 := nonpos_of_descent cs w i hi
  rw [hw, Module.End.one_apply] at h1
  have h2 := h1 i
  rw [simpleRoot_apply_self] at h2
  linarith

private theorem conj_eq (cs : CoxeterSystem M W) {w w' : W} {i j : B}
    (h : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs w' (simpleRoot j)) :
    w * cs.simple i * w⁻¹ = w' * cs.simple j * w'⁻¹ := by
  apply injective cs
  apply LinearMap.ext
  intro v
  rw [conj_apply, conj_apply, h]

/-- Track a positive root through a word. At the step that changes its sign it
is a simple root, so its reflection occurs in the right inversion sequence. -/
theorem reflection_mem_rightInvSeq (cs : CoxeterSystem M W) (w : W) (i : B)
    (hp : IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i))) (ω : List B)
    (hn : Nonpos (CoxeterSystem.geometricRepresentation cs (cs.wordProd ω * w) (simpleRoot i))) :
    w * cs.simple i * w⁻¹ ∈ cs.rightInvSeq ω := by
  induction ω with
  | nil =>
    simp only [cs.wordProd_nil, one_mul] at hn
    have hz : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = 0 := by
      ext l
      exact le_antisymm (hn l) (hp l)
    have he := congrArg (CoxeterSystem.geometricRepresentation cs w⁻¹) hz
    rw [geometricRepresentation_inv_apply_apply, map_zero] at he
    have he' := congrArg (fun v : B →₀ ℝ => v i) he
    simp [simpleRoot] at he'
  | cons j ω ih =>
    let u := cs.wordProd ω * w
    let x := CoxeterSystem.geometricRepresentation cs u (simpleRoot i)
    change w * cs.simple i * w⁻¹ ∈
      (cs.wordProd ω)⁻¹ * cs.simple j * cs.wordProd ω :: cs.rightInvSeq ω
    by_cases hx : Nonpos x
    · exact List.mem_cons_of_mem _ (ih hx)
    have hxpos : IsNonneg x := by
      rcases cs.length_mul_simple u i with ha | hd
      · exact nonneg_of_ascent cs u i (by omega)
      · exact False.elim (hx (nonpos_of_descent cs u i (by omega)))
    have hneg : Nonpos (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) := by
      rw [cs.wordProd_cons, mul_assoc, geometricRepresentation_mul_apply] at hn
      exact hn
    have heq : x = simpleRoot j := by
      apply eq_simpleRoot_of_support cs ⟨u, i, rfl⟩ hxpos j
      intro l hlj
      have hl := hneg l
      rw [simple_apply_apply_of_ne cs j x hlj] at hl
      exact le_antisymm hl (hxpos l)
    have hroot : CoxeterSystem.geometricRepresentation cs w (simpleRoot i) =
        CoxeterSystem.geometricRepresentation cs (cs.wordProd ω)⁻¹ (simpleRoot j) := by
      rw [← heq]
      dsimp only [x, u]
      rw [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply]
    exact List.mem_cons.mpr (Or.inl (by simpa using conj_eq cs hroot))

end HXP1L35AAux

theorem P1L35A.unitProof_P1L35A : P1L35A.UNIT_P1L35A := by
  classical
  intro B W _ _ M _ _ cs r hr
  obtain ⟨⟨w, i, rfl⟩, hp⟩ := hr
  refine ⟨w * cs.simple i * w⁻¹, ?_, ?_⟩
  · intro v hv
    rw [HXP1L35AAux.conj_apply, hv, mul_zero, zero_smul, sub_zero]
  · intro z hz
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced z
    refine (cs.isRightInversion_of_mem_rightInvSeq hω ?_).2
    apply HXP1L35AAux.reflection_mem_rightInvSeq cs w i hp ω
    intro j
    have hj := hz.2 j
    simpa only [map_mul, Module.End.mul_apply, Finsupp.neg_apply, neg_nonneg] using hj
