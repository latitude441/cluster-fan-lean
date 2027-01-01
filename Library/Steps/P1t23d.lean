/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1t23o1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23D

open F16

/-- `cone(f)`: the nonnegative combinations of the `λ(a)`, `a ∈ f`. -/
def coneF {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {v | ∃ c : (B →₀ ℝ) → ℝ, (∀ a ∈ f, 0 ≤ c a) ∧ v = ∑ a ∈ f, c a • TWU.lamV χ a}

/-- The closed fundamental chamber `D = {x : (α_i, x) ≥ 0 for every i}`. -/
def chamberD {B : Type} (M : CoxeterMatrix B) : Set (B →₀ ℝ) :=
  {x | ∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) x}

/-- the cone of a cluster is a union of closed chambers `w D`. -/
def F2UNION : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), ∀ C ∈ gammaC χ, C.card = Fintype.card B → ∀ x ∈ coneF χ C,
      ∃ w : W, x ∈ (CoxeterSystem.geometricRepresentation cs w) '' chamberD M ∧
        (CoxeterSystem.geometricRepresentation cs w) '' chamberD M ⊆ coneF χ C

def UNIT_P1T23D : Prop := F2UNION

end P1T23D

namespace HXP1T23DAux

open F16

private theorem pair_simple {B : Type*} {M : CoxeterMatrix B} (i j : B) :
    M.geometricForm (simpleRoot i) (simpleRoot j) = -Real.cos (Real.pi / M i j) := by
  change F2.CoxGeom.CoxeterMatrix.geometricForm M (Finsupp.single i 1) (Finsupp.single j 1) = _
  rw [F2.CoxGeom.CoxeterMatrix.geometricForm_single_single, one_mul, one_mul]

private theorem pair_comm {B : Type*} {M : CoxeterMatrix B} (x y : B →₀ ℝ) :
    M.geometricForm x y = M.geometricForm y x :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_comm M x y

private theorem simple_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    cs.geometricRepresentation (cs.simple i) v =
      v - (2 * M.geometricForm (simpleRoot i) v) • simpleRoot i := by
  change F2.CoxGeom.CoxeterSystem.geometricRepresentation cs (cs.simple i) v = _
  rw [F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple]
  exact F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

private def altEndingIn {B : Type*} (j i : B) : ℕ → List B
  | 0 => []
  | k + 1 => altEndingIn i j k ++ [j]

private lemma altEndingIn_length {B : Type*} (j i : B) (k : ℕ) :
    (altEndingIn j i k).length = k := by
  induction k generalizing j i with
  | zero => rfl
  | succ k ih => simp [altEndingIn, ih]

private lemma altEndingIn_succ_left {B : Type*} (j i : B) (k : ℕ) :
    altEndingIn j i (k + 1) = (if Even k then j else i) :: altEndingIn j i k := by
  induction k generalizing j i with
  | zero => simp [altEndingIn]
  | succ k ih =>
    have h1 : altEndingIn j i (k + 2) = altEndingIn i j (k + 1) ++ [j] := rfl
    rw [h1, ih i j]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp [hk, hev, altEndingIn]
    · simp [hk, hev, altEndingIn]

private lemma exists_alt_descent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (v : W), cs.length v ≤ n → ∀ (i j : B),
      ¬ cs.IsRightDescent v i → cs.IsRightDescent v j →
      ∃ (u : W) (k : ℕ), 0 < k ∧ ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        cs.length u + k = cs.length v ∧ v = u * cs.wordProd (altEndingIn j i k) := by
  intro n
  induction n with
  | zero =>
    intro v hv i j _ hdj
    have hlen := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    omega
  | succ n ih =>
    intro v hv i j hni hdj
    let v' := v * cs.simple j
    have hlenv' : cs.length v' + 1 = cs.length v := (CoxeterSystem.isRightDescent_iff cs).mp hdj
    have hv'n : cs.length v' ≤ n := by omega
    have hnj' : ¬ cs.IsRightDescent v' j := by
      intro hdj'
      have h1 := (CoxeterSystem.isRightDescent_iff cs).mp hdj'
      have hmul : v' * cs.simple j = v := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hmul] at h1
      omega
    by_cases hdi' : cs.IsRightDescent v' i
    · obtain ⟨u, k', hk', hnj, hni', hlen, hprod⟩ := ih v' hv'n j i hnj' hdi'
      refine ⟨u, k' + 1, Nat.succ_pos k', hni', hnj, by omega, ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq, hprod, altEndingIn, cs.wordProd_append, mul_assoc]
      simp [CoxeterSystem.wordProd]
    · refine ⟨v', 1, Nat.one_pos, hdi', hnj', hlenv', ?_⟩
      have hv_eq : v = v' * cs.simple j := by
        dsimp [v']
        rw [mul_assoc, ← sq, cs.simple_sq j, mul_one]
      rw [hv_eq]
      simp [altEndingIn, CoxeterSystem.wordProd]

private def cheb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * c * cheb c (n + 1) - cheb c n

private lemma cheb_one (n : ℕ) : cheb 1 n = (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      ring

private lemma sin_mul_cheb (θ : ℝ) (n : ℕ) :
    Real.sin θ * cheb (Real.cos θ) n = Real.sin ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 =>
      rw [cheb, mul_sub, ← mul_assoc, mul_comm (Real.sin θ) (2 * Real.cos θ), mul_assoc,
        ih (n + 1) (by omega), ih n (by omega)]
      have hadd : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
        rw [this, Real.sin_add]
      have hsub : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
        have : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
        rw [this, Real.sin_sub]
      linarith

private lemma cheb_nonneg {m n : ℕ} (hm : m = 0 ∨ (2 ≤ m ∧ n ≤ m)) :
    0 ≤ cheb (Real.cos (Real.pi / (m : ℝ))) n := by
  rcases hm with rfl | ⟨hm2, hnm⟩
  · simp [cheb_one]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hθ_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have hθ_lt : Real.pi / (m : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hmul_nonneg : 0 ≤ (n : ℝ) * (Real.pi / (m : ℝ)) := by positivity
    have hmul_le : (n : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
      have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      calc (n : ℝ) * (Real.pi / (m : ℝ))
          ≤ (m : ℝ) * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_right hn_le hθ_pos.le
        _ = Real.pi := mul_div_cancel₀ Real.pi hm_pos.ne'
    have hsin_n : 0 ≤ Real.sin ((n : ℝ) * (Real.pi / (m : ℝ))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hmul_nonneg hmul_le
    rw [← sin_mul_cheb] at hsin_n
    exact nonneg_of_mul_nonneg_right hsin_n hsin_pos

private lemma altEndingIn_add {B : Type*} (a b : B) (d m : ℕ) :
    altEndingIn a b (d + m) =
      (if Even m then altEndingIn a b d else altEndingIn b a d) ++ altEndingIn a b m := by
  induction m generalizing a b with
  | zero => simp [altEndingIn]
  | succ m ih =>
    have h1 : altEndingIn a b (d + (m + 1)) = altEndingIn b a (d + m) ++ [a] := rfl
    rw [h1, ih b a, List.append_assoc]
    have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
    by_cases hm : Even m
    · simp [hm, hev, altEndingIn]
    · simp [hm, hev, altEndingIn]

private lemma wordProd_altEndingIn_even {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t)) = (cs.simple i * cs.simple j) ^ t := by
  induction t with
  | zero => simp [altEndingIn, CoxeterSystem.wordProd]
  | succ t ih =>
    have h1 : altEndingIn j i (2 * (t + 1)) = (altEndingIn j i (2 * t) ++ [i]) ++ [j] := rfl
    rw [h1, cs.wordProd_append, cs.wordProd_append, ih]
    simp only [CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [pow_succ, mul_assoc]

private lemma wordProd_altEndingIn_odd {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (t : ℕ) :
    cs.wordProd (altEndingIn j i (2 * t + 1)) = (cs.simple j * cs.simple i) ^ t * cs.simple j := by
  have h1 : altEndingIn j i (2 * t + 1) = altEndingIn i j (2 * t) ++ [j] := rfl
  rw [h1, cs.wordProd_append, wordProd_altEndingIn_even]
  simp [CoxeterSystem.wordProd]

private lemma inv_simple_mul_simple_pow {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) (t : ℕ) :
    ((cs.simple i * cs.simple j) ^ t)⁻¹ = (cs.simple j * cs.simple i) ^ t := by
  have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  have hinv_j : (cs.simple j)⁻¹ = cs.simple j := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
  rw [← inv_pow, mul_inv_rev, hinv_i, hinv_j]

private lemma wordProd_altEndingIn_swap {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) :
    cs.wordProd (altEndingIn j i (M.M i j)) = cs.wordProd (altEndingIn i j (M.M i j)) := by
  have hpow : (cs.simple i * cs.simple j) ^ M.M i j = 1 := cs.simple_mul_simple_pow i j
  rcases Nat.even_or_odd (M.M i j) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hm : M.M i j = 2 * t := by omega
    rw [hm, wordProd_altEndingIn_even, wordProd_altEndingIn_even]
    rw [hm, two_mul, pow_add] at hpow
    have hinv : (cs.simple i * cs.simple j) ^ t = ((cs.simple i * cs.simple j) ^ t)⁻¹ :=
      eq_inv_of_mul_eq_one_left hpow
    rw [hinv, inv_simple_mul_simple_pow]
  · have hm : M.M i j = 2 * t + 1 := ht
    rw [hm, wordProd_altEndingIn_odd, wordProd_altEndingIn_odd]
    have hinv_ji : ((cs.simple j * cs.simple i) ^ (2 * t + 1)) = 1 := by
      rw [← inv_simple_mul_simple_pow, ← hm, hpow, inv_one]
    have hinv_i : (cs.simple i)⁻¹ = cs.simple i := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, cs.simple_sq])
    have hmul : ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
        ((cs.simple i * cs.simple j) ^ t * cs.simple i)⁻¹ = 1 := by
      rw [mul_inv_rev, hinv_i, inv_simple_mul_simple_pow]
      calc ((cs.simple j * cs.simple i) ^ t * cs.simple j) *
            (cs.simple i * (cs.simple j * cs.simple i) ^ t)
          = (cs.simple j * cs.simple i) ^ t * (cs.simple j * cs.simple i) *
              (cs.simple j * cs.simple i) ^ t := by group
        _ = (cs.simple j * cs.simple i) ^ (2 * t + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
        _ = 1 := hinv_ji
    exact eq_of_mul_inv_eq_one hmul

private lemma isNonneg_single {B : Type*} (i : B) : IsNonneg (simpleRoot i) := by
  classical
  intro j
  simp only [simpleRoot, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma isNonneg_smul {B : Type*} {r : ℝ} {v : B →₀ ℝ} (hr : 0 ≤ r) (hv : IsNonneg v) :
    IsNonneg (r • v) := fun j => by
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hr (hv j)

private lemma isNonneg_add {B : Type*} {u v : B →₀ ℝ} (hu : IsNonneg u) (hv : IsNonneg v) :
    IsNonneg (u + v) := fun j => by
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact add_nonneg (hu j) (hv j)

private lemma geometricForm_simpleRoot_self {B : Type*} (M : CoxeterMatrix B) (i : B) :
    M.geometricForm (simpleRoot i) (simpleRoot i) = 1 := by
  rw [pair_simple, M.diagonal i]
  simp

private lemma altEndingIn_geomRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (j i : B) (k : ℕ) :
    cs.geometricRepresentation (cs.wordProd (altEndingIn j i k)) (simpleRoot i) =
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k) • simpleRoot i +
      (if Even k then cheb (Real.cos (Real.pi / (M.M i j : ℝ))) k
        else cheb (Real.cos (Real.pi / (M.M i j : ℝ))) (k + 1)) • simpleRoot j := by
  let c := Real.cos (Real.pi / (M.M i j : ℝ))
  have hfi : M.geometricForm (simpleRoot i) (simpleRoot i) = 1 :=
    geometricForm_simpleRoot_self M i
  have hfj : M.geometricForm (simpleRoot j) (simpleRoot j) = 1 :=
    geometricForm_simpleRoot_self M j
  have hfij : M.geometricForm (simpleRoot i) (simpleRoot j) = -c := by
    rw [pair_simple]
  have hfji : M.geometricForm (simpleRoot j) (simpleRoot i) = -c := by
    rw [pair_comm, hfij]
  have hsi_i : cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    rw [simple_apply, hfi]
    module
  have hsi_j : cs.geometricRepresentation (cs.simple i) (simpleRoot j) =
      (2 * c) • simpleRoot i + simpleRoot j := by
    rw [simple_apply, hfij]
    module
  have hsj_j : cs.geometricRepresentation (cs.simple j) (simpleRoot j) = -simpleRoot j := by
    rw [simple_apply, hfj]
    module
  have hsj_i : cs.geometricRepresentation (cs.simple j) (simpleRoot i) =
      simpleRoot i + (2 * c) • simpleRoot j := by
    rw [simple_apply, hfji]
    module
  induction k with
  | zero =>
    simp [altEndingIn, CoxeterSystem.wordProd, cheb]
  | succ k ih =>
    rw [altEndingIn_succ_left]
    have hev : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple j * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsj_i, hsj_j]
      simp only [hev, hk, not_true_eq_false, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module
    · simp only [hk, ↓reduceIte, CoxeterSystem.wordProd, List.map_cons, List.prod_cons]
      change cs.geometricRepresentation (cs.simple i * cs.wordProd (altEndingIn j i k))
          (simpleRoot i) = _
      rw [map_mul, Module.End.mul_apply, ih, map_add, map_smul, map_smul, hsi_i, hsi_j]
      simp only [hev, hk, not_false_eq_true, ↓reduceIte]
      have hcheb : cheb c (k + 2) = 2 * c * cheb c (k + 1) - cheb c k := rfl
      rw [hcheb]
      module

private lemma nonneg_of_not_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w ≤ n → ∀ i : B, ¬ cs.IsRightDescent w i →
      IsNonneg (cs.geometricRepresentation w (simpleRoot i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw i hni
    by_cases hw1 : w = 1
    · subst hw1
      simp only [map_one, Module.End.one_apply]
      exact isNonneg_single i
    · obtain ⟨j, hdj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hji : j ≠ i := fun h => hni (h ▸ hdj)
      obtain ⟨u, k, hk_pos, huni, hunj, hlen, hprod⟩ :=
        exists_alt_descent cs (cs.length w) w le_rfl i j hni hdj
      have hk_bound : M.M i j = 0 ∨ (2 ≤ M.M i j ∧ k + 1 ≤ M.M i j) := by
        by_cases hm0 : M.M i j = 0
        · exact Or.inl hm0
        · right
          have hm1 : M.M i j ≠ 1 := M.off_diagonal i j hji.symm
          have hm2 : 2 ≤ M.M i j := by omega
          refine ⟨hm2, ?_⟩
          by_contra hk_gt
          have hmk : M.M i j ≤ k := by omega
          let m := M.M i j
          let d := k + 1 - m
          have hd_pos : 1 ≤ d := by omega
          have hdm : d + m = k + 1 := by omega
          have h_split : altEndingIn i j (k + 1) =
              (if Even m then altEndingIn i j d else altEndingIn j i d) ++ altEndingIn i j m := by
            rw [← hdm, altEndingIn_add]
          let pref := if Even m then altEndingIn i j d else altEndingIn j i d
          have hpref_len : pref.length = d := by
            by_cases hm_ev : Even m <;> simp [pref, hm_ev, altEndingIn_length]
          have hpref_ne : pref ≠ [] := by
            intro h
            rw [h] at hpref_len
            simp at hpref_len
            omega
          let pref' := pref.dropLast
          have hpref'_len : pref'.length + 1 = d := by
            rw [List.length_dropLast, hpref_len]
            omega
          have hlast_eq : pref.getLast hpref_ne = if Even m then i else j := by
            have hd_eq : d = (d - 1) + 1 := by omega
            by_cases hm_ev : Even m
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn i j d = altEndingIn j i (d - 1) ++ [i] := by
                rw [hd_eq]; rfl
              simp [h_alt]
            · simp only [pref, hm_ev, ↓reduceIte]
              have h_alt : altEndingIn j i d = altEndingIn i j (d - 1) ++ [j] := by
                rw [hd_eq]; rfl
              simp [h_alt]
          have hm_eq : m = (m - 1) + 1 := by omega
          have halt_tail : altEndingIn j i m =
              (if Even m then i else j) :: altEndingIn j i (m - 1) := by
            conv_lhs => rw [hm_eq]
            rw [altEndingIn_succ_left]
            have hev : Even (m - 1) ↔ ¬ Even m := by
              have : m = (m - 1) + 1 := hm_eq
              rw [this, Nat.even_add_one]
              simp
            by_cases hm_ev : Even m <;> simp [hm_ev, hev]
          have hprod_si : w * cs.simple i =
              u * cs.wordProd (pref' ++ altEndingIn j i (m - 1)) := by
            have h1 : altEndingIn i j (k + 1) = altEndingIn j i k ++ [i] := rfl
            have h2 : w * cs.simple i = u * cs.wordProd (altEndingIn i j (k + 1)) := by
              rw [hprod, h1, cs.wordProd_append, mul_assoc]
              simp [CoxeterSystem.wordProd]
            rw [h2, h_split]
            change u * cs.wordProd (pref ++ altEndingIn i j m) = _
            rw [cs.wordProd_append, ← wordProd_altEndingIn_swap cs i j]
            have hpref_split : pref = pref' ++ [pref.getLast hpref_ne] :=
              (List.dropLast_append_getLast hpref_ne).symm
            rw [hpref_split, hlast_eq, halt_tail, cs.wordProd_append, cs.wordProd_append]
            have hcons : cs.wordProd ((if Even m then i else j) :: altEndingIn j i (m - 1)) =
                cs.simple (if Even m then i else j) * cs.wordProd (altEndingIn j i (m - 1)) := by
              simp [CoxeterSystem.wordProd]
            rw [hcons]
            have hsingle : cs.wordProd [if Even m then i else j] =
                cs.simple (if Even m then i else j) := by
              simp [CoxeterSystem.wordProd]
            rw [hsingle]
            have hsq : cs.simple (if Even m then i else j) * cs.simple (if Even m then i else j) = 1 := by
              rw [← sq, cs.simple_sq]
            rw [mul_assoc (cs.wordProd pref'), ← mul_assoc (cs.simple _), hsq, one_mul]
          have hlen_si := (CoxeterSystem.not_isRightDescent_iff cs).mp hni
          have hle1 : cs.length (w * cs.simple i) ≤
              cs.length u + cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) := by
            rw [hprod_si]
            exact cs.length_mul_le _ _
          have hle2 : cs.length (cs.wordProd (pref' ++ altEndingIn j i (m - 1))) ≤
              (pref' ++ altEndingIn j i (m - 1)).length := cs.length_wordProd_le _
          have hlen_word : (pref' ++ altEndingIn j i (m - 1)).length = k - 1 := by
            rw [List.length_append, altEndingIn_length]
            omega
          omega
      have hu_len : cs.length u < n := by omega
      have hui : IsNonneg (cs.geometricRepresentation u (simpleRoot i)) :=
        ih (cs.length u) hu_len u le_rfl i huni
      have huj : IsNonneg (cs.geometricRepresentation u (simpleRoot j)) :=
        ih (cs.length u) hu_len u le_rfl j hunj
      rw [hprod, map_mul, Module.End.mul_apply, altEndingIn_geomRep, map_add, map_smul, map_smul]
      refine isNonneg_add (isNonneg_smul ?_ hui) (isNonneg_smul ?_ huj)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
      · by_cases hk_ev : Even k
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg (hk_bound.imp_right fun ⟨h2, hle⟩ => ⟨h2, by omega⟩)
        · simp only [hk_ev, ↓reduceIte]
          exact cheb_nonneg hk_bound

private lemma nonneg_neg_of_isRightDescent {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.IsRightDescent w i) :
    IsNonneg (-cs.geometricRepresentation w (simpleRoot i)) := by
  let w' := w * cs.simple i
  have hlen : cs.length w' + 1 = cs.length w := (CoxeterSystem.isRightDescent_iff cs).mp h
  have hnw' : ¬ cs.IsRightDescent w' i := by
    intro h'
    have h1 := (CoxeterSystem.isRightDescent_iff cs).mp h'
    have hmul : w' * cs.simple i = w := by
      dsimp [w']
      rw [mul_assoc, ← sq, cs.simple_sq i, mul_one]
    rw [hmul] at h1
    omega
  have hnn := nonneg_of_not_isRightDescent cs (cs.length w') w' le_rfl i hnw'
  have heq : cs.geometricRepresentation w' (simpleRoot i) =
      -cs.geometricRepresentation w (simpleRoot i) := by
    dsimp [w']
    rw [map_mul, Module.End.mul_apply, simple_apply,
      geometricForm_simpleRoot_self]
    have h2 : simpleRoot i - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
    rw [h2, map_neg]
  rwa [heq] at hnn

section Chambers

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

omit [Fintype B] [Finite W] in
private theorem inv_apply (w : W) (v : B →₀ ℝ) :
    cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation w v) = v := by
  change (cs.geometricRepresentation w⁻¹ * cs.geometricRepresentation w) v = v
  simp [← map_mul]

omit [Fintype B] [Finite W] in
private theorem pull_pair (w : W) (r x : B →₀ ℝ) :
    M.geometricForm r (cs.geometricRepresentation w x) =
      M.geometricForm (cs.geometricRepresentation w⁻¹ r) x := by
  have h := F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w⁻¹ r
    (cs.geometricRepresentation w x)
  change M.geometricForm (cs.geometricRepresentation w⁻¹ r)
    (cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation w x)) =
      M.geometricForm r (cs.geometricRepresentation w x) at h
  rw [inv_apply] at h
  exact h.symm

private theorem chamber_exists (x : B →₀ ℝ) :
    ∃ w : W, cs.geometricRepresentation w x ∈ P1T23D.chamberD M := by
  classical
  let height (v : B →₀ ℝ) := ∑ i, v i
  obtain ⟨w, hw⟩ := Finite.exists_max (fun w : W => height (cs.geometricRepresentation w x))
  refine ⟨w, fun i => ?_⟩
  have bound := hw (cs.simple i * w)
  simp only [map_mul, Module.End.mul_apply, simple_apply] at bound
  simp [height, simpleRoot, Finset.sum_sub_distrib, Finsupp.single_apply] at bound
  exact bound

/-- A short segment starting at any point has both endpoints in a common closed chamber. -/
theorem chamber_near (x d : B →₀ ℝ) :
    ∃ t > (0 : ℝ), ∃ w : W,
      x ∈ cs.geometricRepresentation w '' P1T23D.chamberD M ∧
      x + t • d ∈ cs.geometricRepresentation w '' P1T23D.chamberD M := by
  classical
  let l (w : W) (i : B) (v : B →₀ ℝ) :=
    M.geometricForm (simpleRoot i) (cs.geometricRepresentation w v)
  have stable : ∀ᶠ t : ℝ in nhds 0, ∀ w i, l w i x < 0 → l w i x + t * l w i d < 0 := by
    apply Filter.eventually_all.mpr
    intro w
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : l w i x < 0
    · have hc : Continuous (fun t : ℝ => l w i x + t * l w i d) := by fun_prop
      have he := (isOpen_lt hc continuous_const).mem_nhds (x := (0 : ℝ))
        (show l w i x + 0 * l w i d < 0 by simpa using h)
      filter_upwards [he] with t ht
      exact fun _ => ht
    · exact Filter.Eventually.of_forall (fun _ hn => (h hn).elim)
  obtain ⟨e, he, hv⟩ := Metric.eventually_nhds_iff.mp stable
  obtain ⟨w, hw⟩ := chamber_exists cs (x + (e / 2) • d)
  have ht : dist (e / 2) 0 < e := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos he)]
    exact half_lt_self he
  refine ⟨e / 2, half_pos he, w⁻¹, ⟨_, ?_, inv_apply cs w x⟩,
    ⟨_, hw, inv_apply cs w _⟩⟩
  intro i
  apply le_of_not_gt
  intro hn
  have hp := hw i
  simp only [map_add, map_smul, smul_eq_mul] at hp
  exact hp.not_gt (hv ht w i hn)

private theorem nonneg_pair {v r : B →₀ ℝ} (hv : v ∈ P1T23D.chamberD M)
    (hr : IsNonneg r) : 0 ≤ M.geometricForm r v := by
  classical
  have ex : r = ∑ i, r i • simpleRoot i := by ext i; simp [simpleRoot]
  conv_rhs => rw [ex]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr i) (hv i))

/-- A root which is strictly positive somewhere on a closed chamber is nonnegative throughout it. -/
theorem root_nonneg_on_chamber {r : B →₀ ℝ} (hr : r ∈ roots cs) (w : W)
    {z : B →₀ ℝ} (hz : z ∈ cs.geometricRepresentation w '' P1T23D.chamberD M)
    (hpos : 0 < M.geometricForm r z) :
    ∀ y ∈ cs.geometricRepresentation w '' P1T23D.chamberD M, 0 ≤ M.geometricForm r y := by
  obtain ⟨u, i, rfl⟩ := hr
  obtain ⟨v, hv, rfl⟩ := hz
  rintro _ ⟨y, hy, rfl⟩
  rw [pull_pair] at hpos ⊢
  have eq : cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation u (simpleRoot i)) =
      cs.geometricRepresentation (w⁻¹ * u) (simpleRoot i) := by rw [map_mul, Module.End.mul_apply]
  rw [eq] at hpos ⊢
  by_cases hd : cs.IsRightDescent (w⁻¹ * u) i
  · have hn := nonneg_pair hv (nonneg_neg_of_isRightDescent cs _ _ hd)
    simp only [map_neg, LinearMap.neg_apply, neg_nonneg] at hn
    exact (hn.not_gt hpos).elim
  · exact nonneg_pair hy (nonneg_of_not_isRightDescent cs _ _ le_rfl _ hd)

end Chambers

section Weights

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

private theorem root_expansion (x : B →₀ ℝ) : x = ∑ i, x i • simpleRoot i := by
  classical
  ext i
  simp [simpleRoot]

omit [Finite W] in
private theorem average_zero (x : B →₀ ℝ) [Fintype W] :
    ∑ w : W, cs.geometricRepresentation w x = 0 := by
  classical
  let A : Module.End ℝ (B →₀ ℝ) := ∑ w : W, cs.geometricRepresentation w
  have invariant (g : W) (v : B →₀ ℝ) : A (cs.geometricRepresentation g v) = A v := by
    simp only [A, LinearMap.sum_apply]
    have h := Equiv.sum_comp (Equiv.mulRight g) (fun w => cs.geometricRepresentation w v)
    change (∑ w, cs.geometricRepresentation (w * g) v) = _ at h
    simpa only [map_mul, Module.End.mul_apply] using h
  have vanish (i : B) : A (simpleRoot i) = 0 := by
    have hs := invariant (cs.simple i) (simpleRoot i)
    have neg : cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i := by
      rw [simple_apply, geometricForm_simpleRoot_self]
      module
    rw [neg, map_neg] at hs
    ext j
    have he := DFunLike.congr_fun hs j
    simp only [Finsupp.neg_apply, Finsupp.zero_apply] at he ⊢
    linarith
  change (∑ w : W, cs.geometricRepresentation w x) = 0
  rw [← LinearMap.sum_apply]
  change A x = 0
  rw [root_expansion x, map_sum]
  simp only [map_smul, vanish, smul_zero, Finset.sum_const_zero]

include cs in
private theorem radical_zero {x : B →₀ ℝ}
    (hx : ∀ i, M.geometricForm (simpleRoot i) x = 0) : x = 0 := by
  classical
  let := Fintype.ofFinite W
  have fixed (w : W) : cs.geometricRepresentation w x = x := by
    induction w using cs.simple_induction with
    | one => simp
    | simple i => simp [simple_apply, hx i]
    | mul _ _ hu hv => rw [map_mul, Module.End.mul_apply, hv, hu]
  have he := average_zero cs x
  simp only [fixed, Finset.sum_const, Finset.card_univ] at he
  exact (smul_eq_zero.mp he).resolve_left Fintype.card_ne_zero

open Classical in
include cs in
private theorem fund_spec (i j : B) :
    2 * M.geometricForm (simpleRoot j) (TWM.fundW M i) = if j = i then 1 else 0 := by
  classical
  let coord : Module.End ℝ (B →₀ ℝ) := (Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm.toLinearMap.comp
    (LinearMap.pi fun k => M.geometricForm (simpleRoot k))
  have inj : Function.Injective coord := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    exact radical_zero cs (fun k => by simpa [coord] using DFunLike.congr_fun hx k)
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (f := coord) inj ((2 : ℝ)⁻¹ • simpleRoot i)
  have spec : ∃ z : B →₀ ℝ, ∀ k, TWM.corootPair M z k = if k = i then 1 else 0 := by
    refine ⟨y, fun k => ?_⟩
    rw [TWM.corootPair, geometricForm_simpleRoot_self, div_one, pair_comm]
    have h := DFunLike.congr_fun hy k
    by_cases he : k = i <;> simp [coord, simpleRoot, he, Ne.symm] at h ⊢ <;> linarith
  have h := Classical.epsilon_spec spec j
  change TWM.corootPair M (TWM.fundW M i) j = _ at h
  rwa [TWM.corootPair, geometricForm_simpleRoot_self, div_one, pair_comm] at h

private theorem lam_pair (χ : Bicolouring cs) (x : B →₀ ℝ) (j : B) :
    2 * M.geometricForm (simpleRoot j) (TWU.lamV χ x) = x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * M.geometricForm (simpleRoot j) (TWM.fundW M i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [fund_spec cs]

private def signedPair (χ : Bicolouring cs) (r x : B →₀ ℝ) : ℝ :=
  ∑ i, (if χ.colour i then (1 : ℝ) else -1) * r i * x i

theorem signedPair_lam (χ : Bicolouring cs) (r x : B →₀ ℝ) :
    signedPair cs χ r x = 2 * M.geometricForm r (TWU.lamV χ x) := by
  conv_rhs => rw [root_expansion r]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := lam_pair cs χ x i
  rw [TWU.epsCol] at h
  linear_combination -(r i) * h

end Weights

section Blocks

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private noncomputable abbrev actV := F16.CoxeterSystem.geometricRepresentation cs
private noncomputable abbrev gram := F16.CoxeterMatrix.geometricForm M

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem same_colour_orth {i j : B} (hne : i ≠ j) (hcol : χ.colour i = χ.colour j) :
    gram (M := M) (simpleRoot i) (simpleRoot j) = 0 := by
  have hcomm := (χ.comm i j hcol).eq
  have e := DFunLike.congr_fun (congrArg (F16.CoxeterSystem.geometricRepresentation cs) hcomm)
    (simpleRoot i)
  have hs : actV (cs := cs) (cs.simple i) (simpleRoot i) = -simpleRoot i := by
    rw [actV, simple_apply, geometricForm_simpleRoot_self]
    module
  simp only [map_mul, Module.End.mul_apply] at e
  rw [show cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i from hs, map_neg,
    simple_apply, simple_apply] at e
  have hj := DFunLike.congr_fun e j
  simp [simpleRoot, hne] at hj
  rw [pair_comm]
  unfold simpleRoot
  linarith

omit [Fintype B] [DecidableEq B] in
private theorem off_diagonal_nonpos {i j : B} (hn : i ≠ j) :
    gram (M := M) (simpleRoot i) (simpleRoot j) ≤ 0 := by
  rw [gram, pair_simple, neg_nonpos]
  by_cases hz : M i j = 0
  · simp [hz]
  have h := M.off_diagonal i j hn
  have ht : (2 : ℝ) ≤ M i j := by exact_mod_cast (show 2 ≤ M i j by omega)
  apply Real.cos_nonneg_of_mem_Icc
  exact ⟨le_trans (show -(Real.pi / 2) ≤ 0 by linarith [Real.pi_pos]) (by positivity),
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) ht⟩

private noncomputable def block (D : Finset B) (c : Bool) : W :=
  (D.filter (fun i => χ.colour i = c)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

omit [Fintype B] [Finite W] in
private theorem prod_apply_aux (c : Bool) (x : B →₀ ℝ) (S : Finset B)
    (hc : ∀ i ∈ S, χ.colour i = c) (comm) :
    cs.geometricRepresentation (S.noncommProd cs.simple comm) x =
      x - ∑ j ∈ S, (2 * M.geometricForm (simpleRoot j) x) • simpleRoot j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, map_mul, Module.End.mul_apply, simple_apply]
    have hS (j) (hj : j ∈ S) : χ.colour j = c := hc j (Finset.mem_insert_of_mem hj)
    rw [ih hS, map_sub, map_sum]
    have hpair : ∑ j ∈ S, M.geometricForm (simpleRoot i) ((2 * M.geometricForm (simpleRoot j) x) • simpleRoot j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [map_smul, show M.geometricForm (simpleRoot i) (simpleRoot j) = 0 from
        same_colour_orth χ (fun h => hi (h.symm ▸ hj)) ((hc i (Finset.mem_insert_self ..)).trans (hS j hj).symm)]
      simp
    rw [hpair, sub_zero, Finset.sum_insert hi]
    abel

private theorem block_apply (D : Finset B) (c : Bool) (x : B →₀ ℝ) :
    cs.geometricRepresentation (block χ D c) x =
      x - ∑ j ∈ D.filter (χ.colour · = c), (2 * M.geometricForm (simpleRoot j) x) • simpleRoot j :=
  prod_apply_aux χ c x _ (fun _ hi => (Finset.mem_filter.mp hi).2) _

private theorem block_coord (D : Finset B) (c : Bool) (x : B →₀ ℝ) (i : B) :
    cs.geometricRepresentation (block χ D c) x i =
      if i ∈ D ∧ χ.colour i = c then x i - 2 * M.geometricForm (simpleRoot i) x else x i := by
  rw [block_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter]
  split_ifs <;> simp

omit [Fintype B] [Finite W] in
private theorem block_sq (D : Finset B) (c : Bool) (x : B →₀ ℝ) :
    cs.geometricRepresentation (block χ D c) (cs.geometricRepresentation (block χ D c) x) = x := by
  have sqprod (S : Finset B) (comm) :
      S.noncommProd cs.simple comm * S.noncommProd cs.simple comm = 1 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      conv_lhs => lhs; rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      conv_lhs => rhs; rw [Finset.noncommProd_insert_of_notMem' _ _ _ _ hi]
      rw [mul_assoc, ← mul_assoc (S.noncommProd cs.simple _), ih, one_mul, ← sq, cs.simple_sq]
  have hi : (block χ D c) * (block χ D c) = 1 := sqprod _ _
  change (cs.geometricRepresentation (block χ D c) * cs.geometricRepresentation (block χ D c)) x = x
  simp [← map_mul, hi]

private def Supported (D : Finset B) (x : B →₀ ℝ) := ∀ i ∉ D, x i = 0

private theorem block_supported {D : Finset B} (c : Bool) {x : B →₀ ℝ} (hx : Supported D x) :
    Supported D (cs.geometricRepresentation (block χ D c) x) := by
  intro i hi
  simp [block_coord, hi, hx i hi]

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem root_image (w : W) {x : B →₀ ℝ} (hx : x ∈ roots cs) :
    cs.geometricRepresentation w x ∈ roots cs := by
  obtain ⟨g, i, rfl⟩ := hx
  exact ⟨w * g, i, by rw [map_mul, Module.End.mul_apply]⟩

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem root_sign {x : B →₀ ℝ} (hx : x ∈ roots cs) : IsNonneg x ∨ IsNonneg (-x) := by
  obtain ⟨w, i, rfl⟩ := hx
  by_cases h : cs.IsRightDescent w i
  · exact Or.inr (nonneg_neg_of_isRightDescent cs _ _ h)
  · exact Or.inl (nonneg_of_not_isRightDescent cs _ _ le_rfl _ h)

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem norm_root {x : B →₀ ℝ} (hx : x ∈ roots cs) : M.geometricForm x x = 1 := by
  obtain ⟨w, i, rfl⟩ := hx
  exact (F2.CoxGeom.CoxeterSystem.geometricForm_geometricRepresentation cs w _ _).trans
    (geometricForm_simpleRoot_self M i)

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem root_neg {x : B →₀ ℝ} (hx : x ∈ roots cs) : -x ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := hx
  refine ⟨w * cs.simple i, i, ?_⟩
  rw [map_mul, Module.End.mul_apply, simple_apply, geometricForm_simpleRoot_self]
  have e : simpleRoot i - (2 * 1 : ℝ) • simpleRoot i = -simpleRoot i := by module
  rw [e, map_neg]

end Blocks

section Pairing

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private noncomputable def form (c : Bool) : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i =>
    (if χ.colour i = c then (1 : ℝ) else -1) • Finsupp.lapply (R := ℝ) (M := ℝ) i

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem form_simple (c : Bool) (i : B) (x : B →₀ ℝ) :
    form χ c (simpleRoot i) x = (if χ.colour i = c then 1 else -1) * x i := by
  by_cases h : χ.colour i = c <;> simp [form, simpleRoot, Finsupp.linearCombination_single, h]

omit [DecidableEq B] [Finite W] in
private theorem form_sum (c : Bool) (x y : B →₀ ℝ) :
    form χ c x y = ∑ i, (if χ.colour i = c then 1 else -1) * x i * y i := by
  conv_lhs => rw [root_expansion x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, form_simple]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem form_symm (c : Bool) (x y : B →₀ ℝ) : form χ c x y = form χ c y x := by
  rw [form_sum, form_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem form_negColour (c : Bool) (x y : B →₀ ℝ) :
    form χ (!c) x y = -form χ c x y := by
  rw [form_sum, form_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases c <;> cases h : χ.colour i <;> simp

private theorem form_lam (x r : B →₀ ℝ) :
    form χ true r x = 2 * M.geometricForm r (TWU.lamV χ x) := by
  rw [← signedPair_lam cs χ, form_sum]
  rfl

omit [DecidableEq B] in
private theorem supported_expansion {D : Finset B} {x : B →₀ ℝ} (hx : Supported D x) :
    x = ∑ i ∈ D, x i • simpleRoot i := by
  calc
    x = ∑ i, x i • simpleRoot i := root_expansion x
    _ = _ := Finset.sum_subset (Finset.subset_univ D) (by intro i _ hi; simp [hx i hi]) |>.symm

-- On the supported subspace the two colour blocks are adjoints for the
-- signed coordinate form when the sign convention is reversed.
private theorem block_adjoint {D : Finset B} {x y : B →₀ ℝ} (c : Bool)
    (hx : Supported D x) (hy : Supported D y) :
    form χ c (cs.geometricRepresentation (block χ D c) x) y =
      form χ (!c) x (cs.geometricRepresentation (block χ D (!c)) y) := by
  have basis (i j : B) (hi : i ∈ D) (hj : j ∈ D) :
      form χ c (cs.geometricRepresentation (block χ D c) (simpleRoot i)) (simpleRoot j) =
        form χ (!c) (simpleRoot i) (cs.geometricRepresentation (block χ D (!c)) (simpleRoot j)) := by
    rw [form_symm, form_simple, form_simple, block_coord, block_coord, pair_comm (simpleRoot j)]
    by_cases e : i = j
    · subst j
      rw [geometricForm_simpleRoot_self]
      cases c <;> cases he : χ.colour i <;> simp [hi, simpleRoot] <;> norm_num
    · by_cases hc : χ.colour i = χ.colour j
      · rw [show M.geometricForm (simpleRoot i) (simpleRoot j) = 0 from same_colour_orth χ e hc]
        cases c <;> cases he : χ.colour j <;> simp [hi, hj, hc, he, e, Ne.symm e, simpleRoot]
      · cases c <;> cases he : χ.colour i <;> cases he' : χ.colour j <;>
          simp_all [simpleRoot, Ne.symm]
  conv => lhs; rw [supported_expansion hx, supported_expansion hy]
  conv => rhs; rw [supported_expansion hx, supported_expansion hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [basis j i hj hi]

private theorem block_simple {D : Finset B} {i : B} (hi : i ∈ D) :
    cs.geometricRepresentation (block χ D (χ.colour i)) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [block_coord]
  by_cases e : i = j
  · subst j
    rw [geometricForm_simpleRoot_self]
    simp [hi, simpleRoot]
    norm_num
  · by_cases hc : χ.colour j = χ.colour i
    · rw [show M.geometricForm (simpleRoot j) (simpleRoot i) = 0 from same_colour_orth χ (Ne.symm e) hc]
      simp [simpleRoot, e]
    · simp [simpleRoot, e, hc]

private theorem form_restrict {D J : Finset B} (h : J ⊆ D) (c : Bool)
    {x : B →₀ ℝ} (hx : Supported J x) (y : B →₀ ℝ) :
    form χ c x (cs.geometricRepresentation (block χ D c) y) =
      form χ c x (cs.geometricRepresentation (block χ J c) y) := by
  rw [form_sum, form_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ J
  · simp [block_coord, hj, h hj]
  · simp [hx j hj]

end Pairing

section Labels

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private abbrev negSimple (x : B →₀ ℝ) := ∃ i, x = -simpleRoot i
private abbrev label (cs : CoxeterSystem M W) (x : B →₀ ℝ) :=
  (x ∈ roots cs ∧ IsNonneg x) ∨ negSimple x
private abbrev fixedNeg (c : Bool) (x : B →₀ ℝ) := ∃ i, χ.colour i ≠ c ∧ x = -simpleRoot i
open Classical in
private noncomputable def tau (D : Finset B) (c : Bool) (x : B →₀ ℝ) :=
  if fixedNeg χ c x then x else cs.geometricRepresentation (block χ D c) x

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem alpha_root (i : B) : simpleRoot i ∈ roots cs :=
  ⟨1, i, by simp⟩

omit [Fintype B] in
private theorem neg_node_inj {i j : B} (he : (-simpleRoot i : B →₀ ℝ) = -simpleRoot j) : i = j := by
  by_contra h
  have e := DFunLike.congr_fun he i
  simp [simpleRoot, h] at e

omit [Fintype B] [DecidableEq B] in
private theorem nonneg_not_neg {x : B →₀ ℝ} (hp : IsNonneg x) : ¬ negSimple x := by
  rintro ⟨i, rfl⟩
  have h := hp i
  norm_num [simpleRoot] at h

omit [Fintype B] in
private theorem node_supported {D : Finset B} {i : B} (h : Supported D (-simpleRoot i)) : i ∈ D := by
  by_contra hn
  have hz := h i hn
  norm_num [simpleRoot] at hz

omit [DecidableEq B] [Finite W] in
private theorem mono_pair {x : B →₀ ℝ} {c : Bool}
    (hx : ∀ j, χ.colour j ≠ c → x j = 0) {i : B} (hi : χ.colour i = c) :
    M.geometricForm (simpleRoot i) x = x i := by
  conv_lhs => rw [root_expansion x]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i, geometricForm_simpleRoot_self, mul_one]
  · intro j _ hji
    by_cases hj : χ.colour j = c
    · rw [show M.geometricForm (simpleRoot i) (simpleRoot j) = 0 from
        same_colour_orth χ (Ne.symm hji) (hi.trans hj.symm), mul_zero]
    · rw [hx j hj, zero_mul]
  · simp

private theorem block_crossing {D : Finset B} {c : Bool} {x : B →₀ ℝ}
    (hr : x ∈ roots cs) (hp : IsNonneg x) (hD : Supported D x)
    (hn : IsNonneg (-cs.geometricRepresentation (block χ D c) x)) :
    ∃ i ∈ D, χ.colour i = c ∧ x = simpleRoot i := by
  classical
  have outside (j) (hj : χ.colour j ≠ c) : x j = 0 := by
    have h := hn j
    simp [block_coord, hj] at h
    exact le_antisymm h (hp j)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    have he : x = 0 := by ext j; exact hz j
    have := norm_root hr
    simp [he] at this
  have hc : χ.colour i = c := by by_contra h; exact hi (outside i h)
  have hpair := mono_pair χ outside hc
  have hsi := root_sign (root_image (cs.simple i) hr)
  rw [simple_apply, hpair] at hsi
  have only_i (j : B) (hij : i ≠ j) : x j = 0 := by
    rcases hsi with p | n
    · have h := p i
      simp [simpleRoot] at h
      linarith [lt_of_le_of_ne (hp i) hi.symm]
    · have h := n j
      simp [simpleRoot, hij] at h
      exact le_antisymm h (hp j)
  have single : x = x i • simpleRoot i := by
    ext j
    by_cases he : i = j <;> simp [simpleRoot, he, only_i j]
  have hnrm := norm_root hr
  conv_lhs at hnrm => arg 1; rw [single]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair] at hnrm
  have hone : x i = 1 := by nlinarith [hp i]
  exact ⟨i, by by_contra h; exact hi (hD i h), hc, by simpa [hone] using single⟩

private theorem tau_label {D : Finset B} {x : B →₀ ℝ} (c : Bool)
    (hl : label cs x) (hD : Supported D x) : label cs (tau χ D c x) := by
  classical
  unfold tau
  split
  · exact hl
  next nf =>
    rcases hl with ⟨hr, hp⟩ | ⟨i, rfl⟩
    · have hroot := root_image (block χ D c) hr
      rcases root_sign hroot with hpos | hn
      · exact Or.inl ⟨hroot, hpos⟩
      · obtain ⟨i, hi, rfl, rfl⟩ := block_crossing χ hr hp hD hn
        exact Or.inr ⟨i, block_simple χ hi⟩
    · have hc : χ.colour i = c := by by_contra h; exact nf ⟨i,h,rfl⟩
      rw [← hc, map_neg, block_simple χ (node_supported hD), neg_neg]
      exact Or.inl ⟨alpha_root i, isNonneg_single i⟩

private theorem tau_supported {D : Finset B} {x : B →₀ ℝ} (c : Bool) (hD : Supported D x) :
    Supported D (tau χ D c x) := by
  unfold tau
  split
  · exact hD
  · exact block_supported χ c hD

private theorem tau_other {D : Finset B} {c : Bool} (x : B →₀ ℝ) {i : B} (hi : χ.colour i ≠ c) :
    tau χ D c x i = x i := by
  unfold tau
  split <;> simp [block_coord, hi]

private theorem tau_invol {D : Finset B} {c : Bool} {x : B →₀ ℝ}
    (hl : label cs x) (hD : Supported D x) : tau χ D c (tau χ D c x) = x := by
  classical
  by_cases f : fixedNeg χ c x
  · simp [tau, f]
  have other (i) (hi : χ.colour i ≠ c) : 0 ≤ x i := by
    rcases hl with ⟨_, h⟩ | ⟨k,rfl⟩
    · exact h i
    · have ne : k ≠ i := by rintro rfl; exact f ⟨k,hi,rfl⟩
      simp [simpleRoot, ne]
  have f' : ¬fixedNeg χ c (tau χ D c x) := by
    rintro ⟨i, hi, eq⟩
    have e := DFunLike.congr_fun eq i
    rw [tau_other χ x hi] at e
    simp [simpleRoot] at e
    linarith [other i hi]
  have eo : tau χ D c (tau χ D c x) =
      cs.geometricRepresentation (block χ D c) (tau χ D c x) := ite_eq_right f'
  rw [eo, show tau χ D c x = _ from ite_eq_right f, block_sq]

end Labels

section Compatibility

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private abbrev Test (D : Finset B) (c : Bool) (x y : B →₀ ℝ) :=
  form χ c x (cs.geometricRepresentation (block χ D c) y) ≤ 0 ∧
  form χ c y (cs.geometricRepresentation (block χ D c) x) ≤ 0

-- For positive labels the two signed pairings give the compatibility test.
-- Two distinct negative simple roots are always compatible.
private def Related (D : Finset B) (x y : B →₀ ℝ) :=
  x ≠ y ∧ ((negSimple x ∧ negSimple y) ∨ Test χ D true x y)

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem related_symm {D : Finset B} {x y : B →₀ ℝ} (h : Related χ D x y) :
    Related χ D y x := ⟨Ne.symm h.1, h.2.imp And.symm And.symm⟩

private theorem test_swap {D : Finset B} {x y : B →₀ ℝ} (c : Bool) (hx : Supported D x)
    (hy : Supported D y) : Test χ D c x y ↔ Test χ D (!c) x y := by
  have e (a b : B →₀ ℝ) (ha : Supported D a) (hb : Supported D b) :
      form χ c a (cs.geometricRepresentation (block χ D c) b) =
        form χ (!c) b (cs.geometricRepresentation (block χ D (!c)) a) := by
    rw [form_symm, block_adjoint χ c hb ha]
  unfold Test
  rw [e x y hx hy, e y x hy hx, and_comm]

private theorem test_colour {D : Finset B} (c : Bool) {x y : B →₀ ℝ}
    (hx : Supported D x) (hy : Supported D y) : Test χ D true x y ↔ Test χ D c x y := by
  cases c
  · exact test_swap χ true hx hy
  · rfl

private theorem pair_le_coord {i : B} {y : B →₀ ℝ} (hy : IsNonneg y) :
    M.geometricForm (simpleRoot i) y ≤ y i := by
  conv_lhs => rw [root_expansion y]
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ j : B, (if j = i then y i else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j; simp [geometricForm_simpleRoot_self]
      · rw [ite_eq_right h]
        exact mul_nonpos_of_nonneg_of_nonpos (hy j) (off_diagonal_nonpos (M := M) (Ne.symm h))
    _ = _ := by simp

private theorem test_neg_pos {D : Finset B} {i : B} (hi : i ∈ D) {y : B →₀ ℝ} (hy : IsNonneg y) :
    Test χ D (χ.colour i) (-simpleRoot i) y ↔ y i = 0 := by
  unfold Test
  rw [map_neg, LinearMap.neg_apply, form_simple, map_neg, block_simple χ hi, neg_neg, form_symm χ _ y,
    form_simple, block_coord]
  simp only [hi, and_self, ite_true, one_mul]
  constructor
  · intro h; exact le_antisymm h.2 (hy i)
  · intro h; have hle := pair_le_coord (M := M) (i := i) hy
    constructor <;> linarith

private theorem related_neg {D : Finset B} {i : B} (hi : i ∈ D) {y : B →₀ ℝ}
    (hy : label cs y) (hs : Supported D y) : Related χ D (-simpleRoot i) y ↔ y i = 0 := by
  classical
  rcases hy with ⟨_, hp⟩ | ⟨j,rfl⟩
  · have hn := nonneg_not_neg hp
    have hne : -simpleRoot i ≠ y := fun h => hn ⟨i,h.symm⟩
    have sd : Supported D (-simpleRoot i) := by
      intro k hk; have ne : i ≠ k := fun e => hk (e ▸ hi)
      simp [simpleRoot, ne]
    simp only [Related, hn, and_false, false_or]
    exact (and_iff_right hne).trans ((test_colour χ (χ.colour i) sd hs).trans (test_neg_pos χ hi hp))
  · by_cases e : i = j
    · subst j; simp [Related, simpleRoot]
    · have ne : (-simpleRoot i : B →₀ ℝ) ≠ -simpleRoot j := fun h => e (neg_node_inj h)
      have h : Related χ D (-simpleRoot i) (-simpleRoot j) :=
        ⟨ne, Or.inl ⟨⟨_,rfl⟩, ⟨_,rfl⟩⟩⟩
      exact iff_of_true h (by simp [simpleRoot, Ne.symm e])

private theorem active_related {D : Finset B} {c : Bool} {x y : B →₀ ℝ}
    (sx : Supported D x) (sy : Supported D y) (fx : ¬fixedNeg χ c x) (fy : ¬fixedNeg χ c y) :
    Related χ D x y ↔ x ≠ y ∧ Test χ D c x y := by
  refine and_congr_right fun ne => ?_
  rw [test_colour χ c sx sy]
  refine or_iff_right_of_imp ?_
  rintro ⟨⟨i,rfl⟩, ⟨j,rfl⟩⟩
  have hi : χ.colour i = c := by by_contra h; exact fx ⟨i,h,rfl⟩
  have hj : χ.colour j = c := by by_contra h; exact fy ⟨j,h,rfl⟩
  have nij : i ≠ j := by rintro rfl; exact ne rfl
  have eqi : cs.geometricRepresentation (block χ D c) (simpleRoot i) = -simpleRoot i :=
    hi ▸ block_simple χ (node_supported sx)
  have eqj : cs.geometricRepresentation (block χ D c) (simpleRoot j) = -simpleRoot j :=
    hj ▸ block_simple χ (node_supported sy)
  simp only [Test, map_neg, eqi, eqj, neg_neg, LinearMap.neg_apply, form_simple]
  simp [simpleRoot, nij, Ne.symm nij]

private theorem tau_keeps {D : Finset B} {x y : B →₀ ℝ} (c : Bool)
    (lx : label cs x) (ly : label cs y) (sx : Supported D x) (sy : Supported D y)
    (h : Related χ D x y) : Related χ D (tau χ D c x) (tau χ D c y) := by
  classical
  have frozen {a b : B →₀ ℝ} (f : fixedNeg χ c a) (lb : label cs b)
      (sa : Supported D a) (sb : Supported D b) (rel : Related χ D a b) :
      Related χ D (tau χ D c a) (tau χ D c b) := by
    have e : tau χ D c a = a := ite_eq_left f
    rw [e]
    obtain ⟨i, hi, rfl⟩ := f
    exact (related_neg χ (node_supported sa) (tau_label χ c lb sb) (tau_supported χ c sb)).2
      ((tau_other χ b hi).trans ((related_neg χ (node_supported sa) lb sb).1 rel))
  by_cases fx : fixedNeg χ c x
  · exact frozen fx ly sx sy h
  by_cases fy : fixedNeg χ c y
  · exact related_symm χ (frozen fy lx sy sx (related_symm χ h))
  have nf {a : B →₀ ℝ} (la : label cs a) (sa : Supported D a) (f : ¬fixedNeg χ c a) :
      ¬fixedNeg χ c (tau χ D c a) := by
    intro f'
    have eq : tau χ D c (tau χ D c a) = tau χ D c a := ite_eq_left f'
    rw [tau_invol χ la sa] at eq
    exact f (eq.symm ▸ f')
  obtain ⟨ne, ht⟩ := (active_related χ sx sy fx fy).1 h
  apply (active_related χ (tau_supported χ c sx) (tau_supported χ c sy) (nf lx sx fx) (nf ly sy fy)).2
  refine ⟨fun e => ne (by simpa only [tau_invol χ lx sx, tau_invol χ ly sy] using congrArg (tau χ D c) e), ?_⟩
  simp only [Test, tau, ite_eq_right fx, ite_eq_right fy, block_sq]
  exact ⟨by rw [form_symm]; exact ht.2, by rw [form_symm]; exact ht.1⟩

private theorem related_restrict {D J : Finset B} (h : J ⊆ D) {x y : B →₀ ℝ}
    (sx : Supported J x) (sy : Supported J y) (hr : Related χ D x y) : Related χ J x y := by
  refine ⟨hr.1, hr.2.imp_right (fun ht => ?_)⟩
  simpa only [Test, form_restrict χ h true sx, form_restrict χ h true sy] using ht

end Compatibility

section Rotation

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

private theorem tau_pos_node {D : Finset B} {i : B} (hi : i ∈ D) :
    tau χ D (χ.colour i) (simpleRoot i) = -simpleRoot i := by
  classical
  have h : ¬fixedNeg χ (χ.colour i) (simpleRoot i) :=
    fun ⟨j, _, eq⟩ => nonneg_not_neg (isNonneg_single i) ⟨j,eq⟩
  exact (ite_eq_right h).trans (block_simple χ hi)

private theorem tau_neg_node {D : Finset B} {i : B} (hi : i ∈ D) :
    tau χ D (χ.colour i) (-simpleRoot i) = simpleRoot i := by
  classical
  have h : ¬fixedNeg χ (χ.colour i) (-simpleRoot i) := by
    rintro ⟨j,hj,eq⟩
    exact hj (congrArg χ.colour (neg_node_inj eq).symm)
  rw [show tau χ D (χ.colour i) (-simpleRoot i) = _ from ite_eq_right h, map_neg, block_simple χ hi, neg_neg]

private theorem rotation_eq (x : B →₀ ℝ) : Rphi χ x = tau χ Finset.univ true (tau χ Finset.univ false x) := by
  classical
  unfold Rphi
  split
  next h =>
    obtain ⟨i, hi, rfl⟩ := h
    have e := tau_pos_node χ (Finset.mem_univ i)
    rw [hi] at e
    rw [e]
    exact (ite_eq_left (show fixedNeg χ true (-simpleRoot i) from ⟨i, by simp [hi],rfl⟩)).symm
  next hp =>
    split
    next h =>
      obtain ⟨i, hi, rfl⟩ := h
      have f : tau χ Finset.univ false (-simpleRoot i) = -simpleRoot i :=
        ite_eq_left (show fixedNeg χ false (-simpleRoot i) from ⟨i,by simp [hi],rfl⟩)
      rw [f, ← hi, tau_neg_node χ (Finset.mem_univ i), neg_neg]
    next hn =>
      have nf : ¬fixedNeg χ false x := by
        rintro ⟨i, hi, eq⟩
        exact hn ⟨i, by simpa using hi, eq⟩
      let w := block χ Finset.univ false
      have ex : tau χ Finset.univ false x = cs.geometricRepresentation w x := ite_eq_right nf
      have nb : ¬fixedNeg χ true (cs.geometricRepresentation w x) := by
        rintro ⟨i, hi, he⟩
        have hw : χ.colour i = false := by simpa using hi
        have eq := congrArg (cs.geometricRepresentation w) he
        rw [show cs.geometricRepresentation w (cs.geometricRepresentation w x) = x from block_sq χ _ _ _,
          map_neg, show cs.geometricRepresentation w (simpleRoot i) = -simpleRoot i from
            by simpa only [w, hw] using block_simple χ (Finset.mem_univ i), neg_neg] at eq
        exact hp ⟨i,hw,eq⟩
      rw [ex, show tau χ Finset.univ true (cs.geometricRepresentation w x) = _ from ite_eq_right nb,
        map_mul, Module.End.mul_apply]
      rfl

omit [DecidableEq B] in
private theorem label_of_mem {x : B →₀ ℝ} (h : x ∈ aPos cs) : label cs x := by
  classical
  unfold aPos at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨hi,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨w,i⟩,_,eq⟩ := Finset.mem_image.mp hi
    exact Or.inl ⟨⟨w,i,eq⟩,hp⟩
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨i,eq.symm⟩

private theorem related_of_compat {x y : B →₀ ℝ} (lx : label cs x) (ly : label cs y)
    (h : Compat χ x y) : Related χ Finset.univ x y := by
  classical
  have sup (z : B →₀ ℝ) : Supported Finset.univ z := fun i hi => (hi (Finset.mem_univ i)).elim
  have rot {a : B →₀ ℝ} (ha : label cs a) : label cs (Rphi χ a) :=
    rotation_eq χ a ▸ tau_label χ true (tau_label χ false ha (sup a)) (sup _)
  have back {a b : B →₀ ℝ} (ha : label cs a) (hb : label cs b) (c : Bool)
      (hh : Related χ Finset.univ (tau χ Finset.univ c a) (tau χ Finset.univ c b)) :
      Related χ Finset.univ a b := by
    have h' := tau_keeps χ c (tau_label χ c ha (sup a)) (tau_label χ c hb (sup b)) (sup _) (sup _) hh
    rwa [tau_invol χ ha (sup a), tau_invol χ hb (sup b)] at h'
  obtain ⟨k,i,hx,hy⟩ := h
  induction k generalizing x y with
  | zero =>
    change x = -simpleRoot i at hx
    subst x
    exact (related_neg χ (Finset.mem_univ i) ly (sup y)).2 hy
  | succ k ih =>
    have h' := ih (rot lx) (rot ly) (by simpa only [Function.iterate_succ_apply] using hx)
      (by simpa only [Function.iterate_succ_apply] using hy)
    rw [rotation_eq, rotation_eq χ y] at h'
    exact back lx ly false (back (tau_label χ false lx (sup _)) (tau_label χ false ly (sup _)) true h')

end Rotation

section Descent

variable {B W ι : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

include cs in
omit [DecidableEq B] in
private theorem supported_radical_zero {D : Finset B} {x : B →₀ ℝ}
    (hs : Supported D x) (hx : ∀ i ∈ D, M.geometricForm (simpleRoot i) x = 0) : x = 0 := by
  classical
  let H := parabolic cs (D : Set B)
  let := Fintype.ofFinite H
  let A : Module.End ℝ (B →₀ ℝ) := ∑ h : H, cs.geometricRepresentation h.val
  have inv (g : H) (v : B →₀ ℝ) : A (cs.geometricRepresentation g.val v) = A v := by
    simp only [A, LinearMap.sum_apply]
    have e := Equiv.sum_comp (Equiv.mulRight g) (fun w : H => cs.geometricRepresentation w.val v)
    change (∑ w : H, cs.geometricRepresentation (w.val * g.val) v) = _ at e
    simpa only [map_mul, Module.End.mul_apply] using e
  have van (i) (hi : i ∈ D) : A (simpleRoot i) = 0 := by
    have hg : cs.simple i ∈ H := Subgroup.subset_closure ⟨i,hi,rfl⟩
    have e := inv ⟨_,hg⟩ (simpleRoot i)
    change A (cs.geometricRepresentation (cs.simple i) (simpleRoot i)) = _ at e
    have neg : cs.geometricRepresentation (cs.simple i) (simpleRoot i) = -simpleRoot i := by
      rw [simple_apply, geometricForm_simpleRoot_self]; module
    rw [neg, map_neg] at e
    ext j
    have he := DFunLike.congr_fun e j
    simp only [Finsupp.neg_apply, Finsupp.zero_apply] at he ⊢
    linarith
  have fixed (g : H) : cs.geometricRepresentation g.val x = x := by
    obtain ⟨w,hw⟩ := g
    change cs.geometricRepresentation w x = x
    induction hw using Subgroup.closure_induction with
    | mem w h =>
      obtain ⟨i,hi,rfl⟩ := h
      simp [simple_apply, hx i hi]
    | one => simp
    | mul a b _ _ ha hb => rw [map_mul, Module.End.mul_apply, hb, ha]
    | inv a _ ha => rw [← ha, inv_apply cs a x, ha]
  have hzero : A x = 0 := by
    rw [supported_expansion hs, map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul, van i hi, smul_zero]
  simp only [A, LinearMap.sum_apply, fixed, Finset.sum_const, Finset.card_univ] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left Fintype.card_ne_zero

private structure Family (D : Finset B) (T : Finset ι) (v : ι → B →₀ ℝ) : Prop where
  labels : ∀ a ∈ T, label cs (v a)
  supp : ∀ a ∈ T, Supported D (v a)
  pairs : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Related χ D (v a) (v b)

-- Independence and existence of a supported annihilating root descend together.
-- The latter is needed only when the number of labels is smaller than the rank.
private def Frame (D : Finset B) (T : Finset ι) (v : ι → B →₀ ℝ) : Prop :=
  (∀ f : ι → ℝ, ∑ a ∈ T, f a • v a = 0 → ∀ a ∈ T, f a = 0) ∧
    (T.card < D.card → ∃ r ∈ roots cs, Supported D r ∧ ∀ a ∈ T, form χ true r (v a) = 0)

private theorem frame_remove {D : Finset B} {T : Finset ι} {v : ι → B →₀ ℝ}
    (fam : Family χ D T v) {a : ι} (ha : a ∈ T) {i : B} (hv : v a = -simpleRoot i)
    (ind : ∀ (J : Finset B), J ⊂ D → ∀ (S : Finset ι) (u : ι → B →₀ ℝ),
      Family χ J S u → Frame χ J S u) : Frame χ D T v := by
  classical
  have hi : i ∈ D := node_supported (hv ▸ fam.supp a ha)
  have zeros (b) (hb : b ∈ T.erase a) : v b i = 0 := by
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    have h := fam.pairs a ha b hb (Ne.symm hne)
    rw [hv] at h
    exact (related_neg χ hi (fam.labels b hb) (fam.supp b hb)).1 h
  have supp (b) (hb : b ∈ T.erase a) : Supported (D.erase i) (v b) := by
    intro j hj
    by_cases he : j = i
    · exact he ▸ zeros b hb
    · exact fam.supp b (Finset.mem_of_mem_erase hb) j
        (fun hd => hj (Finset.mem_erase.mpr ⟨he,hd⟩))
  have subfam : Family χ (D.erase i) (T.erase a) v :=
    ⟨fun b hb => fam.labels b (Finset.mem_of_mem_erase hb), supp,
      fun b hb d hd ne => related_restrict χ (Finset.erase_subset ..) (supp b hb) (supp d hd)
        (fam.pairs b (Finset.mem_of_mem_erase hb) d (Finset.mem_of_mem_erase hd) ne)⟩
  obtain ⟨li, root⟩ := ind _ (Finset.erase_ssubset hi) _ _ subfam
  constructor
  · intro f hf
    rw [← Finset.add_sum_erase T _ ha] at hf
    have hsum : (∑ b ∈ T.erase a, f b • v b) i = 0 := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun b hb => by simp [zeros b hb]
    have at_i := DFunLike.congr_fun hf i
    rw [Finsupp.add_apply, hsum, hv] at at_i
    have fa : f a = 0 := by simpa [simpleRoot] using at_i
    rw [fa, zero_smul, zero_add] at hf
    intro b hb
    by_cases he : b = a
    · simpa [he] using fa
    · exact li f hf b (Finset.mem_erase.mpr ⟨he,hb⟩)
  · intro lt
    obtain ⟨r, hr, sr, ortho⟩ := root (by
      rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hi]
      have hp := Finset.card_pos.mpr ⟨a,ha⟩
      omega)
    refine ⟨r, hr, fun j hj => sr j (fun h => hj (Finset.mem_of_mem_erase h)), ?_⟩
    intro b hb
    by_cases he : b = a
    · subst b
      rw [hv, map_neg, form_symm, form_simple, sr i (by simp), mul_zero, neg_zero]
    · exact ortho b (Finset.mem_erase.mpr ⟨he,hb⟩)

private theorem frame_pull {D : Finset B} {T : Finset ι} {v : ι → B →₀ ℝ}
    (fam : Family χ D T v) (c : Bool)
    (h : Frame χ D T (fun a => cs.geometricRepresentation (block χ D c) (v a))) :
    Frame χ D T v := by
  obtain ⟨li, root⟩ := h
  constructor
  · intro f hf
    apply li f
    simpa only [map_sum, map_smul, map_zero] using
      congrArg (cs.geometricRepresentation (block χ D c)) hf
  · intro lt
    obtain ⟨r, hr, sr, perp⟩ := root lt
    let n := cs.geometricRepresentation (block χ D (!c)) r
    refine ⟨n,root_image _ hr,block_supported χ (!c) sr, ?_⟩
    intro a ha
    have e := block_adjoint χ c (fam.supp a ha) sr
    have z := perp a ha
    cases c
    · have flip (u v : B →₀ ℝ) : form χ false u v = -form χ true u v := form_negColour χ true u v
      rw [flip] at e
      rw [form_symm χ true r] at z
      change form χ true n (v a) = 0
      rw [form_symm]
      exact e.symm.trans (by rw [z, neg_zero])
    · rw [form_negColour] at e
      rw [form_symm χ true r] at z
      change form χ true n (v a) = 0
      rw [form_symm]
      linarith

-- Delete a negative simple label and its node. If deletion never applies,
-- the failed families are closed under both colour blocks and consist of positive
-- roots. Averaging one label over those families produces a nonzero supported
-- vector fixed by both blocks, contradicting nondegeneracy on their support.
private theorem frame_all (D : Finset B) :
    ∀ (T : Finset ι) (v : ι → B →₀ ℝ), Family χ D T v → Frame χ D T v := by
  classical
  let := Fintype.ofFinite W
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro T v fam
    by_cases hT : T.Nonempty
    · by_contra fails
      let p (w : W) (a : ι) := cs.geometricRepresentation w (v a)
      let bad := (Finset.univ : Finset W).filter
        (fun w => Family χ D T (p w) ∧ ¬Frame χ D T (p w))
      have mem (w : W) : w ∈ bad ↔ Family χ D T (p w) ∧ ¬Frame χ D T (p w) := by simp [bad]
      have one : (1 : W) ∈ bad := (mem _).2 (by simpa [p] using And.intro fam fails)
      have pos (w : W) (hw : w ∈ bad) (a : ι) (ha : a ∈ T) : IsNonneg (p w a) := by
        obtain ⟨f, hn⟩ := (mem _).1 hw
        rcases f.labels a ha with hp | ⟨i, hi⟩
        · exact hp.2
        · exact (hn (frame_remove χ f ha hi ih)).elim
      have prod (g w : W) (a : ι) : p (g*w) a = cs.geometricRepresentation g (p w a) := by
        simp only [p, map_mul, Module.End.mul_apply]
      have closed (c : Bool) (w : W) (hw : w ∈ bad) : block χ D c * w ∈ bad := by
        obtain ⟨f, hn⟩ := (mem _).1 hw
        have step (a) (ha : a ∈ T) : tau χ D c (p w a) = p (block χ D c * w) a := by
          rw [prod]
          apply ite_eq_right
          exact fun ⟨i, _, eq⟩ => nonneg_not_neg (pos w hw a ha) ⟨i,eq⟩
        apply (mem _).2
        refine ⟨⟨fun a ha => step a ha ▸ tau_label χ c (f.labels a ha) (f.supp a ha),
          fun a ha => step a ha ▸ tau_supported χ c (f.supp a ha), ?_⟩, ?_⟩
        · intro a ha b hb ne
          rw [← step a ha, ← step b hb]
          exact tau_keeps χ c (f.labels a ha) (f.labels b hb) (f.supp a ha) (f.supp b hb) (f.pairs a ha b hb ne)
        · intro fr
          apply hn (frame_pull χ f c ?_)
          simpa only [show p (block χ D c * w) = _ from funext (prod (block χ D c) w)] using fr
      obtain ⟨a, ha⟩ := hT
      let u := ∑ g ∈ bad, p g a
      have fixed (c : Bool) : cs.geometricRepresentation (block χ D c) u = u := by
        let k := block χ D c
        have inj : Function.Injective (fun w : W => k*w) := fun _ _ h => mul_left_cancel h
        have eq : bad.image (fun w => k*w) = bad := Finset.eq_of_subset_of_card_le
          (by rintro z hz; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz; exact closed c w hw)
          (Finset.card_image_of_injective bad inj).ge
        calc
          _ = ∑ g ∈ bad, p (k*g) a := by simp only [u, map_sum, prod, k]
          _ = ∑ g ∈ bad.image (fun w => k*w), p g a :=
            (Finset.sum_image (f := fun g => p g a) (fun _ _ _ _ he => inj he)).symm
          _ = u := by rw [eq]
      have su : Supported D u := by
        intro j hj
        simp only [u, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun g hg => ((mem g).1 hg).1.supp a ha j hj
      have hz : u = 0 := supported_radical_zero (cs := cs) su (fun i hi => by
        have he := DFunLike.congr_fun (fixed (χ.colour i)) i
        rw [block_coord, ite_eq_left ⟨hi,rfl⟩] at he
        linarith)
      have va : v a = 0 := by
        ext j
        have he := DFunLike.congr_fun hz j
        simp only [u, Finsupp.finsetSum_apply, Finsupp.zero_apply] at he
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun g hg => pos g hg a ha j)).1 he 1 one
        simpa [p] using h
      rcases fam.labels a ha with ⟨hr,_⟩ | ⟨i, he⟩
      · have h := norm_root hr; simp [va] at h
      · have h := DFunLike.congr_fun he i; simp [va, simpleRoot] at h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      constructor
      · simp
      · intro lt
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by simpa using lt)
        refine ⟨simpleRoot i, alpha_root i, fun j hj => ?_, by simp⟩
        have ne : i ≠ j := fun h => hj (h ▸ hi)
        simp [simpleRoot, ne]

end Descent

section Facets

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
variable {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)}

/-- The root normal is oriented towards the omitted generator. -/
def HasFacetRoots (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  ∀ a : C, ∃ r ∈ roots cs, 0 < M.geometricForm r (TWU.lamV χ a) ∧
    ∀ b : C, b ≠ a → M.geometricForm r (TWU.lamV χ b) = 0

/-- A cluster of full cardinality has a root normal to each facet. -/
theorem cluster_facet_roots (hC : C ∈ gammaC χ) (hcard : C.card = Fintype.card B) :
    HasFacetRoots χ C := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at hC
  let v : C → B →₀ ℝ := Subtype.val
  have fam (T : Finset C) : Family χ Finset.univ T v := by
    refine ⟨fun a _ => label_of_mem (hC.1 a.property), fun _ _ i hi => (hi (Finset.mem_univ i)).elim, ?_⟩
    intro a _ b _ ne
    apply related_of_compat χ (label_of_mem (hC.1 a.property)) (label_of_mem (hC.1 b.property))
    exact hC.2 _ a.property _ b.property (fun he => ne (Subtype.ext he))
  have fr := frame_all χ Finset.univ Finset.univ v (fam Finset.univ)
  have li : LinearIndependent ℝ v :=
    Fintype.linearIndependent_iff.mpr (fun f hf a => fr.1 f hf a (Finset.mem_univ a))
  have size : Fintype.card C = Module.finrank ℝ (B →₀ ℝ) := by
    rw [Fintype.card_coe, hcard, Module.finrank_finsupp_self]
  let basis := basisOfLinearIndependentOfCardEqFinrank' v li size
  intro a
  let T := (Finset.univ : Finset C).erase a
  have deficit : T.card < (Finset.univ : Finset B).card := by
    have h := Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ a))
    simpa [T, Fintype.card_coe, hcard] using h
  obtain ⟨r, hr, _, hz⟩ := (frame_all χ Finset.univ T v (fam T)).2 deficit
  have off (b : C) (ne : b ≠ a) : form χ true r (v b) = 0 :=
    hz b (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ b⟩)
  have nonzero : form χ true r (v a) ≠ 0 := by
    intro ha
    have allzero (b : C) : form χ true r (v b) = 0 := by
      by_cases h : b = a
      · simpa [h] using ha
      · exact off b h
    have ann (y : B →₀ ℝ) : form χ true r y = 0 := by
      have e : ∑ b : C, basis.repr y b • v b = y := by simpa [basis] using basis.sum_repr y
      rw [← e, map_sum]
      exact Finset.sum_eq_zero (fun b _ => by rw [map_smul, allzero, smul_zero])
    have rzero : r = 0 := by
      ext i
      have h := ann (simpleRoot i)
      rw [form_symm, form_simple] at h
      cases hc : χ.colour i <;> simpa [hc] using h
    have h := norm_root hr
    simp [rzero] at h
  have zero_wall (b : C) (ne : b ≠ a) : M.geometricForm r (TWU.lamV χ b) = 0 := by
    have h := off b ne
    rw [form_lam] at h
    linarith
  rw [form_lam] at nonzero
  change 2 * M.geometricForm r (TWU.lamV χ a) ≠ 0 at nonzero
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul nonzero) with hn | hp
  · exact ⟨-r, root_neg hr, by simpa using hn, fun b h => by simp [zero_wall b h]⟩
  · exact ⟨r,hr,hp,zero_wall⟩

omit [Fintype B] [Finite W] in
private theorem cone_coordinates (x : B →₀ ℝ) :
    x ∈ P1T23D.coneF χ C ↔
      ∃ c : C → ℝ, (∀ a, 0 ≤ c a) ∧ x = ∑ a : C, c a • TWU.lamV χ a := by
  classical
  constructor
  · rintro ⟨c, hc, hx⟩
    refine ⟨fun a => c a, fun a => hc _ a.property, ?_⟩
    rw [hx]
    exact (Finset.sum_attach C (fun a => c a • TWU.lamV χ a)).symm
  · rintro ⟨c, hc, hx⟩
    let f (a : B →₀ ℝ) := if h : a ∈ C then c ⟨a, h⟩ else 0
    refine ⟨f, fun a ha => by simpa [f, ha] using hc ⟨a, ha⟩, ?_⟩
    rw [← Finset.sum_attach C (fun a => f a • TWU.lamV χ a)]
    simpa [f] using hx

/-- In a full cluster with root facet normals, every point, including every boundary
point, belongs to a whole closed Coxeter chamber inside its cone. -/
theorem chamber_of_facet_roots (hcard : C.card = Fintype.card B)
    (walls : HasFacetRoots χ C) (x : B →₀ ℝ) (hx : x ∈ P1T23D.coneF χ C) :
    ∃ w : W, x ∈ cs.geometricRepresentation w '' P1T23D.chamberD M ∧
      cs.geometricRepresentation w '' P1T23D.chamberD M ⊆ P1T23D.coneF χ C := by
  classical
  choose r isRoot pos off using walls
  let v (a : C) := TWU.lamV χ a
  have eval (a : C) (c : C → ℝ) :
      M.geometricForm (r a) (∑ b : C, c b • v b) = c a * M.geometricForm (r a) (v a) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_single a (fun b _ hba => by rw [show M.geometricForm (r a) (v b) = 0 from off a b hba, mul_zero])
      (fun ha => (ha (Finset.mem_univ a)).elim)
  have indep : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h a
    have h0 := eval a c
    rw [h, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right (pos a).ne'
  have size : Fintype.card C = Module.finrank ℝ (B →₀ ℝ) := by
    rw [Fintype.card_coe, hcard, Module.finrank_finsupp_self]
  let basis := basisOfLinearIndependentOfCardEqFinrank' v indep size
  have expansion (y : B →₀ ℝ) : ∑ a : C, basis.repr y a • v a = y := by
    simpa [basis] using basis.sum_repr y
  have halfspaces (y : B →₀ ℝ) : y ∈ P1T23D.coneF χ C ↔ ∀ a : C, 0 ≤ M.geometricForm (r a) y := by
    rw [cone_coordinates]
    constructor
    · rintro ⟨c, hc, rfl⟩ a
      exact (eval a c).symm ▸ mul_nonneg (hc a) (pos a).le
    · intro h
      refine ⟨fun a => basis.repr y a, fun a => ?_, (expansion y).symm⟩
      have he := eval a (fun b => basis.repr y b)
      rw [expansion] at he
      exact nonneg_of_mul_nonneg_left (he ▸ h a) (pos a)
  let d := ∑ a : C, v a
  have inward (a : C) : 0 < M.geometricForm (r a) d := by
    have he := eval a (fun _ => (1 : ℝ))
    simp only [one_smul, one_mul] at he
    exact he.symm ▸ pos a
  obtain ⟨t, ht, w, hw, hz⟩ := chamber_near cs x d
  refine ⟨w, hw, fun y hy => (halfspaces y).mpr (fun a => ?_)⟩
  apply root_nonneg_on_chamber cs (isRoot a) w hz _ y hy
  rw [map_add, map_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos ((halfspaces x).mp hx a) (mul_pos ht (inward a))

end Facets

end HXP1T23DAux

theorem P1T23D.unitProof_P1T23D : P1T23D.UNIT_P1T23D := by
  intro B W _ _ M _ _ cs χ C hC hcard x hx
  exact HXP1T23DAux.chamber_of_facet_roots hcard (HXP1T23DAux.cluster_facet_roots hC hcard) x hx

theorem P1T23D.coneF_bridge : @P1T23D.coneF = @P1T23S.coneF := rfl
