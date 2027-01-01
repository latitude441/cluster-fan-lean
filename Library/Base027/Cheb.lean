/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace Cheb

section ParityBool

/-- Bookkeeping: `Even (n + 2) ↔ Even n`. -/
theorem iff_even_of_add_two {P : Prop} {n : ℕ} (h : P ↔ Even (n + 1 + 1)) : P ↔ Even n := by
  rw [Nat.even_add_one, Nat.even_add_one, not_not] at h
  exact h

/-- Bookkeeping for two colours: passing from `a` to the other colour `c` flips the parity. -/
theorem iff_even_flip {a b c : Bool} {n : ℕ} (hac : ¬a = c) (h : a = b ↔ Even n) :
    c = b ↔ Even (n + 1) := by
  rw [Nat.even_add_one]
  cases a <;> cases b <;> cases c <;> simp_all

end ParityBool

section ParityInd

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The two-step induction behind `chebV_parity`: the parity statement for `j` and for `j + 1`. -/
theorem chebV_parity_pair [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (j : ℕ) :
    (∀ t s : B, (χ.colour t = χ.colour s ↔ Even j) → chebV (chebN M) j t s = 0) ∧
      (∀ t s : B, (χ.colour t = χ.colour s ↔ Even (j + 1)) → chebV (chebN M) (j + 1) t s = 0) := by
  induction j with
  | zero =>
    refine ⟨fun t s _ => ?_, fun t s h => ?_⟩
    · rw [Glue.chebV_zero]
      rfl
    · rw [Glue.chebV_one]
      have hts : t ≠ s := by
        rintro rfl
        exact Nat.not_even_one (h.mp rfl)
      exact Matrix.one_apply_ne hts
  | succ n ih =>
    refine ⟨ih.2, fun t s h => ?_⟩
    have h0 : chebV (chebN M) n t s = 0 := ih.1 t s (iff_even_of_add_two h)
    have h1 : ∑ u, chebN M t u * chebV (chebN M) (n + 1) u s = 0 := by
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : χ.colour t = χ.colour u
      · rw [Glue.chebN_eq_zero_of_colour_eq χ hu, zero_mul]
      · rw [ih.2 u s (iff_even_flip hu (iff_even_of_add_two h)), mul_zero]
    show chebV (chebN M) (n + 2) t s = 0
    rw [Glue.chebV_add_two, Matrix.sub_apply, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, h0, h1]
    simp

end ParityInd

section HalfSteps

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- if `v_t = V_a(t, s)` on colour `e` and
`v_t = V_{a+1}(t, s)` off it, then `σ(c_e) v` is `V_{a+2}(t, s)` on colour `e` and `V_{a+1}(t, s)` off it. -/
theorem halfStep_cheb [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)
    (s : B) (a : ℕ) (v : B →₀ ℝ)
    (hv : ∀ t, v t = if χ.colour t = e then chebV (chebN M) a t s else chebV (chebN M) (a + 1) t s)
    (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v t =
      if χ.colour t = e then chebV (chebN M) (a + 2) t s else chebV (chebN M) (a + 1) t s := by
  rw [Glue.halfStep χ e v t]
  by_cases ht : χ.colour t = e
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hN : (chebN M).mulVec (⇑v) t = (chebN M * chebV (chebN M) (a + 1)) t s := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : χ.colour u = e
      · rw [Glue.chebN_eq_zero_of_colour_eq χ (ht.trans hu.symm), zero_mul, zero_mul]
      · rw [hv u, ite_eq_right hu]
    rw [hN, hv t, ite_eq_left ht, Glue.chebV_add_two (chebN M) a, Matrix.sub_apply, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
  · rw [ite_eq_right ht, ite_eq_right ht, hv t, ite_eq_right ht]

/-- `c = c_b c_w` (`c_w` acts first) moves the column pattern
`(V_{a+1} on black, V_a on white)` to `(V_{a+3} on black, V_{a+2} on white)`. -/
theorem twoHalfSteps [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s : B)
    (a : ℕ) (v : B →₀ ℝ)
    (hv : ∀ t, v t = if χ.colour t = true then chebV (chebN M) (a + 1) t s else chebV (chebN M) a t s)
    (t : B) :
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v t =
      if χ.colour t = true then chebV (chebN M) (a + 3) t s else chebV (chebN M) (a + 2) t s := by
  have hv' : ∀ u, v u =
      if χ.colour u = false then chebV (chebN M) a u s else chebV (chebN M) (a + 1) u s := by
    intro u
    rw [hv u]
    cases χ.colour u <;> simp
  have hw : ∀ u, CoxeterSystem.geometricRepresentation cs (χ.prod false) v u =
      if χ.colour u = true then chebV (chebN M) (a + 1) u s else chebV (chebN M) (a + 1 + 1) u s := by
    intro u
    rw [halfStep_cheb χ false s a v hv' u]
    cases χ.colour u <;> simp
  rw [Glue.geometricRepresentation_mul_apply, halfStep_cheb χ true s (a + 1) _ hw t]

end HalfSteps

section ColumnForms

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for `s` black, `(σ(c^k) α_s)_t` is `V_{2k+1}(t, s)` for `t` black and
`V_{2k}(t, s)` for `t` white. -/
theorem cheb_black_pattern [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = true) (k : ℕ) (t : B) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) t =
      if χ.colour t = true then chebV (chebN M) (2 * k + 1) t s else chebV (chebN M) (2 * k) t s := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero, Glue.geometricRepresentation_one_apply, Nat.mul_zero, Nat.zero_add, Glue.chebV_one,
      Glue.chebV_zero]
    by_cases ht : χ.colour t = true
    · rw [ite_eq_left ht, Matrix.one_apply]
      simp only [simpleRoot, Finsupp.single_apply]
      by_cases hts : t = s
      · rw [ite_eq_left hts.symm, ite_eq_left hts]
      · rw [ite_eq_right (Ne.symm hts), ite_eq_right hts]
    · rw [ite_eq_right ht]
      have hst : s ≠ t := by
        rintro rfl
        exact ht hs
      simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hst]
      rfl
  | succ k ih =>
    rw [pow_succ', Glue.geometricRepresentation_mul_apply, twoHalfSteps χ s (2 * k) _ ih t,
      show 2 * (k + 1) + 1 = 2 * k + 3 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]

/-- `σ(c_w) α_s = -α_s` for `s` white (`N` vanishes inside the white class). -/
theorem prod_false_simpleRoot [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (s : B) (hs : χ.colour s = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot s) = -simpleRoot s := by
  ext u
  rw [Glue.halfStep χ false (simpleRoot s) u, Finsupp.neg_apply]
  by_cases hu : χ.colour u = false
  · rw [ite_eq_left hu]
    have hN : (chebN M).mulVec (⇑(simpleRoot s)) u = 0 := by
      simp only [Matrix.mulVec, dotProduct, simpleRoot, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact Glue.chebN_eq_zero_of_colour_eq χ (hu.trans hs.symm)
    rw [hN]
    ring
  · rw [ite_eq_right hu]
    have hsu : s ≠ u := by
      rintro rfl
      exact hu hs
    simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hsu, neg_zero]

/-- for `s` white, `(-σ(c) α_s)_t` is `V_2(t, s)` for `t` black and
`V_1(t, s)` for `t` white. -/
theorem cheb_white_pattern_one [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (s : B) (hs : χ.colour s = false) (t : B) :
    (-CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (simpleRoot s)) t =
      if χ.colour t = true then chebV (chebN M) (0 + 2) t s else chebV (chebN M) (0 + 1) t s := by
  have hv : ∀ u, simpleRoot s u =
      if χ.colour u = true then chebV (chebN M) 0 u s else chebV (chebN M) (0 + 1) u s := by
    intro u
    by_cases hu : χ.colour u = true
    · rw [ite_eq_left hu, Glue.chebV_zero]
      have hsu : s ≠ u := by
        rintro rfl
        rw [hs] at hu
        exact Bool.false_ne_true hu
      simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hsu]
      rfl
    · rw [ite_eq_right hu, Nat.zero_add, Glue.chebV_one, Matrix.one_apply]
      simp only [simpleRoot, Finsupp.single_apply]
      by_cases h : u = s
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [Finsupp.neg_apply, Glue.geometricRepresentation_mul_apply, prod_false_simpleRoot χ s hs, map_neg,
    Finsupp.neg_apply, neg_neg, halfStep_cheb χ true s 0 (simpleRoot s) hv t]

/-- for `s` white, `(-σ(c^(k+1)) α_s)_t` is `V_{2k+2}(t, s)` for `t` black
and `V_{2k+1}(t, s)` for `t` white. -/
theorem cheb_white_pattern [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = false) (k : ℕ) (t : B) :
    (-CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (k + 1)) (simpleRoot s)) t =
      if χ.colour t = true then chebV (chebN M) (2 * k + 2) t s else chebV (chebN M) (2 * k + 1) t s := by
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact cheb_white_pattern_one χ s hs t
  | succ k ih =>
    rw [pow_succ', Glue.geometricRepresentation_mul_apply,
      ← map_neg (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)),
      twoHalfSteps χ s (2 * k + 1) _ ih t,
      show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by ring, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]

end ColumnForms

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the colour parity of the Chebyshev matrices, for every bicolouring `χ`: -/
theorem chebV_parity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (j : ℕ)
    (t s : B) (h : χ.colour t = χ.colour s ↔ Even j) : chebV (chebN M) j t s = 0 := by
  exact (chebV_parity_pair χ j).1 t s h

/-- With the shifted `chebV`
(`chebV N (j + 1) = U_j(N)`): `σ(c^k) α_s = V_{2k+1}(N) e_s + V_{2k}(N) e_s`. no finiteness of `W`: -/
theorem cheb_black [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = true) (k : ℕ) :
    CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
      colVec (chebV (chebN M) (2 * k + 1)) s + colVec (chebV (chebN M) (2 * k)) s := by
  ext t
  rw [Finsupp.add_apply, Glue.colVec_apply, Glue.colVec_apply, cheb_black_pattern χ s hs k t]
  by_cases ht : χ.colour t = true
  · rw [ite_eq_left ht, chebV_parity cs χ (2 * k) t s ⟨fun _ => even_two_mul k, fun _ => ht.trans hs.symm⟩,
      add_zero]
  · rw [ite_eq_right ht, chebV_parity cs χ (2 * k + 1) t s
      ⟨fun h => absurd (h.trans hs) ht,
        fun h => absurd h (by rw [Nat.even_add_one, not_not]; exact even_two_mul k)⟩, zero_add]

/--
`-σ(c^k) α_s = V_{2k}(N) e_s + V_{2k-1}(N) e_s`. Same scope as (a). -/
theorem cheb_white [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : B)
    (hs : χ.colour s = false) (k : ℕ) (hk : 1 ≤ k) :
    -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ k) (simpleRoot s) =
      colVec (chebV (chebN M) (2 * k)) s + colVec (chebV (chebN M) (2 * k - 1)) s := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  ext t
  rw [cheb_white_pattern χ s hs k t, Finsupp.add_apply, Glue.colVec_apply, Glue.colVec_apply,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by ring]
  by_cases ht : χ.colour t = true
  · rw [ite_eq_left ht, chebV_parity cs χ (2 * k + 1) t s
      ⟨fun h => absurd (h.trans hs) (by simp [ht]),
        fun h => absurd h (by rw [Nat.even_add_one, not_not]; exact even_two_mul k)⟩, add_zero]
  · have ht' : χ.colour t = false := by simpa using ht
    rw [ite_eq_right ht, chebV_parity cs χ (2 * k + 2) t s
      ⟨fun _ => ⟨k + 1, by ring⟩, fun _ => ht'.trans hs.symm⟩, zero_add]

end Exports

end Cheb

end F27
