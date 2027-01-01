/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Multiset.Filter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace DNCOV

/-- the two reflections of the orbit-face complex -/
inductive Refl
  | S
  | SR
  deriving DecidableEq, Repr

/-- the 32 rows of the grid -/
inductive Row
  | Z1 | Z2 | Z3 | Z4 | Z5 | Z6 | Z7 | Z8 | Z9 | Z10 | Z11 | Z12 | Z13
  | O1 | O2 | O3o | O3e | O4d2 | O4d3 | O4core | O5a | O5b | O6a | O6b | O7 | O10
  | O8a | O8MS0 | O8MSR | O11 | O8MSb | O9
  deriving DecidableEq, Repr

/-- (pos, neg) is a signed cycle type of W(D_n): positive lengths, total n, an even number of negative cycles -/
def IsSignedCycleType (n : ℕ) (pos neg : Multiset ℕ) : Prop :=
  (∀ l ∈ pos, 0 < l) ∧ (∀ l ∈ neg, 0 < l) ∧ pos.sum + neg.sum = n ∧ Multiset.card neg % 2 = 0

/-- a: the number of positive odd cycles -/
def cntA (pos : Multiset ℕ) : ℕ := Multiset.card (pos.filter (fun l => l % 2 = 1))
/-- b: the number of negative odd cycles -/
def cntB (neg : Multiset ℕ) : ℕ := Multiset.card (neg.filter (fun l => l % 2 = 1))
/-- c: the number of positive even cycles -/
def cntC (pos : Multiset ℕ) : ℕ := Multiset.card (pos.filter (fun l => l % 2 = 0))
/-- e: the number of negative even cycles -/
def cntE (neg : Multiset ℕ) : ℕ := Multiset.card (neg.filter (fun l => l % 2 = 0))
/-- f: the positive odd part is exactly one fixed point -/
def fixPt (pos : Multiset ℕ) : Bool := decide (pos.filter (fun l => l % 2 = 1) = {1})

/-- the table's F_C -/
def FC (n : ℕ) (F : Refl) (c e : ℕ) : Prop :=
  1 ≤ c ∧ ((1 ≤ e ∧ ¬ (F = Refl.SR ∧ n % 2 = 0)) ∨ (F = Refl.S ∧ n % 2 = 0 ∧ e = 0))

/-- the condition of each row on (n, F, a, b, c, e, f) -/
def RowP : Row → ℕ → Refl → ℕ → ℕ → ℕ → ℕ → Bool → Prop
  | .Z1, _, _, _, b, c, _, _ => b = 0 ∧ c = 0
  | .Z2, _, _, a, _, c, _, _ => a = 0 ∧ c = 0
  | .Z3, _, _, a, b, c, e, _ => c = 0 ∧ 1 ≤ e ∧ 1 ≤ a ∧ 1 ≤ b
  | .Z4, _, _, a, b, c, e, _ => c = 0 ∧ e = 0 ∧ 1 ≤ a ∧ 2 ≤ b
  | .Z5, n, F, _, _, c, e, _ => c = 1 ∧ (1 ≤ e ∨ (e = 0 ∧ F = Refl.S ∧ n % 2 = 0))
  | .Z6, n, F, a, b, c, e, f =>
      n % 2 = 1 ∧ F = Refl.SR ∧ c = 1 ∧ e = 0 ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ f = false
  | .Z7, n, F, a, b, c, e, f =>
      n % 2 = 1 ∧ F = Refl.SR ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ e = 0 ∧ f = true
  | .Z8, n, F, a, b, c, e, _ => n % 2 = 1 ∧ F = Refl.S ∧ c = 1 ∧ e = 0 ∧ b = 0 ∧ a % 2 = 1
  | .Z9, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ c = 1 ∧ e = 0 ∧ b = 0 ∧ 2 ≤ a
  | .Z10, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ c = 1 ∧ e = 0 ∧ a = 0 ∧ 2 ≤ b
  | .Z11, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ e = 0
  | .Z12, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.S ∧ a = 0 ∧ b = 0 ∧ e = 0 ∧ 1 ≤ c
  | .Z13, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ a = 0 ∧ b = 0 ∧ e = 0 ∧ 1 ≤ c
  | .O1, n, F, _, _, c, e, _ => FC n F c e ∧ c = 2
  | .O2, n, F, _, _, c, e, _ => FC n F c e ∧ 3 ≤ c
  | .O3o, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ 2 ≤ c ∧ 1 ≤ e ∧ e % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ 1 ≤ a ∧ 1 ≤ b
  | .O3e, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ 2 ≤ c ∧ 2 ≤ e ∧ e % 2 = 0 ∧ a % 2 = 0 ∧ b % 2 = 0 ∧ 2 ≤ a ∧ 2 ≤ b
  | .O4d2, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ c = 2 ∧ 2 ≤ e ∧ e % 2 = 0 ∧ ((a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2))
  | .O4d3, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ 2 ≤ c ∧ 2 ≤ e ∧ e % 2 = 0 ∧ (a = 0 ∨ b = 0) ∧ 2 ≤ a + b ∧
        3 ≤ a / 2 + b / 2 + c - 1
  | .O4core, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ 2 ≤ c ∧ 2 ≤ e ∧ e % 2 = 0 ∧ a = 0 ∧ b = 0
  | .O5a, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ c = 2 ∧ 2 ≤ a ∧ b = 0 ∧ e = 0
  | .O5b, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ 3 ≤ c ∧ 2 ≤ a ∧ b = 0 ∧ e = 0
  | .O6a, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ c = 2 ∧ a = 0 ∧ 2 ≤ b ∧ e = 0
  | .O6b, n, F, a, b, c, e, _ => n % 2 = 0 ∧ F = Refl.SR ∧ 3 ≤ c ∧ a = 0 ∧ 2 ≤ b ∧ e = 0
  | .O7, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ 2 ≤ c ∧ e = 0 ∧ 2 ≤ a ∧ 2 ≤ b ∧ a % 2 = 0 ∧ b % 2 = 0
  | .O10, n, F, a, b, c, e, _ =>
      n % 2 = 0 ∧ F = Refl.SR ∧ c = 1 ∧ e = 0 ∧ 2 ≤ a ∧ 2 ≤ b ∧ a % 2 = 0 ∧ b % 2 = 0
  | .O8a, n, F, a, b, c, e, _ => n % 2 = 1 ∧ F = Refl.S ∧ c = 2 ∧ b = 0 ∧ e = 0 ∧ a % 2 = 1
  | .O8MS0, n, F, a, b, c, e, _ => n % 2 = 1 ∧ F = Refl.S ∧ b = 0 ∧ e = 0 ∧ a % 2 = 1 ∧ 3 ≤ c
  | .O8MSR, n, F, a, b, c, e, _ => n % 2 = 1 ∧ F = Refl.SR ∧ e = 0 ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ 2 ≤ c
  | .O11, n, F, a, b, c, e, f =>
      n % 2 = 1 ∧ F = Refl.SR ∧ c = 1 ∧ e = 0 ∧ a = 1 ∧ f = true ∧ b % 2 = 0 ∧ 2 ≤ b
  | .O8MSb, n, F, a, b, c, e, _ =>
      n % 2 = 1 ∧ F = Refl.S ∧ 2 ≤ c ∧ e = 0 ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ 2 ≤ b
  | .O9, n, F, a, b, c, e, _ =>
      n % 2 = 1 ∧ F = Refl.S ∧ c = 1 ∧ e = 0 ∧ a % 2 = 1 ∧ b % 2 = 0 ∧ 2 ≤ b

instance (n : ℕ) (F : Refl) (c e : ℕ) : Decidable (FC n F c e) := by
  unfold FC; infer_instance

instance (r : Row) (n : ℕ) (F : Refl) (a b c e : ℕ) (f : Bool) : Decidable (RowP r n F a b c e f) := by
  cases r <;> unfold RowP <;> infer_instance

/-- row r holds for the signed cycle type (pos, neg) at (n, F) -/
def Covers (r : Row) (n : ℕ) (F : Refl) (pos neg : Multiset ℕ) : Prop :=
  RowP r n F (cntA pos) (cntB neg) (cntC pos) (cntE neg) (fixPt pos)

instance (r : Row) (n : ℕ) (F : Refl) (pos neg : Multiset ℕ) : Decidable (Covers r n F pos neg) := by
  unfold Covers; infer_instance

def COVERAGE : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (F : Refl) (pos neg : Multiset ℕ), IsSignedCycleType n pos neg →
    ∃ r : Row, Covers r n F pos neg

end DNCOV

namespace COVAux

open DNCOV

theorem cardPartition (s : Multiset ℕ) : s.card = cntA s + cntC s := by
  unfold cntA cntC
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      simp [hx] <;> omega

theorem sumParity (s : Multiset ℕ) : s.sum % 2 = cntA s % 2 := by
  unfold cntA
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rw [Multiset.sum_cons, Nat.add_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · simp [hx]
    · simp [hx, Nat.add_comm]

theorem fixedCount (s : Multiset ℕ) (h : fixPt s = true) : cntA s = 1 := by
  unfold fixPt at h
  unfold cntA
  rw [of_decide_eq_true h]
  rfl

private abbrev HasRow (n : ℕ) (F : Refl) (a b c e : ℕ) (f : Bool) :=
  ∃ r : Row, RowP r n F a b c e f

private theorem evenSum (u v : ℕ) : (u + v) % 2 = 0 ↔ u % 2 = v % 2 := by
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one u with hu | hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp [hu, hv]

-- The common condition supplies three rows, according to the number of positive even cycles.
private theorem commonRows {n a b c e : ℕ} {F : Refl} {f : Bool}
    (h : FC n F c e) : HasRow n F a b c e f := by
  obtain ⟨hc, hcases⟩ := h
  by_cases h1 : c = 1
  · refine ⟨.Z5, h1, ?_⟩
    rcases hcases with ⟨he, _⟩ | ⟨hF, hn, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨he, hF, hn⟩
  by_cases h2 : c = 2
  · exact ⟨.O1, ⟨hc, hcases⟩, h2⟩
  · exact ⟨.O2, ⟨hc, hcases⟩, by omega⟩

private theorem evenSRzero {n a b c : ℕ} {f : Bool}
    (hn : n % 2 = 0) (hc : 1 ≤ c) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    HasRow n .SR a b c 0 f := by
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · exact ⟨.Z13, hn, rfl, ha0, hb0, rfl, hc⟩
    have hb2 : 2 ≤ b := by omega
    by_cases h1 : c = 1
    · exact ⟨.Z10, hn, rfl, h1, rfl, ha0, hb2⟩
    by_cases h2 : c = 2
    · exact ⟨.O6a, hn, rfl, h2, ha0, hb2, rfl⟩
    · exact ⟨.O6b, hn, rfl, by omega, ha0, hb2, rfl⟩
  have ha2 : 2 ≤ a := by omega
  by_cases hb0 : b = 0
  · by_cases h1 : c = 1
    · exact ⟨.Z9, hn, rfl, h1, rfl, hb0, ha2⟩
    by_cases h2 : c = 2
    · exact ⟨.O5a, hn, rfl, h2, ha2, hb0, rfl⟩
    · exact ⟨.O5b, hn, rfl, by omega, ha2, hb0, rfl⟩
  have hb2 : 2 ≤ b := by omega
  by_cases h1 : c = 1
  · exact ⟨.O10, hn, rfl, h1, rfl, ha2, hb2, ha, hb⟩
  · exact ⟨.O7, hn, rfl, by omega, rfl, ha2, hb2, ha, hb⟩

private theorem evenSRpositive {n a b c e : ℕ} {f : Bool}
    (hn : n % 2 = 0) (hc : 2 ≤ c) (he : 1 ≤ e)
    (hab : a % 2 = b % 2) (hbe : b % 2 = e % 2) : HasRow n .SR a b c e f := by
  rcases Nat.mod_two_eq_zero_or_one e with he0 | he1
  · have he2 : 2 ≤ e := by omega
    have ha : a % 2 = 0 := hab.trans (hbe.trans he0)
    have hb : b % 2 = 0 := hbe.trans he0
    have boundary (hz : a = 0 ∨ b = 0) (hs : 2 ≤ a + b) : HasRow n .SR a b c e f := by
      by_cases hd : c = 2 ∧ a + b = 2
      · exact ⟨.O4d2, hn, rfl, hd.1, he2, he0, by omega⟩
      · exact ⟨.O4d3, hn, rfl, hc, he2, he0, hz, hs, by omega⟩
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · exact ⟨.O4core, hn, rfl, hc, he2, he0, ha0, hb0⟩
      · exact boundary (Or.inl ha0) (by omega)
    by_cases hb0 : b = 0
    · exact boundary (Or.inr hb0) (by omega)
    · exact ⟨.O3e, hn, rfl, hc, he2, he0, ha, hb, by omega, by omega⟩
  · have hb := hbe.trans he1
    have ha := hab.trans hb
    exact ⟨.O3o, hn, rfl, hc, he, he1, ha, hb, by omega, by omega⟩

private theorem oddZero {n a b c : ℕ} (F : Refl) (f : Bool)
    (hn : n % 2 = 1) (hc : 1 ≤ c) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (hfix : f = true → a = 1) : HasRow n F a b c 0 f := by
  cases F with
  | S =>
    by_cases hb0 : b = 0
    · by_cases h1 : c = 1
      · exact ⟨.Z8, hn, rfl, h1, rfl, hb0, ha⟩
      by_cases h2 : c = 2
      · exact ⟨.O8a, hn, rfl, h2, hb0, rfl, ha⟩
      · exact ⟨.O8MS0, hn, rfl, hb0, rfl, ha, by omega⟩
    have hb2 : 2 ≤ b := by omega
    by_cases h1 : c = 1
    · exact ⟨.O9, hn, rfl, h1, rfl, ha, hb, hb2⟩
    · exact ⟨.O8MSb, hn, rfl, by omega, rfl, ha, hb, hb2⟩
  | SR =>
    by_cases h1 : c = 1
    · cases f with
      | false => exact ⟨.Z6, hn, rfl, h1, rfl, ha, hb, rfl⟩
      | true =>
        by_cases hb0 : b = 0
        · exact ⟨.Z7, hn, rfl, hfix rfl, hb0, h1, rfl, rfl⟩
        · exact ⟨.O11, hn, rfl, h1, rfl, hfix rfl, rfl, hb, by omega⟩
    · exact ⟨.O8MSR, hn, rfl, rfl, ha, hb, by omega⟩

theorem arith (n : ℕ) (F : Refl) (a b c e : ℕ) (f : Bool)
    (hneg : (b + e) % 2 = 0) (htot : (a + b) % 2 = n % 2)
    (hfix : f = true → a = 1) : ∃ r, RowP r n F a b c e f := by
  have hbe := (evenSum b e).mp hneg
  by_cases hc0 : c = 0
  · by_cases hb0 : b = 0
    · exact ⟨.Z1, hb0, hc0⟩
    by_cases ha0 : a = 0
    · exact ⟨.Z2, ha0, hc0⟩
    by_cases he0 : e = 0
    · exact ⟨.Z4, hc0, he0, by omega, by omega⟩
    · exact ⟨.Z3, hc0, by omega, by omega, by omega⟩
  have hc : 1 ≤ c := by omega
  by_cases he0 : e = 0
  · subst e
    have hb : b % 2 = 0 := hbe
    rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod] at htot
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · cases F with
      | S => exact commonRows ⟨hc, Or.inr ⟨rfl, hn, rfl⟩⟩
      | SR => exact evenSRzero hn hc (htot.trans hn) hb
    · exact oddZero F f hn hc (htot.trans hn) hb hfix
  have he : 1 ≤ e := by omega
  by_cases h1 : c = 1
  · exact ⟨.Z5, h1, Or.inl he⟩
  by_cases h : F = .SR ∧ n % 2 = 0
  · obtain ⟨rfl, hn⟩ := h
    exact evenSRpositive hn (by omega) he ((evenSum a b).mp (htot.trans hn)) hbe
  · exact commonRows ⟨hc, Or.inl ⟨he, h⟩⟩

end COVAux

theorem unitProof_COVERAGE : DNCOV.COVERAGE := by
  intro n _ F pos neg h
  obtain ⟨_, _, hsum, hneg⟩ := h
  apply COVAux.arith
  · rw [COVAux.cardPartition neg] at hneg
    exact hneg
  · change (DNCOV.cntA pos + DNCOV.cntA neg) % 2 = n % 2
    rw [← hsum, Nat.add_mod (DNCOV.cntA pos), Nat.add_mod pos.sum,
        COVAux.sumParity pos, COVAux.sumParity neg]
  · exact COVAux.fixedCount pos
