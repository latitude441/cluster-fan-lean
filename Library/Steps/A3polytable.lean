/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3polypair
public import Library.Steps.Fussfanab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

namespace A3POLY
open Finset FUSSFIX

set_option linter.unusedSectionVars false
set_option linter.deprecated false

local notation "Z4" => ZMod (3 + 1)

section Table
variable {m : ℤ} {t β : ℝ} {a b : ZMod (3 + 1) → ℝ} (P : Dat m t β) (Q : Lows t β a b)

theorem hh_two {S : Finset Z4} (h : S.card = 2) : hh β S = β := if_pos h
theorem hh_not {S : Finset Z4} (h : S.card ≠ 2) : hh β S = 1 := if_neg h

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 4000000 in
/-- the relative positions of two proper nonempty sets of letters -/
theorem positions : ∀ S T : Finset Z4, S.Nonempty → S ≠ univ → T.Nonempty → T ≠ univ →
    S = T ∨ (S.card = 1 ∧ T.card = 1 ∧ S ∩ T = ∅ ∧ (S ∪ T).card = 2) ∨ (S.card = 3 ∧ T.card = 3 ∧ S ∪ T = univ ∧ (S ∩ T).card = 2) ∨
    (S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ (S ∪ T).card = 3) ∨
    (S ∩ T = ∅ ∧ S ∪ T = univ ∧ (S.card = 2 ↔ T.card = 2)) ∨
    (S ∩ T = ∅ ∧ (S ∪ T).card = 3 ∧ (S.card = 2 ↔ T.card ≠ 2)) ∨ ((S ∩ T).card = 1 ∧ S ∪ T = univ ∧ (S.card = 2 ↔ T.card ≠ 2)) ∨
    (S ⊆ T ∧ S.card = 1 ∧ T.card = 2 ∧ (T \ S).card = 1) ∨ (T ⊆ S ∧ T.card = 1 ∧ S.card = 2 ∧ (S \ T).card = 1) ∨
    (S ⊆ T ∧ S.card = 2 ∧ T.card = 3 ∧ (T \ S).card = 1) ∨ (T ⊆ S ∧ T.card = 2 ∧ S.card = 3 ∧ (S \ T).card = 1) ∨
    (S ⊆ T ∧ S.card = 1 ∧ T.card = 3) ∨ (T ⊆ S ∧ T.card = 1 ∧ S.card = 3) := by
  set_option maxRecDepth 1000000 in decide +kernel

include Q in
theorem le_one {S : Finset Z4} (h : S.card = 1 ∨ S.card = 3) (k : ℤ) : FF t a b S k ≤ 1 := by
  have h1 : S.Nonempty := card_pos.1 (by omega)
  have h2 : S ≠ univ := fun e => by rw [e, card_univ, ZMod.card] at h; omega
  have := Q.le S h1 h2 k
  rwa [hh_not (by omega)] at this

include Q in
theorem le_two {S : Finset Z4} (h : S.card = 2) (k : ℤ) : FF t a b S k ≤ β := by
  have h1 : S.Nonempty := card_pos.1 (by omega)
  have h2 : S ≠ univ := fun e => by rw [e, card_univ, ZMod.card] at h; omega
  have := Q.le S h1 h2 k
  rwa [hh_two h] at this

theorem FF_sdiff {S T : Finset Z4} (h : S ⊆ T) (k : ℤ) : FF t a b (T \ S) k = FF t a b T k - FF t a b S k := by
  have h1 := FF_add (t := t) (a := a) (b := b) (T \ S) S k
  rw [sdiff_union_of_subset h, sdiff_inter_self, FF_empty] at h1; linarith

include P in
theorem two_cos : 2 * Real.cos t < √2 * β := by
  have h9 := P.lo
  have h10 : (0 : ℝ) < √2 := by positivity
  have h12 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13 : √2 * (√2 * Real.cos t) = 2 * Real.cos t := by linear_combination Real.cos t * h12
  have := mul_lt_mul_of_pos_left h9 h10
  linarith

include P in
theorem b_far : Real.cos t < β * Real.cos t - Real.sin t := by
  have h9 := P.lo; have h1 := P.cbig; have h2 := P.ssmall
  have h3 : (1.41 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : 1.35 ≤ β := by nlinarith
  nlinarith

include P Q in
theorem ex_in' {S T : Finset Z4} {k l : ℤ} (h : S ⊆ T) (c1 : S.card = 1) (c2 : T.card = 2) (c3 : (T \ S).card = 1) (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 :=
  ex_in P Q (card_pos.1 (by omega)) (fun e => by rw [e, card_univ, ZMod.card] at c1; omega) (card_pos.1 (by omega)) (fun e => by rw [e, card_univ, ZMod.card] at c2; omega) h1 h2
    (hh_not (by omega)) (hh_two c2) (fun j => by rw [← FF_sdiff h]; exact le_one Q (Or.inl c3) j) hD

theorem c_compl (S : Finset Z4) : Sᶜ.card + S.card = 4 := by
  have := card_add_card_compl S
  rw [ZMod.card] at this; omega

include P Q in
theorem tight_compl {S : Finset Z4} {k : ℤ} (h1 : FF t a b S k = hh β S) : FF t a b Sᶜ (k + (4 * m + 2)) = hh β Sᶜ := by
  rw [FF_compl Q.toZer, FF_turn P, neg_neg, h1]
  have := c_compl S
  unfold hh; exact if_congr (by omega) rfl rfl

include P Q in
theorem ex_in'' {S T : Finset Z4} {k l : ℤ} (h : S ⊆ T) (c1 : S.card = 2) (c2 : T.card = 3) (c3 : (T \ S).card = 1) (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) : |l - k| ≤ m + 1 := by
  have e1 := c_compl S
  have e2 := c_compl T
  have h3 : Sᶜ \ Tᶜ = T \ S := by ext x; simp only [mem_sdiff, mem_compl, not_not]; tauto
  have := ex_in' P Q (S := Tᶜ) (T := Sᶜ) (compl_subset_compl.2 h) (by omega) (by omega) (by rw [h3]; exact c3) (tight_compl P Q h2) (tight_compl P Q h1)
    (by rw [abs_sub_comm] at hD; convert hD using 2; ring)
  rw [abs_sub_comm]; convert this using 2; ring

/-- the table for phases at a distance of at most half a turn -/
def Near (m : ℤ) (S T : Finset (ZMod (3 + 1))) (D : ℤ) : Prop :=
  (S ⊆ T ∧ |D| ≤ m * ((T.card : ℤ) - S.card) + 1) ∨ (T ⊆ S ∧ |D| ≤ m * ((S.card : ℤ) - T.card) + 1)

include P Q in
theorem table {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T)
    (hD : |l - k| ≤ 2 * m + 1) :
    Near m S T (l - k) ∨ (S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ |l - k| = 2 * m + 1) ∨ (|l - k| = 2 * m + 1 ∧ (S ⊆ Tᶜ ∧ Tᶜ.card = S.card + 2 ∨ Tᶜ ⊆ S ∧ S.card = Tᶜ.card + 2)) := by
  have hc := P.cpos; have hs := P.spos; have hsc := P.sc; have hb := P.bpos
  have hD' : |k - l| ≤ 2 * m + 1 := by rwa [abs_sub_comm]
  have eT := c_compl T
  rcases positions S T hS hS' hT hT' with h | ⟨c1, c2, h3, h4⟩ | ⟨c1, c2, h3, h4⟩ | ⟨c1, c2, h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h, c1, c2, c3⟩ | ⟨h, c1, c2, c3⟩ |
    ⟨h, c1, c2, c3⟩ | ⟨h, c1, c2, c3⟩ | ⟨h, c1, c2⟩ | ⟨h, c1, c2⟩
  · subst h
    exact Or.inl (Or.inl ⟨Subset.refl _, by rw [sub_self, mul_zero, zero_add]; exact ex_same P Q hS hS' h1 h2 hD⟩)
  · refine Or.inr (Or.inr ⟨?_, Or.inl ⟨subset_compl_iff_disjoint_right.2 (disjoint_iff_inter_eq_empty.2 h3), by omega⟩⟩)
    by_contra hne
    exact ex_cross P Q hS hS' hT hT' h1 h2 one_pos (hh_not (by omega)) (hh_not (by omega)) (κ := β) (fun j => by rw [h3, FF_empty, add_zero]; exact le_two Q h4 j)
      (by rw [mul_one]; exact P.hi) (by omega)
  · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨?_, by omega⟩⟩)
    · by_contra hne
      exact ex_cross P Q hS hS' hT hT' h1 h2 one_pos (hh_not (by omega)) (hh_not (by omega)) (κ := β) (fun j => by rw [h3, FF_univ Q.toZer, zero_add]; exact le_two Q h4 j)
        (by rw [mul_one]; exact P.hi) (by omega)
    · intro x hx
      have : x ∈ S ∪ T := by rw [h3]; exact mem_univ x
      exact (mem_union.1 this).resolve_right (mem_compl.1 hx)
  · refine Or.inr (Or.inl ⟨c1, c2, h3, ?_⟩)
    by_contra hne
    exact ex_cross P Q hS hS' hT hT' h1 h2 hb (hh_two c1) (hh_two c2) (κ := 2) (fun j => by
      have := le_one Q (Or.inl h3) j; have := le_one Q (Or.inr h4) j; linarith) (two_cos P) (by omega)
  · exfalso
    refine ex_far P Q hS hS' hT hT' h1 h2 (κ := 0) (fun j => by rw [h3, h4, FF_empty, FF_univ Q.toZer, add_zero]) ?_ hD
    have e : hh β S = hh β T := by unfold hh; exact if_congr h5 rfl rfl
    have : 0 < hh β T := by unfold hh; split_ifs; exacts [hb, one_pos]
    rw [e]; nlinarith
  · exfalso
    by_cases c : S.card = 2
    · refine ex_far P Q hS hS' hT hT' h1 h2 (κ := 1) (fun j => by rw [h3, FF_empty, add_zero]; exact le_one Q (Or.inr h4) j) ?_ hD
      rw [hh_two c, hh_not (h5.1 c), one_mul, one_mul]; exact b_far P
    · have c' : T.card = 2 := by by_contra h; exact c (h5.2 h)
      refine ex_far P Q hT hT' hS hS' h2 h1 (κ := 1) (fun j => by rw [inter_comm, union_comm, h3, FF_empty, add_zero]; exact le_one Q (Or.inr h4) j) ?_ hD'
      rw [hh_two c', hh_not c, one_mul, one_mul]; exact b_far P
  · exfalso
    by_cases c : S.card = 2
    · refine ex_far P Q hS hS' hT hT' h1 h2 (κ := 1) (fun j => by rw [h4, FF_univ Q.toZer, zero_add]; exact le_one Q (Or.inl h3) j) ?_ hD
      rw [hh_two c, hh_not (h5.1 c), one_mul, one_mul]; exact b_far P
    · have c' : T.card = 2 := by by_contra h; exact c (h5.2 h)
      refine ex_far P Q hT hT' hS hS' h2 h1 (κ := 1) (fun j => by rw [inter_comm, union_comm, h4, FF_univ Q.toZer, zero_add]; exact le_one Q (Or.inl h3) j) ?_ hD'
      rw [hh_two c', hh_not c, one_mul, one_mul]; exact b_far P
  · exact Or.inl (Or.inl ⟨h, by rw [c1, c2]; have := ex_in' P Q h c1 c2 c3 h1 h2 hD; push_cast; linarith⟩)
  · exact Or.inl (Or.inr ⟨h, by rw [c1, c2]; have := ex_in' P Q h c1 c2 c3 h2 h1 hD'; rw [abs_sub_comm]; push_cast; linarith⟩)
  · exact Or.inl (Or.inl ⟨h, by rw [c1, c2]; have := ex_in'' P Q h c1 c2 c3 h1 h2 hD; push_cast; linarith⟩)
  · exact Or.inl (Or.inr ⟨h, by rw [c1, c2]; have := ex_in'' P Q h c1 c2 c3 h2 h1 hD'; rw [abs_sub_comm]; push_cast; linarith⟩)
  · exact Or.inl (Or.inl ⟨h, by rw [c1, c2]; push_cast; linarith⟩)
  · exact Or.inl (Or.inr ⟨h, by rw [c1, c2]; push_cast; linarith⟩)

include P in
/-- moving the phase by half turns -/
theorem FF_cpl (Q : Zer a b) (S : Finset Z4) (k j : ℤ) : FF t a b (cpl j S) (k - j * (4 * m + 2)) = FF t a b S k := by
  have e : 2 * ((k - j * (4 * m + 2) : ℤ) : ℝ) * t = 2 * k * t - j * Real.pi := by push_cast; linear_combination (-4 * (j : ℝ)) * P.ht
  have e1 : FF t a b S (k - j * (4 * m + 2)) = (-1) ^ j * FF t a b S k := by
    unfold FF wv; rw [e, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]; ring
  by_cases h : Even j
  · rw [cpl_even h, e1, h.neg_one_zpow, one_mul]
  · rw [cpl_odd h, FF_compl Q, e1, (Int.not_even_iff_odd.1 h).neg_one_zpow]; ring

theorem cpl_prop {S : Finset Z4} (h : S.Nonempty) (h' : S ≠ univ) (j : ℤ) : (cpl j S).Nonempty ∧ cpl j S ≠ univ ∧ hh β (cpl j S) = hh β S := by
  by_cases hj : Even j
  · rw [cpl_even hj]; exact ⟨h, h', rfl⟩
  · rw [cpl_odd hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [nonempty_iff_ne_empty]; intro e; exact h' (compl_eq_empty_iff _ |>.1 e)
    · intro e; exact h.ne_empty (compl_eq_univ_iff _ |>.1 e)
    · have := c_compl S; unfold hh; exact if_congr (by omega) rfl rfl

/-- **the pair table**: for some number `j` of half turns the sets are nested and the phases are near, or two crossing sets of two letters are a quarter turn away -/
def Tab (m : ℤ) (S T : Finset (ZMod (3 + 1))) (D : ℤ) : Prop :=
  ∃ j : ℤ, Near m S (cpl j T) (D - j * (4 * m + 2)) ∨ (S.card = 2 ∧ T.card = 2 ∧ (S ∩ T).card = 1 ∧ D - j * (4 * m + 2) = 2 * m + 1)

include P Q in
theorem tab {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {k l : ℤ} (h1 : FF t a b S k = hh β S) (h2 : FF t a b T l = hh β T) :
    Tab m S T (l - k) := by
  have hm := P.hm
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |l - j * (4 * m + 2) - k| ≤ 2 * m + 1 := by
    refine ⟨(l - k + (2 * m + 1)) / (4 * m + 2), abs_le.2 ?_⟩
    have e1 := Int.ediv_mul_le (l - k + (2 * m + 1)) (show (4 * m + 2 : ℤ) ≠ 0 by omega)
    have e2 := Int.lt_ediv_add_one_mul_self (l - k + (2 * m + 1)) (show (0 : ℤ) < 4 * m + 2 by omega)
    constructor <;> linarith
  obtain ⟨g1, g2, g3⟩ := cpl_prop (β := β) hT hT' j
  have hcc : ∀ j, cpl (j + 1) T = (cpl j T)ᶜ := fun j => by
    by_cases h : Even j
    · rw [cpl_even h, cpl_odd (by rw [Int.even_add_one, not_not]; exact h)]
    · rw [cpl_odd h, cpl_even (by rw [Int.even_add_one]; exact h), compl_compl]
  have hcc' : cpl (j - 1) T = (cpl j T)ᶜ := by rw [← compl_compl (cpl (j - 1) T), ← hcc, sub_add_cancel]
  have e : l - j * (4 * m + 2) - k = l - k - j * (4 * m + 2) := by ring
  rcases table P Q hS hS' g1 g2 h1 (l := l - j * (4 * m + 2)) (by rw [FF_cpl P Q.toZer, g3, h2]) hj with h | ⟨c1, c2, c3, h⟩ | ⟨h, h3⟩
  · exact ⟨j, Or.inl (e ▸ h)⟩
  · have c2' : T.card = 2 ∧ (S ∩ T).card = 1 := by
      by_cases hj : Even j
      · rw [cpl_even hj] at c2 c3; exact ⟨c2, c3⟩
      · rw [cpl_odd hj] at c2 c3
        have := c_compl T
        have h5 := card_inter_add_card_sdiff S T
        rw [show S ∩ Tᶜ = S \ T by ext x; simp] at c3
        exact ⟨by omega, by omega⟩
    rw [e] at h
    rcases le_total 0 (l - k - j * (4 * m + 2)) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact ⟨j, Or.inr ⟨c1, c2'.1, c2'.2, h⟩⟩
    · rw [abs_of_nonpos h0] at h
      exact ⟨j - 1, Or.inr ⟨c1, c2'.1, c2'.2, by linarith⟩⟩
  · rw [e] at h
    have hq : ∀ x : ℤ, |x| = 2 * m + 1 → (S ⊆ (cpl j T)ᶜ ∧ (cpl j T)ᶜ.card = S.card + 2 ∨ (cpl j T)ᶜ ⊆ S ∧ S.card = (cpl j T)ᶜ.card + 2) → Near m S (cpl j T)ᶜ x := by
      rintro x hx (⟨h4, h5⟩ | ⟨h4, h5⟩)
      · exact Or.inl ⟨h4, by rw [h5, hx]; push_cast; linarith⟩
      · exact Or.inr ⟨h4, by rw [h5, hx]; push_cast; linarith⟩
    rcases le_total 0 (l - k - j * (4 * m + 2)) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact ⟨j + 1, Or.inl (by rw [hcc]; exact hq _ (by rw [abs_of_nonpos (by linarith)]; linarith) h3)⟩
    · rw [abs_of_nonpos h0] at h
      exact ⟨j - 1, Or.inl (by rw [hcc']; exact hq _ (by rw [abs_of_nonneg (by linarith)]; linarith) h3)⟩

end Table
end A3POLY
