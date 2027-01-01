/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3polytable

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

/-! ### Two pairs of sets with the same sizes and the same size of the intersection -/

theorem two_sets {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A B S T : Finset α} (h1 : A.card = S.card) (h2 : B.card = T.card) (h3 : (A ∩ B).card = (S ∩ T).card) :
    ∃ σ : Equiv.Perm α, A.image σ = S ∧ B.image σ = T := by
  classical
  have key : ∀ A B : Finset α, (A \ B).card + (A ∩ B).card = A.card := fun A B => card_sdiff_add_card_inter A B
  have k1 := key A B; have k2 := key S T; have k3 := key B A; have k4 := key T S
  rw [inter_comm B A] at k3; rw [inter_comm T S] at k4
  let F : Finset α → Finset α → Fin 3 → Finset α := fun A B i => if i = 0 then A ∩ B else if i = 1 then A \ B else B \ A
  have hd : ∀ A B : Finset α, ∀ i j, i ≠ j → Disjoint (F A B i) (F A B j) := by
    intro A B i j hij
    rw [disjoint_left]
    fin_cases i <;> fin_cases j <;> simp [F] at hij ⊢ <;> tauto
  obtain ⟨f, hf, -, hf3⟩ := tree (univ : Finset (Fin 3)) (univ : Finset α) (univ : Finset α) (F A B) (F S T) rfl (fun _ _ => subset_univ _) (fun _ _ => subset_univ _)
    (fun i _ j _ => by
      by_cases h : i = j
      · subst h; exact Or.inl (Subset.refl _)
      · exact Or.inr (Or.inr (Or.inl (hd A B i j h))))
    (fun i _ j _ => by
      by_cases h : i = j
      · subst h; rw [inter_self, inter_self]
        fin_cases i
        · exact h3
        · change (A \ B).card = (S \ T).card; omega
        · change (B \ A).card = (T \ S).card; omega
      · rw [disjoint_iff_inter_eq_empty.1 (hd A B i j h), disjoint_iff_inter_eq_empty.1 (hd S T i j h)])
  have hinj : Function.Injective f := fun x y h => hf (by simp) (by simp) h
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
  · change A.image f = S
    have e : A = F A B 0 ∪ F A B 1 := by ext x; simp [F]; tauto
    rw [e, image_union, hf3 0 (mem_univ _), hf3 1 (mem_univ _)]; ext x; simp [F]; tauto
  · change B.image f = T
    have e : B = F A B 0 ∪ F A B 2 := by ext x; simp [F]; tauto
    rw [e, image_union, hf3 0 (mem_univ _), hf3 2 (mem_univ _)]; ext x; simp [F]; tauto

/-! ### Arcs of four letters -/

/-- the arc of `p` letters that begins at the residue `r` -/
def ac (r : ZMod (3 + 1)) (p : ℕ) : Finset (ZMod (3 + 1)) := (Finset.range p).image fun i : ℕ => r + (i : ZMod (3 + 1))

theorem arc_ac (a b : ℤ) (p : ℕ) (h : b = a + p) : arc 3 a b = ac (a : Z4) p := by
  subst h
  ext x
  unfold arc ac
  simp only [mem_image, mem_Ico, mem_range]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
    exact ⟨(c - a).toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + i, ⟨by omega, by omega⟩, by push_cast; ring⟩

theorem even_sub : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p.val ≤ p'.val → e.val ≤ p'.val - p.val →
    (ac r p ∩ ac (r - (e.val : Z4)) p').card = p.val ∧ (e.val ≠ p'.val - p.val → (r ∈ ac (r - (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r - (e.val : Z4)) p')) := by
  set_option maxRecDepth 1000000 in decide +kernel

theorem even_sup : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p'.val ≤ p.val → e.val ≤ p.val - p'.val →
    (ac r p ∩ ac (r + (e.val : Z4)) p').card = p'.val ∧ (e.val ≠ 0 → (r ∈ ac (r + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r + (e.val : Z4)) p')) := by
  set_option maxRecDepth 1000000 in decide +kernel

theorem odd_sub : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → p.val + p'.val ≤ 4 → e.val ≤ 4 - p.val - p'.val →
    (ac r p ∩ ac (r + (p.val : Z4) + (e.val : Z4)) p').card = 0 ∧ (e.val ≠ 0 → (r ∈ ac (r + (p.val : Z4) + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r + (p.val : Z4) + (e.val : Z4)) p')) := by
  set_option maxRecDepth 1000000 in decide +kernel

theorem odd_sup : ∀ (r : Z4) (p p' e : Fin 4), 1 ≤ p.val → 1 ≤ p'.val → 4 ≤ p.val + p'.val → e.val ≤ p.val + p'.val - 4 →
    (ac r p ∩ ac (r - (p'.val : Z4) + (e.val : Z4)) p').card = p.val + p'.val - 4 ∧
      (e.val ≠ 0 → (r ∈ ac (r - (p'.val : Z4) + (e.val : Z4)) p' ↔ r + (p.val : Z4) ∈ ac (r - (p'.val : Z4) + (e.val : Z4)) p')) := by
  set_option maxRecDepth 1000000 in decide +kernel

theorem cross_arc : ∀ r : Z4, (ac r 2 ∩ ac (r + 1) 2).card = 1 := by decide +kernel

/-- the comparison of two sets of letters in a mixed tight pair with the arcs of their places; `u` is the difference of the two sums of end points up to `j` half turns -/
theorem arcs_match {m : ℤ} (hm : 1 ≤ m) {S T : Finset Z4} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {a a' τ : ℤ}
    (hτ : τ = 2 * (a' - a) + T.card - S.card) (h0 : 0 ≤ τ) (h1 : τ ≤ 4 * m + 1) (h : Tab m S T (m * τ + 1)) :
    (S ∩ T).card = (ac (a : Z4) S.card ∩ ac (a' : Z4) T.card).card ∧
      (τ ≤ 4 ∨ ((a : Z4) ∈ ac (a' : Z4) T.card ↔ ((a + S.card : ℤ) : Z4) ∈ ac (a' : Z4) T.card)) := by
  have s1 := card_pos.2 hS
  have s2 := card_lt_card (ssubset_univ_iff.2 hS')
  have t1 := card_pos.2 hT
  have t2 := card_lt_card (ssubset_univ_iff.2 hT')
  rw [card_univ, ZMod.card] at s2 t2
  obtain ⟨p, hp⟩ : ∃ p : Fin 4, p.val = S.card := ⟨⟨S.card, by omega⟩, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p : Fin 4, p.val = T.card := ⟨⟨T.card, by omega⟩, rfl⟩
  have four : ((4 : ℤ) : Z4) = 0 := by decide
  -- the inequality for nested sets
  have nest : ∀ {j q : ℤ}, |m * τ + 1 - j * (4 * m + 2)| ≤ m * q + 1 → 0 ≤ q → q ≤ 2 → (τ - q) % 2 = 0 → -q ≤ τ - 4 * j ∧ τ - 4 * j ≤ q ∧ (τ - 4 * j = -q → τ ≤ 4) := by
    intro j q hb hq0 hq2 hpar
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    have c1 : m * (τ - 4 * j - q) ≤ 2 * j := by linarith
    have c2 : 2 * j - 2 ≤ m * (τ - 4 * j + q) := by linarith
    have d1 : τ - 4 * j ≤ q := by
      by_contra hc
      have : 2 ≤ τ - 4 * j - q := by omega
      have : m * 2 ≤ m * (τ - 4 * j - q) := mul_le_mul_of_nonneg_left this (by omega)
      omega
    have d2 : -q ≤ τ - 4 * j := by
      by_contra hc
      have : τ - 4 * j + q ≤ -2 := by omega
      have : m * (τ - 4 * j + q) ≤ m * (-2) := mul_le_mul_of_nonneg_left this (by omega)
      omega
    refine ⟨d2, d1, fun e => ?_⟩
    rw [e, show -q + q = 0 by ring, mul_zero] at c2
    omega
  have hcc := c_compl T
  obtain ⟨j, hj | ⟨c1, c2, c3, hj⟩⟩ := h
  · by_cases ev : Even j
    · obtain ⟨i, hi⟩ := ev
      rw [show cpl j T = T from cpl_even ⟨i, hi⟩ T] at hj
      rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a + 4 * i - a' := ⟨⟨(a + 4 * i - a').toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) - (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he]; push_cast
          linear_combination (i : Z4) * four
        have k := even_sub (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [hp, hp', ← hr] at k
        refine ⟨by rw [k.1, inter_eq_left.2 h2], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i := ⟨⟨(a' - a - 4 * i).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he]; push_cast
          linear_combination (i : Z4) * four
        have k := even_sup (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [hp, hp', ← hr] at k
        refine ⟨by rw [k.1, inter_eq_right.2 h2], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
    · obtain ⟨i, hi⟩ := Int.not_even_iff_odd.1 ev
      rw [show cpl j T = Tᶜ from cpl_odd ev T] at hj
      rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have hle := card_le_card h2
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i - S.card := ⟨⟨(a' - a - 4 * i - S.card).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) + (p.val : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he, hp]; push_cast
          linear_combination (i : Z4) * four
        have k := odd_sub (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [← hr, hp, hp'] at k
        refine ⟨by rw [k.1, disjoint_iff_inter_eq_empty.1 (subset_compl_iff_disjoint_right.1 h2), card_empty], ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
      · have hle := card_le_card h2
        have hun : S ∪ T = univ := by
          ext x; simp only [mem_union, mem_univ, iff_true]
          by_cases hx : x ∈ T
          · exact Or.inr hx
          · exact Or.inl (h2 (mem_compl.2 hx))
        have hcu := card_union_add_card_inter S T
        rw [hun, card_univ, ZMod.card] at hcu
        obtain ⟨d1, d2, d3⟩ := nest h3 (by omega) (by omega) (by omega)
        obtain ⟨e, he⟩ : ∃ e : Fin 4, (e.val : ℤ) = a' - a - 4 * i - 4 + T.card := ⟨⟨(a' - a - 4 * i - 4 + T.card).toNat, by omega⟩, by simp only; omega⟩
        have hr : (a' : Z4) = (a : Z4) - (p'.val : Z4) + (e.val : Z4) := by
          rw [← Int.cast_natCast e.val, he, hp']; push_cast
          linear_combination ((i : Z4) + 1) * four
        have k := odd_sup (a : Z4) p p' e (by omega) (by omega) (by omega) (by omega)
        rw [← hr, hp, hp'] at k
        refine ⟨by rw [k.1]; omega, ?_⟩
        by_cases h5 : τ ≤ 4
        · exact Or.inl h5
        · right; push_cast; exact k.2 fun h6 => h5 (d3 (by omega))
  · have e1 : m * (τ - 2 - 4 * j) = 2 * j := by linarith
    have e2 : τ - 2 - 4 * j = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : m * (τ - 2 - 4 * j) ≤ m * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : m * 2 ≤ m * (τ - 2 - 4 * j) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rw [e2, mul_zero] at e1
    have hr : (a' : Z4) = (a : Z4) + 1 := by rw [show a' = a + 1 by omega]; push_cast; ring
    refine ⟨?_, Or.inl (by omega)⟩
    rw [c1, c2, hr, cross_arc, c3]

/-- a tight pair of two different rays of one copy is a pair of the pair rule -/
theorem rule_of_tab {m : ℕ} (hm : 1 ≤ m) {S T : Finset Z4} {c t t' : ℤ} (h1 : (t - c - ((S.card : ℤ) - 1)) % 2 = 0) (h2 : (t' - c - ((T.card : ℤ) - 1)) % 2 = 0)
    (h : Tab m S T (m * t' - m * t)) (hne : ∀ j : ℤ, S = cpl j T → (m : ℤ) * (t' - t) ≠ j * (4 * m + 2)) : Rule 3 m S T t t' := by
  have hcc := c_compl T
  have hcp : ∀ j : ℤ, (((cpl j T).card : ℤ) - T.card) % 2 = 0 := fun j => by
    by_cases h : Even j
    · rw [cpl_even h]; omega
    · rw [cpl_odd h]; omega
  have cut : ∀ {j q : ℤ}, |(m : ℤ) * t' - m * t - j * (4 * m + 2)| ≤ m * q + 1 → (t' - t - q) % 2 = 0 → |(m : ℤ) * (t' - t) - j * (4 * m + 2)| ≤ m * q := by
    intro j q hb hpar
    obtain ⟨i, hi⟩ : ∃ i, t' - t = q + 2 * i := ⟨(t' - t - q) / 2, by omega⟩
    have e : (m : ℤ) * t' - m * t - j * (4 * m + 2) = m * q + 2 * (m * i - j * (2 * m + 1)) := by
      linear_combination (m : ℤ) * hi
    have e' : (m : ℤ) * (t' - t) - j * (4 * m + 2) = m * q + 2 * (m * i - j * (2 * m + 1)) := by linear_combination (m : ℤ) * hi
    rw [e] at hb; rw [e']
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    generalize (m : ℤ) * q = x at *
    generalize (m : ℤ) * i - j * (2 * m + 1) = y at *
    exact abs_le.2 ⟨by omega, by omega⟩
  obtain ⟨j, hj | ⟨c1, c2, c3, hj⟩⟩ := h
  · have hp := hcp j
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 := cut h4 (by omega)
      refine ⟨j, Or.inl ⟨h3.ssubset_of_ne fun e => hne j e ?_, by convert h5 using 3; push_cast; ring⟩⟩
      rw [← e, sub_self, mul_zero] at h5
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
    · have h5 := cut h4 (by omega)
      refine ⟨j, Or.inr ⟨h3.ssubset_of_ne fun e => hne j e.symm ?_, by convert h5 using 3; push_cast; ring⟩⟩
      rw [e, sub_self, mul_zero] at h5
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h5)
  · exfalso
    obtain ⟨i, hi⟩ : ∃ i, t' - t = 2 * i := ⟨(t' - t) / 2, by omega⟩
    have e : 2 * ((m : ℤ) * i - j * (2 * m + 1) - m) = 1 := by linear_combination hj - (m : ℤ) * hi
    omega

end A3POLY
