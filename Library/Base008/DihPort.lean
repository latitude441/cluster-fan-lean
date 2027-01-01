/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Parts of this file are changed copies from the Tau Ceti project (github.com/TauCetiProject/TauCeti), under the Apache License 2.0,
Copyright (c) 2026 The Tau Ceti contributors. -/
-- `wordProd_alternatingWord_eq_of_mem_parabolic_pair` and `length_le_of_isLeftDescent_pair` are omitted).  Proofs

module

public import Library.Base002.CoxParabolicPort

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F8.Dih.Port

open CoxeterSystem F2.CoxParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "π " => cs.wordProd
local prefix:100 "ℓ " => cs.length

/-! ### Words in two letters -/

/-- The inductive core of `eq_alternatingWord_of_forall_mem_pair`, with the length
of the word made explicit so that the induction may exchange the two letters. -/
private theorem eq_alternatingWord_aux :
    ∀ (n : ℕ) (i i' : B) (ω : List B), ω.length = n → (∀ j ∈ ω, j = i ∨ j = i') →
      ω.IsChain (· ≠ ·) → (∀ j ∈ ω.getLast?, j = i') → ω = alternatingWord i i' n := by
  intro n
  induction n with
  | zero =>
      intro i i' ω hlen _ _ _
      rw [List.length_eq_zero_iff] at hlen
      simp [hlen, alternatingWord]
  | succ n ih =>
      intro i i' ω hlen hmem hchain hlast
      obtain rfl | ⟨σ, a, rfl⟩ := List.eq_nil_or_concat' ω
      · simp at hlen
      have ha : i' = a := (hlast a (by simp)).symm
      subst ha
      have hσlen : σ.length = n := by simpa using hlen
      obtain ⟨hσchain, -, hjoin⟩ := List.isChain_append.mp hchain
      have hσ : σ = alternatingWord i' i n := by
        refine ih i' i σ hσlen (fun j hj => (hmem j (by simp [hj])).symm) hσchain ?_
        intro j hj
        have hjne : j ≠ i' := hjoin j hj i' (by simp)
        have hjmem : j ∈ σ := List.mem_of_mem_getLast? hj
        exact (hmem j (by simp [hjmem])).resolve_right hjne
      rw [alternatingWord_succ, hσ]
      simp

/-- **A list in two letters with no adjacent repetition is an alternating word.** If every letter
of `ω` is `i` or `i'`, no two adjacent letters are equal, and the last letter is `i'`, then `ω` is
the alternating word of its own length ending in `i'`. -/
theorem eq_alternatingWord_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·))
    (hlast : ∀ j ∈ ω.getLast?, j = i') : ω = alternatingWord i i' ω.length :=
  eq_alternatingWord_aux ω.length i i' ω rfl hmem hchain hlast

/-- **A list in two letters with no adjacent repetition is one of the two alternating words of its
length.** Which of the two it is, is decided by its last letter. -/
theorem eq_alternatingWord_or_of_forall_mem_pair {i i' : B} {ω : List B}
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') (hchain : ω.IsChain (· ≠ ·)) :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length := by
  rcases hgl : ω.getLast? with - | a
  · have hnil : ω = [] := List.getLast?_eq_none_iff.mp hgl
    subst hnil
    exact Or.inl (by simp [alternatingWord])
  · have hamem : a ∈ ω.getLast? := by simp [hgl]
    have hlast : ∀ j ∈ ω.getLast?, j = a := by
      intro j hj
      rw [hgl, Option.mem_some_iff] at hj
      exact hj.symm
    rcases hmem a (List.mem_of_mem_getLast? hamem) with rfl | rfl
    · exact Or.inr (eq_alternatingWord_of_forall_mem_pair (fun j hj => (hmem j hj).symm) hchain
        hlast)
    · exact Or.inl (eq_alternatingWord_of_forall_mem_pair hmem hchain hlast)

/-! ### Elements of a rank-two standard parabolic subgroup -/

/-- A reduced word all of whose letters are `i` or `i'` is one of the two alternating words of its
length. -/
theorem eq_alternatingWord_or_of_isReduced {i i' : B} {ω : List B} (hω : cs.IsReduced ω)
    (hmem : ∀ j ∈ ω, j = i ∨ j = i') :
    ω = alternatingWord i i' ω.length ∨ ω = alternatingWord i' i ω.length :=
  eq_alternatingWord_or_of_forall_mem_pair hmem (F2.CoxParabolic.IsReduced.isChain_ne hω)

/-- **The two alternating words of length `m` differ by the `m`-th power of the rotation.** The
word alternating between `i` and `i'` and ending with `i'` is the word ending with `i` followed by
`(s i * s i') ^ m`. -/
theorem wordProd_alternatingWord_eq_mul_pow (i i' : B) (m : ℕ) :
    π (alternatingWord i i' m) = π (alternatingWord i' i m) * (s i * s i') ^ m := by
  induction m generalizing i i' with
  | zero => simp [alternatingWord]
  | succ m ih =>
    -- Conjugating by `s i'` carries the rotation `s i * s i'` to its inverse `s i' * s i`.
    have hsemi : SemiconjBy (s i') ((s i * s i') ^ m) ((s i' * s i) ^ m) :=
      SemiconjBy.pow_right (by simp only [SemiconjBy, mul_assoc]) m
    simp only [alternatingWord_succ, wordProd_concat, ih i' i, pow_succ', mul_assoc,
      simple_mul_simple_cancel_left, hsemi.eq]

/-- **The two alternating words of length `m` have the same product exactly when the rotation
`s i * s i'` is killed by `m`.** This is the dihedral arithmetic of a rank-two parabolic
subgroup. -/
theorem wordProd_alternatingWord_eq_comm_iff (i i' : B) (m : ℕ) :
    π (alternatingWord i i' m) = π (alternatingWord i' i m) ↔ (s i * s i') ^ m = 1 := by
  rw [wordProd_alternatingWord_eq_mul_pow cs, mul_eq_left]

/-- **The products of the alternating words repeat with period twice the order of the rotation
`s i * s i'`.** Only `(s i * s i') ^ n = 1` is used, so the period may be read off any exponent
killing the rotation. -/
theorem wordProd_alternatingWord_add_two_mul (i i' : B) {n : ℕ} (hn : (s i * s i') ^ n = 1)
    (m : ℕ) : π (alternatingWord i i' (m + 2 * n)) = π (alternatingWord i i' m) := by
  have hpar : Even (m + 2 * n) ↔ Even m := by
    simp only [Nat.even_iff]
    omega
  have hhalf : (m + 2 * n) / 2 = m / 2 + n := by omega
  rw [cs.prod_alternatingWord_eq_mul_pow, cs.prod_alternatingWord_eq_mul_pow, hhalf, pow_add, hn,
    mul_one]
  simp only [hpar]

/-! ### Two left descents -/

/-- **An element of a rank-two standard parabolic subgroup with two distinct left descents is
spelled by both alternating words of its length.** The two descents produce two reduced words with
different first letters, and the two alternating words of that length are the only candidates. -/
theorem wordProd_alternatingWord_eq_of_isLeftDescent_pair {i i' : B} (hne : i ≠ i') {w : W}
    (hw : w ∈ parabolic cs {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    π (alternatingWord i i' (ℓ w)) = w ∧ π (alternatingWord i' i (ℓ w)) = w := by
  -- a reduced word for `w` beginning with a given left descent, with letters in `{i, i'}`
  have key : ∀ j : B, j ∈ ({i, i'} : Set B) → cs.IsLeftDescent w j →
      ∃ ω : List B, cs.IsReduced ω ∧ (∀ a ∈ ω, a = i ∨ a = i') ∧ π ω = w ∧
        ω.length = ℓ w ∧ ω.head? = some j := by
    intro j hj hdj
    have hmem : s j * w ∈ parabolic cs {i, i'} :=
      mul_mem (simple_mem_parabolic_of_isLeftDescent cs hw hdj) hw
    obtain ⟨ω, hred, hωJ, hprod⟩ := exists_isReduced_wordProd_eq_of_mem_parabolic cs hmem
    have hredj : cs.IsReduced (j :: ω) := isReduced_cons_of_isLeftDescent cs hdj hred hprod
    have hwprod : π (j :: ω) = w := by
      rw [cs.wordProd_cons, hprod, cs.simple_mul_simple_cancel_left]
    refine ⟨j :: ω, hredj, ?_, hwprod, ?_, rfl⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa using hj
      · simpa using hωJ a ha
    · rw [← hwprod, hredj.eq]
  obtain ⟨ω, hredω, hmemω, hprodω, hlenω, hheadω⟩ := key i (by simp) hd
  obtain ⟨ω', hredω', hmemω', hprodω', hlenω', hheadω'⟩ := key i' (by simp) hd'
  have hωne : ω ≠ ω' := fun h => hne (by rw [← Option.some_inj, ← hheadω, h, hheadω'])
  have hA := eq_alternatingWord_or_of_isReduced cs hredω hmemω
  have hB := eq_alternatingWord_or_of_isReduced cs hredω' hmemω'
  rw [hlenω] at hA
  rw [hlenω'] at hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (hA.trans hB.symm) hωne
  · exact ⟨hA ▸ hprodω, hB ▸ hprodω'⟩
  · exact ⟨hB ▸ hprodω', hA ▸ hprodω⟩
  · exact absurd (hA.trans hB.symm) hωne

/-- The rotation `s i * s i'` is killed by the length of an element of `parabolic cs {i, i'}` with
two distinct left descents. -/
theorem pow_length_eq_one_of_isLeftDescent_pair {i i' : B} (hne : i ≠ i') {w : W}
    (hw : w ∈ parabolic cs {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    (s i * s i') ^ (ℓ w) = 1 := by
  obtain ⟨h, h'⟩ := wordProd_alternatingWord_eq_of_isLeftDescent_pair cs hne hw hd hd'
  exact (wordProd_alternatingWord_eq_comm_iff cs i i' (ℓ w)).mp (by rw [h, h'])

/-- **An element of `parabolic cs {i, i'}` with two distinct left descents has length exactly the
order of the rotation `s i * s i'`.** The order divides the length by
`pow_length_eq_one_of_isLeftDescent_pair`; were the length at least twice the order,
the periodicity of the alternating words would spell `w` by a strictly shorter word. -/
theorem length_eq_orderOf_of_isLeftDescent_pair {i i' : B} (hne : i ≠ i') {w : W}
    (hw : w ∈ parabolic cs {i, i'}) (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ℓ w = orderOf (s i * s i') := by
  have hpos : 0 < ℓ w := by
    have := cs.isLeftDescent_iff.mp hd
    omega
  have hdvd : orderOf (s i * s i') ∣ ℓ w :=
    orderOf_dvd_of_pow_eq_one (pow_length_eq_one_of_isLeftDescent_pair cs hne hw hd hd')
  have hne0 : orderOf (s i * s i') ≠ 0 := by
    rintro h0
    rw [h0, zero_dvd_iff] at hdvd
    omega
  refine Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd ?_
  rcases Nat.lt_or_ge (ℓ w) (2 * orderOf (s i * s i')) with hlt | hge
  · exact hlt
  -- a length at least twice the order would leave a strictly shorter word spelling `w`
  have hA := (wordProd_alternatingWord_eq_of_isLeftDescent_pair cs hne hw hd hd').1
  have hper := wordProd_alternatingWord_add_two_mul cs i i' (pow_orderOf_eq_one (s i * s i'))
    (ℓ w - 2 * orderOf (s i * s i'))
  have hsub : ℓ w - 2 * orderOf (s i * s i') + 2 * orderOf (s i * s i') = ℓ w := by omega
  rw [hsub] at hper
  have hle := cs.length_wordProd_le (alternatingWord i i' (ℓ w - 2 * orderOf (s i * s i')))
  rw [hper.symm.trans hA, length_alternatingWord] at hle
  omega

/-- **The rank-two parabolic factor of an element with two distinct left descents inherits both
descents.** The factorization is the one of `existsUnique_mem_parabolic_mul`, whose
lengths add. -/
theorem exists_mem_parabolic_pair_mul_of_isLeftDescent_pair {i i' : B} {w : W}
    (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ∃ x v : W, x ∈ parabolic cs {i, i'} ∧ cs.IsLeftDescent x i ∧ cs.IsLeftDescent x i' ∧
      w = x * v ∧ ℓ w = ℓ x + ℓ v := by
  obtain ⟨⟨x, v⟩, ⟨hx, hv, rfl⟩, -⟩ := existsUnique_mem_parabolic_mul cs {i, i'} w
  have hadd : ∀ y ∈ parabolic cs ({i, i'} : Set B), ℓ (y * v) = ℓ y + ℓ v := fun y hy =>
    length_mul_of_forall_not_isLeftDescent cs hy hv
  have hdesc : ∀ j : B, j ∈ ({i, i'} : Set B) → cs.IsLeftDescent (x * v) j →
      cs.IsLeftDescent x j := by
    intro j hj hdj
    have hsx : s j * x ∈ parabolic cs ({i, i'} : Set B) :=
      mul_mem (simple_mem_parabolic cs hj) hx
    have h₁ : ℓ (s j * (x * v)) = ℓ (s j * x) + ℓ v := by
      rw [← mul_assoc]; exact hadd _ hsx
    rw [IsLeftDescent, h₁, hadd x hx] at hdj
    rw [IsLeftDescent]
    omega
  exact ⟨x, v, hx, hdesc i (by simp) hd, hdesc i' (by simp) hd', rfl, hadd x hx⟩

/-- **Tits' lemma.** If `i ≠ i'` are both left descents of `w`, then `w` splits as a rank-two
parabolic factor times a remainder, the lengths adding, and the parabolic factor is spelled by
*both* alternating words of length `orderOf (s i * s i')`. -/
theorem exists_wordProd_alternatingWord_mul_of_isLeftDescent_pair {i i' : B} (hne : i ≠ i')
    {w : W} (hd : cs.IsLeftDescent w i) (hd' : cs.IsLeftDescent w i') :
    ∃ v : W, 0 < orderOf (s i * s i') ∧
      w = π (alternatingWord i i' (orderOf (s i * s i'))) * v ∧
      w = π (alternatingWord i' i (orderOf (s i * s i'))) * v ∧
      ℓ w = orderOf (s i * s i') + ℓ v := by
  obtain ⟨x, v, hx, hdx, hdx', rfl, hlen⟩ :=
    exists_mem_parabolic_pair_mul_of_isLeftDescent_pair cs hd hd'
  obtain ⟨h, h'⟩ := wordProd_alternatingWord_eq_of_isLeftDescent_pair cs hne hx hdx hdx'
  have hpos : 0 < ℓ x := by
    have := cs.isLeftDescent_iff.mp hdx
    omega
  rw [length_eq_orderOf_of_isLeftDescent_pair cs hne hx hdx hdx'] at h h' hpos hlen
  exact ⟨v, hpos, by rw [h], by rw [h'], hlen⟩

end F8.Dih.Port
