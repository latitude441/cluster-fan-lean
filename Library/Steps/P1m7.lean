/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1m6

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C53

open F1 F16 FUSS P1OF

open Classical in
/-- The `h`-polynomial of a finite complex given by the finite set of its faces (the empty face included), for facets of
`n` vertices (the earlier paper on shellings, proof of Corollary 5.3, as in the proof of Proposition 3.6):
`h(X; q) = ∑_φ q^{|φ|} (1 - q)^{n - |φ|}`, the sum over the faces `φ`. -/
noncomputable def hPoly {V : Type} (faces : Finset (Finset V)) (n : ℕ) : Polynomial ℤ :=
  ∑ F ∈ faces, Polynomial.X ^ F.card * (1 - Polynomial.X) ^ (n - F.card)

open Classical in
/-- **Corollary 5.3 of the earlier paper on shellings, first assertion (Boolean interval decomposition).** With the order of Theorem 5.1 (A)
(a listing `(Cs i, zs i)`, `i < N`, of the facets `[C, z]` by the length of `z` and then LEX), the faces of `CPF^(m)(W)`,
the empty face included, are the disjoint union over the facets `[Cs i, zs i]` of the Boolean intervals from
`[T(Cs i, zs i), zs i]` to `[Cs i, zs i]`: (1) every face of every interval is a face; (2) every face lies in some interval;
(3) two intervals share no face (the same face from `(i, f)` and `(j, g)` forces `i = j` and `f = g`); and
(4) `h(CPF^(m)(W); q) = ∑_{[C, z]} q^{|T(C, z)|}`, with `n = |B|` vertices in a facet. -/
def COR53 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        (∀ i < N, ∀ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i → pf χ f (zs i) ∈ cpfL cs χ m) ∧
        (∀ S ∈ cpfL cs χ m, ∃ i < N, ∃ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f ∧ f ⊆ Cs i ∧ S = pf χ f (zs i)) ∧
        (∀ i < N, ∀ j < N, ∀ f g, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i →
          Tset cs χ m ρ (Cs j) (zs j) ⊆ g → g ⊆ Cs j → pf χ f (zs i) = pf χ g (zs j) → i = j ∧ f = g) ∧
        hPoly (cpfL cs χ m) (Fintype.card B) =
          ∑ i ∈ Finset.range N, Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card

end P1C53

namespace P1MIN7

open F1 F16 FUSS P1OF

theorem cor53_proved : P1C53.COR53 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL
  classical
  obtain ⟨hA, hcov⟩ := P1MIN6.thm51a_proved B W M cs hirr χ m hm ρ hρ N Cs zs hL
  have hTC : ∀ i, Tset cs χ m ρ (Cs i) (zs i) ⊆ Cs i := fun i => P1F5.Tset_sub cs χ m ρ (Cs i) (zs i)
  have hnew : ∀ i < N, ∀ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i →
      pf χ f (zs i) ∈ cpfL cs χ m ∧ ∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j) := by
    intro i hi f hT hf
    exact ((hA i hi).2.2 (pf χ f (zs i)) ((P1F5.pf_sub_iff χ f (Cs i) (zs i)).2 hf)).2
      ((P1F5.pf_sub_iff χ _ f (zs i)).2 hT)
  have h1 : ∀ i < N, ∀ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i → pf χ f (zs i) ∈ cpfL cs χ m :=
    fun i hi f hT hf => (hnew i hi f hT hf).1
  have h2 : ∀ S ∈ cpfL cs χ m, ∃ i < N, ∃ f, Tset cs χ m ρ (Cs i) (zs i) ⊆ f ∧ f ⊆ Cs i ∧ S = pf χ f (zs i) := by
    intro S hS
    have hex : ∃ i, i < N ∧ S ⊆ pf χ (Cs i) (zs i) := by
      obtain ⟨i, hi, h⟩ := hcov S hS
      exact ⟨i, hi, h⟩
    obtain ⟨i, hi, hmin⟩ : ∃ i, (i < N ∧ S ⊆ pf χ (Cs i) (zs i)) ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (zs j) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj h => Nat.find_min hex hj ⟨lt_trans hj (Nat.find_spec hex).1, h⟩⟩
    obtain ⟨f, hf, hfS⟩ := P1F5.sub_pf χ (Cs i) (zs i) S hi.2
    have hT := ((hA _ hi.1).2.2 S hi.2).1 ⟨hS, hmin⟩
    rw [← hfS, P1F5.pf_sub_iff] at hT
    exact ⟨i, hi.1, f, hT, hf, hfS.symm⟩
  have h3 : ∀ i < N, ∀ j < N, ∀ f g, Tset cs χ m ρ (Cs i) (zs i) ⊆ f → f ⊆ Cs i →
      Tset cs χ m ρ (Cs j) (zs j) ⊆ g → g ⊆ Cs j → pf χ f (zs i) = pf χ g (zs j) → i = j ∧ f = g := by
    intro i hi j hj f g hTf hf hTg hg he
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exfalso
        apply (hnew j hj g hTg hg).2 i h
        rw [← he]
        exact (P1F5.pf_sub_iff χ f (Cs i) (zs i)).2 hf
      · exact h
      · exfalso
        apply (hnew i hi f hTf hf).2 j h
        rw [he]
        exact (P1F5.pf_sub_iff χ g (Cs j) (zs j)).2 hg
    subst hij
    exact ⟨rfl, Finset.Subset.antisymm ((P1F5.pf_sub_iff χ f g (zs i)).1 he.subset)
      ((P1F5.pf_sub_iff χ g f (zs i)).1 he.symm.subset)⟩
  have hU : cpfL cs χ m = (Finset.range N).biUnion (fun i =>
      (((Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f)).image (fun f => pf χ f (zs i)))) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hS
      obtain ⟨i, hi, f, hT, hf, rfl⟩ := h2 S hS
      exact ⟨i, hi, f, ⟨hf, hT⟩, rfl⟩
    · rintro ⟨i, hi, f, ⟨hf, hT⟩, rfl⟩
      exact h1 i hi f hT hf
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range N) (fun i =>
      (((Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f)).image (fun f => pf χ f (zs i)))) := by
    intro i hi j hj hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hSi hSj
    obtain ⟨f, ⟨hf, hT⟩, rfl⟩ := hSi
    obtain ⟨g, ⟨hg, hTg⟩, he⟩ := hSj
    exact hij (h3 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) f g hT hf hTg hg he.symm).1
  have hXX : (Polynomial.X : Polynomial ℤ) + (1 - Polynomial.X) = 1 := by ring
  have hinner : ∀ i < N, ∑ f ∈ (Cs i).powerset.filter (fun f => Tset cs χ m ρ (Cs i) (zs i) ⊆ f),
      (Polynomial.X : Polynomial ℤ) ^ f.card * (1 - Polynomial.X) ^ (Fintype.card B - f.card) =
      Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card := by
    intro i hi
    have hTC' := hTC i
    have hcard : (Cs i).card = Fintype.card B := (hL.1 i hi).2
    generalize Tset cs χ m ρ (Cs i) (zs i) = T at hTC' ⊢
    generalize Cs i = C at hTC' hcard ⊢
    have hset : C.powerset.filter (fun f => T ⊆ f) = (C \ T).powerset.image (fun t => T ∪ t) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hf, hT⟩
        exact ⟨f \ T, Finset.sdiff_subset_sdiff hf (Finset.Subset.refl T), Finset.union_sdiff_of_subset hT⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Finset.union_subset hTC' (fun x hx => (Finset.mem_sdiff.1 (ht hx)).1), Finset.subset_union_left⟩
    have hinj : Set.InjOn (fun t => T ∪ t) ↑((C \ T).powerset) := by
      intro s hs t ht he
      have hs1 : s ⊆ C \ T := Finset.mem_powerset.1 hs
      have ht1 : t ⊆ C \ T := Finset.mem_powerset.1 ht
      have hs' : Disjoint T s := Finset.disjoint_of_subset_right hs1 Finset.disjoint_sdiff
      have ht' : Disjoint T t := Finset.disjoint_of_subset_right ht1 Finset.disjoint_sdiff
      have h := congrArg (fun u => u \ T) he
      simp only at h
      rwa [Finset.union_sdiff_cancel_left hs', Finset.union_sdiff_cancel_left ht'] at h
    rw [hset, Finset.sum_image hinj]
    have hsd := Finset.card_sdiff_add_card_eq_card hTC'
    have hprod := Finset.prod_add (fun _ => (Polynomial.X : Polynomial ℤ)) (fun _ => 1 - Polynomial.X) (C \ T)
    simp only [hXX, Finset.prod_const_one, Finset.prod_const] at hprod
    calc ∑ t ∈ (C \ T).powerset,
          (Polynomial.X : Polynomial ℤ) ^ (T ∪ t).card * (1 - Polynomial.X) ^ (Fintype.card B - (T ∪ t).card)
        = ∑ t ∈ (C \ T).powerset,
          Polynomial.X ^ T.card * (Polynomial.X ^ t.card * (1 - Polynomial.X) ^ ((C \ T) \ t).card) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht1 : t ⊆ C \ T := Finset.mem_powerset.1 ht
          have hdis : Disjoint T t := Finset.disjoint_of_subset_right ht1 Finset.disjoint_sdiff
          have hu := Finset.card_union_of_disjoint hdis
          have h2 := Finset.card_sdiff_add_card_eq_card ht1
          have he : Fintype.card B - (T.card + t.card) = ((C \ T) \ t).card := by omega
          rw [hu, pow_add, mul_assoc, he]
      _ = Polynomial.X ^ T.card := by rw [← Finset.mul_sum, ← hprod, mul_one]
  have h4 : P1C53.hPoly (cpfL cs χ m) (Fintype.card B) =
      ∑ i ∈ Finset.range N, Polynomial.X ^ (Tset cs χ m ρ (Cs i) (zs i)).card := by
    unfold P1C53.hPoly
    rw [hU, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_image]
    · simp only [P1F5.pf_card]
      exact hinner i (Finset.mem_range.1 hi)
    · intro f hf g hg he
      exact Finset.Subset.antisymm ((P1F5.pf_sub_iff χ f g (zs i)).1 he.subset)
        ((P1F5.pf_sub_iff χ g f (zs i)).1 he.symm.subset)
  exact ⟨h1, h2, h3, h4⟩

end P1MIN7
