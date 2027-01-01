/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Base002.Basic
public import Library.Steps.P1fc1p
public import Library.Steps.P1l43a
public import Library.Base002.JoinLinks
public import Library.Base002.JoinChain
public import Library.Base002.CsContract

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1L22J

open F1 F2 F16 FUSS P1OF

/-- Adjacency in the Coxeter graph restricted to the nodes other than `i`. -/
def offAdj {B : Type} (M : CoxeterMatrix B) (i : B) (j k : B) : Prop :=
  j ≠ i ∧ k ≠ i ∧ (coxeterGraph M).Adj j k

/-- The supports of `x` and `y` lie in different components of the Coxeter graph on the nodes other than `i`: no node of
`supp x` is joined to a node of `supp y` by a path avoiding `i`. -/
def SepOff {B : Type} (M : CoxeterMatrix B) (i : B) (x y : B →₀ ℝ) : Prop :=
  ∀ j k : B, x j ≠ 0 → y k ≠ 0 → ¬ Relation.ReflTransGen (offAdj M i) j k

open Classical in
/-- The link of the label `-α_i` (colour 1) in the `m`-cluster complex `gammaP`. -/
noncomputable def linkNeg {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (i : B) : Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (gammaP χ m).filter fun f => (-simpleRoot i, 1) ∉ f ∧ insert (-simpleRoot i, 1) f ∈ gammaP χ m

/-- (A) Labels of different components are compatible, and the link of `-α_i` is the join of the complexes of the components. -/
def JOIN_LINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    F26.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ i : B,
      (∀ x ∈ labelsM cs m, ∀ y ∈ labelsM cs m, x.1 i = 0 → y.1 i = 0 → SepOff M i x.1 y.1 → CompatP χ m x y) ∧
      (∀ f : Finset ((B →₀ ℝ) × ℕ), f ∈ linkNeg χ m i ↔
        (∀ x ∈ f, x ∈ labelsM cs m ∧ x.1 i = 0 ∧ x ≠ (-simpleRoot i, 1)) ∧
        ∀ x ∈ f, ∀ y ∈ f, x ≠ y → ¬ SepOff M i x.1 y.1 → CompatP χ m x y)

/-- (B) The facets of a join are the unions of facets of its factors. -/
def JOIN_FACETS : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')),
    IsComplex K → IsComplex L →
      facets (F2.join K L) = (facets K ×ˢ facets L).image (fun p => F2.joinFace p.1 p.2)

/-- (C) A ridge of a join is a ridge of one factor with a facet of the other. -/
def JOIN_RIDGES : Prop :=
  ∀ (V : Type) [LinearOrder V] (V' : Type) [LinearOrder V'] (K : Finset (Finset V)) (L : Finset (Finset V')),
    IsComplex K → IsComplex L → IsPure K → IsPure L → 0 ≤ dim K → 0 ≤ dim L →
      ∀ (s : Finset V) (t : Finset V'),
        (F2.joinFace s t ∈ F2.join K L ∧ ((F2.joinFace s t).card : ℤ) = dim K + dim L + 1) ↔
          ((s ∈ K ∧ (s.card : ℤ) = dim K ∧ t ∈ facets L) ∨ (s ∈ facets K ∧ t ∈ L ∧ (t.card : ℤ) = dim L))

/-- the three statements. -/
def UNIT_P1L22J : Prop := JOIN_LINK ∧ JOIN_FACETS ∧ JOIN_RIDGES

end P1L22J

namespace HXP1L22JAux

open F1 F2 F16 FUSS P1OF P1L22J

/-- Each summand of the compatibility form vanishes when the two supports consist
of distinct, mutually nonadjacent nodes. -/
private theorem form_zero_of_separated_entries {B : Type} [Fintype B] (M : CoxeterMatrix B) (c : B → Bool)
    (a b : B →₀ ℝ) (h : ∀ j k, a j ≠ 0 → b k ≠ 0 → j ≠ k ∧ M j k = 2) :
    HXP1L43AAux.form M c a b = 0 := by
  classical
  unfold HXP1L43AAux.form
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : b k = 0
  · simp [hk]
  · have ha : a k = 0 := by
      by_contra hn
      exact (h k k hn hk).1 rfl
    have hg : F16.CoxeterMatrix.geometricForm M (simpleRoot k) a = 0 := by
      rw [F16.CoxeterMatrix.geometricForm, simpleRoot, Finsupp.linearCombination_single,
        one_smul, Finsupp.linearCombination_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hkj := (M.symmetric k j).trans ((h j k (Finsupp.mem_support_iff.mp hj) hk).2)
      simp [hkj]
    simp [HXP1L43AAux.coefficient, ha, hg]

theorem join_link : JOIN_LINK := by
  intro B W _ _ _ _ M cs hir χ m hm i
  classical

  let Q := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hir
  have coded {x : (B →₀ ℝ) × ℕ} (hx : x ∈ labelsM cs m) :
      HXFUSS.Cod Q m x (HXFUSS.code Q m x) := (HXFUSS.mem_labels Q m hm).mp hx
  have criterion {x y : (B →₀ ℝ) × ℕ} (hx : x ∈ labelsM cs m) (hy : y ∈ labelsM cs m)
      (hne : x ≠ y) :
      CompatP χ m x y ↔ HXFUSS.Rel Q true (HXFUSS.code Q m x) (HXFUSS.code Q m y) :=
    (HXP1L43AAux.compat_swap χ m x y).trans
      (HXP1L43AAux.Criterion.compat_rel Q m hm (coded hx) (coded hy) hne)
  have separated : ∀ x ∈ labelsM cs m, ∀ y ∈ labelsM cs m,
      x.1 i = 0 → y.1 i = 0 → SepOff M i x.1 y.1 → CompatP χ m x y := by
    intro x hx y hy hxi hyi hs
    have hne : x ≠ y := by
      intro he
      have hn := F49.ProdApiAuxBlock.aPos_ne_zero' cs ((HXP1L43AAux.label_iff cs m x).mp hx).1
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hn
      exact hs j j hj (by rwa [← he]) .refl
    apply (criterion hx hy hne).mpr
    let u := (HXFUSS.code Q m x).1
    let v := (HXFUSS.code Q m y).1
    -- Coding preserves zero coordinates. Paths of length zero and one exclude
    -- a shared node and an edge between the two supports, respectively.
    have cross (j k : B) (hj : u j ≠ 0) (hk : v k ≠ 0) : j ≠ k ∧ M j k = 2 := by
      have hxj : x.1 j ≠ 0 := fun hz => hj ((HXFUSS.cod_root Q m (coded hx) j).mp hz)
      have hyk : y.1 k ≠ 0 := fun hz => hk ((HXFUSS.cod_root Q m (coded hy) k).mp hz)
      have hpath := hs j k hxj hyk
      have hjk : j ≠ k := by
        rintro rfl
        exact hpath .refl
      refine ⟨hjk, ?_⟩
      by_contra hM
      apply hpath
      exact .single ⟨fun e => hxj (by simpa only [e] using hxi),
        fun e => hyk (by simpa only [e] using hyi),
        (SimpleGraph.fromRel_adj _ j k).mpr ⟨hjk, Or.inl hM⟩⟩
    have huv := form_zero_of_separated_entries M Q.chi.colour u v cross
    have hvu := form_zero_of_separated_entries M Q.chi.colour v u (fun j k hj hk =>
      ⟨(cross k j hk hj).1.symm, (M.symmetric j k).trans (cross k j hk hj).2⟩)
    have huv' : HXFUSS.E Q true u v = 0 := (HXP1L43AAux.form_eq Q u v).trans huv
    have hvu' : HXFUSS.E Q true v u = 0 := (HXP1L43AAux.form_eq Q v u).trans hvu
    exact ⟨fun _ => huv', fun _ => hvu', fun _ => ⟨huv'.ge, hvu'.ge⟩⟩
  refine ⟨separated, ?_⟩
  let n : (B →₀ ℝ) × ℕ := (-simpleRoot i, 1)
  have hn : n ∈ labelsM cs m := by
    simp [n, labelsM, (F16.mem_aPos cs _).mpr (Or.inr ⟨i, rfl⟩), hm]
  have negLeft {x : (B →₀ ℝ) × ℕ} (hx : x ∈ labelsM cs m) (hne : x ≠ n) :
      CompatP χ m n x ↔ x.1 i = 0 :=
    (HXP1L43AAux.compat_swap χ m n x).trans (HXP1L43AAux.neg_criterion Q m hm i hx hne)
  have negRight {x : (B →₀ ℝ) × ℕ} (hx : x ∈ labelsM cs m) (hne : x ≠ n)
      (hz : x.1 i = 0) : CompatP χ m x n :=
    (criterion hx hn hne).mpr (HXFUSS.rel_symm Q
      ((criterion hn hx hne.symm).mp ((negLeft hx hne).mpr hz)))
  intro f
  simp only [linkNeg, gammaP, Finset.mem_filter, Finset.mem_powerset]
  change ((f ⊆ labelsM cs m ∧ _) ∧ n ∉ f ∧ (insert n f ⊆ labelsM cs m ∧ _)) ↔ _
  constructor
  · rintro ⟨⟨hl, pairs⟩, hout, _, withNeg⟩
    refine ⟨?_, fun x hx y hy hxy _ => pairs x hx y hy hxy⟩
    intro x hx
    have hne : x ≠ n := fun e => hout (e ▸ hx)
    exact ⟨hl hx, (negLeft (hl hx) hne).mp
      (withNeg n (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx) hne.symm), hne⟩
  · rintro ⟨hl, inside⟩
    have pairs : ∀ x ∈ f, ∀ y ∈ f, x ≠ y → CompatP χ m x y := by
      intro x hx y hy hne
      by_cases h : SepOff M i x.1 y.1
      · exact separated x (hl x hx).1 y (hl y hy).1 (hl x hx).2.1 (hl y hy).2.1 h
      · exact inside x hx y hy hne h
    have sub : f ⊆ labelsM cs m := fun x hx => (hl x hx).1
    refine ⟨⟨sub, pairs⟩, fun h => (hl n h).2.2 rfl, Finset.insert_subset hn sub, ?_⟩
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hne rfl).elim
      · exact (negLeft (sub hy) hne.symm).mpr (hl y hy).2.1
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact negRight (sub hx) hne (hl x hx).2.1
      · exact pairs x hx y hy hne

open F2.JoinLinks

theorem join_facets : JOIN_FACETS := by
  intro V _ V' _ K L _ _
  classical
  ext u
  rw [F1.Glue.mem_facets_iff]
  constructor
  · rintro ⟨hu, hmax⟩
    obtain ⟨s, t, hs, ht, rfl⟩ := exists_of_mem_join hu
    have extend (s' : Finset V) (t' : Finset V') (hs' : s' ∈ K) (ht' : t' ∈ L)
        (hss : s ⊆ s') (htt : t ⊆ t') : s = s' ∧ t = t' := by
      apply F2.JoinChain.joinFace_inj
      apply hmax
      · exact (F2.JoinChain.joinFace_mem_join K L s' t').mpr ⟨hs', ht'⟩
      · simpa only [subset_iff_parts, joinL_joinFace, joinR_joinFace] using And.intro hss htt
    refine Finset.mem_image.mpr ⟨(s, t), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact F1.Glue.mem_facets_iff.mpr ⟨hs, fun s' hs' hss => (extend s' t hs' ht hss le_rfl).1⟩
    · exact F1.Glue.mem_facets_iff.mpr ⟨ht, fun t' ht' htt => (extend s t' hs ht' le_rfl htt).2⟩
  · intro hu
    obtain ⟨⟨s, t⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hp
    obtain ⟨hs, hsmax⟩ := F1.Glue.mem_facets_iff.mp hs
    obtain ⟨ht, htmax⟩ := F1.Glue.mem_facets_iff.mp ht
    refine ⟨(F2.JoinChain.joinFace_mem_join K L s t).mpr ⟨hs, ht⟩, ?_⟩
    intro v hv hsub
    obtain ⟨s', t', hs', ht', rfl⟩ := exists_of_mem_join hv
    have h := (subset_iff_parts _ _).mp hsub
    simp only [joinL_joinFace, joinR_joinFace] at h
    exact congrArg₂ F2.joinFace (hsmax _ hs' h.1) (htmax _ ht' h.2)

private theorem facet_size_iff {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    (hp : IsPure K) (s : Finset V) :
    s ∈ facets K ↔ s ∈ K ∧ (s.card : ℤ) = dim K + 1 := by
  constructor
  · intro hs
    have h := hp s hs
    exact ⟨(F1.Glue.mem_facets_iff.mp hs).1, by omega⟩
  · rintro ⟨hs, hc⟩
    refine F1.Glue.mem_facets_iff.mpr ⟨hs, fun t ht hst => ?_⟩
    have h := F2.CsContract.card_le_dim_add_one K t ht
    exact Finset.eq_of_subset_of_card_le hst (by omega)

theorem join_ridges : JOIN_RIDGES := by
  intro V _ V' _ K L _ _ hpK hpL _ _ s t
  rw [F2.JoinChain.joinFace_mem_join, card_joinFace, Nat.cast_add,
    facet_size_iff hpK, facet_size_iff hpL]
  constructor
  · rintro ⟨⟨hs, ht⟩, hc⟩
    have hsle := F2.CsContract.card_le_dim_add_one K s hs
    have htle := F2.CsContract.card_le_dim_add_one L t ht
    by_cases h : (s.card : ℤ) = dim K
    · exact Or.inl ⟨hs, h, ht, by omega⟩
    · exact Or.inr ⟨⟨hs, by omega⟩, ht, by omega⟩
  · rintro (⟨hs, hsc, ht, htc⟩ | ⟨⟨hs, hsc⟩, ht, htc⟩) <;> exact ⟨⟨hs, ht⟩, by omega⟩

end HXP1L22JAux

theorem P1L22J.unitProof_P1L22J : P1L22J.UNIT_P1L22J := by
  exact ⟨HXP1L22JAux.join_link, HXP1L22JAux.join_facets, HXP1L22JAux.join_ridges⟩
