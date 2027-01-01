/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base024.Glue
public import Library.Base006.Main
public import Library.Base010.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F24

namespace OptCplx

attribute [local instance high] Finset.decidableDforallFinset

open F1

section Internal

variable {V : Type*} [LinearOrder V]

theorem mem_facets {D : Finset (Finset V)} {F : Finset V} :
    F ∈ facets D ↔ F ∈ D ∧ ∀ t ∈ D, F ⊆ t → F = t := by
  unfold facets; rw [Finset.mem_filter]

/-- Links of faces of a Cohen–Macaulay complex are Cohen–Macaulay. -/
theorem isCM_link {D : Finset (Finset V)} (hD : IsCM D) {s : Finset V} (hs : s ∈ D) :
    IsCM (link D s) := by
  refine ⟨F1.Sphere.isComplex_link D s hD.1 hs, ?_⟩
  intro t ht i hi
  have hst : s ∪ t ∈ D := by
    rw [Finset.union_comm]; exact ((F1.Sphere.mem_link D s t).1 ht).2.2
  rw [F1.Sphere.link_link D s t hD.1 ht] at hi ⊢
  exact hD.2 (s ∪ t) hst i hi

/-- The link of a vertex has fewer faces. -/
theorem card_link_lt {D : Finset (Finset V)} {v : V} (hv : ({v} : Finset V) ∈ D) :
    (link D {v}).card < D.card := by
  apply Finset.card_lt_card
  unfold F1.link
  rw [Finset.filter_ssubset]
  refine ⟨{v}, hv, ?_⟩
  rintro ⟨hdis, -⟩
  exact Finset.disjoint_singleton_right.1 hdis (Finset.mem_singleton_self v)

theorem mem_cone {v : V} {K : Finset (Finset V)} {s : Finset V} :
    s ∈ cone v K ↔ s ∈ K ∨ ∃ t ∈ K, insert v t = s := by
  unfold cone; rw [Finset.mem_union, Finset.mem_image]

theorem isComplex_cone {K : Finset (Finset V)} (hK : IsComplex K) (v : V) : IsComplex (cone v K) := by
  refine ⟨mem_cone.2 (Or.inl hK.1), ?_⟩
  intro s hs t hts
  rcases mem_cone.1 hs with hs | ⟨u, hu, rfl⟩
  · exact mem_cone.2 (Or.inl (hK.2 s hs t hts))
  · by_cases hvt : v ∈ t
    · refine mem_cone.2 (Or.inr ⟨t.erase v, hK.2 u hu _ ?_, Finset.insert_erase hvt⟩)
      intro x hx
      rw [Finset.mem_erase] at hx
      have hx' := hts hx.2
      rw [Finset.mem_insert] at hx'
      exact hx'.resolve_left hx.1
    · refine mem_cone.2 (Or.inl (hK.2 u hu t ?_))
      intro x hx
      have hx' := hts hx
      rw [Finset.mem_insert] at hx'
      rcases hx' with h | h
      · rw [h] at hx; exact absurd hx hvt
      · exact h

theorem isComplex_union {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) :
    IsComplex (K ∪ L) := by
  refine ⟨Finset.mem_union_left L hK.1, ?_⟩
  intro s hs t hts
  rcases Finset.mem_union.1 hs with h | h
  · exact Finset.mem_union_left L (hK.2 s h t hts)
  · exact Finset.mem_union_right K (hL.2 s h t hts)

/-- `X` is `A ∪ cone z AD ∪ cone z' AD` (given by membership) and `C = {z, z'}`. -/
structure PairData (A AD X : Finset (Finset V)) (C : Finset V) (z z' : V) : Prop where
  hA : IsComplex A
  hsub : AD ⊆ A
  hzz' : z ≠ z'
  hz : ({z} : Finset V) ∉ A
  hz' : ({z'} : Finset V) ∉ A
  hX : ∀ s, s ∈ X ↔ s ∈ A ∨ s ∈ cone z AD ∨ s ∈ cone z' AD
  hC : ∀ x, x ∈ C ↔ x = z ∨ x = z'

theorem PairData.swap {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : PairData A AD X C z' z where
  hA := h.hA
  hsub := h.hsub
  hzz' := h.hzz'.symm
  hz := h.hz'
  hz' := h.hz
  hX := fun s => by rw [h.hX s]; tauto
  hC := fun x => by rw [h.hC x]; exact Or.comm

theorem PairData.not_mem {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : ∀ s ∈ A, z ∉ s :=
  fun s hs hzs => h.hz (h.hA.2 s hs {z} (Finset.singleton_subset_iff.2 hzs))

/-- No face of `X` holds both apexes. -/
theorem PairData.not_both {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : ∀ s ∈ X, z ∈ s → z' ∈ s → False := by
  intro s hs hzs hz's
  rcases (h.hX s).1 hs with hsA | hsc | hsc
  · exact h.not_mem s hsA hzs
  · rcases mem_cone.1 hsc with hsAD | ⟨t, ht, rfl⟩
    · exact h.not_mem s (h.hsub hsAD) hzs
    · rcases Finset.mem_insert.1 hz's with h' | h'
      · exact h.hzz' h'.symm
      · exact h.swap.not_mem t (h.hsub ht) h'
  · rcases mem_cone.1 hsc with hsAD | ⟨t, ht, rfl⟩
    · exact h.not_mem s (h.hsub hsAD) hzs
    · rcases Finset.mem_insert.1 hzs with h' | h'
      · exact h.hzz' h'
      · exact h.not_mem t (h.hsub ht) h'

theorem PairData.isComplex {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') (hAD : IsComplex AD) : IsComplex X := by
  have hU := isComplex_union (isComplex_union h.hA (isComplex_cone hAD z)) (isComplex_cone hAD z')
  refine ⟨(h.hX ∅).2 (Or.inl h.hA.1), ?_⟩
  intro s hs t hts
  have hs' : s ∈ A ∪ cone z AD ∪ cone z' AD := by
    rw [Finset.mem_union, Finset.mem_union, or_assoc]; exact (h.hX s).1 hs
  have ht' := hU.2 s hs' t hts
  rw [Finset.mem_union, Finset.mem_union, or_assoc] at ht'
  exact (h.hX t).2 ht'

theorem PairData.subset {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : A ⊆ X :=
  fun s hs => (h.hX s).2 (Or.inl hs)

/-- The bottom stage of the cap filtration of `X` by `C` is `A`. -/
theorem PairData.stage_zero {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : F6.stage X C 0 = A := by
  ext s
  simp only [F6.stage, Finset.mem_filter, Nat.le_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨hsX, hsC⟩
    have hz : z ∈ C := (h.hC z).2 (Or.inl rfl)
    have hz' : z' ∈ C := (h.hC z').2 (Or.inr rfl)
    rcases (h.hX s).1 hsX with hsA | hsc | hsc
    · exact hsA
    · rcases mem_cone.1 hsc with hsAD | ⟨t, _, rfl⟩
      · exact h.hsub hsAD
      · exfalso
        have hmem : z ∈ insert z t ∩ C := Finset.mem_inter.2 ⟨Finset.mem_insert_self z t, hz⟩
        rw [hsC] at hmem
        exact Finset.notMem_empty z hmem
    · rcases mem_cone.1 hsc with hsAD | ⟨t, _, rfl⟩
      · exact h.hsub hsAD
      · exfalso
        have hmem : z' ∈ insert z' t ∩ C := Finset.mem_inter.2 ⟨Finset.mem_insert_self z' t, hz'⟩
        rw [hsC] at hmem
        exact Finset.notMem_empty z' hmem
  · intro hs
    refine ⟨(h.hX s).2 (Or.inl hs), ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    rcases (h.hC x).1 hx.2 with hxz | hxz
    · rw [hxz] at hx; exact h.not_mem s hs hx.1
    · rw [hxz] at hx; exact h.swap.not_mem s hs hx.1

/-- The first stage of the cap filtration of `X` by `C` is `X`. -/
theorem PairData.stage_one {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : F6.stage X C 1 = X := by
  ext s
  simp only [F6.stage, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter] at ha hb
  rcases (h.hC a).1 ha.2 with hza | hza <;> rcases (h.hC b).1 hb.2 with hb' | hb'
  · rw [hza, hb']
  · rw [hza] at ha; rw [hb'] at hb; exact (h.not_both s hs ha.1 hb.1).elim
  · rw [hza] at ha; rw [hb'] at hb; exact (h.not_both s hs hb.1 ha.1).elim
  · rw [hza, hb']

/-- The cap link of `{z}` in `X` is `AD`. -/
theorem PairData.capLink_eq {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : F6.capLink X C {z} = AD := by
  ext σ
  simp only [F6.capLink, Finset.mem_filter, F1.Sphere.mem_link]
  constructor
  · rintro ⟨⟨_, hσz, hσzX⟩, _⟩
    have hzσ : z ∉ σ := Finset.disjoint_singleton_right.1 hσz
    have hzin : z ∈ σ ∪ {z} := Finset.mem_union_right σ (Finset.mem_singleton_self z)
    rcases (h.hX _).1 hσzX with h1 | h1 | h1
    · exact absurd hzin (h.not_mem _ h1)
    · rcases mem_cone.1 h1 with h2 | ⟨t, ht, hteq⟩
      · exact absurd hzin (h.not_mem _ (h.hsub h2))
      · have hzt : z ∉ t := h.not_mem t (h.hsub ht)
        have hσt : σ = t := by
          ext x
          constructor
          · intro hx
            have hx' : x ∈ insert z t := by rw [hteq]; exact Finset.mem_union_left _ hx
            rcases Finset.mem_insert.1 hx' with h3 | h3
            · rw [h3] at hx; exact absurd hx hzσ
            · exact h3
          · intro hx
            have hx' : x ∈ σ ∪ {z} := by rw [← hteq]; exact Finset.mem_insert_of_mem hx
            rcases Finset.mem_union.1 hx' with h3 | h3
            · exact h3
            · rw [Finset.mem_singleton] at h3; rw [h3] at hx; exact absurd hx hzt
        rw [hσt]; exact ht
    · rcases mem_cone.1 h1 with h2 | ⟨t, ht, hteq⟩
      · exact absurd hzin (h.not_mem _ (h.hsub h2))
      · have hzmem : z ∈ insert z' t := by rw [hteq]; exact hzin
        rcases Finset.mem_insert.1 hzmem with h3 | h3
        · exact absurd h3 h.hzz'
        · exact absurd h3 (h.not_mem t (h.hsub ht))
  · intro hσ
    have hσA : σ ∈ A := h.hsub hσ
    refine ⟨⟨(h.hX σ).2 (Or.inl hσA), Finset.disjoint_singleton_right.2 (h.not_mem σ hσA), ?_⟩, ?_⟩
    · refine (h.hX _).2 (Or.inr (Or.inl (mem_cone.2 (Or.inr ⟨σ, hσ, ?_⟩))))
      rw [Finset.insert_eq, Finset.union_comm]
    · rw [Finset.disjoint_left]
      intro x hxσ hxC
      rcases (h.hC x).1 hxC with hx | hx
      · rw [hx] at hxσ; exact h.not_mem σ hσA hxσ
      · rw [hx] at hxσ; exact h.swap.not_mem σ hσA hxσ

/-- Every cap face of size one has cap link `AD`. -/
theorem PairData.capLink_capFaces {A AD X : Finset (Finset V)} {C : Finset V} {z z' : V}
    (h : PairData A AD X C z z') : ∀ τ ∈ F6.capFaces X C 1, F6.capLink X C τ = AD := by
  intro τ hτ
  simp only [F6.capFaces, Finset.mem_filter] at hτ
  obtain ⟨_, hτC, hτcard⟩ := hτ
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hτcard
  rcases (h.hC c).1 (hτC (Finset.mem_singleton_self c)) with hc | hc
  · rw [hc]; exact h.capLink_eq
  · rw [hc]; exact h.swap.capLink_eq

end Internal

section Exports

theorem isCM_stronglyConnected {V : Type} [LinearOrder V] [Fintype V] (D : Finset (Finset V))
    (hD : IsCM D) : StronglyConnected D := by
  -- strong induction on the number of faces (a vertex link has fewer faces)
  suffices H : ∀ n : ℕ, ∀ D : Finset (Finset V), D.card = n → IsCM D → StronglyConnected D from
    H _ D rfl hD
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih D hcard hD
  have hDc : IsComplex D := hD.1
  by_cases hdim : dim D ≤ 0
  · -- every face has at most one vertex: distinct facets are singletons meeting in `∅`
    have hle : ∀ s ∈ D, s.card ≤ 1 := by
      intro s hs
      have h1 : s.card ≤ D.sup Finset.card := Finset.le_sup (f := Finset.card) hs
      unfold dim at hdim
      omega
    have hfac : ∀ F ∈ facets D, ∀ G ∈ facets D, F ≠ G → F.card = 1 := by
      intro F hF G hG hFG
      have hF' := mem_facets.1 hF
      have hG' := mem_facets.1 hG
      have hFle := hle F hF'.1
      rcases Nat.lt_or_ge F.card 1 with h | h
      · exfalso
        have hF0 : F = ∅ := Finset.card_eq_zero.1 (by omega)
        exact hFG (hF'.2 G hG'.1 (by rw [hF0]; exact Finset.empty_subset G))
      · omega
    intro F hF G hG
    by_cases hFG : F = G
    · rw [hFG]
    · apply Relation.ReflTransGen.single
      have hF1 := hfac F hF G hG hFG
      have hG1 := hfac G hG F hF (Ne.symm hFG)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hF1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hG1
      have hab : a ≠ b := fun h => hFG (by rw [h])
      have hint : (({a} : Finset V) ∩ {b}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, Finset.mem_singleton, Finset.mem_singleton] at hx
        exact hab (hx.1.symm.trans hx.2)
      exact ⟨hF, hG, by rw [hint, Finset.card_singleton], by rw [hint, Finset.card_singleton]⟩
  · have hdim' : 0 < dim D := lt_of_not_ge hdim
    refine Glue.stronglyConnected_of_links D hDc (F10.isPure_of_isCM D hD) ?_ ?_
    ·
      have h0 := hD.2 ∅ hDc.1 0 (by rw [F1.Sphere.link_empty]; exact hdim')
      rw [F1.Sphere.link_empty] at h0
      exact (Glue.deg0_homology_subsingleton_iff D hDc).1 h0
    · intro v hv
      exact ih _ (by rw [← hcard]; exact card_link_lt hv) (link D {v}) rfl (isCM_link hD hv)

/-- Then X[V_0] is nonempty
and connected"; -/
theorem scVZero {V : Type} [LinearOrder V] [Fintype V] (D : Finset (Finset V)) (hD : IsComplex D)
    (hp : IsPure D) (hs : StronglyConnected D) (hdim : 2 ≤ dim D) (C : Finset V)
    (hC : ∀ s ∈ D, ∀ c ∈ s, ∀ c' ∈ s, c ∈ C → c' ∈ C → c = c') :
    (∃ v, v ∉ C ∧ ({v} : Finset V) ∈ D) ∧ SkeletonConnected (induced D Cᶜ) := by
  -- a face with at least two vertices has a vertex outside `C`
  have hout : ∀ s ∈ D, 2 ≤ s.card → ∃ x ∈ s, x ∉ C := by
    intro s hs h2
    by_contra hcon
    have hcon' : ∀ x ∈ s, x ∈ C := fun x hx => by
      by_contra hxC
      exact hcon ⟨x, hx, hxC⟩
    have h1 : s.card ≤ 1 :=
      Finset.card_le_one.2 (fun a ha b hb => hC s hs a ha b hb (hcon' a ha) (hcon' b hb))
    omega
  -- facets have at least three vertices
  have hfcard : ∀ F ∈ facets D, 3 ≤ F.card := by
    intro F hF
    have h := hp F hF
    omega
  -- every face lies in a facet
  have hfacet : ∀ s ∈ D, ∃ F ∈ facets D, s ⊆ F := by
    intro s hs
    obtain ⟨t, ht, hst, hmax⟩ := F1.Sphere.exists_maximal D s hs
    exact ⟨t, mem_facets.2 ⟨ht, fun u hu htu => (hmax u hu htu).symm⟩, hst⟩
  -- two non-`C` vertices of a face span an edge of `D[Cᶜ]`
  have hedge : ∀ s ∈ D, ∀ x ∈ s, ∀ y ∈ s, x ∉ C → y ∉ C →
      ({x, y} : Finset V) ∈ induced D Cᶜ := by
    intro s hs x hx y hy hxC hyC
    rw [F1.Sphere.mem_induced]
    refine ⟨hD.2 s hs _ (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩), ?_⟩
    exact Finset.insert_subset_iff.2
      ⟨Finset.mem_compl.2 hxC, Finset.singleton_subset_iff.2 (Finset.mem_compl.2 hyC)⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF, -⟩ := hfacet ∅ hD.1
    obtain ⟨x, hx, hxC⟩ := hout F (mem_facets.1 hF).1 (by have := hfcard F hF; omega)
    exact ⟨x, hxC, hD.2 F (mem_facets.1 hF).1 {x} (Finset.singleton_subset_iff.2 hx)⟩
  · intro u v hu hv
    rw [F1.Sphere.mem_induced] at hu hv
    have huC : u ∉ C := Finset.mem_compl.1 (hu.2 (Finset.mem_singleton_self u))
    have hvC : v ∉ C := Finset.mem_compl.1 (hv.2 (Finset.mem_singleton_self v))
    obtain ⟨Fu, hFu, huFu⟩ := hfacet {u} hu.1
    obtain ⟨Fv, hFv, hvFv⟩ := hfacet {v} hv.1
    -- along a chain of ridge-adjacent facets from `Fu`: every non-`C` vertex is reached from `u`
    have key : ∀ G, Relation.ReflTransGen (RidgeAdj D) Fu G → ∀ x ∈ G, x ∉ C →
        Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ induced D Cᶜ) u x := by
      intro G hG
      induction hG with
      | refl =>
        intro x hx hxC
        exact Relation.ReflTransGen.single
          (hedge Fu (mem_facets.1 hFu).1 u (Finset.singleton_subset_iff.1 huFu) x hx huC hxC)
      | @tail G H _ hGH ih =>
        intro x hx hxC
        obtain ⟨hG', hH', hcG, _⟩ := hGH
        have hGHD : G ∩ H ∈ D := hD.2 G (mem_facets.1 hG').1 _ Finset.inter_subset_left
        obtain ⟨y, hy, hyC⟩ := hout _ hGHD (by have := hfcard G hG'; omega)
        exact (ih y (Finset.mem_inter.1 hy).1 hyC).tail
          (hedge H (mem_facets.1 hH').1 y (Finset.mem_inter.1 hy).2 x hx hyC hxC)
    exact key Fv (hs Fu hFu Fv hFv) v (Finset.singleton_subset_iff.1 hvFv) hvC

/-- If H~_i(A) = 0 for i < d and H~_i(A_D) = 0 for i < d - 1, then
H~_i(X) = 0 for i < d"; The two apexes `z ≠ z'` are not vertices of
`A` (so no face holds both and the two cones meet `A` and each other in `A_D`). For every `d : ℤ` (the library's
"dimension d >= 1" is not needed). Route of record: -/
theorem pairLV {V : Type} [LinearOrder V] (A AD : Finset (Finset V)) (hA : IsComplex A)
    (hAD : IsComplex AD) (hsub : AD ⊆ A) (z z' : V) (hzz' : z ≠ z') (hz : ({z} : Finset V) ∉ A)
    (hz' : ({z'} : Finset V) ∉ A) (d : ℤ) (hAv : ∀ i < d, Subsingleton (homology A i))
    (hADv : ∀ i < d - 1, Subsingleton (homology AD i)) :
    ∀ i < d, Subsingleton (homology (A ∪ cone z AD ∪ cone z' AD) i) := by
  intro i hi
  -- the pair data at `X = A ∪ cone z AD ∪ cone z' AD`, `C = {z, z'}`
  have h : PairData A AD (A ∪ cone z AD ∪ cone z' AD) ({z, z'} : Finset V) z z' :=
    { hA := hA
      hsub := hsub
      hzz' := hzz'
      hz := hz
      hz' := hz'
      hX := fun s => by rw [Finset.mem_union, Finset.mem_union, or_assoc]
      hC := fun x => by rw [Finset.mem_insert, Finset.mem_singleton] }
  have hX := h.isComplex hAD

  have hrel : Subsingleton (F6.relHomology (F6.stage (A ∪ cone z AD ∪ cone z' AD) {z, z'} 1)
      (F6.stage (A ∪ cone z AD ∪ cone z' AD) {z, z'} (1 - 1)) i) := by
    obtain ⟨e⟩ := F6.cap_filtration (A ∪ cone z AD ∪ cone z' AD) {z, z'} hX 1 le_rfl i
    refine (Equiv.subsingleton_congr e.toEquiv).2 ⟨fun f g => funext fun τ => ?_⟩
    have hτ := h.capLink_capFaces τ τ.2
    have hsubτ : Subsingleton (homology (F6.capLink (A ∪ cone z AD ∪ cone z' AD) {z, z'}
        (τ : Finset V)) (i - ((1 : ℕ) : ℤ))) := by
      rw [hτ]; exact hADv _ (by push_cast; omega)
    exact @Subsingleton.elim _ hsubτ _ _
  have h1 : F6.stage (A ∪ cone z AD ∪ cone z' AD) {z, z'} 1 = A ∪ cone z AD ∪ cone z' AD :=
    h.stage_one
  have h0 : F6.stage (A ∪ cone z AD ∪ cone z' AD) {z, z'} (1 - 1) = A := h.stage_zero
  rw [h1, h0] at hrel

  have hLES := F6.exact_at_total A (A ∪ cone z AD ∪ cone z' AD) hA hX h.subset i
  have := hAv i hi
  have hzero : ∀ x : homology (A ∪ cone z AD ∪ cone z' AD) i, x = 0 := by
    intro x
    have hx : x ∈ LinearMap.ker (F6.relProjHom (A ∪ cone z AD ∪ cone z' AD) A i) := by
      rw [LinearMap.mem_ker]; exact @Subsingleton.elim _ hrel _ _
    rw [← hLES] at hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩

end Exports

end OptCplx

end F24
