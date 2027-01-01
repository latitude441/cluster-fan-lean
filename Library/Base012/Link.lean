/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base012.Basic
public import Library.Base012.Glue
public import Library.Base012.Struct
public import Library.Base001.Sphere
public import Library.Base002.JoinLinks
public import Library.Base005.CC
public import Library.Base010.PureConn
public import Library.Base010.Stellar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F12.Link

open F1 F12

attribute [local instance high] Finset.decidableDforallFinset

section Gen

variable {V : Type} [LinearOrder V]

/-- (L) and lower vanishing of `X` itself give CM (the link of the empty face is `X`). -/
theorem isCM_of_linksCM (X : Finset (Finset V)) (hX : IsComplex X) (hL : LinksCM X)
    (hLV : LowerVanishing X) : IsCM X := by
  refine (Glue.isCM_iff_links X).2 ⟨hX, fun s hs => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Sphere.link_empty]
    exact hLV
  · exact (F5.CC.converse' _ (hL s hs hne)).2

/-- a connected complex whose vertex links are CM is pure. -/
theorem isPure_of_isConnected (X : Finset (Finset V)) (hX : IsComplex X) (hL : LinksCM X)
    (hc : IsConnected X) : IsPure X := by
  by_cases hv : ∃ c, ({c} : Finset V) ∈ X
  · obtain ⟨c, hc'⟩ := hv
    have h := F10.PureConn.component_isPure' X hX
      (fun v hv => F10.PureConn.isPure_of_isCM' F10.Stellar.pushFacts _
        (hL {v} hv (Finset.singleton_nonempty v))) c hc'
    have hcomp : F10.component X c = X := hc c hc'
    rw [hcomp] at h
    exact h
  · simp only [not_exists] at hv
    have hX0 : X = {∅} := by
      ext s
      rw [Finset.mem_singleton]
      constructor
      · intro hs
        by_contra hne
        obtain ⟨v, hv'⟩ := Finset.nonempty_iff_ne_empty.2 hne
        exact hv v (hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv'))
      · rintro rfl
        exact hX.1
    subst hX0
    intro s hs
    have h0 : s = ∅ := Finset.mem_singleton.1 (Finset.mem_filter.1 hs).1
    subst h0
    simp [dim]

/-- in a pure complex every vertex link has dimension `dim X - 1`. -/
theorem dim_link_of_isPure (X : Finset (Finset V)) (hX : IsComplex X) (hp : IsPure X) (v : V)
    (hv : ({v} : Finset V) ∈ X) : dim (link X {v}) = dim X - 1 := by
  exact F10.PureConn.dim_link_of_pure hX hp hv

/-- a vertex link has dimension at most `dim X - 1`. -/
theorem dim_link_add_one_le (X : Finset (Finset V)) (hX : IsComplex X) (v : V)
    (hv : ({v} : Finset V) ∈ X) : dim (link X {v}) + 1 ≤ dim X := by
  have h := F10.PureConn.dim_link_le hX hv
  omega

end Gen

section Helpers

variable {V : Type} [LinearOrder V]

/-- the void link at a non-face of a down-closed family. -/
theorem link_eq_empty_of_not_mem (K : Finset (Finset V)) (hK : ∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K)
    (s : Finset V) (hs : s ∉ K) : link K s = ∅ := by
  ext t
  simp only [Sphere.mem_link, Finset.notMem_empty, iff_false]
  rintro ⟨-, -, h⟩
  exact hs (hK _ h s Finset.subset_union_right)

/-- the link of a union of down-closed families is the union of the links. -/
theorem link_union (P Q : Finset (Finset V)) (hP : ∀ s ∈ P, ∀ t, t ⊆ s → t ∈ P)
    (hQ : ∀ s ∈ Q, ∀ t, t ⊆ s → t ∈ Q) (s : Finset V) :
    link (P ∪ Q) s = link P s ∪ link Q s := by
  ext t
  simp only [Finset.mem_union, Sphere.mem_link]
  constructor
  · rintro ⟨-, hd, hP' | hQ'⟩
    · exact Or.inl ⟨hP _ hP' t Finset.subset_union_left, hd, hP'⟩
    · exact Or.inr ⟨hQ _ hQ' t Finset.subset_union_left, hd, hQ'⟩
  · rintro (⟨h1, hd, h2⟩ | ⟨h1, hd, h2⟩)
    · exact ⟨Or.inl h1, hd, Or.inl h2⟩
    · exact ⟨Or.inr h1, hd, Or.inr h2⟩

end Helpers

section JoinH

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem join_empty_left (L : Finset (Finset V')) : join (∅ : Finset (Finset V)) L = ∅ := by
  simp [join]

theorem join_empty_right (K : Finset (Finset V)) : join K (∅ : Finset (Finset V')) = ∅ := by
  simp [join]

theorem join_mono {K K' : Finset (Finset V)} {L L' : Finset (Finset V')} (hK : K ⊆ K')
    (hL : L ⊆ L') : join K L ⊆ join K' L' :=
  Finset.image_subset_image (Finset.product_subset_product hK hL)

theorem link_join (K : Finset (Finset V)) (L : Finset (Finset V')) (s : Finset V) (t : Finset V') :
    link (join K L) (joinFace s t) = join (link K s) (link L t) :=
  F2.JoinLinks.link_join' K L s t

theorem isComplex_join (K : Finset (Finset V)) (L : Finset (Finset V')) (hK : IsComplex K)
    (hL : IsComplex L) : IsComplex (join K L) :=
  F2.JoinLinks.isComplex_join' K L hK hL

end JoinH

section Ind

variable {V : Type} [LinearOrder V]

theorem induced_subset (K : Finset (Finset V)) (M : Finset V) : induced K M ⊆ K :=
  Finset.filter_subset _ _

theorem link_induced_subset (K : Finset (Finset V)) (M s : Finset V) :
    link (induced K M) s ⊆ link K s := by
  intro t ht
  rw [Sphere.mem_link] at ht ⊢
  exact ⟨induced_subset K M ht.1, ht.2.1, induced_subset K M ht.2.2⟩

/-- reproved to keep the imports small. -/
theorem link_facet (K : Finset (Finset V)) (hK : IsComplex K) (b : Finset V) (hb : b ∈ facets K) :
    link K b = {∅} := by
  ext t
  rw [Sphere.mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hd, hu⟩
    have h := (Finset.mem_filter.1 hb).2 _ hu Finset.subset_union_right
    have hts : t ⊆ b := by rw [h]; exact Finset.subset_union_left
    exact Finset.subset_empty.1 (fun x hx => (Finset.disjoint_left.1 hd hx (hts hx)).elim)
  · rintro rfl
    refine ⟨hK.1, Finset.disjoint_empty_left _, ?_⟩
    rw [Finset.empty_union]
    exact (Finset.mem_filter.1 hb).1

/-- the link of a facet `b ⊆ M` in `K[M]` is `{∅}`. -/
theorem link_induced_facet (K : Finset (Finset V)) (hK : IsComplex K) (M b : Finset V)
    (hb : b ∈ facets K) (hbM : b ⊆ M) : link (induced K M) b = {∅} := by
  apply Finset.Subset.antisymm
  · rw [← link_facet K hK b hb]
    exact link_induced_subset K M b
  · rw [Finset.singleton_subset_iff, Sphere.mem_link]
    have hbK : b ∈ K := (Finset.mem_filter.1 hb).1
    have hbI : b ∈ induced K M := Finset.mem_filter.2 ⟨hbK, hbM⟩
    refine ⟨(Sphere.isComplex_induced K M hK).1, Finset.disjoint_empty_left _, ?_⟩
    rw [Finset.empty_union]
    exact hbI

end Ind

section LINK

variable {VA VB : Type} [LinearOrder VA] [LinearOrder VB] [Fintype VA] [Fintype VB]

/--
`lk_X(y) = lk_A(y) * BD` (an equality of Finsets on `VA ⊕ₗ VB`). -/
theorem link_blockComplex_badA (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (y : VA) (hy : y ∈ MA) :
    link (blockComplex A B MA MB) (joinFace {y} (∅ : Finset VB)) =
      join (link A {y}) (induced B MBᶜ) := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  have hy' : ({y} : Finset VA) ∉ induced A MAᶜ := fun h =>
    Finset.mem_compl.1 ((Finset.mem_filter.1 h).2 (Finset.mem_singleton_self y)) hy
  rw [link_eq_empty_of_not_mem _ hAD.2 _ hy', join_empty_left, Finset.empty_union]

/--
`lk_A(y) ⊆ AD`. -/
theorem link_badA_subset (A : Finset (Finset VA)) (MA : Finset VA) (hA : IsComplex A)
    (hIA : IsIndependent A MA) (y : VA) (hy : y ∈ MA) : link A {y} ⊆ induced A MAᶜ := by
  intro t ht
  rw [Sphere.mem_link] at ht
  refine Finset.mem_filter.2 ⟨ht.1, fun x hx => Finset.mem_compl.2 fun hxM => ?_⟩
  have hne : x ≠ y := fun h => by
    subst h
    exact Finset.disjoint_left.1 ht.2.1 hx (Finset.mem_singleton_self x)
  apply hIA x hxM y hy hne
  apply hA.2 _ ht.2.2
  intro w hw
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/--
`lk_X(z) = AD * lk_B(z)`. -/
theorem link_blockComplex_badB (A : Finset (Finset VA)) (B : Finset (Finset VB)) (MA : Finset VA)
    (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (z : VB) (hz : z ∈ MB) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) {z}) =
      join (induced A MAᶜ) (link B {z}) := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  have hz' : ({z} : Finset VB) ∉ induced B MBᶜ := fun h =>
    Finset.mem_compl.1 ((Finset.mem_filter.1 h).2 (Finset.mem_singleton_self z)) hz
  rw [link_eq_empty_of_not_mem _ hBD.2 _ hz', join_empty_right, Finset.union_empty]

/--
`lk_B(z) ⊆ BD`. -/
theorem link_badB_subset (B : Finset (Finset VB)) (MB : Finset VB) (hB : IsComplex B)
    (hIB : IsIndependent B MB) (z : VB) (hz : z ∈ MB) : link B {z} ⊆ induced B MBᶜ := by
  intro t ht
  rw [Sphere.mem_link] at ht
  refine Finset.mem_filter.2 ⟨ht.1, fun x hx => Finset.mem_compl.2 fun hxM => ?_⟩
  have hne : x ≠ z := fun h => by
    subst h
    exact Finset.disjoint_left.1 ht.2.1 hx (Finset.mem_singleton_self x)
  apply hIB x hxM z hz hne
  apply hB.2 _ ht.2.2
  intro w hw
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- `lk_X(b) = AD * {∅}`. -/
theorem link_blockComplex_facetB_meets (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (b : Finset VB)
    (hb : b ∈ facets B) (hbM : (b ∩ MB).Nonempty) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) b) =
      join (induced A MAᶜ) ({∅} : Finset (Finset VB)) := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  have hb' : b ∉ induced B MBᶜ := fun h => by
    obtain ⟨x, hx⟩ := hbM
    rw [Finset.mem_inter] at hx
    exact Finset.mem_compl.1 ((Finset.mem_filter.1 h).2 hx.1) hx.2
  rw [link_facet B hB b hb, link_eq_empty_of_not_mem _ hBD.2 _ hb', join_empty_right,
    Finset.union_empty]

/-- `lk_X(b) = A * {∅}`. -/
theorem link_blockComplex_facetB_good (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (b : Finset VB)
    (hb : b ∈ facets B) (hbM : b ⊆ MBᶜ) :
    link (blockComplex A B MA MB) (joinFace (∅ : Finset VA) b) =
      join A ({∅} : Finset (Finset VB)) := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  rw [link_facet B hB b hb, link_induced_facet B hB MBᶜ b hb hbM]
  exact Finset.union_eq_right.2 (join_mono (induced_subset A MAᶜ) (Finset.Subset.refl _))

theorem link_blockComplex_facetA_meets (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (a : Finset VA)
    (ha : a ∈ facets A) (haM : (a ∩ MA).Nonempty) :
    link (blockComplex A B MA MB) (joinFace a (∅ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) (induced B MBᶜ) := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  have ha' : a ∉ induced A MAᶜ := fun h => by
    obtain ⟨x, hx⟩ := haM
    rw [Finset.mem_inter] at hx
    exact Finset.mem_compl.1 ((Finset.mem_filter.1 h).2 hx.1) hx.2
  rw [link_facet A hA a ha, link_eq_empty_of_not_mem _ hAD.2 _ ha', join_empty_left,
    Finset.empty_union]

theorem link_blockComplex_facetA_good (A : Finset (Finset VA)) (B : Finset (Finset VB))
    (MA : Finset VA) (MB : Finset VB) (hA : IsComplex A) (hB : IsComplex B) (a : Finset VA)
    (ha : a ∈ facets A) (haM : a ⊆ MAᶜ) :
    link (blockComplex A B MA MB) (joinFace a (∅ : Finset VB)) =
      join ({∅} : Finset (Finset VA)) B := by
  have hAD := Sphere.isComplex_induced A MAᶜ hA
  have hBD := Sphere.isComplex_induced B MBᶜ hB
  rw [Struct.blockComplex_eq_union]
  refine (link_union _ _ (isComplex_join _ _ hAD hB).2 (isComplex_join _ _ hA hBD).2 _).trans ?_
  rw [link_join, link_join]
  simp only [Sphere.link_empty]
  rw [link_facet A hA a ha, link_induced_facet A hA MAᶜ a ha haM]
  exact Finset.union_eq_left.2 (join_mono (Finset.Subset.refl _) (induced_subset B MBᶜ))

end LINK

end F12.Link
