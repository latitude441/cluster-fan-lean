/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Cmdown
public import Library.Base031.CplxGlue
public import Library.Base031.PureGlue
public import Library.Base018.JoinApi
public import Library.Base071.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSGLUE

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

section Abs
variable {V : Type} [LinearOrder V]

/-- The star of the cap face `D`: the join of the full simplex on `D` with the cap link of `D`: the sets `D' ∪ X`, `D' ⊆ D`, `X` in the cap link. -/
def Star (K : Finset (Finset V)) (C D : Finset V) : Finset (Finset V) := (D.powerset ×ˢ F6.capLink K C D).image fun p => p.1 ∪ p.2

/-- The join of the boundary of the simplex on `D` with the cap link of `D`: the sets `D' ∪ X`, `D'` a proper subset of `D`, `X` in the cap link. -/
def StarBd (K : Finset (Finset V)) (C D : Finset V) : Finset (Finset V) := (D.powerset.erase D ×ˢ F6.capLink K C D).image fun p => p.1 ∪ p.2

variable {K : Finset (Finset V)} (hK : IsComplex K) {C : Finset V}

include hK in
theorem mem_cap {D X : Finset V} (hD : D ⊆ C) : X ∈ F6.capLink K C D ↔ X ∪ D ∈ K ∧ Disjoint X C := by
  rw [F6.Stage.mem_capLink]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hK.2 _ h.1 _ Finset.subset_union_left, h.2.mono_right hD, h.1, h.2⟩⟩

include hK in
theorem cap_split {s : Finset V} (hs : s ∈ K) : s ∩ C ∈ K ∧ s \ C ∈ F6.capLink K C (s ∩ C) := by
  refine ⟨hK.2 s hs _ Finset.inter_subset_left, (mem_cap hK Finset.inter_subset_right).2 ⟨?_, Finset.sdiff_disjoint⟩⟩
  rw [Finset.sdiff_union_inter]; exact hs

theorem cap_part {D' X : Finset V} (hD : D' ⊆ C) (hX : Disjoint X C) : (D' ∪ X) ∩ C = D' ∧ (D' ∪ X) \ C = X := by
  constructor
  · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hD, Finset.disjoint_iff_inter_eq_empty.1 hX, Finset.union_empty]
  · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hD, Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hX]

include hK in
theorem mem_star {D s : Finset V} (hD : D ⊆ C) : s ∈ Star K C D ↔ s ∩ C ⊆ D ∧ s \ C ∈ F6.capLink K C D := by
  unfold Star
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨D', X⟩, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 := Finset.mem_powerset.1 h1
    obtain ⟨e1, e2⟩ := cap_part (h3.trans hD) ((mem_cap hK hD).1 h2).2
    dsimp only
    rw [e1, e2]; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(s ∩ C, s \ C), Finset.mem_product.2 ⟨Finset.mem_powerset.2 h1, h2⟩, by dsimp only; rw [Finset.union_comm, Finset.sdiff_union_inter]⟩

include hK in
theorem mem_starBd {D s : Finset V} (hD : D ⊆ C) : s ∈ StarBd K C D ↔ s ∩ C ⊆ D ∧ s ∩ C ≠ D ∧ s \ C ∈ F6.capLink K C D := by
  unfold StarBd
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨D', X⟩, hp, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨h4, h1⟩ := Finset.mem_erase.1 h1
    have h3 := Finset.mem_powerset.1 h1
    obtain ⟨e1, e2⟩ := cap_part (h3.trans hD) ((mem_cap hK hD).1 h2).2
    dsimp only
    rw [e1, e2]; exact ⟨h3, h4, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨(s ∩ C, s \ C), Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨h3, Finset.mem_powerset.2 h1⟩, h2⟩, by dsimp only; rw [Finset.union_comm, Finset.sdiff_union_inter]⟩

include hK in

theorem glue (C : Finset V) (N : ℕ) (e : ℕ → Finset V) (he : ∀ t < N, e t ∈ K ∧ e t ⊆ C) (hs : ∀ D ∈ K, D ⊆ C → ∃ t < N, e t = D)
    (hi : ∀ t < N, ∀ u < N, e t = e u → t = u) (hc : ∀ t < N, ∀ u ≤ t, (e u).card ≤ (e t).card) :
    (Finset.range N).biUnion (fun t => Star K C (e t)) = K ∧
      ∀ t < N, (Finset.range t).biUnion (fun u => Star K C (e u)) ∩ Star K C (e t) = StarBd K C (e t) := by
  constructor
  · ext s
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, h1⟩
      obtain ⟨h2, h3⟩ := he t (Finset.mem_range.1 ht)
      obtain ⟨h4, h5⟩ := (mem_star hK h3).1 h1
      refine hK.2 _ ((mem_cap hK h3).1 h5).1 s fun x hx => ?_
      by_cases hxC : x ∈ C
      · exact Finset.mem_union_right _ (h4 (Finset.mem_inter.2 ⟨hx, hxC⟩))
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
    · intro h
      obtain ⟨h1, h2⟩ := cap_split hK (C := C) h
      obtain ⟨t, ht, h3⟩ := hs _ h1 Finset.inter_subset_right
      exact ⟨t, Finset.mem_range.2 ht, (mem_star hK (he t ht).2).2 (by rw [h3]; exact ⟨Finset.Subset.refl _, h2⟩)⟩
  · intro t ht
    obtain ⟨a1, a2⟩ := he t ht
    ext s
    rw [Finset.mem_inter, Finset.mem_biUnion, mem_star hK a2, mem_starBd hK a2]
    constructor
    · rintro ⟨⟨u, hu, h1⟩, h2, h3⟩
      have hu' := Finset.mem_range.1 hu
      obtain ⟨h4, -⟩ := (mem_star hK (he u (by omega)).2).1 h1
      refine ⟨h2, fun h5 => ?_, h3⟩
      rw [h5] at h4
      have := Finset.eq_of_subset_of_card_le h4 (hc t ht u (by omega))
      have := hi t ht u (by omega) this
      omega
    · rintro ⟨h1, h2, h3⟩
      have h4 : s ∈ K := by
        refine hK.2 _ ((mem_cap hK a2).1 h3).1 s fun x hx => ?_
        by_cases hxC : x ∈ C
        · exact Finset.mem_union_right _ (h1 (Finset.mem_inter.2 ⟨hx, hxC⟩))
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
      obtain ⟨b1, b2⟩ := cap_split hK (C := C) h4
      obtain ⟨u, hu, h5⟩ := hs _ b1 Finset.inter_subset_right
      have hlt : (s ∩ C).card < (e t).card := Finset.card_lt_card (lt_of_le_of_ne h1 h2)
      have hut : u < t := by
        by_contra hn
        have := hc u hu t (by omega)
        rw [h5] at this; omega
      exact ⟨⟨u, Finset.mem_range.2 hut, (mem_star hK (he u hu).2).2 (by rw [h5]; exact ⟨Finset.Subset.refl _, b2⟩)⟩, h1, h3⟩

include hK in
/-- if a facet of a cap link with its cap face is a facet, all facets of `K` have `d + 1` vertices iff all facets of each cap link have `d + 1 - |D|` vertices -/
theorem pure_glue (d : ℤ) (hfac : ∀ D ∈ K, D ⊆ C → ∀ X ∈ facets (F6.capLink K C D), X ∪ D ∈ facets K) :
    (∀ s ∈ facets K, (s.card : ℤ) = d + 1) ↔ ∀ D ∈ K, D ⊆ C → ∀ X ∈ facets (F6.capLink K C D), (X.card : ℤ) + D.card = d + 1 := by
  constructor
  · intro h D hD hDC X hX
    have h1 := h _ (hfac D hD hDC X hX)
    have h2 := ((mem_cap hK hDC).1 (F31.CplxGlue.mem_facets.1 hX).1).2.mono_right hDC
    rw [Finset.card_union_of_disjoint h2] at h1
    push_cast at h1; exact h1
  · intro h s hs
    obtain ⟨h1, h2⟩ := F31.CplxGlue.mem_facets.1 hs
    obtain ⟨h3, h4⟩ := cap_split hK (C := C) h1
    have h5 := h _ h3 Finset.inter_subset_right (s \ C) (F31.CplxGlue.mem_facets.2 ⟨h4, fun X' hX' hsub => ?_⟩)
    · have := Finset.card_sdiff_add_card_inter s C
      rw [← this]; push_cast; exact h5
    · obtain ⟨h6, h7⟩ := (mem_cap hK Finset.inter_subset_right).1 hX'
      have h8 := h2 _ h6 (fun x hx => by
        by_cases hxC : x ∈ C
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, hxC⟩)
        · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.2 ⟨hx, hxC⟩)))
      refine Finset.Subset.antisymm hsub fun x hx => Finset.mem_sdiff.2 ⟨?_, Finset.disjoint_left.1 h7 hx⟩
      rw [h8]; exact Finset.mem_union_left _ hx

include hK in

theorem vanish (C : Finset V) (d : ℤ) (h : ∀ D ∈ K, D ⊆ C → ∀ i, i < d - D.card → Subsingleton (homology (F6.capLink K C D) i)) :
    ∀ i, i < d → Subsingleton (homology K i) := by
  have key : ∀ p : ℕ, ∀ i, i < d → Subsingleton (homology (F6.stage K C p) i) := by
    intro p
    induction p with
    | zero =>
      intro i hi
      have e : F6.stage K C 0 = F6.capLink K C ∅ := by
        ext s
        rw [F6.Stage.mem_stage, mem_cap hK (Finset.empty_subset _), Finset.union_empty, Nat.le_zero, Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
      rw [e]
      exact h ∅ hK.1 (Finset.empty_subset _) i (by simpa using hi)
    | succ p ih =>
      intro i hi
      refine F31.CplxGlue.homology_subsingleton_of_rel (F6.stage K C p) (F6.stage K C (p + 1)) (F6.stage_isComplex K C p hK) (F6.stage_isComplex K C (p + 1) hK)
        (F6.stage_subset_succ K C p) i (ih i hi) ?_
      have := F31.CplxGlue.rel_stage_subsingleton K C hK (p + 1) (by omega) i fun τ hτ => by
        rw [F6.capFaces, Finset.mem_filter] at hτ
        refine h τ hτ.1 hτ.2.1 _ ?_
        rw [hτ.2.2]; omega
      exact this
  intro i hi
  have := key C.card i hi
  rwa [F6.stage_of_card_le K C C.card le_rfl] at this

include hK in
theorem cap_link {F D : Finset V} (hF : F ∈ K) (hD : D ∈ link K F) (hDC : D ⊆ C) :
    F6.capLink (link K F) C D = link (F6.capLink K C (D ∪ F ∩ C)) (F \ C) := by
  have hL := F31.CplxGlue.isComplex_link K F hK hF
  have hDC' : D ∪ F ∩ C ⊆ C := Finset.union_subset hDC Finset.inter_subset_right
  ext X
  have e : X ∪ F \ C ∪ (D ∪ F ∩ C) = X ∪ D ∪ F := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [mem_cap hL hDC, F31.CplxGlue.mem_link, F31.CplxGlue.mem_link, mem_cap hK hDC', mem_cap hK hDC', e]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨⟨hK.2 _ h3 _ ?_, h4⟩, (Finset.disjoint_union_left.1 h2).1.mono_right Finset.sdiff_subset, h3, Finset.disjoint_union_left.2 ⟨h4, Finset.sdiff_disjoint⟩⟩
    intro x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
  · rintro ⟨⟨h1, h2⟩, h3, h4, -⟩
    refine ⟨⟨hK.2 _ h4 _ Finset.subset_union_left, Finset.disjoint_union_left.2 ⟨?_, ((F31.CplxGlue.mem_link K F D).1 hD).2.1⟩, h4⟩, h2⟩
    rw [Finset.disjoint_left] at h2 h3 ⊢
    exact fun x hx hxF => h3 hx (Finset.mem_sdiff.2 ⟨hxF, h2 hx⟩)

include hK in

theorem cm_glue (C : Finset V) (d : ℤ) (h : ∀ D ∈ K, D ⊆ C → IsCM (F6.capLink K C D) ∧ dim (F6.capLink K C D) + D.card = d) : IsCM K ∧ dim K = d := by
  have hle : ∀ s ∈ K, (s.card : ℤ) ≤ d + 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := cap_split hK (C := C) hs
    have h3 := F31.CplxGlue.card_le_dim h2
    have h4 := (h _ h1 Finset.inter_subset_right).2
    have h5 := Finset.card_sdiff_add_card_inter s C
    omega
  refine ⟨⟨hK, fun F hF i hi => ?_⟩, ?_⟩
  · have hL := F31.CplxGlue.isComplex_link K F hK hF
    refine vanish hL C (d - F.card) (fun D hD hDC j hj => ?_) i (lt_of_lt_of_le hi ?_)
    · obtain ⟨a1, a2, a3⟩ := (F31.CplxGlue.mem_link K F D).1 hD
      have hD' : D ∪ F ∩ C ∈ K := hK.2 _ a3 _ (Finset.union_subset_union_right Finset.inter_subset_left)
      have hDC' : D ∪ F ∩ C ⊆ C := Finset.union_subset hDC Finset.inter_subset_right
      obtain ⟨c1, c2⟩ := h _ hD' hDC'
      have hx : F \ C ∈ F6.capLink K C (D ∪ F ∩ C) := by
        refine (mem_cap hK hDC').2 ⟨hK.2 _ a3 _ ?_, Finset.sdiff_disjoint⟩
        intro x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [cap_link hK hF hD hDC]
      refine c1.2 _ hx j ?_
      rw [F31.CplxGlue.dim_link_of_isPure _ c1.1 (F31.PureGlue.isPure_of_isCM _ c1) _ hx]
      have b1 : (D ∪ F ∩ C).card = D.card + (F ∩ C).card := Finset.card_union_of_disjoint (a2.mono_right Finset.inter_subset_left)
      have b2 := Finset.card_sdiff_add_card_inter F C
      omega
    · obtain ⟨t, ht, he⟩ := F31.CplxGlue.exists_card_dim ⟨∅, hL.1⟩
      obtain ⟨-, a2, a3⟩ := (F31.CplxGlue.mem_link K F t).1 ht
      have := hle _ a3
      rw [Finset.card_union_of_disjoint a2] at this
      push_cast at this; omega
  · obtain ⟨c1, c2⟩ := h ∅ hK.1 (Finset.empty_subset _)
    obtain ⟨t, ht, he⟩ := F31.CplxGlue.exists_card_dim ⟨∅, c1.1.1⟩
    have h1 := ((mem_cap hK (Finset.empty_subset _)).1 ht).1
    rw [Finset.union_empty] at h1
    exact F31.CplxGlue.dim_eq_of h1 (by rw [he]; simp at c2; omega) hle

end Abs

section Img
variable {V U : Type} [LinearOrder V] [LinearOrder U] {K : Finset (Finset V)} (hK : IsComplex K) (ι : V → U)
  (hi : ∀ a b, {a} ∈ K → {b} ∈ K → ι a = ι b → a = b)

include hK in
theorem vtx {s : Finset V} (hs : s ∈ K) {a : V} (ha : a ∈ s) : {a} ∈ K := hK.2 s hs _ (Finset.singleton_subset_iff.2 ha)

include hK hi in
theorem img_sub {s t : Finset V} (hs : s ∈ K) (ht : t ∈ K) (h : s.image ι ⊆ t.image ι) : s ⊆ t := by
  intro a ha
  obtain ⟨b, hb, he⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem ι ha))
  rw [← hi b a (vtx hK ht hb) (vtx hK hs ha) he]; exact hb

include hK hi in
theorem img_card {s : Finset V} (hs : s ∈ K) : (s.image ι).card = s.card :=
  Finset.card_image_of_injOn fun a ha b hb he => hi a b (vtx hK hs ha) (vtx hK hs hb) he

include hK in
theorem img_cx : IsComplex (K.image (Finset.image ι)) := by
  refine ⟨Finset.mem_image.2 ⟨∅, hK.1, Finset.image_empty _⟩, fun t ht t' htt => ?_⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
  refine Finset.mem_image.2 ⟨s.filter fun a => ι a ∈ t', hK.2 s hs _ (Finset.filter_subset _ _), ?_⟩
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (htt hx)
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hx⟩, rfl⟩

include hK hi in
/-- the image of a complex under a vertex map that is injective on the vertices is isomorphic to it -/
theorem iso_image : SimpIso K (K.image (Finset.image ι)) := by
  have hY := img_cx hK ι
  have mv : ∀ a, a ∈ verts K ↔ {a} ∈ K := fun a => F18.JoinApi.mem_verts_iff K a
  have mv' : ∀ a, a ∈ verts (K.image (Finset.image ι)) ↔ {a} ∈ K.image (Finset.image ι) := fun a => F18.JoinApi.mem_verts_iff _ a
  refine F18.JoinApi.simpIso_of_bijOn K _ (fun s hs a ha => (mv a).2 (vtx hK hs ha)) (fun s hs a ha => (mv' a).2 (vtx hY hs ha)) ι
    (fun a ha => (mv' _).2 (Finset.mem_image.2 ⟨{a}, (mv a).1 ha, Finset.image_singleton _ _⟩)) (fun a ha b hb he => hi a b ((mv a).1 ha) ((mv b).1 hb) he)
    (fun b hb => ?_) fun s hs => ⟨fun h => Finset.mem_image_of_mem _ h, fun h => ?_⟩
  · obtain ⟨s, h1, h2⟩ := Finset.mem_image.1 ((mv' b).1 hb)
    have h3 : b ∈ s.image ι := by rw [h2]; exact Finset.mem_singleton_self b
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h3
    exact ⟨a, (mv a).2 (vtx hK h1 ha), rfl⟩
  · obtain ⟨t, h1, h2⟩ := Finset.mem_image.1 h
    refine hK.2 t h1 s fun a ha => ?_
    have h3 : ι a ∈ t.image ι := by rw [h2]; exact Finset.mem_image_of_mem ι ha
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h3
    rw [← hi b a (vtx hK h1 hb) ((mv a).1 (hs ha)) he]; exact hb

include hK hi in
theorem img_facets {s : Finset V} (hs : s ∈ K) : s.image ι ∈ facets (K.image (Finset.image ι)) ↔ s ∈ facets K := by
  rw [F31.CplxGlue.mem_facets, F31.CplxGlue.mem_facets]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hs, fun t ht hst => Finset.Subset.antisymm hst (img_sub hK ι hi ht hs ?_)⟩
    rw [h _ (Finset.mem_image_of_mem _ ht) (Finset.image_subset_image hst)]
  · rintro ⟨-, h⟩
    refine ⟨Finset.mem_image_of_mem _ hs, fun t ht hst => ?_⟩
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
    rw [h t' ht' (img_sub hK ι hi hs ht' hst)]

end Img

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsOuter (cs : CoxeterSystem M W) (m : ℕ) (a : AtomOf (FUSS.FussVtx B)) : Prop := ∃ v ∈ a.val, v.root ∈ positiveRoots cs ∧ (m + 1) / 2 < v.colour

noncomputable abbrev KS [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) : Finset (Finset (AtomOf (FUSS.FussVtx B))) :=
  R3EVEN.KG cs χ m (R3EVEN.fuS χ m) A w

open Classical in
/-- the set of the outer atoms of `K_S(m)` -/
noncomputable def OutA [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) : Finset (AtomOf (FUSS.FussVtx B)) :=
  (F16.verts (KS χ A w m)).filter (IsOuter cs m)

end Defs

section Cap
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {m : ℕ}

include hχ in

theorem grow2 {k : ℕ} (hk : m = 2 * k + 1) {A : Set Vs} {w z g : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hh : ∀ x ∈ h, Gd Q m w z h x)
    {N : Finset Q.B} {V : Submodule ℝ Vs} (hF : Fr Q A w N V g) (hN : Nh Q m h ⊆ N) (hV : Sp Q (pl Q m h) ≤ V) :
    ∃ h', Face Q m true h' ∧ (∀ x ∈ h', Gd Q m w g h' x) ∧ (∀ v ∈ fc Q m h' g, v.pt ∈ R3EVEN.flat Q.M A) ∧ h ⊆ h' ∧
      (∀ x ∈ h', x ∈ h ∨ x.2 = k + 1 ∨ x.2 = m + 1) ∧ (h' ⊆ h → N ⊆ Nh Q m h ∧ V ⊓ Fq Q ≤ Sp Q (pl Q m h) ⊓ Fq Q) := by
  classical
  have hp : ∀ x ∈ pl Q m h, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ (col Q true x.1, m + 1 - x.2) ∈ pl Q m h ∧ x.1 ∈ V := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hx
    rcases hh x h1 with ⟨h4, -⟩ | ⟨-, -, h4, h5, -⟩
    · omega
    · exact ⟨h4, h2, h3, (mem_pl Q).2 ⟨h5, by dsimp only; omega⟩, hV (Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  have hord : Ord Q (pl Q m h) := face_ord Q hf (Finset.filter_subset _ _) fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩
  set P := pl Q m h with hP
  have hrel : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Rel Q true x y := fun x hx y hy hne => hf.2 x ((mem_pl Q).1 hx).1 y ((mem_pl Q).1 hy).1 hne
  set Dm := P.filter fun x => x.2 ≤ k with hDm
  set Dp := P.filter fun x => k + 2 ≤ x.2 with hDp
  set Xc := P.filter fun x => x.2 = k + 1 with hXc
  have mm : ∀ {x}, x ∈ Dm ↔ x ∈ P ∧ x.2 ≤ k := fun {x} => Finset.mem_filter
  have mp : ∀ {x}, x ∈ Dp ↔ x ∈ P ∧ k + 2 ≤ x.2 := fun {x} => Finset.mem_filter
  have mx : ∀ {x}, x ∈ Xc ↔ x ∈ P ∧ x.2 = k + 1 := fun {x} => Finset.mem_filter
  have hlt : ∀ x ∈ P, ∀ y ∈ P, x.2 < y.2 → E Q true x.1 y.1 = 0 := fun x hx y hy hl => (hrel x hx y hy fun h => by rw [h] at hl; exact lt_irrefl _ hl).1 hl
  have sm : ∀ x ∈ Dm, (col Q true x.1, m + 1 - x.2) ∈ Dp := fun x hx => by
    obtain ⟨h1, h2⟩ := mm.1 hx
    exact mp.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩
  have sp : ∀ x ∈ Dp, (col Q true x.1, m + 1 - x.2) ∈ Dm := fun x hx => by
    obtain ⟨h1, h2⟩ := mp.1 hx
    exact mm.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩
  -- the central space
  obtain ⟨u, hu, hVu⟩ := hF.nc
  have hncV : Nc Q V := hVu ▸ nc_mov Q hu
  set U := Cu Q (Cv Q V Dp) Dm with hU
  have mU : ∀ {y}, y ∈ U ↔ (y ∈ V ∧ ∀ x ∈ Dp, E Q true y x.1 = 0) ∧ ∀ x ∈ Dm, E Q true x.1 y = 0 := Iff.rfl
  have hncU : Nc Q U := by
    refine nc_Cu Q (nc_Cv Q hncV Dp (fun x hx => ⟨(hp x (mp.1 hx).1).1.1, (hp x (mp.1 hx).1).2.2.2.2⟩) (ord_mono Q hord (Finset.filter_subset _ _))) Dm
      (fun x hx => ⟨(hp x (mm.1 hx).1).1.1, (hp x (mm.1 hx).1).2.2.2.2, fun y hy => ?_⟩) (ord_mono Q hord (Finset.filter_subset _ _))
    exact hlt x (mm.1 hx).1 y (mp.1 hy).1 (by have := (mm.1 hx).2; have := (mp.1 hy).2; omega)
  have hUq : ∀ y ∈ U, col Q true y ∈ U := by
    intro y hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := mU.1 hy
    refine mU.2 ⟨⟨hF.stab y h1, fun x hx => ?_⟩, fun x hx => ?_⟩
    · have := h3 _ (sp x hx)
      dsimp only at this
      rw [← col_col Q true x.1, E_colcol]; exact this
    · have := h2 _ (sm x hx)
      dsimp only at this
      rw [← col_col Q true x.1, E_colcol]; exact this
  have hX : Gc Q (Xc.image Prod.fst) := by
    refine ⟨fun b hb => ?_, fun b hb b' hb' hne => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      exact (hp x (mx.1 hx).1).1
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb'
      exact ((hrel x (mx.1 hx).1 y (mx.1 hy).1 fun h => hne (by rw [h])).2.2 ((mx.1 hx).2.trans (mx.1 hy).2.symm)).1
  have hXU : ∀ b ∈ Xc.image Prod.fst, b ∈ U := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := mx.1 hx
    refine mU.2 ⟨⟨(hp x h1).2.2.2.2, fun y hy => ?_⟩, fun y hy => ?_⟩
    · exact hlt x h1 y (mp.1 hy).1 (by have := (mp.1 hy).2; omega)
    · exact hlt y (mm.1 hy).1 x h1 (by have := (mm.1 hy).2; omega)
  have hXq : ∀ b ∈ Xc.image Prod.fst, col Q true b ∈ Xc.image Prod.fst := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h1, h2⟩ := mx.1 hx
    exact Finset.mem_image.2 ⟨_, mx.2 ⟨(hp x h1).2.2.2.1, by dsimp only; omega⟩, rfl⟩
  obtain ⟨T, hT, hXT, hTU, hTq, hTs⟩ := extend Q hncU hX hXU hXq hUq
  -- the new labels
  set D := Dm ∪ Dp ∪ T.image (fun b => (b, k + 1)) with hD
  have mD : ∀ {x}, x ∈ D ↔ (x ∈ Dm ∨ x ∈ Dp) ∨ (x.1 ∈ T ∧ x.2 = k + 1) := fun {x} => by
    rw [hD, Finset.mem_union, Finset.mem_union, Finset.mem_image]
    refine or_congr_right ⟨?_, fun h => ⟨x.1, h.1, Prod.ext rfl h.2.symm⟩⟩
    rintro ⟨b, hb, rfl⟩; exact ⟨hb, rfl⟩
  have hDg : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m ∧ x.1 ∈ V ∧ (col Q true x.1, m + 1 - x.2) ∈ D := by
    intro x hx
    rcases mD.1 hx with (h1 | h1) | ⟨h1, h2⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := hp x (mm.1 h1).1
      exact ⟨p1, p2, p3, p5, mD.2 (Or.inl (Or.inr (sm x h1)))⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := hp x (mp.1 h1).1
      exact ⟨p1, p2, p3, p5, mD.2 (Or.inl (Or.inl (sp x h1)))⟩
    · exact ⟨hT.1 _ h1, by omega, by omega, (mU.1 (hTU _ h1)).1.1, mD.2 (Or.inr ⟨hTq _ h1, by dsimp only; omega⟩)⟩
  have mix : ∀ x, x ∈ Dm ∨ x ∈ Dp → ∀ y : Lb, y.1 ∈ T → y.2 = k + 1 → Rel Q true x y := by
    intro x hx y hy hy2
    obtain ⟨⟨-, h2⟩, h3⟩ := mU.1 (hTU _ hy)
    rcases hx with hx | hx
    · have := (mm.1 hx).2
      exact ⟨fun _ => h3 x hx, fun h => by omega, fun h => by omega⟩
    · have := (mp.1 hx).2
      exact ⟨fun h => by omega, fun _ => h2 x hx, fun h => by omega⟩
  have old : ∀ x, x ∈ Dm ∨ x ∈ Dp → x ∈ P := fun x hx => hx.elim (fun h => (mm.1 h).1) fun h => (mp.1 h).1
  have hR : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Rel Q true x y := by
    intro x hx y hy hne
    rcases mD.1 hx with h1 | ⟨h1, h2⟩ <;> rcases mD.1 hy with h3 | ⟨h3, h4⟩
    · exact hrel x (old x h1) y (old y h3) hne
    · exact mix x h1 y h3 h4
    · exact rel_symm Q (mix y h3 x h1 h2)
    · have hne' : x.1 ≠ y.1 := fun h => hne (Prod.ext h (h2.trans h4.symm))
      exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hT.2 _ h1 _ h3 hne', hT.2 _ h3 _ h1 hne'.symm⟩⟩
  obtain ⟨r1, r2, r3⟩ := face_of Q (by omega) hF hDg hR
  have hPD : P ⊆ D := by
    intro x hx
    rcases Nat.lt_trichotomy x.2 (k + 1) with h1 | h1 | h1
    · exact mD.2 (Or.inl (Or.inl (mm.2 ⟨hx, by omega⟩)))
    · exact mD.2 (Or.inr ⟨hXT (Finset.mem_image_of_mem _ (mx.2 ⟨hx, h1⟩)), h1⟩)
    · exact mD.2 (Or.inl (Or.inr (mp.2 ⟨hx, by omega⟩)))
  refine ⟨lb Q m D N, r1, r2, r3, fun x hx => ?_, fun x hx => ?_, fun hs => ⟨fun j hj => ?_, ?_⟩⟩
  · rcases hh x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
    · have hxe : (simpleRoot j, m + 1) = x := Prod.ext he.symm h1.symm
      exact (mem_lb Q).2 (Or.inr ⟨j, hN ((mem_Nh Q).2 ⟨hj, hxe ▸ hx⟩), hxe⟩)
    · exact (mem_lb Q).2 (Or.inl (hPD ((mem_pl Q).2 ⟨hx, h1, h2⟩)))
  · rcases (mem_lb Q).1 hx with hx | ⟨j, -, rfl⟩
    · rcases mD.1 hx with h1 | ⟨-, h1⟩
      · exact Or.inl ((mem_pl Q).1 (old x h1)).1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr rfl)
  · exact (mem_Nh Q).2 ⟨hF.black j hj, hs ((mem_lb Q).2 (Or.inr ⟨j, hj, rfl⟩))⟩
  · -- the fixed vectors
    have hTP : ∀ b ∈ T, b ∈ Sp Q P := fun b hb => by
      have h1 : (b, k + 1) ∈ h := hs ((mem_lb Q).2 (Or.inl (mD.2 (Or.inr ⟨hb, rfl⟩))))
      exact Submodule.subset_span ⟨(b, k + 1), (mem_pl Q).2 ⟨h1, by dsimp only; omega⟩, rfl⟩
    rintro y ⟨hy, hq⟩
    refine ⟨?_, hq⟩
    rw [SetLike.mem_coe, mem_Fq] at hq
    have tri : ∀ D' : Finset Lb, D' ⊆ Dm → ∃ v ∈ Sp Q P, v ∈ V ∧ col Q true v = v ∧ ∀ x ∈ D', E Q true x.1 (y - v) = 0 := by
      intro D' hD'
      induction D' using Finset.induction_on_max_value (P1MK.pos Q true) with
      | empty => exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, map_zero _, by simp⟩
      | insert a s ha hmx ih =>
        obtain ⟨v, h1, h2, h3, h4⟩ := ih ((Finset.subset_insert a s).trans hD')
        have haD := hD' (Finset.mem_insert_self a s)
        have haP := (mm.1 haD).1
        have hqP := (mp.1 (sm a haD))
        set c := 2 * E Q true a.1 (y - v) with hc
        have hsub : ∀ x ∈ Dm, E Q true x.1 (col Q true a.1) = 0 := fun x hx =>
          hlt x (mm.1 hx).1 (col Q true a.1, m + 1 - a.2) hqP.1 (lt_of_le_of_lt (mm.1 hx).2 (lt_of_lt_of_le (by omega) hqP.2))
        refine ⟨v + c • (a.1 + col Q true a.1), Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span ⟨a, haP, rfl⟩) (Submodule.subset_span ⟨_, hqP.1, rfl⟩))),
          Submodule.add_mem _ h2 (Submodule.smul_mem _ _ (Submodule.add_mem _ (hp a haP).2.2.2.2 (hF.stab _ (hp a haP).2.2.2.2))), ?_, fun x hx => ?_⟩
        · rw [map_add, map_smul, map_add, col_col, h3, add_comm a.1]
        · have e : y - (v + c • (a.1 + col Q true a.1)) = (y - v) + (-c) • (a.1 + col Q true a.1) := by module
          have hxD : x ∈ Dm := hD' hx
          rw [e, Ea, Es, Ea, hsub x hxD]
          rcases Finset.mem_insert.1 hx with rfl | hx
          · rw [Eself Q (hp x haP).1.1, hc]; ring
          · rw [h4 x hx, hord x (mm.1 hxD).1 a haP (fun h => ha (h ▸ hx)) (hmx x hx)]; ring
    obtain ⟨v, h1, h2, h3, h4⟩ := tri Dm (Finset.Subset.refl _)
    have h5 : col Q true (y - v) = y - v := by rw [map_sub, hq, h3]
    have h6 : y - v ∈ U := mU.2 ⟨⟨Submodule.sub_mem _ hy h2, fun x hx => by
      have := h4 _ (sp x hx)
      dsimp only at this
      rw [← col_col Q true x.1, ← h5, E_colcol]; exact this⟩, h4⟩
    have h7 := hTs _ h6 h5
    have h8 : Submodule.span ℝ (T : Set Vs) ≤ Sp Q P := Submodule.span_le.2 hTP
    have h9 := Submodule.add_mem _ (h8 h7) h1
    rwa [sub_add_cancel] at h9

include hχ in
theorem mk (hm : 1 ≤ m) {A : Set Vs} {w z : Q.G} {h : Finset Lb} (hf : Face Q m true h) (hg : ∀ x ∈ h, Gd Q m w z h x) (hY : ∀ v ∈ fc Q m h z, v.pt ∈ R3EVEN.flat Q.M A) :
    os (Tw Q χ m false w) (fc Q m h z) ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w) ∧ (os (Tw Q χ m false w) (fc Q m h z)).biUnion AtomOf.val = fc Q m h z := by
  have hst := gd_stable Q hχ hm (z := z) hg
  exact ⟨os_mem (Yf_cx Q hχ hm A) ((mem_Yf Q).2 ⟨fc_cpf Q hχ hm hf z, hY⟩) hst.1 hst.2, os_union hst.1⟩

include hχ in
/-- the atoms of a stable face in terms of the labels -/
theorem os_lab (hm : 1 ≤ m) {w z : Q.G} {h : Finset Lb} (hg : ∀ x ∈ h, Gd Q m w z h x) {a : AtomOf Vx} :
    a ∈ os (Tw Q χ m false w) (fc Q m h z) ↔ ∃ x ∈ h, a.val = {io Q m z x, io Q m z (tau Q m x)} := by
  constructor
  · intro ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨x, hx, by rw [← (Tw_io Q hχ hm hg hx).1]; rfl⟩
  · rintro ⟨x, hx, he⟩
    have : a = AtomOf.emb Vx {io Q m z x, Tw Q χ m false w (io Q m z x)} := atom_ext (by rw [he, (Tw_io Q hχ hm hg hx).1]; rfl)
    rw [this]
    exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx))

theorem io_outer {k : ℕ} {w z : Q.G} {h : Finset Lb} {x : Lb} (hx : Gd Q (2 * k + 1) w z h x) :
    ((io Q (2 * k + 1) z x).root ∈ positiveRoots Q.cs ∧ (2 * k + 1 + 1) / 2 < (io Q (2 * k + 1) z x).colour) ↔ k + 1 < x.2 ∧ x.2 ≤ 2 * k + 1 := by
  change (IsPosRoot Q (icode Q (2 * k + 1) x).1 ∧ (2 * k + 1 + 1) / 2 < (icode Q (2 * k + 1) x).2) ↔ _
  rcases hx with ⟨h4, j, -, h5, -⟩ | ⟨h4, h5, h6, -⟩
  · have h7 : x = (simpleRoot j, 2 * k + 1 + 1) := Prod.ext h5 h4
    constructor
    · rintro ⟨h1, -⟩
      rw [h7, root_last] at h1
      exact absurd h1 (neg_not_pos Q j)
    · intro h1; omega
  · have h7 : icode Q (2 * k + 1) x = x := by unfold icode; rw [if_pos ⟨h4, h5⟩]
    rw [h7]
    constructor
    · rintro ⟨-, h1⟩; omega
    · intro h1; exact ⟨h6, by omega⟩

include hχ in
/-- outer atoms in terms of the labels -/
theorem outer_lab {k : ℕ} {w z : Q.G} {h : Finset Lb} (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w z h x) {x : Lb} (hx : x ∈ h) {a : AtomOf Vx}
    (ha : a.val = {io Q (2 * k + 1) z x, io Q (2 * k + 1) z (tau Q (2 * k + 1) x)}) : IsOuter Q.cs (2 * k + 1) a ↔ x.2 ≠ k + 1 ∧ x.2 ≤ 2 * k + 1 := by
  have h1 := io_outer Q (hg x hx)
  have h2 := io_outer Q (hg _ (Tw_io Q hχ (by omega) hg hx).2.1)
  have h3 : IsOuter Q.cs (2 * k + 1) a ↔ (k + 1 < x.2 ∧ x.2 ≤ 2 * k + 1) ∨ (k + 1 < (tau Q (2 * k + 1) x).2 ∧ (tau Q (2 * k + 1) x).2 ≤ 2 * k + 1) := by
    rw [← h1, ← h2]
    unfold IsOuter
    rw [ha]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [h3]
  have h4 : 1 ≤ x.2 := by
    rcases hg x hx with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  unfold tau
  split_ifs with h5
  · omega
  · dsimp only
    rcases hg x hx with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega

include hχ in
/-- a simplex that no simplex with the same outer atoms contains is a facet -/
theorem cap_facet {k : ℕ} (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w))
    (hmax : ∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w), s ⊆ t → (∀ a ∈ t, IsOuter Q.cs (2 * k + 1) a → a ∈ s) → s = t) :
    ∀ t ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w), s ⊆ t → s = t := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  obtain ⟨h, z, hf, hg, hsu, hfr, hse, -⟩ := coded_face Q hχ ho A w hs
  refine (lem6 Q hχ hm ho A w hs hf hsu).2.2.2 fun N' V' g' hF hab => ?_
  obtain ⟨h', r1, r2, r3, r4, r6, r5⟩ := grow2 Q hχ rfl hf hg hF hab.1 hab.2.1
  have hio : ∀ x ∈ h, io Q (2 * k + 1) z x = io Q (2 * k + 1) g' x := by
    intro x hx
    unfold io
    congr 2
    rcases hg x hx with ⟨h1, j, hj, he, -⟩ | ⟨h1, h2, -⟩
    · rw [vec_last Q h1, map_neg, map_neg, he, hab.2.2.2 j ((mem_Nh Q).2 ⟨hj, by rw [← he, ← h1]; exact hx⟩)]
    · rw [vec_mid Q ⟨h1, h2⟩, hab.2.2.1 _ (Submodule.subset_span ⟨x, (mem_pl Q).2 ⟨hx, h1, h2⟩, rfl⟩)]
  obtain ⟨hT, hTu⟩ := mk Q hχ hm r1 r2 r3
  have hsub : fc Q (2 * k + 1) h z ⊆ fc Q (2 * k + 1) h' g' := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    rw [hio x hx]
    exact Finset.mem_image_of_mem _ (r4 hx)
  have hsT : s ⊆ os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h' g') := by
    rw [hse]; exact Finset.map_subset_map.2 (Finset.image_subset_image hsub)
  have he := hmax _ hT hsT fun a ha hao => by
    obtain ⟨x, hx, hv⟩ := (os_lab Q hχ hm r2).1 ha
    obtain ⟨o1, o2⟩ := (outer_lab Q hχ r2 hx hv).1 hao
    have hxh : x ∈ h := by rcases r6 x hx with h1 | h1 | h1 <;> first | exact h1 | omega
    rw [hse]
    exact (os_lab Q hχ hm hg).2 ⟨x, hxh, by rw [hv, hio x hxh, hio _ (Tw_io Q hχ hm hg hxh).2.1]⟩
  have hfe : fc Q (2 * k + 1) h z = fc Q (2 * k + 1) h' g' := by rw [← hsu, he, hTu]
  have hh : h' ⊆ h := by
    intro x hx
    have h1 : io Q (2 * k + 1) g' x ∈ fc Q (2 * k + 1) h z := by rw [hfe]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
    rw [← (io_inj Q (hf.1 y hy) (r1.1 x hx) h2).1]; exact hy
  obtain ⟨p1, p2⟩ := r5 hh
  exact add_le_add (Finset.card_le_card p1) (Submodule.finrank_mono p2)

include hχ in
/-- each simplex at an odd level has at most as many vertices as some simplex at level one -/
theorem card_one (ho : Odd m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ orbitC (R3EVEN.cpfmY Q.cs χ m A) (Tw Q χ m false w)) :
    ∃ s1 ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w), s.card ≤ s1.card := by
  obtain ⟨h, z, hf, hg, hsu, hfr, hse, -⟩ := coded_face Q hχ ho A w hs
  have hc := (lem6 Q hχ ho.pos ho A w hs hf hsu).2.1
  obtain ⟨u, hu, hVu⟩ := hfr.nc
  obtain ⟨T, hT, -, hTU, hTq, hTs⟩ := extend Q (hVu ▸ nc_mov Q hu : Nc Q (Sp Q (pl Q m h))) (X := ∅) ⟨by simp, by simp⟩ (by simp) (by simp) hfr.stab
  obtain ⟨p1, p2, p3⟩ := face_of Q (m := 1) le_rfl hfr (D := on Q T) (fun x hx => by
    obtain ⟨h1, h2⟩ := (ODDLEM.mem_on Q).1 hx
    exact ⟨hT.1 _ h1, h2.ge, h2.le, hTU _ h1, (ODDLEM.mem_on Q).2 ⟨hTq _ h1, by dsimp only; omega⟩⟩) (on_face Q hT).2
  obtain ⟨q1, q2⟩ := mk Q hχ le_rfl p1 p2 p3
  refine ⟨_, q1, ?_⟩
  rw [← hc, ← (lem6 Q hχ le_rfl odd_one A w q1 p1 q2).2.1]
  refine add_le_add (Finset.card_le_card fun j hj => ?_) (Submodule.finrank_mono ?_)
  · exact (mem_Nh Q).2 ⟨((mem_Nh Q).1 hj).1, (mem_lb Q).2 (Or.inr ⟨j, hj, rfl⟩)⟩
  · rintro y ⟨hy, hq⟩
    refine ⟨?_, hq⟩
    have h1 := hTs y hy ((mem_Fq Q).1 hq)
    refine (Submodule.span_mono ?_ : Submodule.span ℝ (T : Set Vs) ≤ _) h1
    intro b hb
    exact ⟨(b, 1), (mem_pl Q).2 ⟨(mem_lb Q).2 (Or.inl ((ODDLEM.mem_on Q).2 ⟨hb, rfl⟩)), le_rfl, le_rfl⟩, rfl⟩

end Cap

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Centre
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {k : ℕ}

theorem kap_one (b : Vs) : ODDLEM.kap k false (b, 1) = (b, k + 1) := by simp [ODDLEM.kap, kc]
theorem kap_two (b : Vs) : ODDLEM.kap k false (b, 2) = (b, 2 * k + 2) := by simp [ODDLEM.kap, kc]

/-- the good labels at level one -/
theorem gd_good {w z : Q.G} {h : Finset Lb} (hh : ∀ x ∈ h, Gd Q 1 w z h x) {x : Lb} (hx : x ∈ h) : Good Q false x := by
  refine ⟨gd_lab Q (hh x hx), ?_⟩
  rintro ⟨h1, h2⟩
  rcases hh x hx with ⟨h3, -⟩ | ⟨h6, -, h3, h4, -⟩
  · have h5 : x.2 ≤ 1 := h2
    omega
  · have h5 : IsPosRoot Q (col Q true x.1) := by
      rcases hh _ h4 with ⟨h5, -⟩ | ⟨-, -, h5, -⟩
      · dsimp only at h5; omega
      · exact h5
    exact sn_not Q h5 h3 h1

theorem io_kap (hk : 1 ≤ k) {y : Lb} (hy : Good Q false y) (z : Q.G) : io Q (2 * k + 1) z (ODDLEM.kap k false y) = psi Q k false (io Q 1 z y) := by
  unfold io
  rw [psi_cv Q k false hy, kap_vec Q hk false hy, map_smul]

theorem pt_kap (hk : 1 ≤ k) {y : Lb} (hy : Good Q false y) (z : Q.G) : (io Q (2 * k + 1) z (ODDLEM.kap k false y)).pt = (io Q 1 z y).pt := by
  change grp Q z (vec Q (2 * k + 1) true (ODDLEM.kap k false y)) = grp Q z (vec Q 1 true y)
  rw [kap_vec Q hk false hy]
  simp [ODDLEM.sg]

include hχ in
/-- the map `iota` on a stable face of level one, in terms of the labels -/
theorem iota_os (hk : 1 ≤ k) {w z : Q.G} {h : Finset Lb} (hf : Face Q 1 true h) (hg : ∀ x ∈ h, Gd Q 1 w z h x) :
    (os (Tw Q χ 1 false w) (fc Q 1 h z)).image (iota Q.cs (2 * k + 1)) = os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) (h.image (ODDLEM.kap k false)) z) := by
  have hc := fc_cpf Q hχ le_rfl hf z
  have hT := (gd_stable Q hχ le_rfl (z := z) hg).1
  have h1 : iota Q.cs (2 * k + 1) = am (mid Q.cs (2 * k + 1)) := rfl
  rw [h1, os_am (T' := Tw Q χ (2 * k + 1) false w) (mid Q.cs (2 * k + 1)) fun v hv => ?_]
  · congr 1
    unfold fc
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun y hy => ?_
    rw [Function.comp_apply, Function.comp_apply, io_kap Q hk (gd_good Q hg hy)]
    exact mid_psi Q hχ w hc hT (Finset.mem_image_of_mem _ hy)
  · rw [mid_psi Q hχ w hc hT hv, mid_psi Q hχ w hc hT (OrbitApi.mem_of_image_eq hT hv)]
    exact psi_comm Q hχ hk false w hc hT hv

/-- the labels of a stable face in the centre copy and at the `-α_j`, read at level one -/
noncomputable def dn (k : ℕ) (h : Finset Lb) : Finset Lb := (h.filter fun x => x.2 = k + 1 ∨ x.2 = 2 * k + 2).image fun x => (x.1, if x.2 = k + 1 then 1 else 2)

theorem mem_dn {h : Finset Lb} {y : Lb} : y ∈ dn Q k h ↔ (y.2 = 1 ∧ (y.1, k + 1) ∈ h) ∨ (y.2 = 2 ∧ (y.1, 2 * k + 2) ∈ h) := by
  unfold dn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    by_cases h3 : x.2 = k + 1
    · left; dsimp only; rw [if_pos h3]; exact ⟨rfl, by rw [← h3]; exact h1⟩
    · right; dsimp only; rw [if_neg h3]
      have h4 := h2.resolve_left h3
      exact ⟨rfl, by rw [← h4]; exact h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, Finset.mem_filter.2 ⟨h2, Or.inl rfl⟩, Prod.ext rfl (by dsimp only; rw [if_pos rfl, h1])⟩
    · exact ⟨_, Finset.mem_filter.2 ⟨h2, Or.inr rfl⟩, Prod.ext rfl (by dsimp only; rw [if_neg (by omega), h1])⟩

include hχ in

theorem centre (hk : 1 ≤ k) {A : Set Vs} {w z : Q.G} {h : Finset Lb} (hf : Face Q (2 * k + 1) true h) (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w z h x)
    (hY : ∀ v ∈ fc Q (2 * k + 1) h z, v.pt ∈ R3EVEN.flat Q.M A) :
    Face Q 1 true (dn Q k h) ∧ (∀ x ∈ dn Q k h, Gd Q 1 w z (dn Q k h) x) ∧ (∀ v ∈ fc Q 1 (dn Q k h) z, v.pt ∈ R3EVEN.flat Q.M A) ∧
      ∀ a, a ∈ (os (Tw Q χ 1 false w) (fc Q 1 (dn Q k h) z)).image (iota Q.cs (2 * k + 1)) ↔ a ∈ os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h z) ∧ ¬ IsOuter Q.cs (2 * k + 1) a := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have up : ∀ y ∈ dn Q k h, ODDLEM.kap k false y ∈ h ∧ ((ODDLEM.kap k false y).2 = k + 1 ∨ (ODDLEM.kap k false y).2 = 2 * k + 2) := by
    intro y hy
    obtain ⟨b, c⟩ := y
    rcases (mem_dn Q).1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2; subst h1; rw [kap_one]; exact ⟨h2, Or.inl rfl⟩
    · dsimp only at h1 h2; subst h1; rw [kap_two]; exact ⟨h2, Or.inr rfl⟩
  have hg1 : ∀ x ∈ dn Q k h, Gd Q 1 w z (dn Q k h) x := by
    intro y hy
    obtain ⟨b, c⟩ := y
    rcases (mem_dn Q).1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2; subst h1
      rcases hg _ h2 with ⟨h3, -⟩ | ⟨-, -, h3, h4, h5⟩
      · dsimp only at h3; omega
      · refine Or.inr ⟨le_rfl, le_rfl, h3, (mem_dn Q).2 (Or.inl ⟨rfl, ?_⟩), h5⟩
        dsimp only at h4 ⊢
        rwa [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega] at h4
    · dsimp only at h1 h2; subst h1
      rcases hg _ h2 with ⟨-, j, h3, h4, h5⟩ | ⟨-, h3, -⟩
      · exact Or.inl ⟨rfl, j, h3, h4, h5⟩
      · dsimp only at h3; omega
  have hf1 : Face Q 1 true (dn Q k h) := by
    refine ⟨fun x hx => gd_lab Q (hg1 x hx), fun x hx y hy hne => ?_⟩
    exact (ODDLEM.kap_rel Q hk false (gd_good Q hg1 hx) (gd_good Q hg1 hy)).1 (hf.2 _ (up x hx).1 _ (up y hy).1 fun he => hne (ODDLEM.kap_inj Q hk false (gd_good Q hg1 hx) (gd_good Q hg1 hy) he))
  refine ⟨hf1, hg1, fun v hv => ?_, fun a => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    rw [← pt_kap Q hk (gd_good Q hg1 hy)]
    exact hY _ (Finset.mem_image_of_mem _ (up y hy).1)
  · rw [iota_os Q hχ hk hf1 hg1]
    have hsubh : (dn Q k h).image (ODDLEM.kap k false) ⊆ h := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact (up y hy).1
    have key : ∀ x ∈ h, ∀ a : AtomOf Vx, a.val = {io Q (2 * k + 1) z x, io Q (2 * k + 1) z (tau Q (2 * k + 1) x)} → (¬ IsOuter Q.cs (2 * k + 1) a ↔ x.2 = k + 1 ∨ x.2 = 2 * k + 2) := by
      intro x hx a ha
      rw [outer_lab Q hχ hg hx ha]
      have : x.2 ≤ 2 * k + 2 := by rcases hg x hx with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
      omega
    have tw : ∀ x ∈ h, ({io Q (2 * k + 1) z x, Tw Q χ (2 * k + 1) false w (io Q (2 * k + 1) z x)} : Finset Vx) = {io Q (2 * k + 1) z x, io Q (2 * k + 1) z (tau Q (2 * k + 1) x)} := fun x hx => by
      rw [(Tw_io Q hχ hm hg hx).1]
    constructor
    · intro ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      have hxh := hsubh hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.1 hx
      refine ⟨(os_lab Q hχ hm hg).2 ⟨x, hxh, tw x hxh⟩, (key x hxh _ (tw x hxh)).2 ?_⟩
      rw [← he]; exact (up y hy).2
    · rintro ⟨ha, hno⟩
      obtain ⟨x, hx, hv⟩ := (os_lab Q hχ hm hg).1 ha
      have h1 := (key x hx a hv).1 hno
      have h2 : x ∈ (dn Q k h).image (ODDLEM.kap k false) := by
        rcases h1 with h1 | h1
        · exact Finset.mem_image.2 ⟨(x.1, 1), (mem_dn Q).2 (Or.inl ⟨rfl, by rw [← h1]; exact hx⟩), by rw [kap_one, ← h1]⟩
        · exact Finset.mem_image.2 ⟨(x.1, 2), (mem_dn Q).2 (Or.inr ⟨rfl, by rw [← h1]; exact hx⟩), by rw [kap_two, ← h1]⟩
      have : a = AtomOf.emb Vx {io Q (2 * k + 1) z x, Tw Q χ (2 * k + 1) false w (io Q (2 * k + 1) z x)} := atom_ext (by rw [hv, ← tw x hx]; rfl)
      rw [this]
      exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h2))

include hχ in
/-- a stable face with outer labels only and a stable face of level one that fits it, on a sheet that agrees on the roots of the outer face, give a simplex -/
theorem join (hk : 1 ≤ k) {A : Set Vs} {w g g' : Q.G} {h h1 : Finset Lb} (hf : Face Q (2 * k + 1) true h) (hg : ∀ x ∈ h, Gd Q (2 * k + 1) w g h x)
    (hY : ∀ v ∈ fc Q (2 * k + 1) h g, v.pt ∈ R3EVEN.flat Q.M A) (ho : ∀ x ∈ h, x.2 ≠ k + 1 ∧ x.2 ≤ 2 * k + 1)
    (hf1 : Face Q 1 true h1) (hg1 : ∀ x ∈ h1, Gd Q 1 w g' h1 x) (hY1 : ∀ v ∈ fc Q 1 h1 g', v.pt ∈ R3EVEN.flat Q.M A)
    (hs : ∀ x ∈ h, grp Q g' (LL Q x.1) = grp Q g (LL Q x.1))
    (hc : ∀ x ∈ h, ∀ y ∈ h1, y.2 = 1 → (x.2 < k + 1 → E Q true x.1 y.1 = 0) ∧ (k + 1 < x.2 → E Q true y.1 x.1 = 0))
    (hj : ∀ j, (simpleRoot j, 2) ∈ h1 → ∀ x ∈ h, x.1 j = 0) :
    os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h g) ∪ (os (Tw Q χ 1 false w) (fc Q 1 h1 g')).image (iota Q.cs (2 * k + 1)) ∈
      orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w) := by
  classical
  have hm : 1 ≤ 2 * k + 1 := by omega
  set h2 := h1.image (ODDLEM.kap k false) with hh2
  have hio : fc Q (2 * k + 1) h g = fc Q (2 * k + 1) h g' := by
    refine Finset.image_congr fun x hx => ?_
    have h3 : 1 ≤ x.2 := by rcases hg x hx with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    unfold io
    congr 2
    rw [vec_mid Q ⟨h3, (ho x hx).2⟩, hs x hx]
  have cas : ∀ y ∈ h1, (y.2 = 1 ∧ IsPosRoot Q y.1 ∧ ODDLEM.kap k false y = (y.1, k + 1) ∧ (col Q true y.1, 1) ∈ h1 ∧ grp Q w (grp Q g' (LL Q y.1)) = -grp Q g' (LL Q (col Q true y.1))) ∨
      (y.2 = 2 ∧ ODDLEM.kap k false y = (y.1, 2 * k + 2) ∧ ∃ j, Q.chi.colour j ≠ true ∧ y.1 = simpleRoot j ∧ grp Q w (grp Q g' (LL Q y.1)) = grp Q g' (LL Q y.1)) := by
    intro y hy
    obtain ⟨b, c⟩ := y
    rcases hg1 _ hy with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6, h7⟩
    · dsimp only at h3; subst h3; exact Or.inr ⟨rfl, kap_two Q b, h4⟩
    · dsimp only at h3 h4 h6
      obtain rfl : c = 1 := by omega
      exact Or.inl ⟨rfl, h5, kap_one Q b, h6, h7⟩
  have mix : ∀ x ∈ h, ∀ y ∈ h1, Rel Q true x (ODDLEM.kap k false y) := by
    intro x hx y hy
    rcases cas y hy with ⟨h3, -, h4, -⟩ | ⟨h3, h4, j, h5, h6, -⟩
    · rw [h4]
      exact ⟨fun h => (hc x hx y hy h3).1 h, fun h => (hc x hx y hy h3).2 h, fun h => absurd h (ho x hx).1⟩
    · rw [h4]
      have := (ho x hx).2
      refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
      · dsimp only
        rw [h6, E_first Q h5, hj j (by rw [← h6, ← h3]; exact hy) x hx, zero_div]
      · dsimp only at h; omega
      · dsimp only at h; omega
  have hG : ∀ x ∈ h ∪ h2, Gd Q (2 * k + 1) w g' (h ∪ h2) x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases hg x hx with ⟨h3, -⟩ | ⟨h3, h4, h5, h6, h7⟩
      · have := (ho x hx).2; omega
      · exact Or.inr ⟨h3, h4, h5, Finset.mem_union_left _ h6, by rw [hs x hx, h7, hs _ h6]⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rcases cas y hy with ⟨h3, h4, h5, h6, h7⟩ | ⟨h3, h4, h5⟩
      · rw [h5]
        refine Or.inr ⟨by dsimp only; omega, by dsimp only; omega, h4, Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h6, ?_⟩), h7⟩
        rw [kap_one]; dsimp only; rw [show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega]
      · rw [h4]; exact Or.inl ⟨rfl, h5⟩
  have hF : Face Q (2 * k + 1) true (h ∪ h2) := by
    refine ⟨fun x hx => gd_lab Q (hG x hx), fun x hx y hy hne => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hf.2 x hx y hy hne
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact mix x hx y' hy'
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      exact rel_symm Q (mix y hy x' hx')
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact (ODDLEM.kap_rel Q hk false (gd_good Q hg1 hx') (gd_good Q hg1 hy')).2 (hf1.2 x' hx' y' hy' fun h => hne (by rw [h]))
  have hu : fc Q (2 * k + 1) (h ∪ h2) g' = fc Q (2 * k + 1) h g ∪ fc Q (2 * k + 1) h2 g' := by
    rw [hio]; exact Finset.image_union _ _
  have hpt : ∀ v ∈ fc Q (2 * k + 1) (h ∪ h2) g', v.pt ∈ R3EVEN.flat Q.M A := by
    intro v hv
    rw [hu] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact hY v hv
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [pt_kap Q hk (gd_good Q hg1 hy)]
      exact hY1 _ (Finset.mem_image_of_mem _ hy)
  have h9 := (mk Q hχ hm hF hG hpt).1
  rw [hu] at h9
  rw [iota_os Q hχ hk hf1 hg1]
  have h10 : os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h g ∪ fc Q (2 * k + 1) h2 g') =
      os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h g) ∪ os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h2 g') := by
    unfold os; rw [Finset.image_union, Finset.map_union]
  rwa [h10] at h9

end Centre

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B]

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- **an outer face**: a simplex of `K_S(m)` all of whose atoms are outer (the empty simplex is one) -/
def OuterFace [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (D : Finset (AtomOf (FUSS.FussVtx B))) : Prop :=
  D ∈ KS χ A w m ∧ ∀ a ∈ D, IsOuter cs m a

open Classical in
/-- the sets `X` of atoms that are not outer with `D ∪ X` a simplex of `K_S(m)` -/
noncomputable def CentreC [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (D : Finset (AtomOf (FUSS.FussVtx B))) :
    Finset (Finset (AtomOf (FUSS.FussVtx B))) :=
  (KS χ A w m).filter fun X => (∀ a ∈ X, ¬ IsOuter cs m a) ∧ D ∪ X ∈ KS χ A w m

/-- the form `E(a, b) = (a, q λ(b))`, `q = c_K = χ.prod false`, `λ = TWU.lamV χ` -/
noncomputable def EE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ := F16.CoxeterMatrix.geometricForm M a (ρ cs (χ.prod false) (TWU.lamV χ b))

/-- `V_v(D)`: the span of the positive roots of the labels of `f` in the copies above the centre copy -/
noncomputable def upSp (cs : CoxeterSystem M W) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ {b | ∃ a ∈ f, a.1 ∈ positiveRoots cs ∧ (m + 1) / 2 < a.2 ∧ b = a.1}

/-- `V = Mov(v)` for some `v` below `γ = c_K c_J` in the absolute order, `V ≠ 0`, `E(q V, V) = 0`,
`g⁻¹ w g = c_J` on `λ(q V + V)`, and `g λ(q V + V)` lies in `Y`. -/
structure OutFrame {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (V : Submodule ℝ (B →₀ ℝ)) (g : W) : Prop where
  ne : V ≠ ⊥
  nc : ∃ v, PRINTBR.absOrd cs v (χ.prod false * χ.prod true) ∧ V = PRINTBR.movSp cs v
  orth : ∀ x ∈ V, ∀ y ∈ V, EE χ (ρ cs (χ.prod false) x) y = 0
  conj : ∀ y ∈ V, ρ cs (g⁻¹ * w * g) (TWU.lamV χ y) = ρ cs (χ.prod true) (TWU.lamV χ y) ∧
    ρ cs (g⁻¹ * w * g) (TWU.lamV χ (ρ cs (χ.prod false) y)) = ρ cs (χ.prod true) (TWU.lamV χ (ρ cs (χ.prod false) y))
  inY : ∀ y ∈ V, ρ cs g (TWU.lamV χ y) ∈ R3EVEN.flat M A ∧ ρ cs g (TWU.lamV χ (ρ cs (χ.prod false) y)) ∈ R3EVEN.flat M A

open Classical in
/-- the simplices `[X, g h]` of `K_S(1)` with `h` in the pointwise stabilizer of `λ(q V + V)`, the positive roots of `X` in
`V_z = {y : E(q V, y) = 0 = E(y, V)}`, and `j` outside the support of `V` for each label `-α_j` (`j ∈ J`) of `X` -/
noncomputable def Q1 [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (V : Submodule ℝ (B →₀ ℝ)) (g : W) : Finset (Finset (AtomOf (FUSS.FussVtx B))) :=
  (KS χ A w 1).filter fun s => ∃ X ∈ P1OF.gammaP χ 1, ∃ h : W,
    (∀ y ∈ V, ρ cs h (TWU.lamV χ y) = TWU.lamV χ y ∧ ρ cs h (TWU.lamV χ (ρ cs (χ.prod false) y)) = TWU.lamV χ (ρ cs (χ.prod false) y)) ∧
    s.biUnion AtomOf.val = P1OF.pf χ X (g * h) ∧
    (∀ a ∈ X, a.1 ∈ positiveRoots cs → ∀ y ∈ V, EE χ (ρ cs (χ.prod false) y) a.1 = 0 ∧ EE χ a.1 y = 0) ∧
    ∀ j, χ.colour j = true → (-simpleRoot j, 1) ∈ X → ∀ y ∈ V, y j = 0

section Mem
variable [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W)

open Classical in
theorem mem_centreC (m : ℕ) (D X : Finset (AtomOf (FUSS.FussVtx B))) : X ∈ CentreC χ A w m D ↔ X ∈ KS χ A w m ∧ (∀ a ∈ X, ¬ IsOuter cs m a) ∧ D ∪ X ∈ KS χ A w m := by
  unfold CentreC; exact Finset.mem_filter

open Classical in
theorem mem_Q1 (V : Submodule ℝ (B →₀ ℝ)) (g : W) (s : Finset (AtomOf (FUSS.FussVtx B))) : s ∈ Q1 χ A w V g ↔ s ∈ KS χ A w 1 ∧ ∃ X ∈ P1OF.gammaP χ 1, ∃ h : W,
    (∀ y ∈ V, ρ cs h (TWU.lamV χ y) = TWU.lamV χ y ∧ ρ cs h (TWU.lamV χ (ρ cs (χ.prod false) y)) = TWU.lamV χ (ρ cs (χ.prod false) y)) ∧
    s.biUnion AtomOf.val = P1OF.pf χ X (g * h) ∧
    (∀ a ∈ X, a.1 ∈ positiveRoots cs → ∀ y ∈ V, EE χ (ρ cs (χ.prod false) y) a.1 = 0 ∧ EE χ a.1 y = 0) ∧
    ∀ j, χ.colour j = true → (-simpleRoot j, 1) ∈ X → ∀ y ∈ V, y j = 0 := by
  unfold Q1; exact Finset.mem_filter

end Mem

end Defs

section Two
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable {k : ℕ}

include hχ in
theorem rho_q (y : Vs) : ρ Q.cs (χ.prod false) y = col Q true y := by rw [← prK Q hχ]; rfl
include hχ in
theorem rho_J (y : Vs) : ρ Q.cs (χ.prod true) y = col Q false y := by rw [← prJ Q hχ]; rfl
include hχ in
theorem EE_E (a b : Vs) : EE χ a b = E Q true a b := by unfold EE; rw [lam_LL Q hχ, rho_q Q hχ]; rfl

theorem sp_le {U : Finset Lb} {S : Submodule ℝ Vs} (h : ∀ x ∈ U, x.1 ∈ S) : ∀ y ∈ Sp Q U, y ∈ S := by
  have : Sp Q U ≤ S := Submodule.span_le.2 (by rintro b ⟨x, hx, rfl⟩; exact h x hx)
  exact fun y hy => this hy

theorem lin_eq {U : Finset Lb} (F G : Vs →ₗ[ℝ] Vs) (h : ∀ x ∈ U, F x.1 = G x.1) : ∀ y ∈ Sp Q U, F y = G y := by
  intro y hy
  have h1 := sp_le Q (U := U) (S := LinearMap.ker (F - G)) (fun x hx => by rw [LinearMap.mem_ker, LinearMap.sub_apply, h x hx, sub_self]) y hy
  rw [LinearMap.mem_ker, LinearMap.sub_apply] at h1
  exact sub_eq_zero.1 h1

/-- the labels above the centre copy -/
def up (k : ℕ) (h : Finset Lb) : Finset Lb := h.filter fun x => k + 1 < x.2 ∧ x.2 ≤ 2 * k + 1

theorem mem_up {h : Finset Lb} {x : Lb} : x ∈ up Q k h ↔ x ∈ h ∧ k + 1 < x.2 ∧ x.2 ≤ 2 * k + 1 := Finset.mem_filter

theorem upSp_eq {h f : Finset Lb} (hpl : ∀ x : Lb, x ∈ pl Q (2 * k + 1) h ↔ x ∈ f ∧ IsPosRoot Q x.1) : upSp Q.cs (2 * k + 1) f = Sp Q (up Q k h) := by
  unfold upSp ODDLEM.Sp
  congr 1
  ext b
  constructor
  · rintro ⟨a, ha, h1, h2, h3⟩
    obtain ⟨h4, -, h5⟩ := (mem_pl Q).1 ((hpl a).2 ⟨ha, h1⟩)
    exact ⟨a, (mem_up Q).2 ⟨h4, by omega, h5⟩, h3⟩
  · rintro ⟨a, ha, h3⟩
    obtain ⟨h4, h5, h6⟩ := (mem_up Q).1 ha
    obtain ⟨h1, h2⟩ := (hpl a).1 ((mem_pl Q).2 ⟨h4, by omega, h6⟩)
    exact ⟨a, h1, h2, by omega, h3⟩

/-- the coded form of an outer face on a sheet -/
structure OutC (A : Set Vs) (w g : Q.G) (h : Finset Lb) : Prop where
  face : Face Q (2 * k + 1) true h
  gd : ∀ x ∈ h, Gd Q (2 * k + 1) w g h x
  pts : ∀ v ∈ fc Q (2 * k + 1) h g, v.pt ∈ R3EVEN.flat Q.M A
  out : ∀ x ∈ h, x.2 ≠ k + 1 ∧ x.2 ≤ 2 * k + 1

theorem OutC.one {A : Set (Q.B →₀ ℝ)} {w g : Q.G} {h : Finset ((Q.B →₀ ℝ) × ℕ)} (H : OutC Q (k := k) A w g h) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ h) : 1 ≤ x.2 ∧ IsPosRoot Q x.1 ∧ (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ h ∧ grp Q w (grp Q g (LL Q x.1)) = -grp Q g (LL Q (col Q true x.1)) := by
  rcases H.gd x hx with ⟨h1, -⟩ | ⟨h1, -, h2, h3, h4⟩
  · have := (H.out x hx).2; omega
  · exact ⟨h1, h2, h3, h4⟩

/-- each label is above the centre copy, or its image is -/
theorem OutC.two {A : Set (Q.B →₀ ℝ)} {w g : Q.G} {h : Finset ((Q.B →₀ ℝ) × ℕ)} (H : OutC Q (k := k) A w g h) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ h) : (k + 1 < x.2 ∧ x ∈ up Q k h) ∨ (x.2 < k + 1 ∧ (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ up Q k h) := by
  have h1 := H.out x hx
  have h2 := H.one Q hx
  rcases Nat.lt_or_ge x.2 (k + 1) with h3 | h3
  · exact Or.inr ⟨h3, (mem_up Q).2 ⟨h2.2.2.1, by dsimp only; omega, by dsimp only; omega⟩⟩
  · exact Or.inl ⟨by omega, (mem_up Q).2 ⟨hx, by omega, h1.2⟩⟩

theorem OutC.inV {A : Set (Q.B →₀ ℝ)} {w g : Q.G} {h : Finset ((Q.B →₀ ℝ) × ℕ)} (H : OutC Q (k := k) A w g h) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ h) : (k + 1 < x.2 ∧ x.1 ∈ Sp Q (up Q k h)) ∨ (x.2 < k + 1 ∧ col Q true x.1 ∈ Sp Q (up Q k h)) := by
  rcases H.two Q hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, Submodule.subset_span ⟨x, h2, rfl⟩⟩
  · exact Or.inr ⟨h1, Submodule.subset_span ⟨_, h2, rfl⟩⟩

theorem OutC.low {A : Set (Q.B →₀ ℝ)} {w g : Q.G} {h : Finset ((Q.B →₀ ℝ) × ℕ)} (H : OutC Q (k := k) A w g h) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ up Q k h) : (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ h ∧ 2 * k + 1 + 1 - x.2 < k + 1 := by
  obtain ⟨h1, h2, h3⟩ := (mem_up Q).1 hx
  exact ⟨(H.one Q h1).2.2.1, by omega⟩

include hχ in
theorem outC_of (hk : 1 ≤ k) {A : Set Vs} {w g : Q.G} {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {h : Finset Lb} (hF : Face Q (2 * k + 1) true h)
    (hu : D.biUnion AtomOf.val = fc Q (2 * k + 1) h g) : OutC Q (k := k) A w g h ∧ D = os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h g) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have hD' : D ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w) := hD.1
  obtain ⟨u1, u2⟩ := union_stable hD'
  rw [hu] at u1 u2
  have hg := gd_of Q hχ hm ⟨k, rfl⟩ hF ((mem_Yf Q).1 u1).1 u2
  have he : D = os (Tw Q χ (2 * k + 1) false w) (fc Q (2 * k + 1) h g) := by
    have := os_eq (Yf_cx Q hχ hm A) hD' (by rw [hu]; exact (gd_stable Q hχ hm (z := g) hg).2)
    rwa [hu] at this
  refine ⟨⟨hF, hg, ((mem_Yf Q).1 u1).2, fun x hx => ?_⟩, he⟩
  have h1 : (⟨{io Q (2 * k + 1) g x, io Q (2 * k + 1) g (tau Q (2 * k + 1) x)}⟩ : AtomOf Vx) ∈ D := by
    rw [he]; exact (os_lab Q hχ hm hg).2 ⟨x, hx, rfl⟩
  exact (outer_lab Q hχ hg hx rfl).1 (hD.2 _ h1)

/-- the map `iota` gives atoms that are not outer -/
theorem iota_not {m : ℕ} (a : AtomOf Vx) : ¬ IsOuter Q.cs m (iota Q.cs m a) := by
  rintro ⟨v, hv, h1, h2⟩
  obtain ⟨v0, -, rfl⟩ := Finset.mem_image.1 hv
  by_cases h3 : v0.root ∈ positiveRoots Q.cs
  · rw [mid_in m h3] at h2; exact lt_irrefl _ h2
  · rw [mid_out m h3] at h1; exact h3 h1

include hχ in

theorem g2 (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {f : Finset Lb} (hf : f ∈ P1OF.gammaP χ (2 * k + 1)) {g : Q.G}
    (hu : D.biUnion AtomOf.val = P1OF.pf χ f g) :
    CentreC χ A w (2 * k + 1) D = (Q1 χ A w (upSp Q.cs (2 * k + 1) f) g).image (Finset.image (iota Q.cs (2 * k + 1))) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  obtain ⟨h, hF, hpf, -, -, hpl⟩ := coded Q hχ hm hf g
  obtain ⟨H, hDe⟩ := outC_of Q hχ hk hD hF (hu.trans hpf)
  have hcx := OrbitApi.orbitC_isComplex _ (Tw Q χ (2 * k + 1) false w) (Yf_cx Q hχ hm A)
  rw [upSp_eq Q hpl]
  ext X
  rw [mem_centreC, Finset.mem_image]
  constructor
  · rintro ⟨-, hX2, hX3⟩
    have hs : D ∪ X ∈ orbitC (R3EVEN.cpfmY Q.cs χ (2 * k + 1) A) (Tw Q χ (2 * k + 1) false w) := hX3
    obtain ⟨h', g', hF', hg', hu', -, hse, -⟩ := coded_face Q hχ ho A w hs
    have hY' : ∀ v ∈ fc Q (2 * k + 1) h' g', v.pt ∈ R3EVEN.flat Q.M A := by
      have := (union_stable hs).1
      rw [hu'] at this
      exact ((mem_Yf Q).1 this).2
    have hsub : fc Q (2 * k + 1) h g ⊆ fc Q (2 * k + 1) h' g' := by
      rw [← hpf, ← hu, ← hu']; exact Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
    have hlab : ∀ x ∈ h, x ∈ h' ∧ grp Q g' (LL Q x.1) = grp Q g (LL Q x.1) := by
      intro x hx
      obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem _ hx))
      obtain ⟨h3, h4⟩ := io_inj Q (hF'.1 y hy) (hF.1 x hx) h2
      subst h3
      exact ⟨hy, h4⟩
    obtain ⟨c1, c2, c3, c4⟩ := centre Q hχ hk hF' hg' hY'
    obtain ⟨m1, m2⟩ := mk Q hχ le_rfl c1 c2 c3
    obtain ⟨f1, v0, v1, v2, v3⟩ := uncode Q hχ le_rfl c1 g'
    have hR : ∀ x ∈ h', ∀ y ∈ h', x.2 < y.2 → E Q true x.1 y.1 = 0 := fun x hx y hy hl => (hF'.2 x hx y hy fun he => by rw [he] at hl; exact lt_irrefl _ hl).1 hl
    have sheet : ∀ y ∈ Sp Q (up Q k h), grp Q g' (LL Q y) = grp Q g (LL Q y) ∧ grp Q g' (LL Q (col Q true y)) = grp Q g (LL Q (col Q true y)) := by
      intro y hy
      exact ⟨lin_eq Q ((grp Q g') ∘ₗ (LL Q)) ((grp Q g) ∘ₗ (LL Q)) (fun x hx => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply]; exact (hlab x ((mem_up Q).1 hx).1).2) y hy,
        lin_eq Q ((grp Q g') ∘ₗ (LL Q) ∘ₗ (col Q true)) ((grp Q g) ∘ₗ (LL Q) ∘ₗ (col Q true)) (fun x hx => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]; exact (hlab _ (H.low Q hx).1).2) y hy⟩
    have inv : ∀ v : Vs, grp Q g' v = grp Q g v → grp Q (g⁻¹ * g') v = v := fun v hv => by rw [grp_mul, hv, ODDLEM.grp_inv]
    refine ⟨os (Tw Q χ 1 false w) (fc Q 1 (dn Q k h') g'), ?_, ?_⟩
    rotate_left
    · ext a
      rw [c4, ← hse, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h3 => h2 (hD.2 a h3), fun h1 => ⟨Or.inr h1, hX2 a h1⟩⟩
    · refine (mem_Q1 χ A w _ g _).2 ⟨m1, f1, v0, g⁻¹ * g', fun y hy => ?_, ?_, fun a ha hp y hy => ?_, fun j hj hjf y hy => ?_⟩
      · rw [lam_LL Q hχ, lam_LL Q hχ, rho_q Q hχ]
        exact ⟨inv _ (sheet y hy).1, inv _ (sheet y hy).2⟩
      · rw [mul_inv_cancel_left]; exact m2.trans v1.symm
      · have ha1 : a.1 ∈ Sp Q (pl Q 1 (dn Q k h')) := by rw [← v3]; exact Submodule.subset_span ⟨a, ha, hp, rfl⟩
        have hdn : ∀ y' ∈ pl Q 1 (dn Q k h'), (y'.1, k + 1) ∈ h' := by
          intro y' hy'
          obtain ⟨h1, h2, h3⟩ := (mem_pl Q).1 hy'
          rcases (mem_dn Q).1 h1 with ⟨-, h4⟩ | ⟨h4, -⟩
          · exact h4
          · omega
        rw [rho_q Q hχ, EE_E Q hχ, EE_E Q hχ]
        constructor
        · refine Ez_col Q (fun x hx => Ez_right Q (fun y' hy' => ?_) _ ha1) y hy
          exact hR _ (hlab _ (H.low Q hx).1).1 (y'.1, k + 1) (hdn y' hy') (H.low Q hx).2
        · refine Ez_right Q (fun x hx => Ez_left Q (fun y' hy' => ?_) _ ha1) y hy
          obtain ⟨p1, p2, -⟩ := (mem_up Q).1 hx
          exact hR (y'.1, k + 1) (hdn y' hy') _ (hlab _ p1).1 p2
      · have h1 : j ∈ Nh Q 1 (dn Q k h') := by rw [← v2]; exact mem_negJ.2 ⟨hj, hjf⟩
        obtain ⟨h2, h3⟩ := (mem_Nh Q).1 h1
        have h4 : (simpleRoot j, 2 * k + 2) ∈ h' := by
          rcases (mem_dn Q).1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
          · dsimp only at h4; omega
          · exact h4
        refine sp_le Q (U := up Q k h) (S := LinearMap.ker (Finsupp.lapply j : Vs →ₗ[ℝ] ℝ)) (fun x hx => ?_) y hy
        obtain ⟨p1, -, p2⟩ := (mem_up Q).1 hx
        have h5 := hR x (hlab x p1).1 _ h4 (by dsimp only; omega)
        dsimp only at h5
        rw [E_first Q h2] at h5
        change x.1 j = 0
        linarith
  · rintro ⟨s1, hs1, rfl⟩
    obtain ⟨p1, f1, p2, r, p3, p4, p5, p6⟩ := (mem_Q1 χ A w _ g _).1 hs1
    obtain ⟨h1, q1, q2, q3, -, q5⟩ := coded Q hχ le_rfl p2 (g * r)
    have p1' : s1 ∈ orbitC (R3EVEN.cpfmY Q.cs χ 1 A) (Tw Q χ 1 false w) := p1
    have hu1 := p4.trans q2
    obtain ⟨u1, u2⟩ := union_stable p1'
    rw [hu1] at u1 u2
    have hg1 := gd_of Q hχ le_rfl odd_one q1 ((mem_Yf Q).1 u1).1 u2
    have he1 : s1 = os (Tw Q χ 1 false w) (fc Q 1 h1 (g * r)) := by
      have := os_eq (Yf_cx Q hχ le_rfl A) p1' (by rw [hu1]; exact (gd_stable Q hχ le_rfl (z := g * r) hg1).2)
      rwa [hu1] at this
    simp only [lam_LL Q hχ, rho_q Q hχ, EE_E Q hχ] at p3 p5
    have h9 := join Q hχ hk H.face H.gd H.pts H.out q1 hg1 ((mem_Yf Q).1 u1).2 (fun x hx => ?_) (fun x hx y hy hy1 => ?_) (fun j hj x hx => ?_)
    · rw [← hDe, ← he1] at h9
      exact ⟨hcx.2 _ h9 _ Finset.subset_union_right, fun a ha => by obtain ⟨a0, -, rfl⟩ := Finset.mem_image.1 ha; exact iota_not Q a0, h9⟩
    · rw [grp_mul]
      rcases H.inV Q hx with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact congrArg (grp Q g) (p3 _ h2).1
      · have := (p3 _ h2).2
        rw [col_col] at this
        exact congrArg (grp Q g) this
    · obtain ⟨o1, o2⟩ := (q5 y).1 ((mem_pl Q).2 ⟨hy, hy1.ge, hy1.le⟩)
      rcases H.inV Q hx with ⟨h3, h2⟩ | ⟨h3, h2⟩
      · exact ⟨fun h => by omega, fun _ => (p5 y o1 o2 _ h2).2⟩
      · refine ⟨fun _ => ?_, fun h => by omega⟩
        have := (p5 y o1 o2 _ h2).1
        rwa [col_col] at this
    · have h3 : ∃ h : Q.chi.colour j ≠ true, True := by
        rcases hg1 _ hj with ⟨-, j', h4, h5, -⟩ | ⟨-, h4, -⟩
        · rw [simple_inj Q h5]; exact ⟨h4, trivial⟩
        · dsimp only at h4; omega
      obtain ⟨h3, -⟩ := h3
      have h4 : j ∈ negJ χ f1 := by rw [q3]; exact (mem_Nh Q).2 ⟨h3, hj⟩
      obtain ⟨h5, h6⟩ := mem_negJ.1 h4
      rcases H.inV Q hx with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact p6 j h5 h6 _ h2
      · have := p6 j h5 h6 _ h2
        rwa [col_other Q h3] at this

end Two

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Fram
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable {k : ℕ}

include hχ in
theorem gm_eq : gm Q = χ.prod false * χ.prod true := by unfold gm; rw [prK Q hχ, prJ Q hχ]

theorem sp_map {U : Finset Lb} (F : Vs →ₗ[ℝ] Vs) (S : Submodule ℝ Vs) (h : ∀ x ∈ U, F x.1 ∈ S) : ∀ y ∈ Sp Q U, F y ∈ S := by
  intro y hy
  have : Sp Q U ≤ S.comap F := Submodule.span_le.2 (by rintro b ⟨x, hx, rfl⟩; exact h x hx)
  exact this hy

/-- the rule `w g λ(y) = -g λ(q y)` in the form `g⁻¹ w g λ(y) = c_J λ(y)` -/
theorem conj_iff (w g : Q.G) (y : Vs) : grp Q (g⁻¹ * w * g) (LL Q y) = col Q false (LL Q y) ↔ grp Q w (grp Q g (LL Q y)) = -grp Q g (LL Q (col Q true y)) := by
  rw [cJ_LL, grp_mul, grp_mul]
  constructor
  · intro h
    have := congrArg (grp Q g) h
    rwa [ODDLEM.grp_inv', map_neg] at this
  · intro h
    rw [h, map_neg, ODDLEM.grp_inv]

include hχ in
/-- **the frame of an outer face** -/
theorem frame_of (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {f : Finset Lb} (hf : f ∈ P1OF.gammaP χ (2 * k + 1)) {g : Q.G}
    (hu : D.biUnion AtomOf.val = P1OF.pf χ f g) :
    Module.finrank ℝ (upSp Q.cs (2 * k + 1) f) = D.card ∧ (D.Nonempty → OutFrame χ A w (upSp Q.cs (2 * k + 1) f) g) := by
  classical
  have hm : 1 ≤ 2 * k + 1 := by omega
  obtain ⟨h, hF, hpf, -, -, hpl⟩ := coded Q hχ hm hf g
  obtain ⟨H, hDe⟩ := outC_of Q hχ hk hD hF (hu.trans hpf)
  rw [upSp_eq Q hpl]
  have upm : ∀ x ∈ up Q k h, x ∈ h ∧ k + 1 < x.2 ∧ x.2 ≤ 2 * k + 1 := fun x hx => (mem_up Q).1 hx
  have tw : ∀ x ∈ h, tau Q (2 * k + 1) x = (col Q true x.1, 2 * k + 1 + 1 - x.2) := fun x hx => if_neg (by have := (H.out x hx).2; omega)
  obtain ⟨u, h1, h2, h3⟩ := frame_mov Q (up Q k h) (fun x hx => (H.one Q (upm x hx).1).2.1.1)
    (face_ord Q hF (Finset.filter_subset _ _) fun x hx => ⟨(H.one Q (upm x hx).1).2.1, (H.one Q (upm x hx).1).1⟩)
  have hcard : (up Q k h).card = D.card := by
    let φ : Lb → AtomOf Vx := fun x => ⟨{io Q (2 * k + 1) g x, io Q (2 * k + 1) g (tau Q (2 * k + 1) x)}⟩
    have hφ : (up Q k h).image φ = D := by
      ext a
      rw [Finset.mem_image, hDe]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (os_lab Q hχ hm H.gd).2 ⟨x, (upm x hx).1, rfl⟩
      · intro ha
        obtain ⟨x, hx, hv⟩ := (os_lab Q hχ hm H.gd).1 ha
        rcases H.two Q hx with ⟨-, h4⟩ | ⟨-, h4⟩
        · exact ⟨x, h4, atom_ext hv.symm⟩
        · refine ⟨_, h4, atom_ext ?_⟩
          rw [hv, ← tw x hx]
          change ({_, _} : Finset Vx) = _
          rw [(Tw_io Q hχ hm H.gd hx).2.2, Finset.pair_comm]
    rw [← hφ, Finset.card_image_of_injOn]
    intro x hx y hy he
    have hx' := upm x hx
    have hy' := upm y hy
    have he' : ({io Q (2 * k + 1) g x, io Q (2 * k + 1) g (tau Q (2 * k + 1) x)} : Finset Vx) = {io Q (2 * k + 1) g y, io Q (2 * k + 1) g (tau Q (2 * k + 1) y)} := congrArg AtomOf.val he
    have h4 : io Q (2 * k + 1) g x ∈ ({io Q (2 * k + 1) g y, io Q (2 * k + 1) g (tau Q (2 * k + 1) y)} : Finset Vx) := by rw [← he']; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 h4 with h4 | h4
    · exact (io_inj Q (hF.1 x hx'.1) (hF.1 y hy'.1) h4).1
    · have h5 := (io_inj Q (hF.1 x hx'.1) (hF.1 _ (Tw_io Q hχ hm H.gd hy'.1).2.1) (Finset.mem_singleton.1 h4)).1
      rw [tw y hy'.1] at h5
      have := congrArg Prod.snd h5
      dsimp only at this
      omega
  refine ⟨h3.trans hcard, fun hne => ⟨fun h0 => ?_, ⟨u, by rw [← gm_eq Q hχ]; exact h1, h2⟩, fun x hx y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩⟩
  · rw [h0, finrank_bot, hcard] at h3
    exact Finset.card_ne_zero.2 hne h3.symm
  · rw [rho_q Q hχ, EE_E Q hχ]
    refine Ez_col Q (fun x' hx' => Ez_right Q (fun y' hy' => ?_) y hy) x hx
    have h4 := H.low Q hx'
    have h5 := upm y' hy'
    exact (hF.2 _ h4.1 y' h5.1 fun he => by have := congrArg Prod.snd he; dsimp only at this; omega).1 (by dsimp only; omega)
  · rw [rho_q Q hχ, rho_J Q hχ, rho_J Q hχ, lam_LL Q hχ, lam_LL Q hχ]
    refine ⟨(conj_iff Q w g y).2 ?_, (conj_iff Q w g _).2 ?_⟩
    · exact lin_eq Q ((grp Q w) ∘ₗ (grp Q g) ∘ₗ (LL Q)) (-((grp Q g) ∘ₗ (LL Q) ∘ₗ (col Q true))) (fun x hx => (H.one Q (upm x hx).1).2.2.2) y hy
    · exact lin_eq Q ((grp Q w) ∘ₗ (grp Q g) ∘ₗ (LL Q) ∘ₗ (col Q true)) (-((grp Q g) ∘ₗ (LL Q) ∘ₗ (col Q true) ∘ₗ (col Q true))) (fun x hx => (H.one Q (H.low Q hx).1).2.2.2) y hy
  · rw [rho_q Q hχ, lam_LL Q hχ, lam_LL Q hχ]
    have h4 : ∀ x ∈ h, grp Q g (LL Q x.1) ∈ R3EVEN.flat Q.M A := fun x hx => by
      have := H.pts (io Q (2 * k + 1) g x) (Finset.mem_image_of_mem _ hx)
      change grp Q g (vec Q (2 * k + 1) true x) ∈ _ at this
      rwa [vec_mid Q ⟨(H.one Q hx).1, (H.out x hx).2⟩] at this
    constructor
    · exact sp_map Q ((grp Q g) ∘ₗ (LL Q)) (R3EVEN.flat Q.M A) (fun x hx => h4 x (upm x hx).1) y hy
    · exact sp_map Q ((grp Q g) ∘ₗ (LL Q) ∘ₗ (col Q true)) (R3EVEN.flat Q.M A) (fun x hx => h4 (col Q true x.1, 2 * k + 1 + 1 - x.2) (H.low Q hx).1) y hy

include hχ in
/-- the face of the cluster complex of a coded face, with its positive labels -/
theorem uncode2 {m : ℕ} (hm : 1 ≤ m) {h : Finset Lb} (hf : Face Q m true h) (z : Q.G) :
    ∃ f ∈ P1OF.gammaP χ m, P1OF.pf χ f z = fc Q m h z ∧ ∀ x : Lb, x ∈ pl Q m h ↔ x ∈ f ∧ IsPosRoot Q x.1 := by
  obtain ⟨f, h1, h2, -, -⟩ := uncode Q hχ hm hf z
  obtain ⟨h', p1, p2, -, -, p5⟩ := coded Q hχ hm h1 z
  have he : fc Q m h' z = fc Q m h z := p2.symm.trans h2
  have sub : ∀ {a b : Finset Lb}, Face Q m true a → Face Q m true b → fc Q m a z = fc Q m b z → a ⊆ b := by
    intro a b ha hb he x hx
    have h1 : io Q m z x ∈ fc Q m b z := by rw [← he]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 h1
    rw [← (io_inj Q (hb.1 y hy) (ha.1 x hx) h2).1]; exact hy
  have hh : h' = h := Finset.Subset.antisymm (sub p1 hf he) (sub hf p1 he.symm)
  exact ⟨f, h1, h2, by rw [← hh]; exact p5⟩

include hχ in
/-- **each outer frame comes from an outer face**, at each odd level at least three -/
theorem of_frame (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) {V : Submodule ℝ Vs} {g : Q.G} (hV : OutFrame χ A w V g) :
    ∃ D, OuterFace χ A w (2 * k + 1) D ∧ D.Nonempty ∧ ∃ f ∈ P1OF.gammaP χ (2 * k + 1), D.biUnion AtomOf.val = P1OF.pf χ f g ∧ upSp Q.cs (2 * k + 1) f = V := by
  classical
  have hm : 1 ≤ 2 * k + 1 := by omega
  obtain ⟨u, u1, u2⟩ := hV.nc
  have hor := hV.orth
  have hco := hV.conj
  have hin := hV.inY
  simp only [rho_q Q hχ, rho_J Q hχ, lam_LL Q hχ, EE_E Q hχ] at hor hco hin
  obtain ⟨T, t1, t2, t3⟩ := fill Q (U := V) (u2 ▸ nc_mov Q (by rw [gm_eq Q hχ]; exact u1))
  have qpos : ∀ b ∈ T, IsPosRoot Q (col Q true b) := by
    intro b hb
    refine col_pos Q (t1.1 b hb) ?_
    rintro j hj rfl
    have h1 := hor _ (t2 _ hb) _ (t2 _ hb)
    rw [col_simple Q hj, neg_E, Eself Q (simple_pos Q j).1] at h1
    norm_num at h1
  let D : Finset Lb := (T.image fun b => (b, k + 2)) ∪ T.image fun b => (col Q true b, k)
  have memD : ∀ x, x ∈ D ↔ (x.1 ∈ T ∧ x.2 = k + 2) ∨ (col Q true x.1 ∈ T ∧ x.2 = k) := by
    intro x
    change x ∈ (T.image fun b => (b, k + 2)) ∪ (T.image fun b => (col Q true b, k)) ↔ _
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨hb, rfl⟩
      · exact Or.inr ⟨by dsimp only; rw [col_col]; exact hb, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨x.1, h1, Prod.ext rfl h2.symm⟩
      · exact Or.inr ⟨_, h1, Prod.ext (col_col Q true x.1) h2.symm⟩
  have hD : ∀ x ∈ D, IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * k + 1 ∧ (col Q true x.1, 2 * k + 1 + 1 - x.2) ∈ D ∧
      grp Q w (grp Q g (LL Q x.1)) = -grp Q g (LL Q (col Q true x.1)) ∧ grp Q g (LL Q x.1) ∈ R3EVEN.flat Q.M A := by
    intro x hx
    rcases (memD x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨t1.1 _ h1, by omega, by omega, (memD _).2 (Or.inr ⟨by dsimp only; rw [col_col]; exact h1, by dsimp only; omega⟩), (conj_iff Q w g _).1 (hco _ (t2 _ h1)).1, (hin _ (t2 _ h1)).1⟩
    · have h3 := (hco _ (t2 _ h1)).2
      have h4 := (hin _ (t2 _ h1)).2
      have h5 := qpos _ h1
      rw [col_col] at h3 h4 h5
      exact ⟨h5, by omega, by omega, (memD _).2 (Or.inl ⟨h1, by dsimp only; omega⟩), (conj_iff Q w g _).1 h3, h4⟩
  have main : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (x.2 < y.2 → E Q true x.1 y.1 = 0) ∧ (x.2 = y.2 → 0 ≤ E Q true x.1 y.1) := by
    intro x hx y hy hne
    have hne' : x.2 = y.2 → x.1 ≠ y.1 := fun h1 h2 => hne (Prod.ext h2 h1)
    rcases (memD x).1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (memD y).1 hy with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      refine ⟨fun hlt => ?_, fun heq => ?_⟩ <;> try omega
    · exact t1.2 _ h1 _ h3 (hne' heq)
    · have := hor _ (t2 _ h1) _ (t2 _ h3); rwa [col_col] at this
    · rw [← E_colcol]
      exact t1.2 _ h3 _ h1 fun h => hne' heq (by rw [← col_col Q true x.1, ← h, col_col])
  have hG : ∀ x ∈ D, Gd Q (2 * k + 1) w g D x := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := hD x hx
    exact Or.inr ⟨h2, h3, h1, h4, h5⟩
  have hF : Face Q (2 * k + 1) true D := ⟨fun x hx => gd_lab Q (hG x hx), fun x hx y hy hne =>
    ⟨(main x hx y hy hne).1, (main y hy x hx hne.symm).1, fun h => ⟨(main x hx y hy hne).2 h, (main y hy x hx hne.symm).2 h.symm⟩⟩⟩
  obtain ⟨m1, m2⟩ := mk Q hχ hm hF hG (A := A) fun v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨-, h2, h3, -, -, h6⟩ := hD x hx
    change grp Q g (vec Q (2 * k + 1) true x) ∈ _
    rwa [vec_mid Q ⟨h2, h3⟩]
  obtain ⟨f, f1, f2, f3⟩ := uncode2 Q hχ hm hF g
  have hTne : T.Nonempty := by
    by_contra hn
    refine hV.ne (Submodule.eq_bot_iff _ |>.2 fun y hy => ?_)
    have := t3 y hy
    rwa [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at this
  refine ⟨_, ⟨m1, fun a ha => ?_⟩, ?_, f, f1, m2.trans f2.symm, ?_⟩
  · obtain ⟨x, hx, hv⟩ := (os_lab Q hχ hm hG).1 ha
    refine (outer_lab Q hχ hG hx hv).2 ?_
    rcases (memD x).1 hx with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · obtain ⟨b, hb⟩ := hTne
    let a : AtomOf Vx := ⟨{io Q (2 * k + 1) g (b, k + 2), io Q (2 * k + 1) g (tau Q (2 * k + 1) (b, k + 2))}⟩
    exact ⟨a, (os_lab Q hχ hm hG).2 ⟨(b, k + 2), (memD _).2 (Or.inl ⟨hb, rfl⟩), rfl⟩⟩
  · rw [upSp_eq Q f3]
    refine le_antisymm (fun y hy => sp_le Q (S := V) (fun x hx => ?_) y hy) fun y hy => ?_
    · obtain ⟨h1, h2, -⟩ := (mem_up Q).1 hx
      rcases (memD x).1 h1 with ⟨h3, -⟩ | ⟨-, h4⟩
      · exact t2 _ h3
      · omega
    · refine (Submodule.span_mono ?_ : Submodule.span ℝ (T : Set Vs) ≤ _) (t3 y hy)
      intro b hb
      exact ⟨(b, k + 2), (mem_up Q).2 ⟨(memD _).2 (Or.inl ⟨hb, rfl⟩), by dsimp only; omega, by dsimp only; omega⟩, rfl⟩

end Fram

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

section Defs
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

/-- **the star `St(D)`** of an outer face: the sets `D' ∪ X` with `D' ⊆ D` and `X` in the centre complex `Q(D)` (the join of the full simplex on `D` with `Q(D)`) -/
noncomputable def St (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (D : Finset (AtomOf (FUSS.FussVtx B))) : Finset (Finset (AtomOf (FUSS.FussVtx B))) :=
  (D.powerset ×ˢ CentreC χ A w m D).image fun p => p.1 ∪ p.2

/-- **`(boundary of D) * Q(D)`**: the sets `D' ∪ X` with `D'` a proper subset of `D` and `X` in the centre complex `Q(D)` -/
noncomputable def BdSt (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) (D : Finset (AtomOf (FUSS.FussVtx B))) : Finset (Finset (AtomOf (FUSS.FussVtx B))) :=
  (D.powerset.erase D ×ˢ CentreC χ A w m D).image fun p => p.1 ∪ p.2

/-- **(Q-pure)**, a sentence on level one alone:
This is a definition; the sentence is not proved here. -/
def QPure (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) : Prop :=
  IsPure (KS χ A w 1) → ∀ V g, OutFrame χ A w V g → ∀ s ∈ facets (Q1 χ A w V g), (s.card : ℤ) + Module.finrank ℝ V = dim (KS χ A w 1) + 1

/-- **(Q-CM)**, a sentence on level one alone: This is a definition; the sentence is not proved here. -/
def QCM (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) : Prop :=
  IsCM (KS χ A w 1) → ∀ V g, OutFrame χ A w V g → IsCM (Q1 χ A w V g) ∧ dim (Q1 χ A w V g) + Module.finrank ℝ V = dim (KS χ A w 1)

/-- if `K_S(1)` is Cohen-Macaulay over `ℤ`, then `K_S(m)` is pure and `H~_i(lk(s, K_S(m)); ℤ) = 0` for each simplex `s` (the empty one included) and each
`i < r_S - |s| - 1`, `r_S = dim K_S(1) + 1`. This is a definition; the sentence is not proved here. -/
def O4 (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ) : Prop :=
  IsCM (KS χ A w 1) → IsPure (KS χ A w m) ∧ ∀ s ∈ KS χ A w m, ∀ i : ℤ, i < dim (KS χ A w 1) - s.card → Subsingleton (homology (link (KS χ A w m) s) i)

end Defs

/--
(a) The map `ι` is injective on the vertices of `K_S(1)`, and `Q(∅) = ι(K_S(1))`.
(b) The outer faces can be listed, each once, as `D_0, ..., D_(N-1)` with `|D_t|` not decreasing; and for each such list `K_S(m)` is the union of the stars `St(D_t)`, and
`(St(D_0) ∪ ... ∪ St(D_(t-1))) ∩ St(D_t) = (boundary of D_t) * Q(D_t)` for each `t < N`. -/
def LEMMAG0 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → 3 ≤ m →
      (∀ a b, {a} ∈ KS χ A w 1 → {b} ∈ KS χ A w 1 → iota cs m a = iota cs m b → a = b) ∧
      CentreC χ A w m ∅ = (KS χ A w 1).image (Finset.image (iota cs m)) ∧
      (∃ (N : ℕ) (e : ℕ → Finset (AtomOf (FUSS.FussVtx B))), (∀ t < N, OuterFace χ A w m (e t)) ∧ (∀ D, OuterFace χ A w m D → ∃ t < N, e t = D) ∧
        (∀ t < N, ∀ u < N, e t = e u → t = u) ∧ ∀ t < N, ∀ u ≤ t, (e u).card ≤ (e t).card) ∧
      ∀ (N : ℕ) (e : ℕ → Finset (AtomOf (FUSS.FussVtx B))), (∀ t < N, OuterFace χ A w m (e t)) → (∀ D, OuterFace χ A w m D → ∃ t < N, e t = D) →
        (∀ t < N, ∀ u < N, e t = e u → t = u) → (∀ t < N, ∀ u ≤ t, (e u).card ≤ (e t).card) →
          (Finset.range N).biUnion (fun t => St χ A w m (e t)) = KS χ A w m ∧
          ∀ t < N, (Finset.range t).biUnion (fun u => St χ A w m (e u)) ∩ St χ A w m (e t) = BdSt χ A w m (e t)

/-- `r_S = dim K_S(1) + 1`.
(0) `dim K_S(m) = dim K_S(1)`; and for each outer face `D` and each `X` in `Q(D)`: `X` is a facet of `Q(D)` iff `D ∪ X` is a facet of `K_S(m)`.
(a) `K_S(m)` is pure iff `K_S(1)` is pure and, for each nonempty outer face `D`, each facet of `Q(D)` has `r_S - |D|` vertices.
(b) If `K_S(1)` is Cohen-Macaulay over `ℤ` and, for each nonempty outer face `D`, `Q(D)` is Cohen-Macaulay over `ℤ` of dimension `r_S - |D| - 1`, then `K_S(m)` is Cohen-Macaulay over `ℤ`.
(c) If `H~_i(K_S(1); ℤ) = 0` for `i < r_S - 1` and, for each nonempty outer face `D`, `H~_i(Q(D); ℤ) = 0` for `i < r_S - |D| - 1`, then `H~_i(K_S(m); ℤ) = 0` for `i < r_S - 1`. -/
def THEOREMG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → 3 ≤ m →
      dim (KS χ A w m) = dim (KS χ A w 1) ∧
      (∀ D, OuterFace χ A w m D → ∀ X ∈ CentreC χ A w m D, (X ∈ facets (CentreC χ A w m D) ↔ D ∪ X ∈ facets (KS χ A w m))) ∧
      (IsPure (KS χ A w m) ↔ IsPure (KS χ A w 1) ∧ ∀ D, OuterFace χ A w m D → D.Nonempty → ∀ X ∈ facets (CentreC χ A w m D), (X.card : ℤ) + D.card = dim (KS χ A w 1) + 1) ∧
      (IsCM (KS χ A w 1) → (∀ D, OuterFace χ A w m D → D.Nonempty → IsCM (CentreC χ A w m D) ∧ dim (CentreC χ A w m D) + D.card = dim (KS χ A w 1)) → IsCM (KS χ A w m)) ∧
      ((∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w 1) i)) →
        (∀ D, OuterFace χ A w m D → D.Nonempty → ∀ i, i < dim (KS χ A w 1) - D.card → Subsingleton (homology (CentreC χ A w m D) i)) →
          ∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w m) i))

/--
(i) Each outer face `D` is `[f, g]` for some face `f` of the `m`-cluster complex and some `g`.
(ii) For each outer face `D = [f, g]` with `V = V_v(D)` (the span of the roots of `f` above the centre copy):
`dim V = |D|`; and if `D` is not empty, `(V, g)` is an outer frame.
(iii) Each outer frame `(V, g)` comes in this way from a nonempty outer face of `K_S(m)`. -/
def LEMMAG2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → 3 ≤ m →
      (∀ D, OuterFace χ A w m D → ∃ f ∈ P1OF.gammaP χ m, ∃ g, D.biUnion AtomOf.val = P1OF.pf χ f g) ∧
      (∀ D, OuterFace χ A w m D → ∀ f ∈ P1OF.gammaP χ m, ∀ g, D.biUnion AtomOf.val = P1OF.pf χ f g →
        CentreC χ A w m D = (Q1 χ A w (upSp cs m f) g).image (Finset.image (iota cs m)) ∧ SimpIso (Q1 χ A w (upSp cs m f) g) (CentreC χ A w m D) ∧
          Module.finrank ℝ (upSp cs m f) = D.card ∧ (D.Nonempty → OutFrame χ A w (upSp cs m f) g)) ∧
      ∀ V g, OutFrame χ A w V g → ∃ D, OuterFace χ A w m D ∧ D.Nonempty ∧ ∃ f ∈ P1OF.gammaP χ m, D.biUnion AtomOf.val = P1OF.pf χ f g ∧ upSp cs m f = V

/-- `r_S = dim K_S(1) + 1`.
(c) The same as (b) for the vanishing of the homology below the top dimension. -/
def COROLLARYG3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (A : Set (B →₀ ℝ)) (w : W) (m : ℕ), Odd m → 3 ≤ m →
      (IsPure (KS χ A w m) ↔ IsPure (KS χ A w 1) ∧ ∀ V g, OutFrame χ A w V g → ∀ s ∈ facets (Q1 χ A w V g), (s.card : ℤ) + Module.finrank ℝ V = dim (KS χ A w 1) + 1) ∧
      (IsCM (KS χ A w 1) → (∀ V g, OutFrame χ A w V g → IsCM (Q1 χ A w V g) ∧ dim (Q1 χ A w V g) + Module.finrank ℝ V = dim (KS χ A w 1)) → IsCM (KS χ A w m)) ∧
      ((∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w 1) i)) →
        (∀ V g, OutFrame χ A w V g → ∀ i, i < dim (KS χ A w 1) - Module.finrank ℝ V → Subsingleton (homology (Q1 χ A w V g) i)) →
          ∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w m) i)) ∧
      (O3 χ A w m ↔ QPure χ A w) ∧
      (QCM χ A w → O4 χ A w m)

section Gam
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}

open Classical in
theorem gamma_sub {χ : Bicolouring cs} {m : ℕ} {f f' : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ P1OF.gammaP χ m) (h : f' ⊆ f) : f' ∈ P1OF.gammaP χ m := by
  unfold P1OF.gammaP at hf ⊢
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (h.trans (Finset.mem_powerset.1 h1)), fun a ha b hb => h2 a (h ha) b (h hb)⟩

end Gam

def UNIT_FUSSGLUE : Prop := LEMMAG0 ∧ THEOREMG ∧ LEMMAG2 ∧ COROLLARYG3

/-- the elements of a finite set can be listed, each once, with a weight that does not decrease -/
theorem listing {α : Type} [DecidableEq α] (F : Finset α) (f : α → ℕ) (d : α) :
    ∃ (N : ℕ) (e : ℕ → α), (∀ t < N, e t ∈ F) ∧ (∀ x ∈ F, ∃ t < N, e t = x) ∧ (∀ t < N, ∀ u < N, e t = e u → t = u) ∧ ∀ t < N, ∀ u ≤ t, f (e u) ≤ f (e t) := by
  induction F using Finset.induction_on_max_value f with
  | empty => exact ⟨0, fun _ => d, by simp, by simp, by simp, by simp⟩
  | insert a s ha hmx ih =>
    obtain ⟨N, e, h1, h2, h3, h4⟩ := ih
    have e1 : ∀ t < N, (if t < N then e t else a) = e t := fun t ht => if_pos ht
    have e2 : (if N < N then e N else a) = a := if_neg (lt_irrefl _)
    refine ⟨N + 1, fun t => if t < N then e t else a, fun t ht => ?_, fun x hx => ?_, fun t ht u hu he => ?_, fun t ht u hu => ?_⟩ <;> dsimp only at *
    · split_ifs with h
      · exact Finset.mem_insert_of_mem (h1 t h)
      · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨N, Nat.lt_succ_self N, e2⟩
      · obtain ⟨t, ht, he⟩ := h2 x hx
        exact ⟨t, by omega, (e1 t ht).trans he⟩
    · split_ifs at he with p1 p2 p2
      · exact h3 t p1 u p2 he
      · exact absurd (he ▸ h1 t p1) ha
      · exact absurd (he ▸ h1 u p2) ha
      · omega
    · split_ifs with p1 p2 p2
      · exact h4 t p2 u hu
      · exact hmx _ (h1 u p1)
      · omega
      · exact le_rfl

section Main
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {k : ℕ}

include hχ in
theorem ks_cx {m : ℕ} (hm : 1 ≤ m) (A : Set Vs) (w : Q.G) : IsComplex (KS χ A w m) := OrbitApi.orbitC_isComplex _ _ (Yf_cx Q hχ hm A)

include hχ in
open Classical in
theorem mem_outA {m : ℕ} (hm : 1 ≤ m) (A : Set Vs) (w : Q.G) {s : Finset (AtomOf Vx)} (hs : s ∈ KS χ A w m) {a : AtomOf Vx} (ha : a ∈ s) : a ∈ OutA χ A w m ↔ IsOuter Q.cs m a := by
  unfold OutA
  rw [Finset.mem_filter]
  exact and_iff_right ((F18.JoinApi.mem_verts_iff _ _).2 (vtx (ks_cx Q hχ hm A w) hs ha))

include hχ in
theorem outer_iff' {m : ℕ} (hm : 1 ≤ m) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} : OuterFace χ A w m D ↔ D ∈ KS χ A w m ∧ D ⊆ OutA χ A w m :=
  and_congr_right fun hD => ⟨fun h a ha => (mem_outA Q hχ hm A w hD ha).2 (h a ha), fun h a ha => (mem_outA Q hχ hm A w hD ha).1 (h ha)⟩

include hχ in
theorem centre_eq {m : ℕ} (hm : 1 ≤ m) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w m D) : CentreC χ A w m D = F6.capLink (KS χ A w m) (OutA χ A w m) D := by
  have hK := ks_cx Q hχ hm A w
  ext X
  rw [mem_centreC, mem_cap hK ((outer_iff' Q hχ hm A w).1 hD).2, Finset.union_comm X D]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, Finset.disjoint_left.2 fun a ha hao => h2 a ha ((mem_outA Q hχ hm A w h1 ha).1 hao)⟩
  · rintro ⟨h1, h2⟩
    have h3 := hK.2 _ h1 X Finset.subset_union_right
    exact ⟨h3, fun a ha hao => Finset.disjoint_left.1 h2 ha ((mem_outA Q hχ hm A w h3 ha).2 hao), h1⟩

include hχ in
/-- a facet of a centre complex gives a facet -/
theorem hfac (A : Set Vs) (w : Q.G) : ∀ D ∈ KS χ A w (2 * k + 1), D ⊆ OutA χ A w (2 * k + 1) → ∀ X ∈ facets (F6.capLink (KS χ A w (2 * k + 1)) (OutA χ A w (2 * k + 1)) D), X ∪ D ∈ facets (KS χ A w (2 * k + 1)) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have hK := ks_cx Q hχ hm A w
  intro D hD hDC X hX
  obtain ⟨h1, h2⟩ := F31.CplxGlue.mem_facets.1 hX
  obtain ⟨h3, h4⟩ := (mem_cap hK hDC).1 h1
  refine F31.CplxGlue.mem_facets.2 ⟨h3, cap_facet Q hχ A w h3 fun t ht hst hout => ?_⟩
  have ht' : t ∈ KS χ A w (2 * k + 1) := ht
  obtain ⟨h5, h6⟩ := cap_split hK (C := OutA χ A w (2 * k + 1)) ht'
  have h7 : t ∩ OutA χ A w (2 * k + 1) = D := by
    refine Finset.Subset.antisymm (fun a ha => ?_) (Finset.subset_inter (Finset.subset_union_right.trans hst) hDC)
    obtain ⟨h8, h9⟩ := Finset.mem_inter.1 ha
    rcases Finset.mem_union.1 (hout a h8 ((mem_outA Q hχ hm A w ht' h8).1 h9)) with h10 | h10
    · exact absurd h9 (Finset.disjoint_left.1 h4 h10)
    · exact h10
  rw [h7] at h6
  have h8 := h2 _ h6 fun a ha => Finset.mem_sdiff.2 ⟨hst (Finset.mem_union_left _ ha), Finset.disjoint_left.1 h4 ha⟩
  conv_lhs => rw [h8, ← h7]
  exact Finset.sdiff_union_inter _ _

include hχ in
theorem iota_inj {m : ℕ} (ho : Odd m) (A : Set Vs) (w : Q.G) : ∀ a b, {a} ∈ KS χ A w 1 → {b} ∈ KS χ A w 1 → iota Q.cs m a = iota Q.cs m b → a = b := (rs_core Q hχ A w ho).1.2.1

include hχ in
theorem dim_level {m : ℕ} (ho : Odd m) (A : Set Vs) (w : Q.G) : dim (KS χ A w m) = dim (KS χ A w 1) := by
  have h1 := ks_cx Q hχ le_rfl A w
  have hK := ks_cx Q hχ ho.pos A w
  apply le_antisymm
  · obtain ⟨s, hs, he⟩ := F31.CplxGlue.exists_card_dim ⟨∅, hK.1⟩
    obtain ⟨s1, hs1, hle⟩ := card_one Q hχ ho A w hs
    have := F31.CplxGlue.card_le_dim (K := KS χ A w 1) hs1
    omega
  · obtain ⟨s, hs, he⟩ := F31.CplxGlue.exists_card_dim ⟨∅, h1.1⟩
    have := F31.CplxGlue.card_le_dim (K := KS χ A w m) ((rs_core Q hχ A w ho).1.1 s hs)
    rw [img_card h1 _ (iota_inj Q hχ ho A w) hs] at this
    omega

include hχ in
theorem on_sheet {m : ℕ} (ho : Odd m) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : D ∈ KS χ A w m) : ∃ f ∈ P1OF.gammaP χ m, ∃ g, D.biUnion AtomOf.val = P1OF.pf χ f g :=
  (lemma6 Q hχ A w ho hD).1

include hχ in
theorem q1_cx (A : Set Vs) (w : Q.G) (V : Submodule ℝ Vs) (g : Q.G) : IsComplex (Q1 χ A w V g) := by
  classical
  have h1 := ks_cx Q hχ le_rfl A w
  constructor
  · obtain ⟨f, hf, -⟩ := on_sheet Q hχ odd_one A w h1.1
    refine (mem_Q1 χ A w V g _).2 ⟨h1.1, ∅, gamma_sub hf (Finset.empty_subset _), 1, fun y _ => ⟨?_, ?_⟩, by simp [P1OF.pf], by simp, by simp⟩ <;> rw [map_one] <;> rfl
  · intro s hs t hts
    obtain ⟨p1, X, p2, r, p3, p4, p5, p6⟩ := (mem_Q1 χ A w V g _).1 hs
    have h2 : t.biUnion AtomOf.val ⊆ P1OF.pf χ X (g * r) := by rw [← p4]; exact Finset.biUnion_subset_biUnion_of_subset_left _ hts
    unfold P1OF.pf at h2
    obtain ⟨X', h3, h4⟩ := Finset.subset_image_iff.1 h2
    refine (mem_Q1 χ A w V g _).2 ⟨h1.2 s p1 t hts, X', gamma_sub p2 h3, r, p3, ?_, fun a ha => p5 a (h3 ha), fun j hj hjX => p6 j hj (h3 hjX)⟩
    unfold P1OF.pf
    rw [← h4]

theorem q1_sub (A : Set Vs) (w : Q.G) (V : Submodule ℝ Vs) (g : Q.G) {s : Finset (AtomOf Vx)} (h : s ∈ Q1 χ A w V g) : s ∈ KS χ A w 1 := ((mem_Q1 χ A w V g _).1 h).1

include hχ in
theorem q1_bot (A : Set Vs) (w : Q.G) (g : Q.G) : Q1 χ A w ⊥ g = KS χ A w 1 := by
  ext s
  refine ⟨q1_sub Q A w ⊥ g, fun hs => ?_⟩
  obtain ⟨f, hf, z, hz⟩ := on_sheet Q hχ odd_one A w hs
  refine (mem_Q1 χ A w ⊥ g _).2 ⟨hs, f, hf, g⁻¹ * z, fun y hy => ?_, by rw [mul_inv_cancel_left]; exact hz, fun a _ _ y hy => ?_, fun j _ _ y hy => ?_⟩
  · rw [(Submodule.mem_bot ℝ).1 hy, lam_LL Q hχ, lam_LL Q hχ]; simp
  · rw [(Submodule.mem_bot ℝ).1 hy, rho_q Q hχ, EE_E Q hχ, EE_E Q hχ, map_zero]; exact ⟨oE Q _, E0 Q _⟩
  · rw [(Submodule.mem_bot ℝ).1 hy]; rfl

include hχ in

theorem centre_empty (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) : CentreC χ A w (2 * k + 1) ∅ = (KS χ A w 1).image (Finset.image (iota Q.cs (2 * k + 1))) := by
  classical
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hK := ks_cx Q hχ ho.pos A w
  obtain ⟨f, hf, -⟩ := on_sheet Q hχ ho A w hK.1
  have h1 := g2 Q hχ hk A w (D := ∅) ⟨hK.1, by simp⟩ (gamma_sub hf (Finset.empty_subset _)) (g := 1) (by simp [P1OF.pf])
  have h2 : upSp Q.cs (2 * k + 1) ∅ = ⊥ := by unfold upSp; rw [Submodule.span_eq_bot]; rintro b ⟨a, ha, -⟩; exact absurd ha (Finset.notMem_empty a)
  rw [h2, q1_bot Q hχ] at h1
  exact h1

include hχ in
theorem q1_inj {m : ℕ} (ho : Odd m) (A : Set Vs) (w : Q.G) (V : Submodule ℝ Vs) (g : Q.G) : ∀ a b, {a} ∈ Q1 χ A w V g → {b} ∈ Q1 χ A w V g → iota Q.cs m a = iota Q.cs m b → a = b :=
  fun a b ha hb => iota_inj Q hχ ho A w a b (q1_sub Q A w V g ha) (q1_sub Q A w V g hb)

end Main

end FUSSGLUE

namespace FUSSGLUE

open F1 F16 F16.OrbitApi F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY FUSSRED ODDLEM CMDOWN

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

theorem sub_iso {V V' : Type} [LinearOrder V] [LinearOrder V'] {X : Finset (Finset V)} {X' : Finset (Finset V')} (h : SimpIso X X') (i : ℤ) : Subsingleton (homology X i) ↔ Subsingleton (homology X' i) := by
  obtain ⟨e⟩ := (F16.Glue.simpIso_homIso X X' h).2 i
  exact ⟨fun _ => e.symm.toEquiv.subsingleton, fun _ => e.toEquiv.subsingleton⟩

section Core
variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

local notation "Vs" => Q.B →₀ ℝ
local notation "Vx" => FUSS.FussVtx Q.B
local notation "Lb" => (Q.B →₀ ℝ) × ℕ

variable {k : ℕ}

include hχ in
theorem g0_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) (N : ℕ) (e : ℕ → Finset (AtomOf Vx)) (h1 : ∀ t < N, OuterFace χ A w (2 * k + 1) (e t)) (h2 : ∀ D, OuterFace χ A w (2 * k + 1) D → ∃ t < N, e t = D)
    (h3 : ∀ t < N, ∀ u < N, e t = e u → t = u) (h4 : ∀ t < N, ∀ u ≤ t, (e u).card ≤ (e t).card) :
    (Finset.range N).biUnion (fun t => St χ A w (2 * k + 1) (e t)) = KS χ A w (2 * k + 1) ∧
      ∀ t < N, (Finset.range t).biUnion (fun u => St χ A w (2 * k + 1) (e u)) ∩ St χ A w (2 * k + 1) (e t) = BdSt χ A w (2 * k + 1) (e t) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have hK := ks_cx Q hχ hm A w
  have hs : ∀ t < N, St χ A w (2 * k + 1) (e t) = Star (KS χ A w (2 * k + 1)) (OutA χ A w (2 * k + 1)) (e t) := fun t ht => by unfold St Star; rw [centre_eq Q hχ hm A w (h1 t ht)]
  have hb : ∀ t < N, BdSt χ A w (2 * k + 1) (e t) = StarBd (KS χ A w (2 * k + 1)) (OutA χ A w (2 * k + 1)) (e t) := fun t ht => by unfold BdSt StarBd; rw [centre_eq Q hχ hm A w (h1 t ht)]
  obtain ⟨g1, g3⟩ := glue hK (OutA χ A w (2 * k + 1)) N e (fun t ht => (outer_iff' Q hχ hm A w).1 (h1 t ht)) (fun D hD hDC => h2 D ((outer_iff' Q hχ hm A w).2 ⟨hD, hDC⟩)) h3 h4
  constructor
  · ext s
    have g4 := Finset.ext_iff.1 g1 s
    rw [Finset.mem_biUnion] at g4
    rw [Finset.mem_biUnion, ← g4]
    constructor
    · rintro ⟨t, ht, h5⟩
      exact ⟨t, ht, by rw [← hs t (Finset.mem_range.1 ht)]; exact h5⟩
    · rintro ⟨t, ht, h5⟩
      exact ⟨t, ht, by rw [hs t (Finset.mem_range.1 ht)]; exact h5⟩
  · intro t ht
    ext s
    have g4 := Finset.ext_iff.1 (g3 t ht) s
    rw [Finset.mem_inter, Finset.mem_biUnion] at g4
    rw [hb t ht, ← g4, Finset.mem_inter, Finset.mem_biUnion, hs t ht]
    refine and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨u, hu, h5⟩
      exact ⟨u, hu, by rw [← hs u (lt_trans (Finset.mem_range.1 hu) ht)]; exact h5⟩
    · rintro ⟨u, hu, h5⟩
      exact ⟨u, hu, by rw [hs u (lt_trans (Finset.mem_range.1 hu) ht)]; exact h5⟩

include hχ in
theorem facet_core (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {X : Finset (AtomOf Vx)} (hX : X ∈ CentreC χ A w (2 * k + 1) D) :
    X ∈ facets (CentreC χ A w (2 * k + 1) D) ↔ D ∪ X ∈ facets (KS χ A w (2 * k + 1)) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  obtain ⟨h1, h2⟩ := (outer_iff' Q hχ hm A w).1 hD
  constructor
  · intro h
    rw [centre_eq Q hχ hm A w hD] at h
    rw [Finset.union_comm]
    exact hfac Q hχ A w D h1 h2 X h
  · intro h
    refine F31.CplxGlue.mem_facets.2 ⟨hX, fun X' hX' hsub => Finset.Subset.antisymm hsub fun a ha => ?_⟩
    have h3 := (F31.CplxGlue.mem_facets.1 h).2 _ ((mem_centreC χ A w _ D X').1 hX').2.2 (Finset.union_subset_union_right hsub)
    have h4 : a ∈ D ∪ X := by rw [h3]; exact Finset.mem_union_right _ ha
    exact (Finset.mem_union.1 h4).resolve_left fun h5 => ((mem_centreC χ A w _ D X').1 hX').2.1 a ha (hD.2 a h5)

include hχ in
theorem empty_outer (A : Set Vs) (w : Q.G) : OuterFace χ A w (2 * k + 1) ∅ := ⟨(ks_cx Q hχ (by omega) A w).1, by simp⟩

include hχ in
/-- facets and purity of `K_S(1)` against those of `Q(∅)` -/
theorem pure_one (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) : IsPure (KS χ A w 1) ↔ ∀ X ∈ facets (CentreC χ A w (2 * k + 1) ∅), (X.card : ℤ) = dim (KS χ A w 1) + 1 := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hK := ks_cx Q hχ le_rfl A w
  have hi := iota_inj Q hχ ho A w
  rw [centre_empty Q hχ hk A w]
  constructor
  · intro h X hX
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (F31.CplxGlue.mem_facets.1 hX).1
    have := h s ((img_facets hK _ hi hs).1 hX)
    rw [img_card hK _ hi hs]; omega
  · intro h s hs
    have hs' := (F31.CplxGlue.mem_facets.1 hs).1
    have := h _ ((img_facets hK _ hi hs').2 hs)
    rw [img_card hK _ hi hs'] at this; omega

include hχ in
theorem g_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) :
    (IsPure (KS χ A w (2 * k + 1)) ↔ IsPure (KS χ A w 1) ∧ ∀ D, OuterFace χ A w (2 * k + 1) D → D.Nonempty → ∀ X ∈ facets (CentreC χ A w (2 * k + 1) D), (X.card : ℤ) + D.card = dim (KS χ A w 1) + 1) ∧
      (IsCM (KS χ A w 1) → (∀ D, OuterFace χ A w (2 * k + 1) D → D.Nonempty → IsCM (CentreC χ A w (2 * k + 1) D) ∧ dim (CentreC χ A w (2 * k + 1) D) + D.card = dim (KS χ A w 1)) → IsCM (KS χ A w (2 * k + 1))) ∧
      ((∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w 1) i)) →
        (∀ D, OuterFace χ A w (2 * k + 1) D → D.Nonempty → ∀ i, i < dim (KS χ A w 1) - D.card → Subsingleton (homology (CentreC χ A w (2 * k + 1) D) i)) →
          ∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w (2 * k + 1)) i)) := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hK := ks_cx Q hχ hm A w
  have hK1 := ks_cx Q hχ le_rfl A w
  have hd := dim_level Q hχ ho A w
  have iso0 : SimpIso (KS χ A w 1) (CentreC χ A w (2 * k + 1) ∅) := by
    rw [centre_empty Q hχ hk A w]; exact iso_image hK1 _ (iota_inj Q hχ ho A w)
  refine ⟨?_, fun h0 h => ?_, fun h0 h => ?_⟩
  · have h1 := pure_glue hK (C := OutA χ A w (2 * k + 1)) (dim (KS χ A w 1)) (hfac Q hχ A w)
    have h2 : IsPure (KS χ A w (2 * k + 1)) ↔ ∀ s ∈ facets (KS χ A w (2 * k + 1)), (s.card : ℤ) = dim (KS χ A w 1) + 1 := by
      unfold IsPure
      rw [hd]
      exact forall₂_congr fun s _ => by omega
    rw [h2, h1, pure_one Q hχ hk A w]
    constructor
    · intro h
      refine ⟨fun X hX => ?_, fun D hD _ X hX => ?_⟩
      · rw [centre_eq Q hχ hm A w (empty_outer Q hχ A w)] at hX
        have := h ∅ hK.1 (Finset.empty_subset _) X hX
        simpa using this
      · obtain ⟨h3, h4⟩ := (outer_iff' Q hχ hm A w).1 hD
        rw [centre_eq Q hχ hm A w hD] at hX
        exact h D h3 h4 X hX
    · rintro ⟨h3, h4⟩ D hD hDC X hX
      have hD' := (outer_iff' Q hχ hm A w).2 ⟨hD, hDC⟩
      rw [← centre_eq Q hχ hm A w hD'] at hX
      rcases D.eq_empty_or_nonempty with rfl | hne
      · simpa using h3 X hX
      · exact h4 D hD' hne X hX
  · refine (cm_glue hK (OutA χ A w (2 * k + 1)) (dim (KS χ A w 1)) fun D hD hDC => ?_).1
    have hD' := (outer_iff' Q hχ hm A w).2 ⟨hD, hDC⟩
    rw [← centre_eq Q hχ hm A w hD']
    rcases D.eq_empty_or_nonempty with rfl | hne
    · refine ⟨(F16.Glue.simpIso_isCM _ _ iso0).1 h0, ?_⟩
      rw [← F71.dim_eq_of_simpIso _ _ iso0]; simp
    · exact h D hD' hne
  · refine vanish hK (OutA χ A w (2 * k + 1)) (dim (KS χ A w 1)) fun D hD hDC i hi => ?_
    have hD' := (outer_iff' Q hχ hm A w).2 ⟨hD, hDC⟩
    rw [← centre_eq Q hχ hm A w hD']
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact (sub_iso iso0 i).1 (h0 i (by simpa using hi))
    · exact h D hD' hne i hi

include hχ in
theorem g2_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {f : Finset Lb} (hf : f ∈ P1OF.gammaP χ (2 * k + 1)) {g : Q.G}
    (hu : D.biUnion AtomOf.val = P1OF.pf χ f g) :
    CentreC χ A w (2 * k + 1) D = (Q1 χ A w (upSp Q.cs (2 * k + 1) f) g).image (Finset.image (iota Q.cs (2 * k + 1))) ∧ SimpIso (Q1 χ A w (upSp Q.cs (2 * k + 1) f) g) (CentreC χ A w (2 * k + 1) D) ∧
      Module.finrank ℝ (upSp Q.cs (2 * k + 1) f) = D.card ∧ (D.Nonempty → OutFrame χ A w (upSp Q.cs (2 * k + 1) f) g) := by
  have h1 := g2 Q hχ hk A w hD hf hu
  refine ⟨h1, ?_, frame_of Q hχ hk A w hD hf hu⟩
  rw [h1]
  exact iso_image (q1_cx Q hχ A w _ g) _ (q1_inj Q hχ ⟨k, rfl⟩ A w _ g)

include hχ in

theorem size_iff (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) {D : Finset (AtomOf Vx)} (hD : OuterFace χ A w (2 * k + 1) D) {f : Finset Lb} (hf : f ∈ P1OF.gammaP χ (2 * k + 1)) {g : Q.G}
    (hu : D.biUnion AtomOf.val = P1OF.pf χ f g) (r : ℤ) :
    (∀ X ∈ facets (CentreC χ A w (2 * k + 1) D), (X.card : ℤ) + D.card = r) ↔
      ∀ s ∈ facets (Q1 χ A w (upSp Q.cs (2 * k + 1) f) g), (s.card : ℤ) + Module.finrank ℝ (upSp Q.cs (2 * k + 1) f) = r := by
  have hc := q1_cx Q hχ A w (upSp Q.cs (2 * k + 1) f) g
  have hi := q1_inj Q hχ (m := 2 * k + 1) ⟨k, rfl⟩ A w (upSp Q.cs (2 * k + 1) f) g
  obtain ⟨h1, -, h2, -⟩ := g2_core Q hχ hk A w hD hf hu
  rw [h1, h2]
  constructor
  · intro h s hs
    have hs' := (F31.CplxGlue.mem_facets.1 hs).1
    have := h _ ((img_facets hc _ hi hs').2 hs)
    rwa [img_card hc _ hi hs'] at this
  · intro h X hX
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (F31.CplxGlue.mem_facets.1 hX).1
    rw [img_card hc _ hi hs]
    exact h s ((img_facets hc _ hi hs).1 hX)

include hχ in
/-- outer faces against outer frames, for the facet sizes -/
theorem sizes_all (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) (r : ℤ) :
    (∀ D, OuterFace χ A w (2 * k + 1) D → D.Nonempty → ∀ X ∈ facets (CentreC χ A w (2 * k + 1) D), (X.card : ℤ) + D.card = r) ↔
      ∀ V g, OutFrame χ A w V g → ∀ s ∈ facets (Q1 χ A w V g), (s.card : ℤ) + Module.finrank ℝ V = r := by
  constructor
  · intro h V g hV
    obtain ⟨D, hD, hne, f, hf, hu, rfl⟩ := of_frame Q hχ hk A w hV
    exact (size_iff Q hχ hk A w hD hf hu r).1 (h D hD hne)
  · intro h D hD hne
    obtain ⟨f, hf, g, hu⟩ := on_sheet Q hχ ⟨k, rfl⟩ A w hD.1
    exact (size_iff Q hχ hk A w hD hf hu r).2 (h _ g ((g2_core Q hχ hk A w hD hf hu).2.2.2 hne))

include hχ in
theorem g3_cm (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) (h0 : IsCM (KS χ A w 1))
    (h : ∀ V g, OutFrame χ A w V g → IsCM (Q1 χ A w V g) ∧ dim (Q1 χ A w V g) + Module.finrank ℝ V = dim (KS χ A w 1)) : IsCM (KS χ A w (2 * k + 1)) := by
  refine (g_core Q hχ hk A w).2.1 h0 fun D hD hne => ?_
  obtain ⟨f, hf, g, hu⟩ := on_sheet Q hχ ⟨k, rfl⟩ A w hD.1
  obtain ⟨-, h2, h3, h4⟩ := g2_core Q hχ hk A w hD hf hu
  obtain ⟨h5, h6⟩ := h _ g (h4 hne)
  exact ⟨(F16.Glue.simpIso_isCM _ _ h2).1 h5, by rw [← F71.dim_eq_of_simpIso _ _ h2, ← h3]; exact h6⟩

include hχ in

theorem o3_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) : O3 χ A w (2 * k + 1) ↔ QPure χ A w := by
  have hm : 1 ≤ 2 * k + 1 := by omega
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hK := ks_cx Q hχ hm A w
  have hd := dim_level Q hχ ho A w
  unfold O3 QPure
  refine imp_congr_right fun _ => ?_
  rw [← sizes_all Q hχ hk A w]
  constructor
  · intro h D hD hne X hX
    have hX' := (F31.CplxGlue.mem_facets.1 hX).1
    have h1 := (facet_core Q hχ A w hD hX').1 hX
    obtain ⟨a, ha⟩ := hne
    have h2 := h _ h1 ⟨a, Finset.mem_union_left _ ha, hD.2 a ha⟩
    have h3 : Disjoint D X := Finset.disjoint_left.2 fun b hb hbX => ((mem_centreC χ A w _ D X).1 hX').2.1 b hbX (hD.2 b hb)
    rw [Finset.card_union_of_disjoint h3] at h2
    push_cast at h2
    have h4 : dim (R3EVEN.KG Q.cs χ (2 * k + 1) (R3EVEN.fuS χ (2 * k + 1)) A w) = dim (KS χ A w 1) := hd
    omega
  · intro h s hs hout
    have hs' : s ∈ KS χ A w (2 * k + 1) := (F31.CplxGlue.mem_facets.1 hs).1
    obtain ⟨h1, h2⟩ := cap_split hK (C := OutA χ A w (2 * k + 1)) hs'
    have hD := (outer_iff' Q hχ hm A w).2 ⟨h1, Finset.inter_subset_right⟩
    rw [← centre_eq Q hχ hm A w hD] at h2
    have h3 : s ∩ OutA χ A w (2 * k + 1) ∪ s \ OutA χ A w (2 * k + 1) = s := by rw [Finset.union_comm]; exact Finset.sdiff_union_inter _ _
    have hne : (s ∩ OutA χ A w (2 * k + 1)).Nonempty := by
      obtain ⟨a, ha, hao⟩ := hout
      exact ⟨a, Finset.mem_inter.2 ⟨ha, (mem_outA Q hχ hm A w hs' ha).2 hao⟩⟩
    have h4 := h _ hD hne _ ((facet_core Q hχ A w hD h2).2 (by rw [h3]; exact hs))
    have h5 := Finset.card_sdiff_add_card_inter s (OutA χ A w (2 * k + 1))
    have h6 : dim (R3EVEN.KG Q.cs χ (2 * k + 1) (R3EVEN.fuS χ (2 * k + 1)) A w) = dim (KS χ A w 1) := hd
    omega

include hχ in
theorem o4_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) (h : QCM χ A w) : O4 χ A w (2 * k + 1) := by
  intro h0
  have h1 := g3_cm Q hχ hk A w h0 (h h0)
  have hp := F31.PureGlue.isPure_of_isCM _ h1
  refine ⟨hp, fun s hs i hi => h1.2 s hs i ?_⟩
  rw [F31.CplxGlue.dim_link_of_isPure _ h1.1 hp s hs, dim_level Q hχ ⟨k, rfl⟩ A w]
  exact hi

include hχ in
theorem g3_core (hk : 1 ≤ k) (A : Set Vs) (w : Q.G) :
    (IsPure (KS χ A w (2 * k + 1)) ↔ IsPure (KS χ A w 1) ∧ ∀ V g, OutFrame χ A w V g → ∀ s ∈ facets (Q1 χ A w V g), (s.card : ℤ) + Module.finrank ℝ V = dim (KS χ A w 1) + 1) ∧
      (IsCM (KS χ A w 1) → (∀ V g, OutFrame χ A w V g → IsCM (Q1 χ A w V g) ∧ dim (Q1 χ A w V g) + Module.finrank ℝ V = dim (KS χ A w 1)) → IsCM (KS χ A w (2 * k + 1))) ∧
      ((∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w 1) i)) →
        (∀ V g, OutFrame χ A w V g → ∀ i, i < dim (KS χ A w 1) - Module.finrank ℝ V → Subsingleton (homology (Q1 χ A w V g) i)) →
          ∀ i, i < dim (KS χ A w 1) → Subsingleton (homology (KS χ A w (2 * k + 1)) i)) ∧
      (O3 χ A w (2 * k + 1) ↔ QPure χ A w) ∧ (QCM χ A w → O4 χ A w (2 * k + 1)) := by
  obtain ⟨a, -, c⟩ := g_core Q hχ hk A w
  refine ⟨?_, g3_cm Q hχ hk A w, fun h0 h => c h0 fun D hD hne i hi => ?_, o3_core Q hχ hk A w, o4_core Q hχ hk A w⟩
  · rw [a, sizes_all Q hχ hk A w]
  · obtain ⟨f, hf, g, hu⟩ := on_sheet Q hχ ⟨k, rfl⟩ A w hD.1
    obtain ⟨-, h2, h3, h4⟩ := g2_core Q hχ hk A w hD hf hu
    exact (sub_iso h2 i).1 (h _ g (h4 hne) i (by rw [h3]; exact hi))

end Core

theorem half_of {m : ℕ} (ho : Odd m) (h3 : 3 ≤ m) : ∃ k, 1 ≤ k ∧ m = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega, hk⟩

theorem unitProof_LEMMAG0 : LEMMAG0 := by
  intro B W _ _ M _ _ cs hirr χ A w m ho h3
  obtain ⟨k, hk, rfl⟩ := half_of ho h3
  have key := g0_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert iota_inj (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl ho A w
  · convert centre_empty (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w
  · classical
    obtain ⟨N, e, h1, h2, h4, h5⟩ := listing ((KS χ A w (2 * k + 1)).filter fun D => ∀ a ∈ D, IsOuter cs (2 * k + 1) a) Finset.card ∅
    exact ⟨N, e, fun t ht => Finset.mem_filter.1 (h1 t ht), fun D hD => h2 D (Finset.mem_filter.2 hD), h4, h5⟩
  · convert key

theorem unitProof_THEOREMG : THEOREMG := by
  intro B W _ _ M _ _ cs hirr χ A w m ho h3
  obtain ⟨k, hk, rfl⟩ := half_of ho h3
  refine ⟨?_, ?_, ?_⟩
  · convert dim_level (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl ho A w
  · intro D hD X hX
    exact facet_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl A w hD hX
  · convert g_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w

theorem unitProof_LEMMAG2 : LEMMAG2 := by
  intro B W _ _ M _ _ cs hirr χ A w m ho h3
  obtain ⟨k, hk, rfl⟩ := half_of ho h3
  refine ⟨fun D hD => on_sheet (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl ho A w hD.1, fun D hD f hf g hu => ?_, fun V g hV => ?_⟩
  · exact g2_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w hD hf hu
  · exact of_frame (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w hV

theorem unitProof_COROLLARYG3 : COROLLARYG3 := by
  intro B W _ _ M _ _ cs hirr χ A w m ho h3
  obtain ⟨k, hk, rfl⟩ := half_of ho h3
  convert g3_core (CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr) (χ := χ) rfl hk A w

theorem unitProof_FUSSGLUE : UNIT_FUSSGLUE := ⟨unitProof_LEMMAG0, unitProof_THEOREMG, unitProof_LEMMAG2, unitProof_COROLLARYG3⟩

end FUSSGLUE
