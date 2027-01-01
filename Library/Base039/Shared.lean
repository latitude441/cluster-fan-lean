/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace Shared

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Complexes, links, induced subcomplexes, dimension, vertices (any linearly ordered vertex type) -/

section Generic

variable {V : Type*} [LinearOrder V]

theorem mem_induced {K : Finset (Finset V)} {A s : Finset V} :
    s ∈ induced K A ↔ s ∈ K ∧ s ⊆ A := by
  unfold F1.induced
  rw [Finset.mem_filter]

theorem mem_link {K : Finset (Finset V)} {σ t : Finset V} :
    t ∈ link K σ ↔ t ∈ K ∧ Disjoint t σ ∧ t ∪ σ ∈ K := by
  unfold F1.link
  rw [Finset.mem_filter]

/-- The link is a subset of the complex (no hypothesis). -/
theorem link_subset (K : Finset (Finset V)) (σ : Finset V) : link K σ ⊆ K := by
  intro t ht
  exact (mem_link.1 ht).1

/-- The link at the empty face is the whole complex (no hypothesis). -/
theorem link_empty (K : Finset (Finset V)) : link K ∅ = K := by
  ext t
  rw [mem_link, Finset.union_empty]
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, Finset.disjoint_empty_right t, h⟩

/-- The link of a face of a complex is a complex. -/
theorem link_isComplex {K : Finset (Finset V)} (hK : IsComplex K) {σ : Finset V} (hσ : σ ∈ K) :
    IsComplex (link K σ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_link, Finset.empty_union]
    exact ⟨hK.1, Finset.disjoint_empty_left σ, hσ⟩
  · intro s hs t hts
    rw [mem_link] at hs ⊢
    exact ⟨hK.2 s hs.1 t hts, Finset.disjoint_of_subset_left hts hs.2.1,
      hK.2 _ hs.2.2 _ (Finset.union_subset_union hts (Finset.Subset.refl σ))⟩

omit [LinearOrder V] in

theorem dim_mono {A A' : Finset (Finset V)} (h : A ⊆ A') : dim A ≤ dim A' := by
  unfold F1.dim
  have h1 : A.sup Finset.card ≤ A'.sup Finset.card := Finset.sup_mono h
  omega

theorem mem_verts_iff {K : Finset (Finset V)} {v : V} : v ∈ verts K ↔ ({v} : Finset V) ∈ K := by
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

theorem mem_verts_of_mem {K : Finset (Finset V)} (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) {v : V}
    (hv : v ∈ s) : v ∈ verts K :=
  mem_verts_iff.2 (hK.2 s hs {v} (Finset.singleton_subset_iff.2 hv))

/-- Every face of a complex is a set of its vertices. -/
theorem face_subset_verts {K : Finset (Finset V)} (hK : IsComplex K) {s : Finset V} (hs : s ∈ K) :
    s ⊆ verts K :=
  fun _ hv => mem_verts_of_mem hK hs hv

end Generic

section Orbit

variable {V : Type*} [LinearOrder V]

theorem mem_atoms {Y : Finset (Finset V)} {T : V → V} {s : Finset V} :
    s ∈ atoms Y T ↔ s ∈ Y ∧ s.Nonempty ∧ s.image T = s ∧
      ∀ t ∈ Y, t ⊆ s → t.Nonempty → t.image T = t → t = s := by
  unfold F16.atoms
  rw [Finset.mem_filter]

theorem mem_orbitC {Y : Finset (Finset V)} {T : V → V} {A : Finset (AtomOf V)} :
    A ∈ orbitC Y T ↔ A ⊆ (atoms Y T).map (AtomOf.emb V) ∧ A.biUnion AtomOf.val ∈ Y := by
  unfold F16.orbitC
  rw [Finset.mem_filter, Finset.mem_powerset]

omit [LinearOrder V] in
/-- An atom vertex `a : AtomOf V` lies in `S.map (AtomOf.emb V)` iff its set `a.val` lies in `S`. -/
theorem mem_map_emb {S : Finset (Finset V)} {a : AtomOf V} :
    a ∈ S.map (AtomOf.emb V) ↔ a.val ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro h
    exact ⟨a.val, h, rfl⟩

end Orbit

section Kind

variable {V : Type*} [LinearOrder V]

open Classical in
/-- Membership in `kindSel`, unfolded (no hypothesis): `s ∈ K[X]` iff `s ∈ K` and every element of `s` is a
vertex of `K` with some kind in `X`. -/
theorem mem_kindSel_iff (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind)
    (s : Finset (AtomOf V)) :
    s ∈ kindSel K T E X ↔ s ∈ K ∧ ∀ a ∈ s, a ∈ verts K ∧ ∃ k ∈ X, HasKind T E a.val k := by
  unfold F39.kindSel
  rw [mem_induced]
  constructor
  · rintro ⟨hs, hsub⟩
    exact ⟨hs, fun a ha => Finset.mem_filter.1 (hsub ha)⟩
  · rintro ⟨hs, h⟩
    exact ⟨hs, fun a ha => Finset.mem_filter.2 (h a ha)⟩

end Kind

end Shared

end F39
