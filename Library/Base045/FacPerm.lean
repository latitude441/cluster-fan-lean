/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base045.Fibre
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace FacPerm

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Internal

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- (FAC-1) A set of vertices of a join of complexes with at most one element over every index is a face of the
join (each fibre is `∅` or a vertex `{v}` of `X j`). -/
theorem mem_joinF_of_idx_inj (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (s : Finset (Σₗ j, V j)) (hs : s ⊆ verts (joinF X))
    (h1 : ∀ x ∈ s, ∀ y ∈ s, (ofLex x).1 = (ofLex y).1 → x = y) : s ∈ joinF X := by
  rw [Fibre.mem_joinF_iff_fib]
  intro j
  by_cases hne : (Fibre.fib j s).Nonempty
  · obtain ⟨v, hv⟩ := hne
    have hvs : toLex (⟨j, v⟩ : Σ j, V j) ∈ s := Fibre.mem_fib.1 hv
    have hvv : v ∈ verts (X j) := (F18.mem_verts_joinF X hX j v).1 (hs hvs)
    have hsing : ({v} : Finset (V j)) ∈ X j := (F18.JoinApi.mem_verts_iff (X j) v).1 hvv
    refine (hX j).2 {v} hsing _ ?_
    intro w hw
    have hws : toLex (⟨j, w⟩ : Σ j, V j) ∈ s := Fibre.mem_fib.1 hw
    have hwv := h1 _ hws _ hvs rfl
    rw [Finset.mem_singleton]
    exact F18.JoinApi.toLex_mk_inj_same.1 hwv
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact (hX j).1

/-- (FAC-2) If `{u, u'}` is not a face of `X j` (`u`, `u'` vertices of `X j`: an edge of the complement graph), then a
simplicial automorphism `T` of the join maps `(j, u)` and `(j, u')` over ONE index: else the image of the non-face
`{(j, u), (j, u')}` would be a pair over two indices, a face of the join (FAC-1). -/
theorem idx_eq_of_not_mem (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (hT : IsSimpAut (joinF X) T) (j : Fin r) {u u' : V j}
    (hu : u ∈ verts (X j)) (hu' : u' ∈ verts (X j)) (huu : ({u, u'} : Finset (V j)) ∉ X j) :
    (ofLex (T (toLex (⟨j, u⟩ : Σ j, V j)))).1 = (ofLex (T (toLex (⟨j, u'⟩ : Σ j, V j)))).1 := by
  by_contra hne
  obtain ⟨s, hs_def⟩ : ∃ s : Finset (Σₗ j, V j),
      s = {toLex (⟨j, u⟩ : Σ j, V j), toLex (⟨j, u'⟩ : Σ j, V j)} := ⟨_, rfl⟩
  have hsv : s ⊆ verts (joinF X) := by
    intro z hz
    rw [hs_def] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (F18.mem_verts_joinF X hX j u).2 hu
    · exact (F18.mem_verts_joinF X hX j u').2 hu'
  have hsn : s ∉ joinF X := by
    intro hs
    have hj := (Fibre.mem_joinF_iff_fib X s).1 hs j
    have hfib : Fibre.fib j s = {u, u'} := by
      ext w
      rw [Fibre.mem_fib, hs_def]
      simp only [Finset.mem_insert, Finset.mem_singleton, F18.JoinApi.toLex_mk_inj_same]
    rw [hfib] at hj
    exact huu hj
  apply hsn
  refine (hT.2 s hsv).2 ?_
  apply mem_joinF_of_idx_inj X hX
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_coe.1 (hT.1.mapsTo (Finset.mem_coe.2 (hsv hy)))
  · intro a ha b hb hab
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    rw [hs_def] at hy hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl

/-- (FAC-3) With a preconnected complement graph of `X j` (`hco j`), the index of `T (j, u)` does not depend on the
vertex `u` of `X j` (induction along a walk of the complement graph, FAC-2 at each edge). -/
theorem idx_const (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (hco : ∀ j, (SimpleGraph.fromRel fun u v : ↥(verts (X j)) =>
      ({u.1, v.1} : Finset (V j)) ∉ X j).Preconnected)
    (T : (Σₗ j, V j) → Σₗ j, V j) (hT : IsSimpAut (joinF X) T) (j : Fin r) {u u' : V j}
    (hu : u ∈ verts (X j)) (hu' : u' ∈ verts (X j)) :
    (ofLex (T (toLex (⟨j, u⟩ : Σ j, V j)))).1 = (ofLex (T (toLex (⟨j, u'⟩ : Σ j, V j)))).1 := by
  obtain ⟨p⟩ := hco j ⟨u, hu⟩ ⟨u', hu'⟩
  suffices H : ∀ a b : ↥(verts (X j)), (SimpleGraph.fromRel fun u v : ↥(verts (X j)) =>
      ({u.1, v.1} : Finset (V j)) ∉ X j).Walk a b →
      (ofLex (T (toLex (⟨j, a.1⟩ : Σ j, V j)))).1 = (ofLex (T (toLex (⟨j, b.1⟩ : Σ j, V j)))).1 by
    exact H _ _ p
  intro a b q
  induction q with
  | nil => rfl
  | @cons x y z hadj _ ih =>
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with h | h
    · exact (idx_eq_of_not_mem X hX T hT j x.2 y.2 h).trans ih
    · exact (idx_eq_of_not_mem X hX T hT j y.2 x.2 h).symm.trans ih

end Internal

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- in a join of complexes with connected complement graphs,
the complement graph has exactly the factors' vertex sets as components, so ... every automorphism permutes the
factors"; if every factor `X j` is a complex whose complement graph
(vertices: the vertices of `X j`; edges: the pairs that are NOT an edge of `X j`) is connected, then every simplicial
automorphism `T` of `*_j X_j` permutes the factors: -/
theorem factor_perm (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (hco : ∀ j, (SimpleGraph.fromRel fun u v : ↥(verts (X j)) =>
      ({u.1, v.1} : Finset (V j)) ∉ X j).Preconnected)
    (T : (Σₗ j, V j) → Σₗ j, V j) (hT : IsSimpAut (joinF X) T) :
    ∃ π : Equiv.Perm (Fin r), ∀ v ∈ verts (joinF X), (ofLex (T v)).1 = π (ofLex v).1 := by
  -- the image of a vertex over `j` lies over an index whose factor has a vertex
  have hJ : ∀ (j : Fin r) (u : V j), u ∈ verts (X j) →
      (verts (X (ofLex (T (toLex (⟨j, u⟩ : Σ j, V j)))).1)).Nonempty := by
    intro j u hu
    have hm : T (toLex (⟨j, u⟩ : Σ j, V j)) ∈ verts (joinF X) :=
      Finset.mem_coe.1 (hT.1.mapsTo (Finset.mem_coe.2 ((F18.mem_verts_joinF X hX j u).2 hu)))
    exact ⟨_, (Fibre.mem_verts_joinF_iff X hX _).1 hm⟩
  -- the induced map on the indices of the factors with a vertex (FAC-3: well defined)
  have hex : ∀ j : {j : Fin r // (verts (X j)).Nonempty}, ∃ k : {k : Fin r // (verts (X k)).Nonempty},
      ∀ u ∈ verts (X j.1), (ofLex (T (toLex (⟨j.1, u⟩ : Σ j, V j)))).1 = k.1 := by
    intro j
    obtain ⟨u0, hu0⟩ := j.2
    exact ⟨⟨_, hJ j.1 u0 hu0⟩, fun u hu => idx_const X hX hco T hT j.1 hu hu0⟩
  choose f hf using hex
  -- onto (every vertex is an image: `hT.1.surjOn`), hence bijective
  have hsurj : Function.Surjective f := by
    rintro ⟨k, w, hw⟩
    have hkw : toLex (⟨k, w⟩ : Σ j, V j) ∈ verts (joinF X) := (F18.mem_verts_joinF X hX k w).2 hw
    obtain ⟨x, hx, hTx⟩ := hT.1.surjOn (Finset.mem_coe.2 hkw)
    obtain ⟨j, u, rfl⟩ := Fibre.exists_eq_toLex x
    have hu : u ∈ verts (X j) := (F18.mem_verts_joinF X hX j u).1 (Finset.mem_coe.1 hx)
    refine ⟨⟨j, u, hu⟩, Subtype.ext ?_⟩
    have h1 : (ofLex (T (toLex (⟨j, u⟩ : Σ j, V j)))).1 = (f ⟨j, u, hu⟩).1 := hf ⟨j, u, hu⟩ u hu
    rw [hTx] at h1
    exact h1.symm
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  -- extend the bijection of the nonempty factors to a permutation of all indices
  refine ⟨Equiv.Perm.ofSubtype (Equiv.ofBijective f hbij), ?_⟩
  intro v hv
  obtain ⟨j, u, rfl⟩ := Fibre.exists_eq_toLex v
  have hu : u ∈ verts (X j) := (F18.mem_verts_joinF X hX j u).1 hv
  have hjJ : (verts (X j)).Nonempty := ⟨u, hu⟩
  have e1 := Equiv.Perm.ofSubtype_apply_of_mem (Equiv.ofBijective f hbij) (a := j) hjJ
  show (ofLex (T (toLex (⟨j, u⟩ : Σ j, V j)))).1 = Equiv.Perm.ofSubtype (Equiv.ofBijective f hbij) j
  rw [e1]
  exact hf ⟨j, hjJ⟩ u hu

end Exports

end FacPerm

end F45
