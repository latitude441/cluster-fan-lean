/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.CentreAuxTree

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The graph endomorphism given by an adjacency-preserving map. -/
def homOf (φ : V → V) (hadj : ∀ x y, G.Adj x y → G.Adj (φ x) (φ y)) : G →g G where
  toFun := φ
  map_rel' h := hadj _ _ h

theorem homOf_apply (φ : V → V) (hadj : ∀ x y, G.Adj x y → G.Adj (φ x) (φ y)) (x : V) :
    homOf φ hadj x = φ x := rfl

/-- **Path reversal.** A connected acyclic graph with an adjacency-preserving, fixed-point-free involution `φ`
has a vertex `u` adjacent to `φ u`. -/
theorem exists_adj_flip (hconn : G.Connected) (hacyc : G.IsAcyclic) (φ : V → V)
    (hinv : ∀ x, φ (φ x) = x) (hadj : ∀ x y, G.Adj x y → G.Adj (φ x) (φ y))
    (hfree : ∀ x, φ x ≠ x) : ∃ u, G.Adj u (φ u) := by
  obtain ⟨x0⟩ := hconn.nonempty
  have hfinj : Function.Injective (homOf φ hadj) := by
    intro a b h
    have h' : φ (φ a) = φ (φ b) := congrArg φ h
    rwa [hinv, hinv] at h'
  obtain ⟨p, hp⟩ := hconn.exists_isPath x0 (φ x0)
  have hq : (((p.map (homOf φ hadj)).copy (homOf_apply φ hadj x0)
      ((homOf_apply φ hadj (φ x0)).trans (hinv x0))).reverse).IsPath := by
    apply Walk.IsPath.reverse
    rw [Walk.isPath_copy]
    exact hp.map hfinj
  have hrev : ((p.map (homOf φ hadj)).copy (homOf_apply φ hadj x0)
      ((homOf_apply φ hadj (φ x0)).trans (hinv x0))).reverse = p :=
    congrArg Subtype.val ((hacyc.subsingleton_path x0 (φ x0)).elim ⟨_, hq⟩ ⟨p, hp⟩)
  have hget : ∀ k, p.getVert k = φ (p.getVert (p.length - k)) := by
    intro k
    have h := congrArg (fun w => Walk.getVert w k) hrev
    rw [Walk.getVert_reverse, Walk.length_copy, Walk.length_map, Walk.getVert_copy,
      Walk.getVert_map, homOf_apply] at h
    exact h.symm
  rcases Nat.even_or_odd p.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have h := hget m
    rw [show p.length - m = m by omega] at h
    exact hfree _ h.symm
  · refine ⟨p.getVert m, ?_⟩
    have h1 := p.adj_getVert_succ (i := m) (by omega)
    have h2 := hget (m + 1)
    rw [show p.length - (m + 1) = m by omega] at h2
    rwa [h2] at h1

/-- **The two sides of the flipped edge.** In a connected acyclic graph with an adjacency-preserving involution
`φ` and an edge `u - φ u`: after deleting that edge, `φ u` is not reachable from `u`; `y` is reachable from `u` iff
`φ y` is not; and an edge from the side of `u` to the other side is `u - φ u`. -/
theorem flip_sides (hconn : G.Connected) (hacyc : G.IsAcyclic) (φ : V → V)
    (hinv : ∀ x, φ (φ x) = x) (hadj : ∀ x y, G.Adj x y → G.Adj (φ x) (φ y))
    {u : V} (hu : G.Adj u (φ u)) :
    ¬ (G.deleteEdges {s(u, φ u)}).Reachable u (φ u) ∧
      (∀ y, (G.deleteEdges {s(u, φ u)}).Reachable u y ↔
        ¬ (G.deleteEdges {s(u, φ u)}).Reachable u (φ y)) ∧
      (∀ x y, (G.deleteEdges {s(u, φ u)}).Reachable u x →
        ¬ (G.deleteEdges {s(u, φ u)}).Reachable u y → G.Adj x y → x = u ∧ y = φ u) := by
  have hbr : ¬ (G.deleteEdges {s(u, φ u)}).Reachable u (φ u) :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hacyc hu)
  have hadj' : ∀ x y, (G.deleteEdges {s(u, φ u)}).Adj x y →
      (G.deleteEdges {s(u, φ u)}).Adj (φ x) (φ y) := by
    intro x y hxy
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
    refine ⟨hadj _ _ hxy.1, fun hmem => hxy.2 ?_⟩
    have h : s(φ (φ x), φ (φ y)) = s(φ u, φ (φ u)) := congrArg (Sym2.map φ) hmem
    rw [hinv, hinv, hinv] at h
    rw [h]
    exact Sym2.eq_swap
  have hreach' : ∀ a b, (G.deleteEdges {s(u, φ u)}).Reachable a b →
      (G.deleteEdges {s(u, φ u)}).Reachable (φ a) (φ b) :=
    fun _ _ h => h.map (homOf φ hadj')
  have hcover : ∀ y, (G.deleteEdges {s(u, φ u)}).Reachable u y ∨
      (G.deleteEdges {s(u, φ u)}).Reachable (φ u) y := by
    intro y
    have hr := (reachable_iff_reflTransGen u y).mp (hconn.preconnected u y)
    induction hr with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail a b _ hab ih =>
      by_cases he : s(a, b) = s(u, φ u)
      · rcases Sym2.eq_iff.mp he with ⟨_, hb⟩ | ⟨_, hb⟩
        · rw [hb]
          exact Or.inr (Reachable.refl _)
        · rw [hb]
          exact Or.inl (Reachable.refl _)
      · have hab' : (G.deleteEdges {s(u, φ u)}).Adj a b := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hab, he⟩
        rcases ih with h | h
        · exact Or.inl (h.trans hab'.reachable)
        · exact Or.inr (h.trans hab'.reachable)
  refine ⟨hbr, fun y => ⟨fun hy hφy => ?_, fun hφy => ?_⟩, fun x y hx hy hxy => ?_⟩
  · have h1 := hreach' _ _ hφy
    rw [hinv] at h1
    exact hbr (hy.trans h1.symm)
  · rcases hcover (φ y) with h | h
    · exact absurd h hφy
    · have h1 := hreach' _ _ h
      rwa [hinv, hinv] at h1
  · by_cases he : s(x, y) = s(u, φ u)
    · rcases Sym2.eq_iff.mp he with ⟨hx1, hy1⟩ | ⟨hx1, _⟩
      · exact ⟨hx1, hy1⟩
      · rw [hx1] at hx
        exact absurd hx hbr
    · refine absurd (hx.trans (Adj.reachable ?_)) hy
      rw [deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy, he⟩

/-- **Walks into an induced graph.** If `g : G' →g H`, the property `S` is kept by every step of `G'`, and `g`
maps every vertex with `S` into `t`, then a `G'`-walk from a vertex with `S` gives reachability in `H.induce t`
between the images of its ends. -/
theorem reachable_induce_of_walk {V' W : Type*} {G' : SimpleGraph V'} {H : SimpleGraph W}
    (g : G' →g H) (S : V' → Prop) (t : Set W) (hSt : ∀ v, S v → g v ∈ t)
    (hS : ∀ a b, G'.Adj a b → S a → S b) :
    ∀ {a b : V'} (_ : G'.Walk a b), S a → ∀ (ha : g a ∈ t) (hb : g b ∈ t),
      (H.induce t).Reachable ⟨g a, ha⟩ ⟨g b, hb⟩ := by
  intro a b p
  induction p with
  | nil => exact fun _ _ _ => Reachable.refl _
  | @cons a c b hac p ih =>
    intro hSa ha hb
    have hSc : S c := hS a c hac hSa
    have hc : g c ∈ t := hSt c hSc
    have hadj : (H.induce t).Adj ⟨g a, ha⟩ ⟨g c, hc⟩ := g.map_adj hac
    exact Reachable.trans hadj.reachable (ih hSc hc hb)

end F13.CentreAuxTree
