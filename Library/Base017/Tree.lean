/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Form

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17.Tree

open Real

variable {B : Type*} {M : CoxeterMatrix B}

/-- consecutive nodes of a simple-bond path are adjacent in the Coxeter graph (label `3 ≠ 2`; distinct
because the path is injective). -/
theorem adj_succ {n : ℕ} {p : Fin n → B} (hp : IsLabel3Path M p) (i : ℕ) (hi : i + 1 < n) :
    (coxeterGraph M).Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
  rw [Glue.coxeterGraph_adj_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have h' : i = i + 1 := congrArg Fin.val (hp.1 h)
    omega
  · rw [hp.2.1 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl]
    omega

/-- in the subgraph induced on any node set `s` containing a simple-bond path `p`, every node `p t` of the
path is reachable from `p 0` (induction on the position `t`, one edge `adj_succ` per step). -/
theorem reachable_path {n : ℕ} (hn : 0 < n) {p : Fin n → B} (hp : IsLabel3Path M p) {s : Set B}
    (hs : Set.range p ⊆ s) (t : Fin n) :
    ((coxeterGraph M).induce s).Reachable ⟨p ⟨0, hn⟩, hs (Set.mem_range_self _)⟩
      ⟨p t, hs (Set.mem_range_self t)⟩ := by
  obtain ⟨i, hi⟩ := t
  revert hi
  induction i with
  | zero => intro hi; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (adj_succ hp i hi))

theorem ncl_tree (hacyc : (coxeterGraph M).IsAcyclic) {n : ℕ} (hn : 0 < n) (p : Fin n → B)
    (hp : IsLabel3Path M p) : ((coxeterGraph M).induce (Set.range p ∪ ncN M p)).IsTree := by
  have hsub : Set.range p ⊆ Set.range p ∪ ncN M p := Set.subset_union_left
  refine ⟨?_, hacyc.induce _⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨p ⟨0, hn⟩, hsub (Set.mem_range_self _)⟩, ?_⟩
  rintro ⟨v, ⟨t, rfl⟩ | ⟨-, i, ⟨s, -, rfl⟩, hsv⟩⟩
  · exact reachable_path hn hp hsub t
  · exact (reachable_path hn hp hsub s).trans (SimpleGraph.Adj.reachable hsv)

end F17.Tree
