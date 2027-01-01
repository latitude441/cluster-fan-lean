/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base036.Defs
public import Library.Base027.Main
public import Library.Base013.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace BallGF

section WalkDist

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A node `y` on a walk `p` from `u` to `v` satisfies `d(u, y) + d(y, v) ≤ |p|` (split `p` at `y`). -/
theorem dist_add_dist_le_length {u v y : V} (p : G.Walk u v) (hy : y ∈ p.support) :
    G.dist u y + G.dist y v ≤ p.length := by
  have h := congrArg SimpleGraph.Walk.length (p.take_spec hy)
  rw [SimpleGraph.Walk.length_append] at h
  have h1 := SimpleGraph.dist_le (p.takeUntil y hy)
  have h2 := SimpleGraph.dist_le (p.dropUntil y hy)
  omega

end WalkDist

section Ball

variable {B : Type*}

/-- The ball `ballSet M s t l` of a connected Coxeter graph induces a connected subgraph: every ball node `x` is
joined to `s` by a geodesic `s → p` (`p ∈ [s, t]` with `d(p, x) ≤ l`), whose nodes lie on `[s, t]`, followed by
a geodesic `p → x`, whose nodes are within `l` of `p`. -/
theorem induce_ballSet_connected [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)
    (hc : (coxeterGraph M).Connected) (s t : B) (l : ℕ) :
    ((coxeterGraph M).induce (ballSet M s t l : Set B)).Connected := by
  apply SimpleGraph.induce_connected_of_patches s (Finset.mem_coe.mpr (Glue.left_mem_ballSet M s t l))
  intro x hx
  obtain ⟨p, hp, hpx⟩ := (Glue.mem_ballSet_iff M s t l x).mp (Finset.mem_coe.mp hx)
  obtain ⟨w1, hw1⟩ := hc.exists_walk_length_eq_dist s p
  obtain ⟨w2, hw2⟩ := hc.exists_walk_length_eq_dist p x
  refine ⟨{v | v ∈ (w1.append w2).support}, ?_, (w1.append w2).start_mem_support,
    (w1.append w2).end_mem_support, (w1.append w2).connected_induce_support _ _⟩
  intro y hy
  have hy' : y ∈ w1.support ∨ y ∈ w2.support :=
    (SimpleGraph.Walk.mem_support_append_iff w1 w2).mp hy
  rw [Finset.mem_coe, Glue.mem_ballSet_iff]
  rcases hy' with hy1 | hy2
  · -- `y` on the geodesic `s → p`: `y ∈ [s, t]`
    refine ⟨y, ?_, by simp⟩
    have h1 := dist_add_dist_le_length w1 hy1
    have hpt : (coxeterGraph M).dist s p + (coxeterGraph M).dist p t = (coxeterGraph M).dist s t :=
      (Finset.mem_filter.mp hp).2
    have htri1 := hc.dist_triangle (u := y) (v := p) (w := t)
    have htri2 := hc.dist_triangle (u := s) (v := y) (w := t)
    simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · -- `y` on the geodesic `p → x`: `d(p, y) ≤ d(p, x) ≤ l`
    refine ⟨p, hp, ?_⟩
    have h2 := dist_add_dist_le_length w2 hy2
    omega

end Ball

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem ballGF [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    Defs.BallGFFacts M := by
  intro s t l
  -- (i), (ii) the ball induces a connected subgraph, the Coxeter graph of `M|_ball`: `M|_ball` is irreducible.
  have hirr' : IsIrreducible (restrictMatrix M (ballSet M s t l : Set B)) := by
    refine ⟨⟨⟨s, Finset.mem_coe.mpr (Glue.left_mem_ballSet M s t l)⟩⟩, ?_⟩
    rw [Glue.coxeterGraph_restrictMatrix]
    exact induce_ballSet_connected M hirr.2 s t l

  obtain ⟨cs', -, -⟩ := F13.parabolicCoxeter_fact cs (ballSet M s t l : Set B)

  exact fun s' t' => F27.pathGF cs' hirr' s' t'

end Exports

end BallGF

end F36
