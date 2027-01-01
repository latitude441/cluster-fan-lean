/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base025.Main
public import Library.Base025.TVGraph
public import Library.Base025.RankOdd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F25

section OPT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, a
finite set `K` of nodes (connected or not: the proof does not use connectedness) and `g ∈ W_K` with no nonzero
fixed vector in `V_K = span {α_k : k ∈ K}` and `dim ker (σ(g) + 1) = 1` on `V`: `|K|` is odd. -/
theorem rankOdd [Finite W] (cs : CoxeterSystem M W) (K : Finset B) {g : W} (hg : g ∈ parabolic cs (K : Set B))
    (hfix : ∀ v ∈ Submodule.span ℝ (simpleRoot '' (K : Set B)),
      CoxeterSystem.geometricRepresentation cs g v = v → v = 0)
    (hneg : Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs g + LinearMap.id)) = 1) :
    Odd K.card := by
  exact F25.RankOdd.rankOdd cs K hg hfix hneg

/-- For finite irreducible `W` whose
off-diagonal entries lie in `{2, 3, 4, 6}` (the crystallographic condition, a hypothesis on `M`): (a) if a node has
3 neighbours, every edge has `M = 3`; (b) at most one edge has `M ≠ 3`; (c) an edge `u - v` with `M u v ≠ 3` and a
further neighbour at `u` and at `v` forces `|B| = 4`; (d) an entry `M u v = 6` (`u ≠ v`) forces `|B| = 2`. -/
theorem tvGraph [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) :
    (∀ (j : B) (N : Finset B), (∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) → N.card = 3 →
        ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) ∧
      (∀ u v u' v', (coxeterGraph M).Adj u v → (coxeterGraph M).Adj u' v' → M u v ≠ 3 → M u' v' ≠ 3 →
        (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧
      (∀ u v x y, (coxeterGraph M).Adj u v → M u v ≠ 3 → (coxeterGraph M).Adj u x → x ≠ v →
        (coxeterGraph M).Adj v y → y ≠ u → Fintype.card B = 4) ∧
      (∀ u v, u ≠ v → M u v = 6 → Fintype.card B = 2) := by
  exact F25.TVGraph.tvGraph cs hirr hcr (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic cs))

end OPT

end F25
