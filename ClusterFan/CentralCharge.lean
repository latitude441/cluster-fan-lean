/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabend

@[expose] public section

/-!
# The quotient `Stab(D)/Br(D)` and the regular orbit space

`Q` is a quiver on the finite set `B` of nodes whose underlying graph is a connected simply laced Dynkin diagram; `M` is the Coxeter
matrix of this diagram and `W`, with the Coxeter system `cs`, its finite Coxeter group. `D = VIII10C.DG.DQ B` is the derived category of the
dg modules with finite-dimensional cohomology over the CY3 Ginzburg algebra of `Q`; `Stab(D) = VIII10C.DG.Stab B` is its space of
stability conditions; `Stab(D)/Br(D) = VIII10C.DG.StabBr B` is the quotient by the group that the spherical twists in the simple objects
of the standard heart generate; `V_ℂ^reg / W = CLFOLDOPP.Orb cs` has the complex structure for which the quotient map of the free action
of `W` on `V_ℂ^reg` is locally biholomorphic.

The complex structure of `Stab(D)/Br(D)` is that of Bridgeland: `STABZ.IsZAtlas S c` says that the charts of the structure `c` are the
maps `[σ] ↦ (Z_σ(S_i))_i`, on local lifts, for the simple objects `S_i` of the standard heart.

* `Stab_quotient`: `Stab(D)/Br(D)` and `V_ℂ^reg / W` are isomorphic complex manifolds. No cited theorem is a hypothesis.
  Here the Ginzburg algebra is the path algebra with its differential, not completed; the printed paper has the complete Ginzburg algebra.
  `GINZHAT.stab_quotient_completion`, in `ClusterFan/Completion.lean`, has the same conclusion for each completion of this algebra.
* `Cluster_comparison`: with the same structure, `Stab(D)/Br(D)` and the cluster stability space are isomorphic complex manifolds. This is
  the statement of Theorem 9.4 of Bridgeland and Ruddat for this category, which `Corollary_10_11_a` has as a hypothesis.
-/

open scoped Manifold ContDiff

namespace ClusterFan

/-- `Stab(D)/Br(D)` and `V_ℂ^reg / W` are isomorphic complex manifolds, for each orientation of each connected simply laced Dynkin diagram.

Source. Corollary 8.8 of the geometry paper (*Convex polytopes and cluster stability spaces from doubled cluster fans*): "For every quiver Q whose underlying graph is a connected simply laced Dynkin diagram, the
complex manifolds Stab(D)/Br(D) and V_C^reg/W are isomorphic."

Hand proof. Notation: `S_i` are the simple objects of the standard heart, `H` is the set of the numbers `r exp(πit)` with `r > 0` and
`0 ≤ t < 1`, a collection is a simple-minded collection of `D`, and `𝒮` is the cluster stability space of an exchange graph that has the
matrix of `Q` at a vertex.
(1) For each node `i` let `J` be the kernel of the coefficient of `e_i` in the Ginzburg algebra. The functor `E ↦ EJ` is an equivalence of
`D`, and its inverse is a spherical twist in `S_i`. So the twists exist. Up to isomorphism a twist changes the forward tilt of a collection
at one member into the backward tilt.
(2) The Euler form of the diagram is positive definite, so there is at most one extension, in one direction, between two members of a
collection in the interval of `S`. Hence the matrix of the Euler form changes by mutation at each tilt, and the classes of the members
change by the rule of the tropical coordinates. The exchange graph has finite type, so there are finitely many collections in each
interval, each heart of `D` is the heart of a collection that is reached from `S` by tilts, and by confluence the vertex of the exchange
graph that belongs to a collection does not depend on the chain of tilts.
(3) Let `σ` be a stability condition and `Y` a collection whose heart is the heart of `σ`. Let `Ω(σ)` be the point of `𝒮` with the
coordinates `(Z_σ(Y_i))_i`, which are in `H`, at the vertex of `Y`. Two collections have one vertex exactly if a product of twists carries
one to the other; so `Ω` is a bijection from `Stab(D)/Br(D)` to `𝒮`. For `σ'` near `σ` the charges `Z_σ'(Y_i)` are the coordinates of
`Ω(σ')` in the chart of `𝒮` at the cell of `Ω(σ)`. So `Ω` is a homeomorphism.
(4) The classes of the `Y_i` are a basis of the Grothendieck group, so `(Z(Y_i))_i` is an invertible integral matrix times `(Z(S_i))_i`.
Therefore the charges `(Z(S_i))_i` on local lifts are the charts of a complex structure on `Stab(D)/Br(D)`, and `Ω` is biholomorphic.
(5) The diagram is a tree, and mutations at sinks and sources join its orientations. So the exchange graph also has a vertex with the
matrix of the two-coloured orientation, and the theorem on the cluster stability space (`BRCHART.UNIT_ADE`) gives a biholomorphic map from
`V_ℂ^reg / W` to `𝒮`. Compose `Ω` with its inverse.
In Lean the steps (1) to (3) are `K8A.k8a` and `SKEL.br94q_of_twists`, and all five are put together in `STABEND.unitProof_END`. The
colouring `χ` that this theorem asks for exists, because the diagram is a tree (`VIII10C.colouring`).

Fidelity. `IsOrient M` says that `Q` has one arrow, in one of the two directions, between `i` and `j` if `m_ij = 3`, and no arrow between
them in all other cases; with `IsIrreducible M`, `m_ij ∈ {2, 3}` for `i ≠ j` and `W` finite, `Q` runs over the quivers of the printed
statement, and `cs` over all realizations of the group of the diagram. The printed corollary has the structure of Theorem 9.4 of Bridgeland
and Ruddat, which is the structure of the central charge. Here its charts are written out with the simple objects; such a family `S` exists,
the structure exists for each `S`, and the isomorphism is for each such `S` and each structure with these charts. That `Stab(D)/Br(D)` is a
complex manifold with this structure is a part of the conclusion. The category `D` is formed with right modules, over the algebra that is
not completed, with the potential 0 (a tree has no cycle); a reversal of all arrows changes right modules to left modules, and the
statement is for all orientations. `Br(D)` is the group of the permutations of `Stab(D)` that the twists generate, which has the same
quotient. The printed proof cites the theorem of Bridgeland and Ruddat; here it is proved for this category, by the steps (1) to (4), and
the credit for it stays with them. -/
theorem Stab_quotient :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
      F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
      ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
        (∃ S : B → VIII10C.DG.DQ B, STABZ.IsSimples S) ∧
        ∀ S : B → VIII10C.DG.DQ B, STABZ.IsSimples S →
          (∃ c : ChartedSpace (B → ℂ) (VIII10C.DG.StabBr B), STABZ.IsZAtlas S c) ∧
          ∀ c : ChartedSpace (B → ℂ) (VIII10C.DG.StabBr B), STABZ.IsZAtlas S c →
            letI := c
            IsManifold 𝓘(ℂ, B → ℂ) ω (VIII10C.DG.StabBr B) ∧
            Nonempty (VIII10C.DG.StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CLFOLDOPP.Orb cs) := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ
  obtain ⟨χ⟩ := VIII10C.colouring cs
  obtain ⟨h1, h2⟩ := STABEND.unitProof_END.{0}.2.1 B W M cs hM hs χ hQ
  refine ⟨h1, fun S hS => ⟨(h2 S hS).1, fun c hc => ?_⟩⟩
  obtain ⟨h3, -, Ξ, -⟩ := (h2 S hS).2 c hc
  exact ⟨h3, ⟨Ξ⟩⟩

/-- `Stab(D)/Br(D)` with the structure of the central charge, and the cluster stability space `𝒮` of each exchange graph that has the matrix
of `Q` at some vertex, are isomorphic complex manifolds.

Source. T. Bridgeland and H. Ruddat, arXiv:2505.03433, Theorem 9.4, for an orientation of a connected simply laced Dynkin diagram; cited in
the proof of Corollary 8.8 of the geometry paper.

Hand proof. Steps (1) to (4) of the proof of `Stab_quotient`: the map `Ω` is a bijection onto `𝒮`, and near each point it is a chart of the
central charge followed by an invertible matrix and the inverse of a chart of `𝒮`.

Fidelity. `BRCHART.BridgelandRuddat94For A cA J X` is the sentence "`X` and `𝒮` are isomorphic complex manifolds", for the exchange graph
`A` and the charts `cA` of the source. It was the hypothesis of `BRCHART.UNIT_STAB`; here it is the conclusion. The source has any vertex of
an exchange graph of finite type; here the quiver at one vertex is an orientation of the diagram. -/
theorem Cluster_comparison :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W),
      F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
      ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
        ∀ S : B → VIII10C.DG.DQ B, STABZ.IsSimples S →
          ∀ c : ChartedSpace (B → ℂ) (VIII10C.DG.StabBr B), STABZ.IsZAtlas S c →
            ∀ (A : CLCHART.TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
              ∀ cA : ChartedSpace (B → ℂ) A.S, BRCHART.IsAtlas A cA →
                letI := c
                BRCHART.BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (VIII10C.DG.StabBr B) := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ S hS c hc
  obtain ⟨χ⟩ := VIII10C.colouring cs
  exact (((STABEND.unitProof_END.{0}.2.1 B W M cs hM hs χ hQ).2 S hS).2 c hc).2.1

end ClusterFan
