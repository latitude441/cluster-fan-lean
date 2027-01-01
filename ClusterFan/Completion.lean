/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.CentralCharge
public import Library.Stab.Complete
public import Library.Stab.Restrict
public import Library.Stab.Transport

@[expose] public section

/-!
# Corollary 8.8 of the geometry paper, for each completion of the Ginzburg algebra

The geometry paper is *Convex polytopes and cluster stability spaces from doubled cluster fans*. `stab_quotient_completion` is its Corollary 8.8 with the complete Ginzburg
algebra, as printed; `cluster_comparison_completion` is the comparison with the cluster stability space for the same algebra, for every choice of the data; `comparison_exists` says also that the data exist.
No published theorem is a hypothesis.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Manifold ContDiff CategoryTheory
open TauCeti TauCeti.PathAlgebra SIMPLES

namespace GINZHAT

section Quiver
variable {Q : Type} [Quiver.{0} Q] [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
variable {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A}

/-- `S` is the simple object at the node `i`, for the derived category of an algebra `A` with a map `ι` from the Ginzburg algebra: the text of `VIII10C.DG.IsSimpleAt`, with
the idempotent `ι(e_i)`: its cohomology is one-dimensional, it lies in degree 0, and the idempotent of the node `i` acts on it as the identity. -/
def IsSimpleOver {h : IsDGAlgebra 𝒜 d} (ι : Gm Q →ₐ[ℂ] A) (i : Q) (S : VIII10C.DG.D h) : Prop :=
  ∃ x ∈ S.obj.obj.grading 0, S.obj.obj.differential x = 0 ∧ (∀ y, S.obj.obj.differential y ≠ x) ∧ (∀ z, S.obj.obj.differential z = 0 → ∃ (c : ℂ) (y : S.obj.obj), z = c • x + S.obj.obj.differential y) ∧
    ∃ y, MulOpposite.op (ι (vertexIdempotent ℂ (show GinzburgQuiver Q from i))) • x = x + S.obj.obj.differential y

/-- the space `Stab(D)/Br(D)` for the algebra `A` -/
abbrev StabBrOver (h : IsDGAlgebra 𝒜 d) (ι : Gm Q →ₐ[ℂ] A) : Type 1 := VIII10C.CatStab.Quo (C := VIII10C.DG.D h) fun S => ∃ i : Q, IsSimpleOver ι i S

/-- the isomorphism of dg algebras from the Ginzburg algebra to its completion -/
noncomputable def toIso (hQ : TWGEN.NOC Q) {ι : Gm Q →ₐ[ℂ] A} {F : ℕ → Submodule ℂ A} (h : IsCompletion 𝒜 d ι F) : RESTR.DGE (Gr Q) 𝒜 (dG Q) d where
  e := AlgEquiv.ofBijective ι (completion_bij hQ h).1
  deg p a := ⟨h.map_deg p a, fun ha => by
    obtain ⟨x, hx, h1⟩ := ((completion_bij hQ h).2 p _).1 ha
    rwa [← (completion_bij hQ h).1.1 h1]⟩
  dm := h.map_d

end Quiver

/-- **The comparison of the two spaces.** For a quiver without oriented circles and a completion `A` of its Ginzburg algebra: there are simple objects over `A`, and for
each family `S` of them there are a family `S'` of simple objects over the Ginzburg algebra, a homeomorphism `Θ` of the spaces of the stability conditions with
`Z_Θ(σ)(S'_i) = Z_σ(S_i)`, and a homeomorphism `Ξ` of the quotients by the twist groups with `Ξ[σ] = [Θ(σ)]`.

Hand proof. The map `ι` of the completion is an isomorphism of dg algebras (`completion_bij`). So the restriction of the modules along `ι` and along its inverse are two
`ℂ`-linear triangulated functors between the derived categories that are inverse to each other (`RESTR.RD`, `RESTR.RDnat`). They keep the underlying complexes, and `ι(e_i)` acts
as `e_i`; so they keep the simple objects. A triangulated equivalence `Φ` with the inverse `Ψ` maps `(Z, P)` to `(Z ∘ Ψ, Ψ⁻¹P)`, and this is an isometry for the metric of
Bridgeland, because a filtration of an object goes to a filtration of its image (`TRANSP.homeo`). If `T` is the twist in `S`, then `Φ T Ψ` is the twist in `ΦS`
(`TRANSP.conj_twist`): apply `Φ` to the triangle of `T` at `ΨE`. So the homeomorphism carries the twist group onto the twist group (`TRANSP.conj_br`), and the quotients are
homeomorphic. -/
theorem setup {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : TWGEN.NOC B)
    {A : Type} [Ring A] [Algebra ℂ A] {𝒜 : ℤ → Submodule ℂ A} [GradedAlgebra 𝒜] {d : A →ₗ[ℂ] A} (hA : IsDGAlgebra 𝒜 d) {ι : Gm B →ₐ[ℂ] A} {F : ℕ → Submodule ℂ A} (h : IsCompletion 𝒜 d ι F) :
    (∃ S : B → VIII10C.DG.D hA, ∀ i, IsSimpleOver ι i (S i)) ∧
    ∀ S : B → VIII10C.DG.D hA, (∀ i, IsSimpleOver ι i (S i)) → ∃ S' : B → VIII10C.DG.DQ B, STABZ.IsSimples S' ∧
      ∃ (Θ : VIII10C.CatStab.Cond (VIII10C.DG.D hA) ≃ₜ VIII10C.DG.Stab B) (Ξ : StabBrOver hA ι ≃ₜ VIII10C.DG.StabBr B),
        (∀ σ, Ξ (Quotient.mk'' σ) = Quotient.mk'' (Θ σ)) ∧ ∀ σ i, (Θ σ).Z (S' i) = σ.Z (S i) := by
  let I := toIso hQ h
  let Φ : VIII10C.DG.D hA ⥤ VIII10C.DG.DQ B := RESTR.RD (VIII10C.DG.gam B) hA I
  let Ψ : VIII10C.DG.DQ B ⥤ VIII10C.DG.D hA := RESTR.RD hA (VIII10C.DG.gam B) I.symm
  let e : Ψ ⋙ Φ ≅ CategoryTheory.Functor.id _ := RESTR.RDnat I
  let e' : Φ ⋙ Ψ ≅ CategoryTheory.Functor.id _ := RESTR.RDnat' I
  have a1 : ∀ i (S : VIII10C.DG.D hA), IsSimpleOver ι i S → VIII10C.DG.IsSimpleAt i (Φ.obj S) := fun i S hS => hS
  have a2 : ∀ i (S : VIII10C.DG.DQ B), VIII10C.DG.IsSimpleAt i S → IsSimpleOver ι i (Ψ.obj S) := by
    rintro i S ⟨x, hx, b1, b2, b3, y, hy⟩
    refine ⟨x, hx, b1, b2, b3, y, ?_⟩
    have b4 : I.e.symm (ι (vertexIdempotent ℂ (show GinzburgQuiver B from i))) = vertexIdempotent ℂ (show GinzburgQuiver B from i) := I.e.symm_apply_apply _
    have b5 : MulOpposite.op (I.e.symm (ι (vertexIdempotent ℂ (show GinzburgQuiver B from i)))) • x = x + S.obj.obj.differential y := by rw [b4]; exact hy
    exact b5
  refine ⟨⟨fun i => Ψ.obj (So B i), fun i => a2 i _ (isSimpleAt_So i)⟩, fun S hS => ⟨fun i => Φ.obj (S i), fun i => a1 i _ (hS i), TRANSP.homeo e e', ?_⟩⟩
  exact ⟨TRANSP.quoHomeo (TRANSP.homeo e e') (fun π hπ => TRANSP.conj_br e e' (fun S ⟨i, hS⟩ => ⟨i, a1 i S hS⟩) hπ) (fun π hπ => TRANSP.conj_br e' e (fun S ⟨i, hS⟩ => ⟨i, a2 i S hS⟩) hπ),
    fun _ => rfl, fun σ i => (TRANSP.car_push e e' σ).1 (S i)⟩

/-- **Corollary 8.8 with the complete Ginzburg algebra.** For each orientation of a connected simply laced Dynkin diagram and each completion `A` of its Ginzburg algebra:
`Stab(D)/Br(D)` and `V_ℂ^reg / W` are isomorphic complex manifolds, for the derived category `D` of the dg modules over `A` with finite-dimensional cohomology.

SOURCE. The geometry paper, Corollary 8.8: "For every quiver Q whose underlying graph is a connected simply laced Dynkin diagram, the complex manifolds Stab(D)/Br(D) and
V_C^reg/W are isomorphic." Section 8: "Let D be the category of [BR, Sections 1.2 and 9.1] for Q. It is the C-linear derived category of the differential graded modules over
the complete CY3 Ginzburg algebra of Q over C, with the potential 0, whose total cohomology has finite dimension."

HAND PROOF. (1) A Dynkin diagram is a tree, so `Q` has `n` nodes and no oriented circle (`TWGEN.noc_orient`). Let `r(v)` be the largest length of a path of `Q` that ends at `v`; then
`0 ≤ r(v) ≤ n - 1`, and `r(w) ≥ r(v) + 1` for an arrow `v → w`. In the Ginzburg quiver an arrow `a` of `Q` has degree 0 and raises `r` by at least 1; the opposite arrow `a*` has
degree -1 and lowers `r` by at most `n - 1`; the loop has degree -2 and keeps `r`. So by induction a path `γ` from `u` to `v` has
`length(γ) ≤ r(v) - r(u) - n deg(γ) ≤ n (1 - deg γ)` (`length_le`).
(2) So an element of degree `p` in the `N`-th power of the arrow ideal is 0 for `N > n (1 - p)` (`pow_zero`). Let `A` be a completion and `a ∈ A^p ∩ F_N` with such an `N`. For each `k ≥ N`
there is `x ∈ G^p` with `a - ι(x) ∈ F_k`; then `ι(x) ∈ F_N`, so `x ∈ m^N`, so `x = 0` and `a ∈ F_k`. So `a = 0`, because `A^p` is separated. Hence `ι : G^p → A^p` is onto and one-to-one for
each `p`: the Ginzburg algebra and its completion are the same dg algebra (`completion_bij`), and the Ginzburg algebra with the identity map is a completion (`self_completion`).
(3) An isomorphism of dg algebras carries the derived category, the stability conditions, the twist group, the quotient and the charts to those of the other algebra (`setup`,
`TRANSP.transport`). So the statement for the Ginzburg algebra, `ClusterFan.Stab_quotient`, gives the statement for `A`.

FIDELITY. `IsCompletion 𝒜 d ι F` is the definition of the complete Ginzburg algebra by its property: `A` is complete in each degree for the filtration `F`, and `ι` induces isomorphisms
`G^p/(G^p ∩ m^n) ≅ A^p/(A^p ∩ F_n)`. So `A^p` is the limit of `G^p/(G^p ∩ m^n)`: the elements of `A^p` are the infinite sums of paths of degree `p`, as in Keller and Yang, Derived equivalences from
mutations of quivers with potential, Section 2.6. A completion exists (`self_completion`), and the theorem is for each one. The other words are those of `ClusterFan.Stab_quotient`: `IsOrient M`, with `M` irreducible
and `m_ij ∈ {2, 3}`, gives the quivers of the print; `D hA` is the homotopy category of the K-projective right dg modules over `A` with finite-dimensional total cohomology;
`IsSimpleOver ι i` is the simple object at the node `i`, with the idempotent `ι(e_i)`; `StabBrOver` is the quotient of the space of the stability conditions with the support property by the
group of the spherical twists in these simple objects; `TRANSP.ZAtlas` says that the charts are `[σ] ↦ (Z_σ(S_i))_i` on local lifts. That the quotient is a complex manifold is part
of the conclusion. The print has left modules; the statement is for all orientations, so a reversal of the arrows changes nothing.
One difference in words stays: the source of the category has "locally finite" stability conditions, and Lean has the support property, for each additive real function. On this category the two
agree by Section 9.3 of Bridgeland and Ruddat (each heart has finite length and `n` simple objects); this agreement is not stated in Lean. -/
theorem stab_quotient_completion :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
      F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
      ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
        ∀ (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A) [GradedAlgebra 𝒜] (d : A →ₗ[ℂ] A) (hA : IsDGAlgebra 𝒜 d) (ι : Gm B →ₐ[ℂ] A) (F : ℕ → Submodule ℂ A), IsCompletion 𝒜 d ι F →
          (∃ S : B → VIII10C.DG.D hA, ∀ i, IsSimpleOver ι i (S i)) ∧
          ∀ S : B → VIII10C.DG.D hA, (∀ i, IsSimpleOver ι i (S i)) →
            (∃ c : ChartedSpace (B → ℂ) (StabBrOver hA ι), TRANSP.ZAtlas _ S c) ∧
            ∀ c : ChartedSpace (B → ℂ) (StabBrOver hA ι), TRANSP.ZAtlas _ S c →
              letI := c
              IsManifold 𝓘(ℂ, B → ℂ) ω (StabBrOver hA ι) ∧
              Nonempty (StabBrOver hA ι ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ CLFOLDOPP.Orb cs) := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ A _ _ 𝒜 _ d hA ι F h
  obtain ⟨h1, h2⟩ := setup (TWGEN.noc_orient cs hQ) hA h
  refine ⟨h1, fun S hS => ?_⟩
  obtain ⟨S', hS', Θ, Ξ, hΞ, hZ⟩ := h2 S hS
  obtain ⟨⟨c', hc'⟩, h3⟩ := (ClusterFan.Stab_quotient B W M cs hM hs hQ).2 S' hS'
  exact TRANSP.transport Θ Ξ hΞ hZ c' hc' (h3 c' hc')

/-- **The comparison of Bridgeland and Ruddat (Theorem 9.4) with the complete Ginzburg algebra**, for an orientation of a connected simply laced Dynkin diagram: with the
structure of the central charge, `Stab(D)/Br(D)` and the cluster stability space are isomorphic complex manifolds. This is `ClusterFan.Cluster_comparison` for each completion.

Hand proof. As for `stab_quotient_completion`, from `ClusterFan.Cluster_comparison`.

Fidelity. As there. The theorem of Bridgeland and Ruddat is for more quivers; here the quiver at one vertex of the exchange graph is an orientation of the diagram. -/
theorem cluster_comparison_completion :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W),
      F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
      ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
        ∀ (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A) [GradedAlgebra 𝒜] (d : A →ₗ[ℂ] A) (hA : IsDGAlgebra 𝒜 d) (ι : Gm B →ₐ[ℂ] A) (F : ℕ → Submodule ℂ A), IsCompletion 𝒜 d ι F →
          ∀ S : B → VIII10C.DG.D hA, (∀ i, IsSimpleOver ι i (S i)) →
            ∀ c : ChartedSpace (B → ℂ) (StabBrOver hA ι), TRANSP.ZAtlas _ S c →
              ∀ (X : CLCHART.TropAtlas) (s₀ : X.V) (e₀ : B ≃ X.I s₀), (∀ i j, X.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
                ∀ cX : ChartedSpace (B → ℂ) X.S, BRCHART.IsAtlas X cX →
                  letI := c
                  BRCHART.BridgelandRuddat94For X cX 𝓘(ℂ, B → ℂ) (StabBrOver hA ι) := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ A _ _ 𝒜 _ d hA ι F h S hS c hc X s₀ e₀ hX cX hcX
  obtain ⟨S', hS', Θ, Ξ, hΞ, hZ⟩ := (setup (TWGEN.noc_orient cs hQ) hA h).2 S hS
  obtain ⟨⟨c', hc'⟩, h3⟩ := (ClusterFan.Stab_quotient B W M cs hM hs hQ).2 S' hS'
  let _ := cX
  exact ((TRANSP.transport Θ Ξ hΞ hZ c' hc' ⟨(h3 c' hc').1, ClusterFan.Cluster_comparison B W M cs hM hs hQ S' hS' c' hc' X s₀ e₀ hX cX hcX⟩).2 c hc).2

/-- **The data exist, and the two spaces are isomorphic.** For each orientation of a connected simply laced Dynkin diagram the Ginzburg algebra has a completion. For each completion `A` there
are simple objects `S_i`, the structure `c` of the central charge on `Stab(D)/Br(D)`, an exchange graph `X` with the matrix of the quiver at a vertex, and the structure `cX` of the source on its
cluster stability space, such that both spaces are complex manifolds and are isomorphic.

Hand proof. The Ginzburg algebra is its own completion, because the quiver has no oriented circle (`self_completion`, `TWGEN.noc_orient`). For a completion `A`, `stab_quotient_completion` gives the
simple objects, the structure `c` and the manifold `Stab(D)/Br(D)`. Each square real matrix is the matrix of a vertex of an exchange graph (`CLCHART.unitProof_CLSPACE`); take the matrix of the quiver.
For this graph `BRCHART.unitProof_ADE` gives the structure `cX` and the manifold. `cluster_comparison_completion` gives the isomorphism.

Fidelity. This theorem puts the existence of the data and the conclusion of `cluster_comparison_completion` in one statement; that theorem has the isomorphism for every choice of the data. The theorem
of Bridgeland and Ruddat (arXiv:2505.03433, Theorem 9.4) is for more quivers, and the credit for it stays with them. The exchange graph is one in the sense of `CLCHART.TropAtlas`, which does not
ask that it is minimal. That a diagram has an orientation is `ClusterFan.Hypotheses.orientation`. -/
theorem comparison_exists :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W),
      F16.IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
      ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
        (∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (𝒜 : ℤ → Submodule ℂ A) (_ : GradedAlgebra 𝒜) (d : A →ₗ[ℂ] A) (ι : Gm B →ₐ[ℂ] A) (F : ℕ → Submodule ℂ A),
          IsDGAlgebra 𝒜 d ∧ IsCompletion 𝒜 d ι F) ∧
        ∀ (A : Type) [Ring A] [Algebra ℂ A] (𝒜 : ℤ → Submodule ℂ A) [GradedAlgebra 𝒜] (d : A →ₗ[ℂ] A) (hA : IsDGAlgebra 𝒜 d) (ι : Gm B →ₐ[ℂ] A) (F : ℕ → Submodule ℂ A), IsCompletion 𝒜 d ι F →
          ∃ (S : B → VIII10C.DG.D hA) (c : ChartedSpace (B → ℂ) (StabBrOver hA ι)) (X : CLCHART.TropAtlas) (s₀ : X.V) (e₀ : B ≃ X.I s₀) (cX : ChartedSpace (B → ℂ) X.S),
            (∀ i, IsSimpleOver ι i (S i)) ∧ TRANSP.ZAtlas _ S c ∧ (∀ i j, X.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) ∧ BRCHART.IsAtlas X cX ∧
            (letI := c; IsManifold 𝓘(ℂ, B → ℂ) ω (StabBrOver hA ι)) ∧
            (letI := cX; IsManifold 𝓘(ℂ, B → ℂ) ω X.S) ∧
            (letI := c; BRCHART.BridgelandRuddat94For X cX 𝓘(ℂ, B → ℂ) (StabBrOver hA ι)) := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ
  refine ⟨⟨Gm B, inferInstance, inferInstance, Gr B, inferInstance, dG B, AlgHom.id ℂ (Gm B), fun n => pathSpan ℂ (GinzburgQuiver B) n,
    VIII10C.DG.gam B, self_completion (TWGEN.noc_orient cs hQ)⟩, ?_⟩
  intro A _ _ 𝒜 _ d hA ι F h
  obtain ⟨⟨S, hS⟩, h1⟩ := stab_quotient_completion B W M cs hM hs hQ A 𝒜 d hA ι F h
  obtain ⟨⟨c, hc⟩, h2⟩ := h1 S hS
  obtain ⟨X, s₀, e₀, hX⟩ := CLCHART.unitProof_CLSPACE.1 B fun i j => (VIII10C.quivM B i j : ℝ)
  obtain ⟨⟨cX, hcX⟩, h3⟩ := BRCHART.unitProof_ADE B W M cs hM hs hQ X s₀ e₀ hX
  exact ⟨S, c, X, s₀, e₀, cX, hS, hc, hX, hcX, (h2 c hc).1, (h3 cX hcX).1,
    cluster_comparison_completion B W M cs hM hs hQ A 𝒜 d hA ι F h S hS c hc X s₀ e₀ hX cX hcX⟩

end GINZHAT
