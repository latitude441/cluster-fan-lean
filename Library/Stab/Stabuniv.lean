/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabfin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The space of stability conditions is the universal covering of V^reg/W and its central charge is the period map: headline and all forms of STABZ, STABCOV, STABUC with the simple objects supplied. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Topology Filter
open scoped Manifold ContDiff
namespace FINAL
open CLCHART (TropAtlas)
open BRCHART VIII10C.DG STABZ STABUC
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

/-! ### The end results without a cited hypothesis. All names and conventions are those of the modules STABZ, STABUC and STABFIN. -/

/-- **THE HEADLINE THEOREM, with no cited hypothesis.** Let `W` be a finite irreducible simply laced Coxeter group with Coxeter number `h`, `Q` an orientation of its diagram, `D` the derived category of dg modules with finite-dimensional cohomology over the CY3 Ginzburg algebra of `Q`, and `S_1, ..., S_n` the simple objects of its standard heart.
The maps `[σ] ↦ (Z_σ(S_i))_i`, on local lifts, are the charts of a complex structure on `Stab(D)/Br(D)`, and there is a biholomorphic map `Stab(D)/Br(D) → V_ℂ^reg / W` under which, near each point, the functions `Z(S_1), ..., Z(S_n)` on a local lift are a basis of the solutions of the system
`d_ξ d_η f = ∑_u ((u, ξ)(u, η)/(u, z)) d_u f`, `d_z f = ((h+2)/2) f`, where `u` runs over the positive roots and `(u, u) = 1`.
In Lean: the family `S` exists, and for each such family there are the structure `c` and the map `Ξ`; for `Ξ[σ] = W e` there is a frame `G` of solutions near `e` with `(Z_σ'(S_i))_i = G(e')` for all `σ'` near `σ` and `e'` near `e` with `Ξ[σ'] = W e'`. -/
def HEADLINE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S → ∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c ∧
        letI := c
        IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧ ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
          ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)

/-- **The quotient `Stab(D)/Br(D)`, with no cited hypothesis.** The clauses are those of `STABFIN.UNIT_STABZF`: (1) the charts of the central charge make `Stab(D)/Br(D)` a complex manifold; (2) it is isomorphic to the cluster stability space `𝒮` with the charts of the source, for EVERY exchange graph `A` with the matrix of `Q` at some vertex; (3) a biholomorphic `Ξ` to `V_ℂ^reg / W` for which the central charge is a period map; (4) the same along paths. -/
def UNIT_STABZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        -- (1)
        (∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c) ∧ ∀ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c →
          letI := c
          IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧
          -- (2)
          (∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) → ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (StabBr B)) ∧
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            -- (3)
            (∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧
              ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)) ∧
            -- (4)
            ∀ (σ : C(unitInterval, Stab B)) (e : C(unitInterval, Reg cs)), (∀ t, Ξ (cl (σ t)) = oc cs (e t)) → ∀ t₀, ∃ G, IsFrame cs χ G (vc cs (e t₀).1) ∧ ∀ᶠ t in 𝓝 t₀, Zc S (σ t) = G (vc cs (e t).1)

/-- **The covering, with no cited hypothesis.** The clauses are those of `STABFIN.UNIT_STABCOVF`: `Stab(D) → Stab(D)/Br(D)` is a covering; the central charge is a local homeomorphism on `Stab(D)`; for each homeomorphism `Ξ` of the quotient to `V_ℂ^reg / W`, `Stab(D) → V_ℂ^reg / W` is a covering, and paths in `V_ℂ^reg` lift. -/
def UNIT_STABCOV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        IsCoveringMap (cl : Stab B → StabBr B) ∧ IsLocalHomeomorph (Zc S) ∧
        ∀ Ξ : StabBr B ≃ₜ Orb cs, IsCoveringMap (fun σ : Stab B => Ξ (cl σ)) ∧
          ∀ (e : C(unitInterval, Reg cs)) (σ₀ : Stab B), Ξ (cl σ₀) = oc cs (e 0) → ∃ σ : C(unitInterval, Stab B), σ 0 = σ₀ ∧ ∀ t, Ξ (cl (σ t)) = oc cs (e t)

/-- **The space `Stab(D)`, clauses (A1) to (C2) of `STABFIN.UNIT_STABUCF`, with no cited hypothesis; the clauses (D1) to (D5) are left out.**
(A1) the structure of the central charge on `Stab(D)`; (A2) `Br(D)` acts linearly through the central charge; (A3) `Stab(D)` is a Hausdorff complex manifold, `Br(D)` acts by biholomorphic maps, the class map and the central charge are local biholomorphisms;
(B) `Br(D)` acts freely and `Stab(D) → Stab(D)/Br(D)` is its quotient covering; (C1) the frames; (C2) `Stab(D) → V_ℂ^reg / W` is a surjective covering and a local biholomorphism. -/
def UNIT_STABUC_ABC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        -- (A1)
        (∃ c : ChartedSpace (B → ℂ) (Stab B), IsSAtlas S c) ∧
        -- (A2)
        (∃ ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ)), ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ)) ∧
        -- (B)
        ((∀ (g : Gr B) (σ : Stab B), g • σ = σ → g = 1) ∧ IsQuotientCoveringMap (cl : Stab B → StabBr B) (Gr B)) ∧
        ∀ (c : ChartedSpace (B → ℂ) (Stab B)) (c' : ChartedSpace (B → ℂ) (StabBr B)), IsSAtlas S c → IsZAtlas S c' →
          letI := c
          letI := c'
          -- (A3)
          (T2Space (Stab B) ∧ IsManifold 𝓘(ℂ, B → ℂ) ω (Stab B) ∧ (∀ g : Gr B, ContMDiff 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω fun σ : Stab B => g • σ) ∧
            IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (cl : Stab B → StabBr B) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (Zc S)) ∧
          -- (C)
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            -- (C1)
            (∀ (σ : Stab B) (e : Reg cs), pr Ξ σ = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, pr Ξ p.1 = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)) ∧
            -- (C2)
            (IsCoveringMap (pr Ξ) ∧ Function.Surjective (pr Ξ) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (pr Ξ))

/-- **The full statement on `Stab(D)`, all clauses of `STABFIN.UNIT_STABUCF`, with no cited hypothesis.** (A1) to (C2) as in `UNIT_STABUC_ABC`, and, for the same `Ξ`:
(D1) `Stab(D) → V_ℂ^reg / W` is the universal covering, equivariantly; (D2) `Br(D)` is the fundamental group of `V_ℂ^reg / W`, by the ends of the lifted loops; (D3) `Stab(D)` is the universal covering of `V_ℂ^reg`, and `Br(D) → W`; (D4), (D5) the central charge is a global map on the universal covering, near each point a frame of solutions.
("Universal" is the uniqueness in (D1), (D5) for every simply connected covering. That `Stab(D)` itself is simply connected is the sentence `InStabSC`.) -/
def UNIT_STABUC.{w} : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        -- (A1)
        (∃ c : ChartedSpace (B → ℂ) (Stab B), IsSAtlas S c) ∧
        -- (A2)
        (∃ ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ)), ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ)) ∧
        -- (B)
        ((∀ (g : Gr B) (σ : Stab B), g • σ = σ → g = 1) ∧ IsQuotientCoveringMap (cl : Stab B → StabBr B) (Gr B)) ∧
        ∀ (c : ChartedSpace (B → ℂ) (Stab B)) (c' : ChartedSpace (B → ℂ) (StabBr B)), IsSAtlas S c → IsZAtlas S c' →
          letI := c
          letI := c'
          -- (A3)
          (T2Space (Stab B) ∧ IsManifold 𝓘(ℂ, B → ℂ) ω (Stab B) ∧ (∀ g : Gr B, ContMDiff 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω fun σ : Stab B => g • σ) ∧
            IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (cl : Stab B → StabBr B) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (Zc S)) ∧
          -- (C)
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            -- (C1)
            (∀ (σ : Stab B) (e : Reg cs), pr Ξ σ = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, pr Ξ p.1 = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)) ∧
            -- (C2)
            (IsCoveringMap (pr Ξ) ∧ Function.Surjective (pr Ξ) ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (pr Ξ)) ∧
            (
              -- (D1)
              (∀ (U : Type w) [TopologicalSpace U] (q : U → Orb cs), SimplyConnectedSpace U → IsCoveringMap q → ∀ (u₀ : U) (σ₀ : Stab B), q u₀ = pr Ξ σ₀ →
                ∃ Φ : U ≃ₜ Stab B, Φ u₀ = σ₀ ∧ (∀ x, pr Ξ (Φ x) = q x) ∧ ∃ δ : deck q ≃* Gr B, ∀ (d : deck q) (x : U), Φ (d • x) = δ d • Φ x) ∧
              -- (D2)
              (∀ σ₀ : Stab B, ∃ Θ : FundamentalGroup (Orb cs) (pr Ξ σ₀) ≃* (Gr B)ᵐᵒᵖ, ∀ (γ : Path (pr Ξ σ₀) (pr Ξ σ₀)) (Γ : C(unitInterval, Stab B)), Γ 0 = σ₀ → (∀ t, pr Ξ (Γ t) = γ t) →
                Γ 1 = (Θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).unop • σ₀) ∧
              ∃ (P : Stab B → Reg cs) (κ : Gr B →* W),
                -- (D3)
                (∀ σ, oc cs (P σ) = pr Ξ σ) ∧ (∀ (g : Gr B) σ, P (g • σ) = κ g • P σ) ∧ Function.Surjective κ ∧ IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω P ∧ IsQuotientCoveringMap P κ.ker ∧
                -- (D4)
                (∀ σ, ∃ G, IsFrame cs χ G (vc cs (P σ).1) ∧ ∀ᶠ τ in 𝓝 σ, Zc S τ = G (vc cs (P τ).1)) ∧
                -- (D5)
                ∀ (U : Type w) [TopologicalSpace U] (u : U → Reg cs), SimplyConnectedSpace U → IsCoveringMap u → ∀ (u₀ : U) (σ₀ : Stab B), u u₀ = P σ₀ →
                  ∃ Φ : U ≃ₜ Stab B, Φ u₀ = σ₀ ∧ (∀ x, P (Φ x) = u x) ∧ (∃ δ : deck (fun x => oc cs (u x)) ≃* Gr B, ∀ (d : deck fun x => oc cs (u x)) (x : U), Φ (d • x) = δ d • Φ x) ∧
                    (∀ x, ∃ G, IsFrame cs χ G (vc cs (u x).1) ∧ ∀ᶠ y in 𝓝 x, Zc S (Φ y) = G (vc cs (u y).1)) ∧
                    ∀ cU : ChartedSpace (B → ℂ) U, letI := cU; IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω u → ∃ Φ' : U ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Stab B, ∀ x, Φ' x = Φ x)

/-! ### The three inputs, each as a closed sentence. An input enters the theorems below as a named hypothesis, until its theorem stands. -/

/-- **INPUT 1**: for each finite irreducible simply laced `W` and each orientation of its diagram, `STABFIN.BR94Q B` (Bridgeland and Ruddat, arXiv:2505.03433v1, Theorem 9.4 and its proof). -/
def InBR94Q : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → STABFIN.BR94Q B

/-- **INPUT 2**: for the same `W` and orientations `Stab(D)` is connected (Adachi, Mizuno, Yang, arXiv:1708.08168v3, Theorem 9.1(a) with Corollary 8.6 for `d = 2`). -/
def InStabConn : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → StabConn B

/-- **INPUT 3**: for the same `W` and orientations `Stab(D)` is simply connected (Qiu and Woolf, Geom. Topol. 22 (2018), Corollary 5.1 and Theorem B; Adachi, Mizuno, Yang, Corollary 9.5(a) for `d = 2`). -/
def InStabSC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → StabSC B

end FINAL
end

/-! ## The proofs: each end result from the inputs that it uses, and no other -/
section
namespace FINAL

theorem headline (h₁ : InBR94Q) : HEADLINE :=
  fun B W _ _ M _ _ cs hM hs χ _ _ hQ => STABFIN.headline B W M cs hM hs χ hQ (h₁ B W M cs hM hs hQ)

/-- the statement without the hypothesis gives the relative statement -/
theorem HEADLINE_bridge : FINAL.HEADLINE → STABFIN.HEADLINE :=
  fun h B W _ _ M _ _ cs hM hs χ _ _ hQ _ => h B W M cs hM hs χ hQ

theorem stabz (h₁ : InBR94Q) : UNIT_STABZ :=
  fun B W _ _ M _ _ cs hM hs χ _ _ hQ => STABFIN.unitProof_STABZF B W M cs hM hs χ hQ (h₁ B W M cs hM hs hQ)

theorem stabcov (h₁ : InBR94Q) : UNIT_STABCOV :=
  fun B W _ _ M _ _ cs hM hs _ _ hQ => STABFIN.unitProof_STABCOVF B W M cs hM hs hQ (h₁ B W M cs hM hs hQ)

theorem stabuc_abc (h₁ : InBR94Q) (h₂ : InStabConn) : UNIT_STABUC_ABC := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ
  obtain ⟨e, H⟩ := STABFIN.unitProof_STABUCF.{0} B W M cs hM hs χ hQ (h₁ B W M cs hM hs hQ)
  refine ⟨e, fun S hS => ?_⟩
  obtain ⟨a1, a2, b, H⟩ := H S hS
  refine ⟨a1, a2, b (h₂ B W M cs hM hs hQ), fun c c' hc hc' => ?_⟩
  obtain ⟨a3, Ξ, c1, c2, -⟩ := H c c' hc hc'
  exact ⟨a3, Ξ, c1, c2⟩

/-- input 3 contains input 2: a simply connected space is path connected -/
theorem conn_of_sc (h₃ : InStabSC) : InStabConn := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ
  have h : SimplyConnectedSpace (VIII10C.DG.Stab B) := h₃ B W M cs hM hs hQ
  exact (inferInstance : ConnectedSpace (VIII10C.DG.Stab B))

set_option maxHeartbeats 4000000 in
theorem stabuc.{w} (h₁ : InBR94Q) (h₃ : InStabSC) : UNIT_STABUC.{w} := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ
  obtain ⟨e, H⟩ := STABFIN.unitProof_STABUCF.{w} B W M cs hM hs χ hQ (h₁ B W M cs hM hs hQ)
  refine ⟨e, fun S hS => ?_⟩
  obtain ⟨a1, a2, b, H⟩ := H S hS
  refine ⟨a1, a2, b (conn_of_sc h₃ B W M cs hM hs hQ), fun c c' hc hc' => ?_⟩
  obtain ⟨a3, Ξ, c1, c2, d⟩ := H c c' hc hc'
  exact ⟨a3, Ξ, c1, c2, d (h₃ B W M cs hM hs hQ)⟩

/-- **THE END RESULT WITHOUT THE CLAUSES (D)**, from inputs 1 and 2 -/
theorem unitProof_FINAL₁ (h₁ : InBR94Q) (h₂ : InStabConn) : HEADLINE ∧ UNIT_STABZ ∧ UNIT_STABCOV ∧ UNIT_STABUC_ABC :=
  ⟨headline h₁, stabz h₁, stabcov h₁, stabuc_abc h₁ h₂⟩

/-- **THE FULL END RESULT**, from inputs 1 and 3 (input 3 gives input 2) -/
theorem unitProof_FINAL₂.{w} (h₁ : InBR94Q) (h₃ : InStabSC) : HEADLINE ∧ UNIT_STABZ ∧ UNIT_STABCOV ∧ UNIT_STABUC_ABC ∧ UNIT_STABUC.{w} :=
  ⟨headline h₁, stabz h₁, stabcov h₁, stabuc_abc h₁ (conn_of_sc h₃), stabuc h₁ h₃⟩

end FINAL
end
