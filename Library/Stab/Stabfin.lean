/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Stab.Stabuc
public import Library.Stab.K0free

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The statements of `STABZ` and `STABUC` with the family of simple objects supplied; the one input left is `STABFIN.BR94Q`, the comparison theorem. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section
open Topology Filter
open scoped Manifold ContDiff
namespace STABFIN
open CLCHART (TropAtlas)
open BRCHART VIII10C.DG STABZ STABUC

/-! ### The units STABZ, STABCOV and STABUC with the simple objects supplied and without the premise `K0Gen`. All names and conventions are those of the units STABZ and STABUC. -/

/-- **THE ONE CITED HYPOTHESIS OF ALL CLAUSES**: Bridgeland and Ruddat, arXiv:2505.03433v1, Theorem 9.4 and its proof, for the quiver `Q` on `B`, stated ONCE: for ONE exchange graph `A` that has the matrix of `Q` at some vertex `s₀`, and for ONE family `S` of simple objects of the standard heart, the sentence `STABZ.BR94Z A S` holds. (By `UNIT_FAM` it holds then for each family.) -/
def BR94Q (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop :=
  ∃ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (S : B → DQ B), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) ∧ IsSimples S ∧ BR94Z A S

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A HXTW25 CLHALF CLFOLDOPP

/-- **THE SIMPLE OBJECTS. No cited hypothesis.** `Q` an orientation of the diagram of a finite Coxeter group. There is a family `S_i` of simple objects of the standard heart. For two families `S`, `S'`: `S_i` and `S'_i` are isomorphic; the classes `[S_i]` are a basis of the abelian group `K_0(D)` over `ℤ` (`K0FREE.IsK0Basis`, with its two other forms: each family of values `g_i` in an abelian group belongs to exactly one additive function, and `Hom(K_0(D), ℂ) = ℂ^B` by `Z ↦ (Z(S_i))_i`); the central charges `Z_σ(S_i)` and `Z_σ(S'_i)` are equal, so the charts, the structures and the maps of the units below do not depend on the family; and `BR94Z` for `S` is `BR94Z` for `S'`. -/
def UNIT_FAM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    (∃ S : B → DQ B, IsSimples S) ∧ ∀ S S' : B → DQ B, IsSimples S → IsSimples S' →
      (∀ i, Nonempty (S i ≅ S' i)) ∧ K0FREE.IsK0Basis S ∧ (∀ σ, Zc S σ = Zc S' σ) ∧ ∀ A : TropAtlas, BR94Z A S ↔ BR94Z A S'

/-- **THE HEADLINE THEOREM.** Let `W` be a finite irreducible simply laced Coxeter group with Coxeter number `h`, `Q` an orientation of its diagram, `D` the derived category of dg modules with finite-dimensional cohomology over the CY3 Ginzburg algebra of `Q`, and `S_1, ..., S_n` the simple objects of its standard heart. Assume Theorem 9.4 and its proof (Bridgeland and Ruddat; `BR94Q`).
The maps `[σ] ↦ (Z_σ(S_i))_i`, on local lifts, are the charts of a complex structure on `Stab(D)/Br(D)`, and there is a biholomorphic map `Stab(D)/Br(D) → V_ℂ^reg / W` under which, near each point, the functions `Z(S_1), ..., Z(S_n)` on a local lift are a basis of the solutions of the system
`d_ξ d_η f = ∑_u ((u, ξ)(u, η)/(u, z)) d_u f`, `d_z f = ((h+2)/2) f`, where `u` runs over the positive roots and `(u, u) = 1`.
In Lean: the family `S` exists, and for each such family there are the structure `c` and the map `Ξ`; for `Ξ[σ] = W e` there is a frame `G` of solutions near `e` with `(Z_σ'(S_i))_i = G(e')` for all `σ'` near `σ` and `e'` near `e` with `Ξ[σ'] = W e'`. -/
def HEADLINE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S → ∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c ∧
        letI := c
        IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧ ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
          ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)

/-- **`UNIT_STABZ` with the simple objects supplied.** From `BR94Q` alone. The clauses (1), (3), (4) are those of `STABZ.UNIT_STABZ`; clause (2) is STRONGER: it holds for EVERY exchange graph with the matrix of `Q` at some vertex, and `STABZ.UNIT_STABZ` has it only for the exchange graph of the hypothesis. (1) the charts of the central charge make `Stab(D)/Br(D)` a complex manifold; (2) it is isomorphic to the cluster stability space `𝒮` with the charts of the source, for every such exchange graph `A`; (3) a biholomorphic `Ξ` to `V_ℂ^reg / W` for which the central charge is a period map; (4) the same along paths. -/
def UNIT_STABZF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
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

/-- **`UNIT_STABCOV` with the simple objects supplied.** From `BR94Q` alone; the premise `K0Gen` is gone. The clauses are those of `STABZ.UNIT_STABCOV`: (a) `Stab(D) → Stab(D)/Br(D)` is a covering; (b) the central charge is a local homeomorphism on `Stab(D)`; (c) for each homeomorphism `Ξ` of the quotient to `V_ℂ^reg / W`, `Stab(D) → V_ℂ^reg / W` is a covering, and paths in `V_ℂ^reg` lift. -/
def UNIT_STABCOVF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        IsCoveringMap (cl : Stab B → StabBr B) ∧ IsLocalHomeomorph (Zc S) ∧
        ∀ Ξ : StabBr B ≃ₜ Orb cs, IsCoveringMap (fun σ : Stab B => Ξ (cl σ)) ∧
          ∀ (e : C(unitInterval, Reg cs)) (σ₀ : Stab B), Ξ (cl σ₀) = oc cs (e 0) → ∃ σ : C(unitInterval, Stab B), σ 0 = σ₀ ∧ ∀ t, Ξ (cl (σ t)) = oc cs (e t)

/-- **`UNIT_STABUC` with the simple objects supplied.** The premise `K0Gen` is gone. So the clauses (A1), (A2), (A3), (C1), (C2) come from `BR94Q` ALONE; the clause (B) uses also `StabConn` (`Stab(D)` is connected), and the clauses (D1) to (D5) use also `StabSC` (`Stab(D)` is simply connected). The clauses are those of `STABUC.UNIT_STABUC`:
(A1) the structure of the central charge on `Stab(D)`; (A2) `Br(D)` acts linearly through the central charge; (A3) `Stab(D)` is a Hausdorff complex manifold, `Br(D)` acts by biholomorphic maps, the class map and the central charge are local biholomorphisms;
(B) `Br(D)` acts freely and `Stab(D) → Stab(D)/Br(D)` is its quotient covering; (C1) the frames; (C2) `Stab(D) → V_ℂ^reg / W` is a surjective covering and a local biholomorphism;
(D1) it is the universal covering, equivariantly; (D2) `Br(D)` is the fundamental group of `V_ℂ^reg / W`, by the ends of the lifted loops; (D3) `Stab(D)` is the universal covering of `V_ℂ^reg`, and `Br(D) → W`; (D4), (D5) the central charge is a global map on the universal covering, near each point a frame of solutions. -/
def UNIT_STABUCF.{w} : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        -- (A1)
        (∃ c : ChartedSpace (B → ℂ) (Stab B), IsSAtlas S c) ∧
        -- (A2)
        (∃ ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ)), ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ)) ∧
        -- (B)
        (StabConn B → (∀ (g : Gr B) (σ : Stab B), g • σ = σ → g = 1) ∧ IsQuotientCoveringMap (cl : Stab B → StabBr B) (Gr B)) ∧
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
            (StabSC B →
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

end STABFIN
end

/-! ## The proofs -/
section
namespace STABFIN
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe v u
section Gen
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {f : C → ℂ}
/-- the two texts of "additive function" are the same (in a general category) -/
theorem bridge (h : STABZ.IsAdd f) : SIMPLES.IsAdd f := h

theorem add_iso' (h : STABZ.IsAdd f) {X Y : C} (i : X ≅ Y) : f X = f Y := STABZ.add_iso h i
end Gen
end STABFIN
end

section
open Topology Filter
open scoped Manifold ContDiff
namespace STABFIN
open CLCHART (TropAtlas)
open BRCHART VIII10C.DG STABZ STABUC

section Fam
variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem k0gen {W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hQ : VIII10C.IsOrient M) {S : B → DQ B} (hS : IsSimples S) : K0Gen S :=
  fun f hf h0 E => ((SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ).2.2 S hS).1 f (bridge hf) h0 E

theorem br_iso {S S' : B → DQ B} (h : ∀ i, Nonempty (S i ≅ S' i)) {A : TropAtlas} (H : BR94Z A S) : BR94Z A S' := by
  obtain ⟨Ω, H⟩ := H
  refine ⟨Ω, fun σ => ?_⟩
  obtain ⟨s, τ, w, o, T, g, h1, h2, h3, h4, h5, hT, h6⟩ := H σ
  refine ⟨s, τ, w, o, T, g, h1, h2, h3, h4, h5, fun f hf i => (hT f hf i).trans (Finset.sum_congr rfl fun j _ => ?_), h6⟩
  rw [add_iso' hf (h j).some]

end Fam

theorem unitProof_FAM : UNIT_FAM := by
  intro B W _ _ M _ _ cs _ _ hQ
  obtain ⟨h1, h2, -⟩ := SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ
  refine ⟨h1, fun S S' hS hS' => ⟨h2 S S' hS hS', (K0FREE.unitProof_K0FREE.2.2 B W M cs hQ).2 S hS, fun σ => funext fun i => add_iso' (isAdd_Z σ) (h2 S S' hS hS' i).some, fun A => ⟨br_iso (h2 S S' hS hS'), br_iso (h2 S' S hS' hS)⟩⟩⟩

/-- the hypothesis for one family gives it for each family -/
theorem br_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) (H : BR94Q B) {S : B → DQ B} (hS : IsSimples S) :
    ∃ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) ∧ BR94Z A S := by
  obtain ⟨A, s₀, e₀, S', he, hS', H⟩ := H
  exact ⟨A, s₀, e₀, he, ((unitProof_FAM B W M cs hQ).2 S' S hS' hS).2.2.2 A |>.1 H⟩

theorem unitProof_STABZF : UNIT_STABZF := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ H
  refine ⟨(unitProof_FAM B W M cs hQ).1, fun S hS => ?_⟩
  obtain ⟨A, s₀, e₀, he, H⟩ := br_all cs hQ H hS
  obtain ⟨h1, h2⟩ := unitProof_STABZ B W M cs hM hs χ hQ A s₀ e₀ he S hS H
  refine ⟨h1, fun c hc => ?_⟩
  let _ := c
  obtain ⟨m, -, Ξ, h3, h4⟩ := h2 c hc
  refine ⟨m, fun A' s₁ e₁ he' cA hcA => ?_, Ξ, h3, h4⟩
  let _ := cA
  obtain ⟨-, ⟨Θ⟩⟩ := (unitProof_ADE B W M cs hM hs hQ A' s₁ e₁ he').2 cA hcA
  exact ⟨Ξ.trans Θ⟩

theorem unitProof_STABCOVF : UNIT_STABCOVF := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ H
  refine ⟨(unitProof_FAM B W M cs hQ).1, fun S hS => ?_⟩
  obtain ⟨A, s₀, e₀, he, H⟩ := br_all cs hQ H hS
  exact unitProof_STABCOV B W M cs hM hs hQ A s₀ e₀ he S hS H (k0gen cs hQ hS)

theorem unitProof_STABUCF : UNIT_STABUCF := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ H
  refine ⟨(unitProof_FAM B W M cs hQ).1, fun S hS => ?_⟩
  obtain ⟨A, s₀, e₀, he, H⟩ := br_all cs hQ H hS
  exact unitProof_STABUC B W M cs hM hs χ hQ A s₀ e₀ he S hS H (k0gen cs hQ hS)

theorem headline : HEADLINE := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ H
  obtain ⟨h1, h2⟩ := unitProof_STABZF B W M cs hM hs χ hQ H
  refine ⟨h1, fun S hS => ?_⟩
  obtain ⟨⟨c, hc⟩, h3⟩ := h2 S hS
  obtain ⟨m, -, Ξ, h4, -⟩ := h3 c hc
  exact ⟨c, hc, m, Ξ, h4⟩

end STABFIN
end
