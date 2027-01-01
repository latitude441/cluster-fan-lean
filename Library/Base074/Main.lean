/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.Basic
public import Library.Base074.Def
public import Library.Base074.Equivar
public import Library.Base074.Fan
public import Library.Base074.Disch
public import Library.Base071.Main
public import Library.Base074.RowFaces
public import Library.Base074.RowAtoms
public import Library.Base074.RowIso
public import Library.Base074.SphPerm
public import Library.Base074.Sph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F74

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Core1

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/--  `xiT` keeps the copy (`X+` stays `X+`, `X-` stays `X-`). -/
theorem xiT_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (v : XiVtx B) :
    (xiT χ w v).half = v.half := by
  exact Def.xiT_half cs χ w v

/--  `T_{F,w} = F ∘ w` on `Ξ`'s vertices: -/
theorem xiT_eq_conj_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (v : XiVtx B) :
    xiT χ w v = xiT χ 1 ⟨v.half, act cs w v.vtx⟩ := by
  exact Def.xiT_eq_conj_act cs χ w v

/--  `σ_w = σ_1 ∘ (w ⊗ 1)`: -/
theorem sigmaW_eq_conj_comp (cs : CoxeterSystem M W) (w : W) :
    sigmaW cs w = (sigmaW cs 1).comp (LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs w)
      (CoxeterSystem.geometricRepresentation cs w)) := by
  exact Def.sigmaW_eq_conj_comp cs w

/-- `V_σ = E₊ ⊕ i E₋`; -/
theorem finrank_fixSigma (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (fixSigma cs w) = F71.eDim cs w := by
  exact Def.finrank_fixSigma cs w

/-- with a decoration, `σ_w` maps the ray of every vertex of `Ξ(W)` to the
ray of its image under `xiT` (`Φ(T_{S,w} v) = σ_w Φ(v)`, `ν Φ(T_{SR,w} v) = σ_w (ν Φ(v))`). -/
theorem xiRay_xiT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) :
    ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, xiRay χ k (xiT χ w v) = sigmaW cs w (xiRay χ k v) := by
  exact Equivar.xiRay_xiT cs χ ω k hk w

/-- the orbit complex of `Ξ(W)` under a
permutation extending `xiT` is a complete simplicial fan in `V_σ = Fix(σ_w)` on the orbit sums. -/
theorem xi_trace_fan (hTr : TraceFan) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k) (w : W)
    (hSym : XiSymAt cs χ ω k w) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) := by
  exact Fan.xi_trace_fan hTr cs χ ω k hk hXI w hSym π hπ

end Core1

theorem traceFan : TraceFan := by
  exact Disch.traceFan

theorem fanSphere : FanSphere := by
  exact Disch.fanSphere

section Core2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_half_faces (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (b : Bool)
    (s : Finset (CPFVtx B)) : s.image (XiVtx.mk b) ∈ Xi cs χ ω k ↔ s ∈ cpf cs χ := by
  exact RowFaces.xi_half_faces cs χ ω k hU1 b s

/-- the `⟨σ_w⟩`-orbits of rays that span faces of `Ξ` in `X+` are the
atoms of `K(S, w)`, in `X-` those of `K(SR, w)`; an orbit with two vertices over one root is not a face. -/
theorem atoms_xi_half (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) (b : Bool) :
    (atoms (Xi cs χ ω k) π).filter (fun s => ∀ v ∈ s, v.half = b) =
      (atoms (cpf cs χ) (Tmap χ (if b then Refl.SR else Refl.S) w)).image (fun s => s.image (XiVtx.mk b)) := by
  exact RowAtoms.atoms_xi_half cs χ ω k hU1 w π hπ b

/-- the classes `X+`, `X-` of the trace induce `K(S, w)`, `K(SR, w)`. -/
theorem traceIsRowAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    TraceIsRowAt cs χ ω k w π := by
  exact RowIso.traceIsRowAt cs χ ω k hU1 w π hπ

/--  If `Ξ(W)` is a complete simplicial fan, every pair of clusters has a sheet
(`hU1`) and `σ_w` is a symmetry of `Ξ(W)` (`hSym`), then for every permutation `π` extending `xiT` on `Ξ`'s faces, the
orbit complex is a complete simplicial fan in `V_σ = Fix(σ_w)` on the orbit sums, and its classes `X+`, `X-` induce
`K(S, w)`, `K(SR, w)`. -/
theorem xi_trace (hTr : TraceFan) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k)
    (hU1 : ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r) (w : W)
    (hSym : XiSymAt cs χ ω k w)
    (π : XiVtx B ≃ XiVtx B) (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) ∧
      TraceIsRowAt cs χ ω k w π := by
  exact ⟨Fan.xi_trace_fan hTr cs χ ω k hk hXI w hSym π hπ, RowIso.traceIsRowAt cs χ ω k hU1 w π hπ⟩

/-- a symmetry `σ_w` of `Ξ(W)` gives a permutation of the vertex type extending `xiT` on `Ξ`'s faces (the
`π` of `xi_trace`; `xiT` is injective on `Ξ`'s vertices because it permutes `Ξ`'s faces). -/
theorem exists_perm_xiT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (hSym : XiSymAt cs χ ω k w) :
    ∃ π : XiVtx B ≃ XiVtx B, ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v := by
  exact SphPerm.exists_perm_xiT cs χ ω k w hSym

end Core2

theorem sph_of_xi (hXI : XI) (hDec : DecorationExists) (hTr : TraceFan) (hFS : FanSphere) (hU1 : U1E)
    (hSym : XiSym) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact Sph.sph_of_xi hXI hDec hTr hFS hU1 hSym

/-- the named inputs as in `sph_of_xi`. -/
theorem mainTheorem_of_xi (hXI : XI) (hDec : DecorationExists) (hTr : TraceFan) (hFS : FanSphere)
    (hU1 : U1E) (hSym : XiSym)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w)) :
    MainTheorem :=
  F71.mainTheorem_of_sph (sph_of_xi hXI hDec hTr hFS hU1 hSym) hD hEdge

theorem mainTheorem_of_xi_named (hXI : XI) (hDec : DecorationExists) (hU1 : U1E) (hSym : XiSym)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w)) :
    MainTheorem :=
  mainTheorem_of_xi hXI hDec traceFan fanSphere hU1 hSym hD hEdge

end F74
