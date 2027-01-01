/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base076.Basic
public import Library.Base076.RayDef
public import Library.Base076.XiBase
public import Library.Base076.StarFork
public import Library.Base076.RealPoint
public import Library.Base076.StarOnly
public import Library.Base076.StCount
public import Library.Base076.FanCertXi
public import Library.Base076.Checks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## 3. The statements -/

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/--  `OnRay` is non-vacuous: every vector lies on its own ray. -/
theorem onRay_refl {U : Type*} [AddCommGroup U] [Module ℝ U] (v : U) : OnRay v v := by
  exact F76.RayDef.onRay_refl v

/--  A real vertex (`sin (xiAngle) = 0`) has its ray in `V × {0}`, equal to `± y_v`. -/
theorem xiRay_of_real {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v : XiVtx B)
    (hv : Real.sin (xiAngle χ k v) = 0) :
    (xiRay χ k v).2 = 0 ∧ ((xiRay χ k v).1 = v.vtx.pt ∨ (xiRay χ k v).1 = -v.vtx.pt) := by
  exact F76.RayDef.xiRay_of_real χ k v hv

/--  (ii)
alone does not give (iii): the signs of the sines are needed (`hph`; the fork: the phase index is in `0 .. h+2`). -/
theorem xiPointed_of_halfSpace (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hph : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, 0 ≤ Real.sin (xiAngle χ k v))
    (hii : ∀ F ∈ xiFacets cs χ ω k, ∃ ξ : B →₀ ℝ, ∀ v ∈ F, Real.sin (xiAngle χ k v) ≠ 0 →
      0 < CoxeterMatrix.geometricForm M ξ v.vtx.pt) :
    XiPointed cs χ ω k := by
  exact F76.RayDef.xiPointed_of_halfSpace cs χ ω k hph hii

/-- a facet of `CPF(W)` has `n`. -/
theorem card_of_mem_xiFacets (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    ∀ c ∈ xiFacets cs χ ω k, c.card = 2 * Fintype.card B := by
  exact F76.XiBase.card_of_mem_xiFacets cs χ ω k

/--  The facets of the complex `Ξ(W)` are exactly the rule facets `xiFacets`. -/
theorem facets_xi (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    facets (Xi cs χ ω k) = xiFacets cs χ ω k := by
  exact F76.XiBase.facets_xi cs χ ω k

/--  `Ξ(W)` is a simplicial complex once it has a facet. -/
theorem xi_isComplex (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hne : (xiFacets cs χ ω k).Nonempty) :
    IsComplex (Xi cs χ ω k) := by
  exact F76.XiBase.xi_isComplex cs χ ω k hne

/--  `V ⊗ ℂ = V × V` has real dimension `2n`. -/
theorem finrank_top_prod :
    Module.finrank ℝ (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) = 2 * Fintype.card B := by
  exact F76.XiBase.finrank_top_prod

theorem xiRealStar_of_star [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hS : XiStar cs χ ω k) (hR : XiStarRays cs χ ω k) :
    XiRealStar cs χ ω k := by
  exact F76.StarFork.xiRealStar_of_star cs χ ω k hS hR

open Classical in

theorem xi_real_point (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hC3 : XiPointed cs χ ω k)
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) {x : (B →₀ ℝ) × (B →₀ ℝ)}
    (hx : x ∈ coneOf (xiRay χ k) F) (hre : x.2 = 0) :
    x ∈ coneOf (xiRay χ k) (F.filter (fun v => Real.sin (xiAngle χ k v) = 0)) := by
  exact F76.RealPoint.xi_real_point cs χ ω k hC3 hF hx hre

/--  If the cone of a facet contains the real point
`(∑ i, σ(g) ω_i, 0)` of the open chamber `g`, the facet has a vertex on each of the `n` real rays of that chamber.
Inputs: -/
theorem xi_star_only (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC3 : XiPointed cs χ ω k) (hRP : XiRealPairs cs χ ω k) (g : W) {F : Finset (XiVtx B)}
    (hF : F ∈ xiFacets cs χ ω k)
    (hx : ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)), (0 : B →₀ ℝ)) ∈ coneOf (xiRay χ k) F) :
    ∀ i, ∃ v ∈ F, OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)) := by
  exact F76.StarOnly.xi_star_only hFlag cs χ ω hω k hC3 hRP g hF hx

/-- the degree is one).  A point `(x, ε x)`, `x` the real point of the
chamber of (ST) and `ε > 0` small, lies on no boundary of a facet cone and in exactly one facet cone: the fields `p`,
`p_generic`, `cover` of `FanCert` for `Ξ(W)`. -/
theorem xi_st_point (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k) (hST : XiRealStar cs χ ω k)
    (hRP : XiRealPairs cs χ ω k) :
    ∃ p : (B →₀ ℝ) × (B →₀ ℝ), (∀ c ∈ facets (Xi cs χ ω k), ∀ s, s ⊂ c → p ∉ coneOf (xiRay χ k) s) ∧
      ∃! c, c ∈ facets (Xi cs χ ω k) ∧ p ∈ coneOf (xiRay χ k) c := by
  exact F76.StCount.xi_st_point hFlag cs χ ω hω k hC1 hC3 hST hRP

/-- a fan certificate for `Ξ(W)` in `E = V × V` from the
four properties, the real pairs and the flag input (complex, card_eq, mem: indep, sep:
closed: p, p_mem, p_generic, cover: `xi_st_point`). -/
theorem xi_fanCert (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC0 : XiClosed cs χ ω k) (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k)
    (hST : XiRealStar cs χ ω k) (hRP : XiRealPairs cs χ ω k) :
    Nonempty (FanCert (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k)) := by
  exact F76.FanCertXi.xi_fanCert hFlag cs χ ω hω k hC0 hC1 hC3 hST hRP

theorem xi_of_checks (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hC0 : XiClosed cs χ ω k) (hC1 : XiUnfolded cs χ ω k) (hC3 : XiPointed cs χ ω k)
    (hST : XiRealStar cs χ ω k) (hRP : XiRealPairs cs χ ω k) :
    XIAt cs χ ω k := by
  exact F76.Checks.xi_of_checks h36u h36c h37 hFlag cs χ ω hω k hC0 hC1 hC3 hST hRP

end Statements

theorem xi_of_checksAll (h36u : T36ExistsUniqueCone) (h36c : T36ExistsCone) (h37 : T37IsCompleteFanOfFanCert)
    (hFlag : CoxFlag) (hX : XiChecks) : XI := by
  exact F76.Checks.xi_of_checksAll h36u h36c h37 hFlag hX

end F76
