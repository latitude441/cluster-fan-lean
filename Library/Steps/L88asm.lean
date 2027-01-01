/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base079.MainOpt
public import Library.Base084.MainOpt
public import Library.Base016.OrbitApi
public import Library.Base039.SxSign
public import Library.Tools028.Main
public import Library.Steps.Sigfan

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L88E

open F1 F16 F74 F76
open HXT41 (levIdx kDec)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## 1. The conditions on a complex with rays -/

section Abstract

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- Purity half of (N): every facet has `dim E` vertices. -/
def PureIn (E : Submodule ℝ U) (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, c.card = Module.finrank ℝ E

/-- Independence half of (N): the rays of every facet are linearly independent. -/
def IndepFacets (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))

/-- First half of (R): every ridge `c - a` of a facet `c` lies in exactly one other facet. -/
def RidgeClosed (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, ∀ a ∈ c, ∃! c', c' ∈ facets Φ ∧ c' ≠ c ∧ c.erase a ⊆ c'

/-- Second half of (R): the two facets at a ridge lie strictly on opposite sides of it. -/
def RidgeTwoSided (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  ∀ c ∈ facets Φ, ∀ a ∈ c, ∀ c' ∈ facets Φ, c' ≠ c → c.erase a ⊆ c' →
    ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (ρ b) = 0) ∧ ∀ b ∈ c', b ∉ c → ℓ (ρ b) < 0

/-- Covering number one: a point of `E` on no boundary lies in exactly one facet cone. -/
def CoveredOnce (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  ∃ p ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → p ∉ coneOf ρ s) ∧ ∃! c, c ∈ facets Φ ∧ p ∈ coneOf ρ c

end Abstract

/-! ## 2. The doubled complex, the traces `T(w)`, the flats and the gaps -/

section Groups

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- a linear form is `0` on the rays of the
copy `X+` over `C` and on the common rays of the copy `X-`, is `1` on the ray that leaves and is negative on the ray that
enters. The rays are those of the sheets `r` of `(C, D)` and `r'` of `(C, D')`. -/
def TwoSidedFlip (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C D D' : Finset (B →₀ ℝ)) : Prop :=
  HXT61.IsFlip χ D D' ∧ ∀ r r' : W, SheetAdj cs χ ω k C D r → SheetAdj cs χ ω k C D' r' →
    ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ,
      (∀ a ∈ C, ℓ (xiRay χ k ⟨false, ⟨a, xv χ a⟩⟩) = 0) ∧
      (∀ b ∈ D, b ∈ D' → ℓ (xiRay χ k ⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩⟩) = 0) ∧
      (∀ b ∈ D, b ∉ D' → ℓ (xiRay χ k ⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩⟩) = 1) ∧
      ∀ b ∈ D', b ∉ D → ℓ (xiRay χ k ⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs r' (xv χ b)⟩⟩) < 0

/-- `T(w)`: the orbit complex of the doubled complex under the vertex map of `z ↦ w (conj z)`. Its vertices of the copy
`X+` are those of `K(S, w)`, its vertices of the copy `X-` those of `K(SR, w)`. -/
noncomputable def traceC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) : Finset (Finset (AtomOf (XiVtx B))) :=
  orbitC (Xi cs χ ω k) (xiT χ w)

/-- `V+ = ker (w - 1)`. -/
noncomputable def vP (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1)

/-- `V- = ker (w + 1)`. -/
noncomputable def vM (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1)

/-- `b` is orthogonal to `E` for the invariant form. -/
def Orth (M : CoxeterMatrix B) (b : B →₀ ℝ) (E : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∀ x ∈ E, CoxeterMatrix.geometricForm M b x = 0

/-- A wall root of `w`: a root orthogonal to exactly one of `V+`, `V-`. -/
def WallRoot (cs : CoxeterSystem M W) (w : W) (b : B →₀ ℝ) : Prop :=
  b ∈ F16.roots cs ∧ ((Orth M b (vP cs w) ∧ ¬ Orth M b (vM cs w)) ∨ (Orth M b (vM cs w) ∧ ¬ Orth M b (vP cs w)))

/-- A flat of the split arrangement of `w`: -/
def IsFlat (cs : CoxeterSystem M W) (w : W) (L : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ S : Set (B →₀ ℝ), (∀ b ∈ S, WallRoot cs w b) ∧
    ∀ x, x ∈ L ↔ x ∈ vP cs w ⊔ vM cs w ∧ ∀ b ∈ S, CoxeterMatrix.geometricForm M b x = 0

open Classical in
/-- `T_L`: the full subcomplex of `T(w)` on the atoms whose points lie in `L`. -/
noncomputable def sect (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (L : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (AtomOf (XiVtx B))) :=
  (traceC cs χ ω k w).filter fun s => ∀ A ∈ s, ∀ v ∈ A.val, v.vtx.pt ∈ L

/-- the orbit complex is a complete simplicial fan in the
fixed space, a homology sphere, and its two colour classes are `K(S, w)` and `K(SR, w)`. -/
def TraceAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) : Prop :=
  ∃ π : XiVtx B ≃ XiVtx B, (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) ∧
    IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) ∧
    IsHomologySphere (orbitC (Xi cs χ ω k) π) ((F71.eDim cs w : ℤ) - 1) ∧
    TraceIsRowAt cs χ ω k w π

end Groups

/-- (N) at a flat `L`: `T_L` is pure of dimension `dim L - 1` and the rays of each facet are independent. -/
def NAt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) : Prop :=
  PureIn L (sect cs χ ω k w L) ∧ IndepFacets (orbitSum (xiRay χ k)) (sect cs χ ω k w L)

/-- (R) at a flat `L`: each ridge of `T_L` lies in exactly two facets, strictly on opposite sides. -/
def RAt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) : Prop :=
  RidgeClosed (sect cs χ ω k w L) ∧ RidgeTwoSided (orbitSum (xiRay χ k)) (sect cs χ ω k w L)

/-- A property of all `(W, χ)`, weights, decorations and elements `w`. -/
def ForAllMembers (P : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (_ : B → B →₀ ℝ) (_ : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (_ : W), Prop) :
    Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ w : W, P B W M cs χ ω k w

/-- Ridge condition of the doubled fan at every ridge: the second half of (R) for the complex `Ξ(W)`. -/
def FanTwoSided : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      RidgeTwoSided (xiRay χ k) (Xi cs χ ω k)

/-- Ridge condition of the doubled fan, only at the ridges that leave out a vertex of the copy `X-`. -/
def MinusTwoSided : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = true → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
        ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
          ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0

def PathTwoSided : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      ∀ C D, IsCluster χ C → IsCluster χ D → Relation.ReflTransGen (TwoSidedFlip cs χ ω k C) C D

/-- **GAP A.** (N) at every flat `L` with `dim (L ∩ V-) ≥ 2`. -/
def GapA : Prop :=
  ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => ∀ L, IsFlat cs w L → 2 ≤ Module.finrank ℝ (L ⊓ vM cs w : Submodule ℝ _) →
    NAt cs χ ω k w L

/-- The rest of (N): -/
def LowN : Prop :=
  ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => ∀ L, IsFlat cs w L → Module.finrank ℝ (L ⊓ vM cs w : Submodule ℝ _) ≤ 1 →
    NAt cs χ ω k w L

/-- **GAP B.** (R) at every flat. -/
def GapB : Prop :=
  ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => ∀ L, IsFlat cs w L → RAt cs χ ω k w L

/-- The input that the route page does not name: -/
def Cover : Prop :=
  ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w =>
    CoveredOnce (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w)

/-- it is a complete simplicial fan if and only if it is pure of dimension
`dim E`, each ridge lies in exactly two facets, the two facets lie strictly on opposite sides, and one point is covered exactly once; and the
two ridge conditions alone make the rays of each facet independent.
(2) The doubled cluster fan is complete, for every finite irreducible coloured group, if and only if its ridges are two-sided; it is enough
to know this at the ridges that leave out a vertex of `X-`; it is enough that for each cluster `C` each cluster `D` is reached from `C` by
flips that are two-sided over `C`;
(3) Two-sided ridges of the doubled fan give both clauses of goal 2: the complete fan, and the spheres of all traces.
(4) (N) at every flat, (R) at every flat and the covering number one give the spheres of all traces.
(5) (N) and (R) hold, with no hypothesis, at every flat `L` of every `w` with `L ∩ V- = 0` or `L ∩ V+ = 0`.
(6) The trace statement holds, with no hypothesis, for every `w` that does not have both eigenvalues `1` and `-1`.
(7) The trace statement for all `w` is equivalent to four conditions on `T(w)` for the `w` with both eigenvalues. -/
def UNIT_L88ASM : Prop :=
  (∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U) [FiniteDimensional ℝ E] (ρ : ι → U)
      (Φ : Finset (Finset ι)), IsComplex Φ → (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) →
      (IsCompleteFan E ρ Φ ↔ PureIn E Φ ∧ RidgeClosed Φ ∧ RidgeTwoSided ρ Φ ∧ CoveredOnce E ρ Φ) ∧
        (RidgeClosed Φ → RidgeTwoSided ρ Φ → IndepFacets ρ Φ)) ∧
  ((FanTwoSided ↔ XI) ∧ (MinusTwoSided ↔ XI) ∧ (PathTwoSided ↔ XI) ∧ (SIGFAN.SIGN1 ↔ XI)) ∧
  (FanTwoSided → XI ∧ SIGFAN.TRACES) ∧
  (GapA → LowN → GapB → Cover → SIGFAN.TRACES) ∧
  (ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => ∀ L, IsFlat cs w L → (L ⊓ vM cs w = ⊥ ∨ L ⊓ vP cs w = ⊥) →
    NAt cs χ ω k w L ∧ RAt cs χ ω k w L) ∧
  (ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => ¬ F71.BothEig cs w → TraceAt cs χ ω k w) ∧
  (SIGFAN.TRACES ↔ ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => F71.BothEig cs w →
    PureIn (fixSigma cs w) (traceC cs χ ω k w) ∧ RidgeClosed (traceC cs χ ω k w) ∧
      RidgeTwoSided (orbitSum (xiRay χ k)) (traceC cs χ ω k w) ∧ CoveredOnce (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w))

end L88E

/-! ## Proofs -/

namespace L88E

open F1 F16 F74 F76
open HXT41 (levIdx kDec)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-! ## 1. The conditions on a complex with rays -/

section Abstract

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- (R) gives the independence half of (N): the forms of the ridges of a facet are a dual family of its rays. -/
theorem indep_of_ridges {ρ : ι → U} {Φ : Finset (Finset ι)} (hcl : RidgeClosed Φ) (hts : RidgeTwoSided ρ Φ) :
    IndepFacets ρ Φ := by
  intro c hc
  have h : ∀ a : c, ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ ∀ b : c, b ≠ a → ℓ (ρ b) = 0 := by
    intro a
    obtain ⟨c', ⟨hc', hne, hsub⟩, -⟩ := hcl c hc a a.2
    obtain ⟨ℓ, h1, h0, -⟩ := hts c hc a a.2 c' hc' hne hsub
    exact ⟨ℓ, h1, fun b hb => h0 b (Finset.mem_erase.2 ⟨fun h => hb (Subtype.ext h), b.2⟩)⟩
  choose ℓ h1 h0 using h
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (ℓ a) hg
  rw [map_sum, Finset.sum_eq_single a, map_smul, h1, map_zero, smul_eq_mul, mul_one] at this
  · exact this
  · intro b _ hb
    rw [map_smul, h0 a b hb, smul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

end Abstract

/-- a complex with rays in `E`, pure of the right dimension, with (R), covering a point once,
is a complete simplicial fan. -/
theorem completeFan_of_ridges {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)) (hΦ : IsComplex Φ) (hE : ∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E)
    (hP : PureIn E Φ) (hcl : RidgeClosed Φ) (hts : RidgeTwoSided ρ Φ) (hcov : CoveredOnce E ρ Φ) : IsCompleteFan E ρ Φ := by
  obtain ⟨p, hp, hgen, hc⟩ := hcov
  exact F76.fanCertSound F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 U ι E ρ Φ
    { complex := hΦ, card_eq := hP, indep := indep_of_ridges hcl hts,
      mem := fun c hc => hE c (Finset.mem_filter.1 hc).1, closed := hcl, sep := hts, p := p, p_mem := hp,
      p_generic := hgen, cover := hc }

/-! ## 2. The doubled fan `Ξ(W)` -/

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- every ridge of `Ξ(W)` lies in exactly two facets. -/
theorem xi_ridgeClosed (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    RidgeClosed (Xi cs χ ω k) := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  exact F78.ClosedGlue.xiClosed_glue cs hM χ ω hω k hk (F78.OneSheetGlue.oneSheet_glue h91 h92 h93 h94 SIGFAN.middle cs hM χ ω hω k hk)

/-- `Ξ(W)` is pure of dimension `2n - 1`. -/
theorem xi_pure (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) :
    PureIn (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (Xi cs χ ω k) := by
  intro c hc
  rw [F79.Kit.card_facet cs χ ω k hc, finrank_top, Module.finrank_prod, Module.finrank_finsupp_self, two_mul]

end Fan

/-! ## 3. The sign law from two-sided flips along a path -/

section Path

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- Across a two-sided flip the determinant of the sheet changes its sign, once it is not zero before the flip. -/
theorem det_flip_of_twoSided (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (e e' : B → B →₀ ℝ) (he' : Function.Injective e') (hC : IsCluster χ (Finset.univ.image e))
    (j0 : B) (v : B →₀ ℝ) (hv : v ∉ Set.range e')
    (h2 : TwoSidedFlip cs χ ω k (Finset.univ.image e) (Finset.univ.image e') (Finset.univ.image (Function.update e' j0 v)))
    (r r' : W) (hr : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image e') r)
    (hr' : SheetAdj cs χ ω k (Finset.univ.image e) (Finset.univ.image (Function.update e' j0 v)) r')
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hdet : (b.prod b).det (F79.Kit.sheetFam χ k r e e') ≠ 0) :
    (b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r' e (Function.update e' j0 v)) < 0 := by
  obtain ⟨-, h2⟩ := h2
  obtain ⟨ℓ, hC0, hD0, hD1, hneg⟩ := h2 r r' hr hr'
  have hagree : ∀ j, j ≠ j0 → CoxeterSystem.geometricRepresentation cs r' (xv χ (e' j)) = CoxeterSystem.geometricRepresentation cs r (xv χ (e' j)) := by
    intro j hj
    refine (HXT60.sheet_labels_agree cs χ ω hω k (F79.Base.clusterSpans cs hM χ) _ _ _ hC r r' hr hr' (e' j)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ?_).symm
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, Function.update_of_ne hj v e'⟩
  have hmem : ∀ j, e' j ∈ Finset.univ.image e' := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hin : ∀ j, j ≠ j0 → e' j ∈ Finset.univ.image (Function.update e' j0 v) := fun j hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ j, Function.update_of_ne hj v e'⟩
  have hout : e' j0 ∉ Finset.univ.image (Function.update e' j0 v) := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    by_cases hjj : j = j0
    · subst hjj
      rw [Function.update_self] at hj
      exact hv ⟨j, hj.symm⟩
    · rw [Function.update_of_ne hjj] at hj
      exact hjj (he' hj)
  have hvD : v ∉ Finset.univ.image e' := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact hv ⟨j, hj⟩
  have hvD' : v ∈ Finset.univ.image (Function.update e' j0 v) :=
    Finset.mem_image.2 ⟨j0, Finset.mem_univ _, Function.update_self j0 v e'⟩
  set w := F79.Kit.sheetFam χ k r' e (Function.update e' j0 v) (Sum.inr j0) with hw
  have hw' : w = xiRay χ k ⟨true, ⟨v, CoxeterSystem.geometricRepresentation cs r' (xv χ v)⟩⟩ := by
    rw [hw, F79.Kit.sheetFam_inr, Function.update_self]
  have hupd : F79.Kit.sheetFam χ k r' e (Function.update e' j0 v) = Function.update (F79.Kit.sheetFam χ k r e e') (Sum.inr j0) w := by
    funext s
    rcases s with i | j
    · rw [Function.update_of_ne (by simp : (Sum.inl i : B ⊕ B) ≠ Sum.inr j0)]
      rfl
    · by_cases hj : j = j0
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne (fun h => hj (Sum.inr_injective h)), F79.Kit.sheetFam_inr, F79.Kit.sheetFam_inr, Function.update_of_ne hj, hagree j hj]
  have h0 : ∀ s, s ≠ Sum.inr j0 → ℓ (F79.Kit.sheetFam χ k r e e' s) = 0 := by
    rintro (i | j) hs
    · exact hC0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · have hj : j ≠ j0 := fun h => hs (by rw [h])
      exact hD0 _ (hmem j) (hin j hj)
  have h1 : ℓ (F79.Kit.sheetFam χ k r e e' (Sum.inr j0)) = 1 := hD1 _ (hmem j0) hout
  have hn : ℓ w < 0 := by rw [hw']; exact hneg v hvD' hvD
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det (b.prod b)).2 (isUnit_iff_ne_zero.2 hdet)
  let f := Module.Basis.mk hli hsp.ge
  have hwc : w = ∑ s, f.repr w s • F79.Kit.sheetFam χ k r e e' s := by
    conv_lhs => rw [← f.sum_repr w]
    exact Finset.sum_congr rfl fun s _ => by rw [Module.Basis.mk_apply]
  have hℓ : ℓ w = f.repr w (Sum.inr j0) := by
    conv_lhs => rw [hwc]
    rw [map_sum, Finset.sum_eq_single (Sum.inr j0)]
    · rw [map_smul, h1, smul_eq_mul, mul_one]
    · intro s _ hs
      rw [map_smul, h0 s hs, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hd := F80.Opt79.hx79.2.2.2.1 (b.prod b) (F79.Kit.sheetFam χ k r e e') (Sum.inr j0) (fun s => f.repr w s) w hwc
  rw [hupd, hd, ← hℓ]
  have hsq : 0 < (b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r e e') := mul_self_pos.2 hdet
  calc _ = ℓ w * ((b.prod b).det (F79.Kit.sheetFam χ k r e e') * (b.prod b).det (F79.Kit.sheetFam χ k r e e')) := by ring
    _ < 0 := mul_neg_of_neg_of_pos hn hsq

theorem sheet_exists (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r := by
  obtain ⟨h91, h92, h93, h94, -, -, -⟩ := F80.Opt9x.hx9x
  exact F78.u1e_glue h91 h92 h93 h94 SIGFAN.middle B W M cs hM χ ω hω k hk

/-- The sign law at the diagonal pair `(C, C)`: the matrix is `sin (π/(h+2))` times the identity. -/
theorem lawAt_diag (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (hC : IsCluster χ (Finset.univ.image a))
    (b : Module.Basis B ℝ (B →₀ ℝ)) (hb : ∀ i, b i = xv χ (a i)) :
    SIGFAN.LawAt cs χ ω k a b (Finset.univ.image a) := by
  obtain ⟨r, hr⟩ := sheet_exists cs hM χ ω hω k hk _ _ hC hC
  refine SIGFAN.lawAt_of_one cs hM χ ω hω k a hC b a hC r hr ?_
  have hdiag : ∀ j, a j = ∑ i, (1 : Matrix B B ℝ) i j • F79.winLift χ (HXT41.levIdx χ (a j) + 1) (a i) := by
    intro j
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [Matrix.one_apply_ne hij, zero_smul]) (fun hj => absurd (Finset.mem_univ j) hj),
      Matrix.one_apply_eq, one_smul]
    simp only [F79.winLift, Nat.le_add_right, ↓reduceIte]
  have h1 : ∀ x : B →₀ ℝ, F79.elapsed χ (HXT41.levIdx χ x + 1) x = 1 := by
    intro x
    simp only [F79.elapsed, Nat.le_add_right, ↓reduceIte]
    omega
  have hsin : 0 < Real.sin (Real.pi / ((χ.order : ℝ) + 2)) := by
    have h0 : (0 : ℝ) ≤ (χ.order : ℝ) := Nat.cast_nonneg _
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos (by linarith))
  have hmat : (Matrix.of fun i j => Real.sin (Real.pi * (F79.elapsed χ (HXT41.levIdx χ (a j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * (1 : Matrix B B ℝ) i j) =
      Matrix.diagonal (fun _ => Real.sin (Real.pi / ((χ.order : ℝ) + 2))) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [h1]
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [show (b.prod b).det (F79.Kit.sheetFam χ k r a a) = _ from
      F79.FacetDet.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a ha ha hC hC r hr b hb 1 hdiag,
    ← SIGFAN.goSign_all B W M cs hM χ a a ha ha hC hC 1 hdiag, hmat, Matrix.det_diagonal, Finset.prod_const,
    sign_pos (pow_pos hsin _), Matrix.det_one, sign_one]

/-- One step: the sign law passes over a two-sided flip. -/
theorem lawAt_step (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (a : B → B →₀ ℝ) (hC : IsCluster χ (Finset.univ.image a)) (b : Module.Basis B ℝ (B →₀ ℝ))
    (D D' : Finset (B →₀ ℝ)) (h2 : TwoSidedFlip cs χ ω k (Finset.univ.image a) D D') (ih : SIGFAN.LawAt cs χ ω k a b D) :
    SIGFAN.LawAt cs χ ω k a b D' := by
  obtain ⟨hcD, hcD', hout, hin⟩ := h2.1
  obtain ⟨e', he', rfl⟩ := F79.Kit.exists_enum cs χ hcD
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hout
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hin
  have hu0 : ∀ x, (x ∈ Finset.univ.image e' ∧ x ∉ D') ↔ x = u := fun x => by
    have := Finset.ext_iff.1 hu x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using this
  have hv0 : ∀ x, (x ∈ D' ∧ x ∉ Finset.univ.image e') ↔ x = v := fun x => by
    have := Finset.ext_iff.1 hv x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using this
  have hu' := (hu0 u).2 rfl
  have hv' := (hv0 v).2 rfl
  obtain ⟨j0, -, hj0⟩ := Finset.mem_image.1 hu'.1
  have himg : Finset.univ.image (Function.update e' j0 v) = D' := by
    rw [F79.Kit.image_update e' he' j0 v, hj0]
    ext x
    rw [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨h1, h3⟩)
      · exact hv'.1
      · by_contra h4
        exact h1 ((hu0 x).1 ⟨h3, h4⟩)
    · intro h1
      by_cases h3 : x ∈ Finset.univ.image e'
      · exact Or.inr ⟨fun h => hu'.2 (h ▸ h1), h3⟩
      · exact Or.inl ((hv0 x).1 ⟨h1, h3⟩)
  subst himg
  have hvr : v ∉ Set.range e' := by
    rintro ⟨j, rfl⟩
    exact hv'.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨r, hr⟩ := sheet_exists cs hM χ ω hω k hk _ _ hC hcD
  obtain ⟨r', hr'⟩ := sheet_exists cs hM χ ω hω k hk _ _ hC hcD'
  have hlaw := ih e' he' rfl r hr
  have hoa : ∀ x : B → B →₀ ℝ, IsCluster χ (Finset.univ.image x) → Function.Injective x →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det x ≠ 0 := by
    intro x hx hxi h0
    obtain ⟨b1, hb1⟩ := F79.Kit.exists_labelBasis cs hM χ x hx
    have := lawAt_diag cs hM χ ω hω k hk x hxi hx b1 hb1
    have hdiag : ∀ j, x j = ∑ i, (1 : Matrix B B ℝ) i j • F79.winLift χ (HXT41.levIdx χ (x j) + 1) (x i) := by
      intro j
      rw [Finset.sum_eq_single j (fun i _ hij => by rw [Matrix.one_apply_ne hij, zero_smul]) (fun hj => absurd (Finset.mem_univ j) hj),
        Matrix.one_apply_eq, one_smul]
      simp only [F79.winLift, Nat.le_add_right, ↓reduceIte]
    have h1 := SIGFAN.goSign_all B W M cs hM χ x x hxi hxi hx hx 1 hdiag
    rw [Matrix.det_one, sign_one, h0, sign_zero, mul_zero] at h1
    exact one_ne_zero h1
  have ha : Function.Injective a := by
    have h1 : (Finset.univ.image a).card = Fintype.card B := F79.Base.clusterPure cs χ _ hC
    have h3 := Finset.card_image_iff.1 (h1.trans Finset.card_univ.symm)
    exact fun x y h => h3 (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) h
  have hdet : (b.prod b).det (F79.Kit.sheetFam χ k r a e') ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hlaw
    rcases mul_eq_zero.1 hlaw.symm with h | h
    · exact hoa a hC ha (sign_eq_zero_iff.1 h)
    · exact hoa e' hcD he' (sign_eq_zero_iff.1 h)
  refine SIGFAN.lawAt_of_one cs hM χ ω hω k a hC b _ hcD' r' hr' ?_
  exact SIGFAN.sign_flip hlaw (det_flip_of_twoSided cs hM χ ω hω k a e' he' hC j0 v hvr h2 r r' hr hr' b hdet)
    (F84.flipSignAll_holds B W M cs hM χ e' j0 v he' hvr hcD hcD')

end Path

/-- The sign law from the path form. -/
theorem sign1_of_path (h : PathTwoSided) : SIGFAN.SIGN1 := by
  refine SIGFAN.sign1_of_orGAll fun B W _ _ M _ _ cs hM χ => ?_
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  intro a a' ha ha' hC hC' G hG
  obtain ⟨b, hb⟩ := F79.Kit.exists_labelBasis cs hM χ a hC
  have hall : ∀ D, Relation.ReflTransGen (TwoSidedFlip cs χ ω k (Finset.univ.image a)) (Finset.univ.image a) D →
      SIGFAN.LawAt cs χ ω k a b D := by
    intro D hD
    induction hD with
    | refl => exact lawAt_diag cs hM χ ω hω k hk a ha hC b hb
    | @tail D D' _ hfl ih => exact lawAt_step cs hM χ ω hω k hk a hC b D D' hfl ih
  obtain ⟨r, hr⟩ := sheet_exists cs hM χ ω hω k hk _ _ hC hC'
  have h1 := hall _ (h B W M cs hM χ ω hω k hk _ _ hC hC') a' ha' rfl r hr
  rwa [show (b.prod b).det (F79.Kit.sheetFam χ k r a a') = _ from
    F79.FacetDet.facet_det F80.Opt77.hx77 F80.Opt79.hx79 cs hM χ ω hω k hk a a' ha ha' hC hC' r hr b hb G hG] at h1

/-- If the ridges at `X-` are two-sided, then every flip is two-sided over every cluster. -/
theorem twoSidedFlip_of_minus {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (h : ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, a.half = true → ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
        ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
          ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0)
    (C D D' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hf : HXT61.IsFlip χ D D') : TwoSidedFlip cs χ ω k C D D' := by
  refine ⟨hf, fun r r' hr hr' => ?_⟩
  obtain ⟨hcD, hcD', hout, hin⟩ := hf
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hout
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hin
  have hu0 : ∀ x, (x ∈ D ∧ x ∉ D') ↔ x = u := fun x => by
    have := Finset.ext_iff.1 hu x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using this
  have hv0 : ∀ x, (x ∈ D' ∧ x ∉ D) ↔ x = v := fun x => by
    have := Finset.ext_iff.1 hv x
    simpa only [Finset.mem_sdiff, Finset.mem_singleton] using this
  have hu' := (hu0 u).2 rfl
  have hv' := (hv0 v).2 rfl
  have hagree : ∀ b ∈ D, b ∈ D' → CoxeterSystem.geometricRepresentation cs r (xv χ b) =
      CoxeterSystem.geometricRepresentation cs r' (xv χ b) := fun b hb hb' =>
    HXT60.sheet_labels_agree cs χ ω hω k (F79.Base.clusterSpans cs hM χ) _ _ _ hC r r' hr hr' b hb hb'
  let P : Finset (XiVtx B) := C.image fun a => (⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs 1 (xv χ a)⟩⟩ : XiVtx B)
  let N : W → Finset (B →₀ ℝ) → Finset (XiVtx B) := fun g E =>
    E.image fun b => (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (1 * g) (xv χ b)⟩⟩ : XiVtx B)
  have hc : P ∪ N r D ∈ facets (Xi cs χ ω k) := (F79.Facets.mem_facets_xi_iff cs χ ω k _).2 ⟨C, D, hC, hcD, 1, r, hr, rfl⟩
  have hc' : P ∪ N r' D' ∈ facets (Xi cs χ ω k) := (F79.Facets.mem_facets_xi_iff cs χ ω k _).2 ⟨C, D', hC, hcD', 1, r', hr', rfl⟩
  have hNP : ∀ (g : W) (b : B →₀ ℝ) (E : Finset (B →₀ ℝ)) (g' : W),
      (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs g (xv χ b)⟩⟩ : XiVtx B) ∈ P ∪ N g' E →
        b ∈ E ∧ CoxeterSystem.geometricRepresentation cs g (xv χ b) = CoxeterSystem.geometricRepresentation cs g' (xv χ b) := by
    intro g b E g' hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hx
      exact (Bool.false_ne_true (congrArg XiVtx.half ha)).elim
    · obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hx
      have h1 : a = b := congrArg (fun x : XiVtx B => x.vtx.root) hab
      subst h1
      refine ⟨ha, ?_⟩
      have h2 := congrArg (fun x : XiVtx B => x.vtx.pt) hab
      simpa only [one_mul] using h2.symm
  have hN : ∀ (g : W) (E : Finset (B →₀ ℝ)), ∀ b ∈ E,
      (⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs g (xv χ b)⟩⟩ : XiVtx B) ∈ P ∪ N g E := by
    intro g E b hb
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb, ?_⟩)
    rw [one_mul]
  have hvc : (⟨true, ⟨v, CoxeterSystem.geometricRepresentation cs r' (xv χ v)⟩⟩ : XiVtx B) ∉ P ∪ N r D :=
    fun hx => hv'.2 (hNP r' v D r hx).1
  obtain ⟨ℓ, h1, h0, hneg⟩ := h (P ∪ N r D) hc ⟨true, ⟨u, CoxeterSystem.geometricRepresentation cs r (xv χ u)⟩⟩ (hN r D u hu'.1) rfl
    (P ∪ N r' D') hc' (fun he => hvc (he ▸ hN r' D' v hv'.1)) (by
      intro x hx
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        have hbu : b ≠ u := fun hbu => hne (by rw [hbu, one_mul])
        have hbD' : b ∈ D' := by
          by_contra h3
          exact hbu ((hu0 b).1 ⟨hb, h3⟩)
        rw [one_mul, hagree b hb hbD']
        exact hN r' D' b hbD')
  refine ⟨ℓ, fun a ha => ?_, fun b hb hb' => ?_, fun b hb hb' => ?_, fun b hb hb' => ?_⟩
  · refine h0 _ (Finset.mem_erase.2 ⟨fun he => Bool.false_ne_true (congrArg XiVtx.half he), ?_⟩)
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, ?_⟩)
    rw [map_one]
    rfl
  · refine h0 _ (Finset.mem_erase.2 ⟨fun he => ?_, hN r D b hb⟩)
    have h3 : b = u := congrArg (fun x : XiVtx B => x.vtx.root) he
    exact hu'.2 (h3 ▸ hb')
  · have h3 := (hu0 b).1 ⟨hb, hb'⟩
    subst h3
    exact h1
  · have h3 := (hv0 b).1 ⟨hb, hb'⟩
    subst h3
    exact hneg _ (hN r' D' b hb) hvc

/-- The four forms of the ridge condition on the doubled fan, the sign law and the complete fan are equivalent. -/
theorem fan_equivalences :
    (FanTwoSided ↔ XI) ∧ (MinusTwoSided ↔ XI) ∧ (PathTwoSided ↔ XI) ∧ (SIGFAN.SIGN1 ↔ XI) := by
  have h1 : FanTwoSided → MinusTwoSided := fun h B W _ _ M _ _ cs hM χ ω hω k hk c hc a ha _ =>
    h B W M cs hM χ ω hω k hk c hc a ha
  have h2 : MinusTwoSided → PathTwoSided := by
    intro h B W _ _ M _ _ cs hM χ ω hω k hk C D hC hD
    have hp := F78.flipConnected_glue cs χ C D hC hD
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail E E' _ hE ih =>
      exact (ih hE.1).tail (twoSidedFlip_of_minus cs hM χ ω hω k (h B W M cs hM χ ω hω k hk) C E E' hC hE)
  have h3 : PathTwoSided → XI := fun h => SIGFAN.xi (sign1_of_path h)
  have h4 : XI → FanTwoSided := by
    intro h B W _ _ M _ _ cs hM χ ω hω k hk
    exact (SIGFAN.unfolded_of_xiAt cs χ ω k (h B W M cs hM χ ω hω k hk)).2
  exact ⟨⟨fun h => h3 (h2 (h1 h)), h4⟩, ⟨fun h => h3 (h2 h), fun h => h1 (h4 h)⟩, ⟨h3, fun h => h2 (h1 (h4 h))⟩,
    ⟨SIGFAN.xi, SIGFAN.sign1_of_xi⟩⟩

/-! ## 4. The traces: the complex `T(w)`, its flats, the gaps A and B -/

section Trace

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- A face of the doubled complex has at most one vertex over a label in each copy. -/
theorem vtx_unique (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {s : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k) {v v' : XiVtx B}
    (hv : v ∈ s) (hv' : v' ∈ s) (hh : v.half = v'.half) (hr : v.vtx.root = v'.vtx.root) : v = v' := by
  unfold Xi at hs
  obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.1 hs
  rw [← F76.facets_xi cs χ ω k] at hf
  obtain ⟨C, C', -, -, u, r, -, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k f).1 hf
  have h1 := Finset.mem_powerset.1 hsf hv
  have h2 := Finset.mem_powerset.1 hsf hv'
  simp only [Finset.mem_union, Finset.mem_image] at h1 h2
  rcases h1 with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rcases h2 with ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
  · have h3 : a = b := hr
    rw [h3]
  · exact (Bool.false_ne_true hh).elim
  · exact (Bool.false_ne_true hh.symm).elim
  · have h3 : a = b := hr
    rw [h3]

/-- The points of an atom of `T(w)` are fixed by `w²` (the return equation). -/
theorem sq_fix (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) {A : Finset (XiVtx B)}
    (hA : A ∈ atoms (Xi cs χ ω k) (xiT χ w)) {v : XiVtx B} (hv : v ∈ A) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w v.vtx.pt) = v.vtx.pt := by
  obtain ⟨hAX, -, hAT, -⟩ := F16.OrbitApi.mem_atoms_iff.1 hA
  have h1 := F16.OrbitApi.mem_of_image_eq hAT hv
  have h2 := F16.OrbitApi.mem_of_image_eq hAT h1
  have hroot : (xiT χ w (xiT χ w v)).vtx.root = v.vtx.root := by
    have h3 := congrArg CPFVtx.root (HXT73.tmap_tmap cs hM χ (if v.half then Refl.SR else Refl.S)
      (F74.Def.mem_verts_of_mem_Xi cs χ ω k hAX hv))
    refine Eq.trans ?_ h3
    unfold xiT
    cases v.half <;> rfl
  have h4 : xiT χ w (xiT χ w v) = v := vtx_unique cs χ ω k hAX h2 hv (by rw [xiT_half, xiT_half]) hroot
  have h5 := F74.xiRay_xiT cs χ ω k hk w A hAX _ h1
  rw [h4, F74.xiRay_xiT cs χ ω k hk w A hAX v hv] at h5
  have h6 := congrArg Prod.fst h5
  have h7 := congrArg Prod.snd h5
  simp only [xiRay, sigmaW, LinearMap.prodMap_apply, LinearMap.neg_apply, map_neg, neg_neg, map_smul] at h6 h7
  by_cases hc : Real.cos (xiAngle χ k v) = 0
  · have hs : Real.sin (xiAngle χ k v) ≠ 0 := by
      intro hs
      have := Real.sin_sq_add_cos_sq (xiAngle χ k v)
      rw [hs, hc] at this
      norm_num at this
    exact (smul_right_injective _ hs h7).symm
  · exact (smul_right_injective _ hc h6).symm

theorem sect_top (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) :
    sect cs χ ω k w (vP cs w ⊔ vM cs w) = traceC cs χ ω k w := by
  classical
  unfold sect
  ext s
  refine Finset.mem_filter.trans ⟨And.left, fun hs => ⟨hs, fun A hA v hv => ?_⟩⟩
  have hat : A.val ∈ atoms (Xi cs χ ω k) (xiT χ w) := by
    obtain ⟨a, ha, haA⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hs).1 hA)
    rw [← haA]
    exact ha
  have h := sq_fix cs hM χ ω k hk w hat hv
  set y := v.vtx.pt
  set g := CoxeterSystem.geometricRepresentation cs w
  refine Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (y + g y), ?_, (1 / 2 : ℝ) • (y - g y), ?_, ?_⟩
  · rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_smul, map_add, h, ← smul_sub, add_comm y (g y), sub_self, smul_zero]
  · rw [vM, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_smul, map_sub, h, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ y, smul_smul]
    norm_num

omit [Fintype B] [DecidableEq B] [Finite W] in

theorem isFlat_top (cs : CoxeterSystem M W) (w : W) : IsFlat cs w (vP cs w ⊔ vM cs w) :=
  ⟨∅, fun _ h => h.elim, fun _ => ⟨fun h => ⟨h, fun _ h => h.elim⟩, fun h => h.1⟩⟩

theorem finrank_top_flat (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (vP cs w ⊔ vM cs w : Submodule ℝ (B →₀ ℝ)) = Module.finrank ℝ (fixSigma cs w) := by
  rw [F74.finrank_fixSigma]
  have hd : vP cs w ⊓ vM cs w = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1
    rw [vM, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, h1, ← two_smul ℝ x] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vP cs w) (vM cs w)
  rw [hd, finrank_bot, add_zero] at h
  rw [h]
  rfl

/-- The orbit sums lie in the fixed space. -/
theorem orbitSum_mem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) :
    ∀ c ∈ traceC cs χ ω k w, ∀ A ∈ c, orbitSum (xiRay χ k) A ∈ fixSigma cs w := by
  intro s hs A hA
  obtain ⟨a, ha, haA⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hs).1 hA)
  obtain ⟨hAX, -, hAT, -⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
  subst haA
  refine Submodule.mem_inf.2 ⟨Submodule.mem_top, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  show sigmaW cs w (∑ v ∈ a, xiRay χ k v) = ∑ v ∈ a, xiRay χ k v
  rw [map_sum]
  conv_rhs => rw [← hAT, Finset.sum_image fun x hx y hy h => F16.OrbitApi.injOn_of_image_eq hAT hx hy h]
  exact Finset.sum_congr rfl fun v hv => (F74.xiRay_xiT cs χ ω k hk w a hAX v hv).symm

/-- The orbit complex depends only on the vertex map on the faces. -/
theorem orbitC_congr {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T T' : V → V)
    (h : ∀ c ∈ Y, ∀ v ∈ c, T v = T' v) : orbitC Y T = orbitC Y T' := by
  have himg : ∀ c ∈ Y, c.image T = c.image T' := fun c hc => Finset.image_congr fun v hv => h c hc v hv
  have hat : atoms Y T = atoms Y T' := by
    unfold atoms
    refine Finset.filter_congr fun s hs => ?_
    rw [himg s hs]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun t => forall_congr' fun ht => by rw [himg t ht]
  unfold orbitC
  rw [hat]

/-- The doubled complex is a complex. -/
theorem xi_complex (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    IsComplex (Xi cs χ ω k) := by
  refine F76.xi_isComplex cs χ ω k ?_
  have h := ((F78.xiStar_glue cs hM χ ω hω k hk) 1 (starFacet cs χ 1 fun _ => true)).2 ⟨_, rfl⟩
  exact ⟨_, h.1⟩

/-- A complete fan on the orbit sums is all that `TraceAt` needs. -/
theorem traceAt_of_fan (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (h : IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w)) : TraceAt cs χ ω k w := by
  obtain ⟨π, hπ⟩ := F74.exists_perm_xiT cs χ ω k w (F78.xiSym_glue B W M cs hM χ ω hω k hk w)
  have hT : IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) := by
    rw [orbitC_congr _ _ _ hπ]
    exact h
  refine ⟨π, hπ, hT, ?_, F74.traceIsRowAt cs χ ω k (sheet_exists cs hM χ ω hω k hk) w π hπ⟩
  have hF := F74.fanSphere _ _ (fixSigma cs w) _ _ hT
  rwa [F74.finrank_fixSigma cs w] at hF

theorem traceAt_of_ridges (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (hP : PureIn (fixSigma cs w) (traceC cs χ ω k w)) (hcl : RidgeClosed (traceC cs χ ω k w))
    (hts : RidgeTwoSided (orbitSum (xiRay χ k)) (traceC cs χ ω k w))
    (hcov : CoveredOnce (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w)) : TraceAt cs χ ω k w :=
  traceAt_of_fan cs hM χ ω hω k hk w
    (completeFan_of_ridges _ _ _ (F16.OrbitApi.orbitC_isComplex _ _ (xi_complex cs hM χ ω hω k hk)) (orbitSum_mem cs χ ω k hk w) hP hcl hts hcov)

end Trace

/-! ## 6. The route -/

/-- What the traces use of (N) and (R): purity and (R) at the top flat only. -/
theorem traces_of_top
    (hP : ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => PureIn (fixSigma cs w) (traceC cs χ ω k w))
    (hR : ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => RidgeClosed (traceC cs χ ω k w) ∧
      RidgeTwoSided (orbitSum (xiRay χ k)) (traceC cs χ ω k w))
    (hC : Cover) : SIGFAN.TRACES := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  exact traceAt_of_ridges cs hM χ ω hω k hk w (hP B W M cs hM χ ω hω k hk w) (hR B W M cs hM χ ω hω k hk w).1
    (hR B W M cs hM χ ω hω k hk w).2 (hC B W M cs hM χ ω hω k hk w)

theorem traces_of_gaps (hA : GapA) (hL : LowN) (hB : GapB) (hC : Cover) : SIGFAN.TRACES := by
  refine traces_of_top ?_ ?_ hC
  · intro B W _ _ M _ _ cs hM χ ω hω k hk w c hc
    have hN : NAt cs χ ω k w (vP cs w ⊔ vM cs w) := by
      rcases Nat.lt_or_ge (Module.finrank ℝ ((vP cs w ⊔ vM cs w) ⊓ vM cs w : Submodule ℝ (B →₀ ℝ))) 2 with h | h
      · exact hL B W M cs hM χ ω hω k hk w _ (isFlat_top cs w) (Nat.lt_succ_iff.1 h)
      · exact hA B W M cs hM χ ω hω k hk w _ (isFlat_top cs w) h
    have h1 := hN.1
    rw [sect_top cs hM χ ω k hk w] at h1
    rw [h1 c hc, finrank_top_flat]
  · intro B W _ _ M _ _ cs hM χ ω hω k hk w
    have h1 := hB B W M cs hM χ ω hω k hk w _ (isFlat_top cs w)
    unfold RAt at h1
    rwa [sect_top cs hM χ ω k hk w] at h1

/-- The doubled complex alone is enough: its two-sided ridges give both clauses of goal 2. -/
theorem goal2_of_fan (hU : FanTwoSided) : XI ∧ SIGFAN.TRACES := by
  have h := fan_equivalences.1.1 hU
  exact ⟨h, SIGFAN.traces (SIGFAN.sign1_of_xi h)⟩

/-! ## 7. The converse: a complete fan has all the ridge conditions -/

section Converse

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]

/-- In a complete simplicial fan in `E` the two facets at a ridge lie strictly on opposite sides. -/
theorem twoSided_of_fan {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : RidgeTwoSided ρ Φ := by
  classical
  intro c hc a ha c' hc' hne hsub
  have hcF := (Finset.mem_filter.1 hc).1
  have hcF' := (Finset.mem_filter.1 hc').1
  have hcard : c'.card = c.card := (HXT6.card_facet h c' hc').trans (HXT6.card_facet h c hc).symm
  obtain ⟨a', ha'c', ha'c, hins, hnew⟩ := F79.Kit.ridge_new c c' hcard a ha hne hsub
  let g : ι → E := fun b => if hb : ρ b ∈ E then ⟨ρ b, hb⟩ else 0
  have hg : ∀ d ∈ Φ, ∀ b ∈ d, (g b : U) = ρ b := fun d hd b hb => by
    simp only [g, h.2.1 d hd b hb, ↓reduceDIte]
  have hli : ∀ d ∈ Φ, LinearIndependent ℝ (fun x : d => g (x : ι)) := fun d hd => by
    refine LinearIndependent.of_comp E.subtype ?_
    have h1 : (E.subtype ∘ fun x : d => g (x : ι)) = fun x : d => ρ (x : ι) := funext fun x => hg d hd x x.2
    rw [h1]
    exact h.2.2.1 d hd
  have hcone : ∀ d ∈ Φ, ∀ x : E, x ∈ coneOf g d ↔ (x : U) ∈ coneOf ρ d := by
    intro d hd x
    have h2 : ∀ l : ι → ℝ, ((∑ b ∈ d, l b • g b : E) : U) = ∑ b ∈ d, l b • ρ b := fun l => by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun b hb => by rw [Submodule.coe_smul, hg d hd b hb]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨l, hl, h2 l⟩
    · rintro ⟨l, hl, hx⟩
      exact ⟨l, hl, Subtype.ext (hx.trans (h2 l).symm)⟩
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun x : c => g (x : ι))) := by
    refine ((hli c hcF).span_eq_top_of_card_eq_finrank' ?_).ge
    rw [Fintype.card_coe, HXT6.card_facet h c hc]
  have hic : c ∩ c' = c.erase a := by
    rw [hins]
    ext x
    rw [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd h1 ha'c
      · exact h2
    · exact fun h => ⟨Finset.mem_of_mem_erase h, Or.inr h⟩
  have heF : c.erase a ∈ Φ := h.1.2 c hcF _ (Finset.erase_subset _ _)
  obtain ⟨ℓ, h1, h0, hneg⟩ := SIGFAN.sep_of_fan g c c' a a' ha ha'c hins (hli c hcF) (hli c' hcF') hsp (by
    rintro x ⟨hx, hx'⟩
    rw [hcone _ heF, ← hic, ← h.2.2.2.1 c hcF c' hcF']
    exact ⟨(hcone c hcF x).1 hx, (hcone c' hcF' x).1 hx'⟩)
  obtain ⟨L, hL⟩ := ℓ.exists_extend
  have hLg : ∀ d ∈ Φ, ∀ b ∈ d, L (ρ b) = ℓ (g b) := fun d hd b hb => by
    rw [← hL, LinearMap.comp_apply, Submodule.subtype_apply, hg d hd b hb]
  refine ⟨L, (hLg c hcF a ha).trans h1, fun b hb => (hLg c hcF b (Finset.mem_of_mem_erase hb)).trans (h0 b hb), fun b hb hbc => ?_⟩
  rw [hLg c' hcF' b hb, hnew b hb hbc]
  exact hneg

/-- In a complete simplicial fan in `E` every ridge lies in exactly two facets. -/
theorem closed_of_fan {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : RidgeClosed Φ := by
  classical
  intro c hc a ha
  have hcF := (Finset.mem_filter.1 hc).1
  set e := c.erase a with he
  have heF : e ∈ Φ := h.1.2 c hcF _ (Finset.erase_subset _ _)
  have hspan : ∀ d ∈ facets Φ, ∀ x ∈ E, x ∈ Submodule.span ℝ (ρ '' (d : Set ι)) := fun d hd x hx => by
    rw [HXT6.span_facet h d hd]; exact hx
  let w : U := ∑ b ∈ e, (1 : ℝ) • ρ b
  have hw : w ∈ E := Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (h.2.1 e heF b hb)
  have haE : ρ a ∈ E := h.2.1 c hcF a ha
  -- existence
  obtain ⟨c', hc', hinf⟩ := HXT6.ray_lemma h w (-ρ a) hw (E.neg_mem haE)
  have hcF' := (Finset.mem_filter.1 hc').1
  have hwc : w ∈ coneOf ρ c' := by
    refine ⟨HXT6.coordIn ρ c' w, fun b hb => ?_, (HXT6.coordIn_spec h c' hcF' w (hspan c' hc' w hw)).1⟩
    by_contra hneg
    push Not at hneg
    obtain ⟨N, hN⟩ := exists_nat_gt (HXT6.coordIn ρ c' (-ρ a) b / (-HXT6.coordIn ρ c' w b))
    obtain ⟨n, hn, hnN⟩ := hinf.exists_gt N
    obtain ⟨l, hl, hle⟩ := hn
    have h1 := (HXT6.coordIn_spec h c' hcF' _ (hspan c' hc' _ (E.add_mem (E.smul_mem (n : ℝ) hw) (E.neg_mem haE)))).2 l hle b hb
    rw [HXT6.coordIn_add h hcF' (hspan c' hc' _ (E.smul_mem _ hw)) (hspan c' hc' _ (E.neg_mem haE)) hb,
      HXT6.coordIn_smul h hcF' _ (hspan c' hc' _ hw) hb] at h1
    have h2 := hl b hb
    have h3 : (0 : ℝ) < -HXT6.coordIn ρ c' w b := neg_pos.2 hneg
    rw [div_lt_iff₀ h3] at hN
    have h4 : (N : ℝ) < n := by exact_mod_cast hnN
    nlinarith
  have hsub : e ⊆ c' := by
    have h1 : w ∈ coneOf ρ (e ∩ c') := by
      rw [← h.2.2.2.1 e heF c' hcF']
      exact ⟨⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩, hwc⟩
    by_contra hns
    have h2 : e ∩ c' ⊂ e := Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h3 => hns (h3 ▸ Finset.inter_subset_right)⟩
    exact F76.Coord.sum_not_mem_coneOf_of_ssubset (h.2.2.1 e heF) (l := fun _ => 1) (fun _ _ => zero_lt_one) h2 h1
  have hne : c' ≠ c := by
    rintro rfl
    obtain ⟨n, l, hl, hle⟩ := hinf.nonempty
    have h1 : (n : ℝ) • w + -ρ a = ∑ b ∈ c', (if b = a then (-1 : ℝ) else n) • ρ b := by
      rw [← Finset.add_sum_erase c' _ ha, ite_eq_left rfl, neg_one_smul, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hb), one_smul]
    have hs := HXT6.coordIn_spec h c' hcF _ (hspan c' hc _ (E.add_mem (E.smul_mem (n : ℝ) hw) (E.neg_mem haE)))
    have h2 := (hs.2 l hle a ha).trans (hs.2 _ h1 a ha).symm
    rw [ite_eq_left rfl] at h2
    have := hl a ha
    linarith
  refine ⟨c', ⟨hc', hne, hsub⟩, ?_⟩
  -- uniqueness
  rintro d ⟨hd, hdne, hdsub⟩
  have hdF := (Finset.mem_filter.1 hd).1
  have key : ∀ d ∈ facets Φ, d ≠ c → e ⊆ d → ∃ a' ∉ c, d = insert a' e ∧ ∃ m : ι → ℝ, ∃ t : ℝ, 0 < t ∧
      t • ρ a' = -ρ a + ∑ b ∈ e, m b • ρ b := by
    intro d hd hdne hdsub
    have hcard : d.card = c.card := (HXT6.card_facet h d hd).trans (HXT6.card_facet h c hc).symm
    obtain ⟨a', ha'd, ha'c, hins, -⟩ := F79.Kit.ridge_new c d hcard a ha hdne hdsub
    obtain ⟨ℓ, h1, h0, hneg⟩ := twoSided_of_fan h c hc a ha d hd hdne hdsub
    have hneg := hneg a' ha'd ha'c
    have hs := (HXT6.coordIn_spec h c hcF _ (hspan c hc _ (h.2.1 d (Finset.mem_filter.1 hd).1 a' ha'd))).1
    set m := HXT6.coordIn ρ c (ρ a')
    have hma : ℓ (ρ a') = m a := by
      conv_lhs => rw [hs]
      rw [map_sum, Finset.sum_eq_single a, map_smul, h1, smul_eq_mul, mul_one]
      · intro b hb hba
        rw [map_smul, h0 b (Finset.mem_erase.2 ⟨hba, hb⟩), smul_zero]
      · exact fun h => absurd ha h
    refine ⟨a', ha'c, hins, fun b => (-m a)⁻¹ * m b, (-m a)⁻¹, inv_pos.2 (by linarith), ?_⟩
    conv_lhs => rw [hs, ← Finset.add_sum_erase c _ ha, smul_add, smul_smul, Finset.smul_sum]
    have h2 : (-m a)⁻¹ * m a = -1 := by
      have h3 : m a ≠ 0 := by linarith
      field_simp
    rw [h2, neg_one_smul]
    congr 1
    exact Finset.sum_congr rfl fun b _ => smul_smul _ _ _
  obtain ⟨a1, ha1, hd1, m1, t1, ht1, hm1⟩ := key c' hc' hne hsub
  obtain ⟨a2, ha2, hd2, m2, t2, ht2, hm2⟩ := key d hd hdne hdsub
  have hae : ∀ x ∉ c, x ∉ e := fun x hx hxe => hx (Finset.mem_of_mem_erase hxe)
  let T : ℝ := ∑ b ∈ e, (|m1 b| + |m2 b|)
  have hT : ∀ b ∈ e, |m1 b| + |m2 b| ≤ T := fun b hb =>
    Finset.single_le_sum (f := fun b => |m1 b| + |m2 b|) (fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hb
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun b _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hz := HXT13.coeff_global_unique h hcF' hdF
    (fun b => if b = a1 then t1 else if b ∈ e then T else 0)
    (fun b => if b = a2 then t2 else if b ∈ e then T + m1 b - m2 b else 0)
    (fun b => by split_ifs <;> linarith)
    (fun b => by
      split_ifs with h1 h2
      · exact ht2.le
      · have := hT b h2
        have h3 := neg_abs_le (m1 b)
        have h4 := le_abs_self (m2 b)
        linarith
      · exact le_rfl)
    (fun b hb => by
      rw [hd1, Finset.mem_insert, not_or] at hb
      rw [ite_eq_right hb.1, ite_eq_right hb.2])
    (fun b hb => by
      rw [hd2, Finset.mem_insert, not_or] at hb
      rw [ite_eq_right hb.1, ite_eq_right hb.2])
    (by
      have e1 : ∑ b ∈ c', (if b = a1 then t1 else if b ∈ e then T else 0) • ρ b = -ρ a + ∑ b ∈ e, (T + m1 b) • ρ b := by
        rw [hd1, Finset.sum_insert (hae a1 ha1), ite_eq_left rfl, hm1, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (fun hq : b = a1 => hae a1 ha1 (hq ▸ hb)), ite_eq_left hb, ← add_smul, add_comm]
      have e2 : ∑ b ∈ d, (if b = a2 then t2 else if b ∈ e then T + m1 b - m2 b else 0) • ρ b = -ρ a + ∑ b ∈ e, (T + m1 b) • ρ b := by
        rw [hd2, Finset.sum_insert (hae a2 ha2), ite_eq_left rfl, hm2, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (fun hq : b = a2 => hae a2 ha2 (hq ▸ hb)), ite_eq_left hb, ← add_smul]
        congr 1
        ring
      exact e1.trans e2.symm)
  have h1 := congrFun hz a1
  rw [ite_eq_left rfl, ite_eq_right (hae a1 ha1)] at h1
  by_cases h12 : a1 = a2
  · rw [hd2, hd1, h12]
  · rw [ite_eq_right h12] at h1
    exact absurd h1 ht1.ne'

/-- In a complete simplicial fan in `E` a generic point is covered exactly once. -/
theorem covered_of_fan {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (h : IsCompleteFan E ρ Φ) : CoveredOnce E ρ Φ := by
  classical
  -- a facet and the sum of its rays
  obtain ⟨c, hc, -⟩ := HXT6.ray_lemma h 0 0 E.zero_mem E.zero_mem
  have hcF := (Finset.mem_filter.1 hc).1
  have hp : ∑ b ∈ c, (1 : ℝ) • ρ b ∈ E := Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (h.2.1 c hcF b hb)
  have hin : ∀ d ∈ Φ, ∑ b ∈ c, (1 : ℝ) • ρ b ∈ coneOf ρ d → c ⊆ d := by
    intro d hd hx
    have h1 : ∑ b ∈ c, (1 : ℝ) • ρ b ∈ coneOf ρ (c ∩ d) := by
      rw [← h.2.2.2.1 c hcF d hd]
      exact ⟨⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩, hx⟩
    by_contra hns
    have h2 : c ∩ d ⊂ c := Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h3 => hns (h3 ▸ Finset.inter_subset_right)⟩
    exact F76.Coord.sum_not_mem_coneOf_of_ssubset (h.2.2.1 c hcF) (l := fun _ => 1) (fun _ _ => zero_lt_one) h2 h1
  refine ⟨_, hp, fun d hd s hs hx => ?_, c, ⟨hc, fun _ => 1, fun _ _ => zero_le_one, rfl⟩, ?_⟩
  · have hdF := (Finset.mem_filter.1 hd).1
    have h1 := hin s (h.1.2 d hdF s hs.1) hx
    have h2 := (Finset.mem_filter.1 hc).2 d hdF (h1.trans hs.1)
    exact hs.2 (h2 ▸ h1)
  · rintro d ⟨hd, hx⟩
    exact ((Finset.mem_filter.1 hc).2 d (Finset.mem_filter.1 hd).1 (hin d (Finset.mem_filter.1 hd).1 hx)).symm

/-- **The ridge conditions are exact.** For a complex with rays in `E`: complete simplicial fan if and only if pure of the
right dimension, two facets at each ridge, strictly on opposite sides, and one point covered exactly once. -/
theorem completeFan_iff {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hΦ : IsComplex Φ) (hE : ∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) :
    IsCompleteFan E ρ Φ ↔ PureIn E Φ ∧ RidgeClosed Φ ∧ RidgeTwoSided ρ Φ ∧ CoveredOnce E ρ Φ :=
  ⟨fun h => ⟨HXT6.card_facet h, closed_of_fan h, twoSided_of_fan h, covered_of_fan h⟩,
    fun h => completeFan_of_ridges E ρ Φ hΦ hE h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end Converse

/-! ## 8. The flats without a negative direction: all the gaps are true there -/

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The weight coordinates of a combination of fundamental weights. -/
theorem form_comb {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (c : B → ℝ) (j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, c i • ω i) = c j := by
  rw [map_sum, Finset.sum_eq_single j]
  · rw [map_smul, hω j j, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [map_smul, hω i j, ite_eq_right (Ne.symm hij), smul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Two nonnegative combinations of the weight rays of two chambers that agree have the same coefficients, and the chambers
have the same rays wherever the coefficient is positive. -/
theorem comb_unique (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g1 g2 : W) (p q : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∑ i, p i • CoxeterSystem.geometricRepresentation cs g1 (ω i) = ∑ i, q i • CoxeterSystem.geometricRepresentation cs g2 (ω i)) :
    p = q ∧ ∀ i, 0 < p i → CoxeterSystem.geometricRepresentation cs g1 (ω i) = CoxeterSystem.geometricRepresentation cs g2 (ω i) := by
  have hmap : ∀ (g : W) (c : B → ℝ), ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) =
      CoxeterSystem.geometricRepresentation cs g (∑ i, c i • ω i) := fun g c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
  rw [hmap, hmap] at h
  have hu : CoxeterSystem.geometricRepresentation cs (g2⁻¹ * g1) (∑ i, p i • ω i) = ∑ i, q i • ω i := by
    rw [F16.Glue.geometricRepresentation_mul_apply, h, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hx : (∑ i, p i • ω i) ∈ F9.closedChamber M := fun j => by
    show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, p i • ω i)
    rw [form_comb hω]
    exact hp j
  have hux : CoxeterSystem.geometricRepresentation cs (g2⁻¹ * g1) (∑ i, p i • ω i) = ∑ i, p i • ω i :=
    F9.Glue.eq_of_mem_closedChamber cs hx (fun j => by
      show 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (CoxeterSystem.geometricRepresentation cs (g2⁻¹ * g1) (∑ i, p i • ω i))
      rw [hu, form_comb hω]
      exact hq j)
  refine ⟨funext fun j => ?_, fun i hi => ?_⟩
  · rw [← form_comb hω p j, ← form_comb hω q j, ← hu, hux]
  · have h1 := (F9.Glue.fix_iff_mem_parabolic cs hx (g2⁻¹ * g1)).1 hux
    have h2 : g2⁻¹ * g1 ∈ F9.parabolic cs ({i} : Set B)ᶜ := by
      refine Subgroup.closure_mono (Set.image_mono ?_) h1
      intro j hj
      have h3 : CoxeterMatrix.geometricForm M (simpleRoot j) (∑ i, p i • ω i) = 0 := hj
      rw [form_comb hω] at h3
      rintro rfl
      exact hi.ne' h3
    have h3 : CoxeterSystem.geometricRepresentation cs (g2⁻¹ * g1) (ω i) = ω i :=
      ((F9.Glue.fixer_fundamentalWeights cs hω ({i} : Set B) _).2 h2) i rfl
    rw [F16.Glue.geometricRepresentation_mul_apply] at h3
    have h4 := congrArg (CoxeterSystem.geometricRepresentation cs g2) h3
    rwa [F16.Glue.geometricRepresentation_apply_inv_apply] at h4

theorem star_facts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiStar cs χ ω k ∧ XiStarRays cs χ ω k ∧ XiRealPairs cs χ ω k := by
  obtain ⟨-, -, -, -, -, h96, h97⟩ := F80.Opt9x.hx9x
  refine ⟨F78.xiStar_glue cs hM χ ω hω k hk, ?_, ?_⟩
  · exact h96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  · exact h97 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
      (fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk)
        (HXT41.levIdx_spec cs hM χ) (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) ha hb g g')

/-- In one copy, two vertices of a face with proportional points are equal, and no point is zero. -/
theorem pt_facts (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {s : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k) {v v' : XiVtx B}
    (hv : v ∈ s) (hv' : v' ∈ s) (hh : v.half = v'.half) :
    v.vtx.pt ≠ 0 ∧ ∀ c : ℝ, v'.vtx.pt = c • v.vtx.pt → v = v' := by
  have hker : ∀ g : W, Function.Injective (CoxeterSystem.geometricRepresentation cs g) := fun g x y h => by
    have := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) h
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
  have core : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ g : W, ∀ a ∈ C, ∀ b ∈ C,
      CoxeterSystem.geometricRepresentation cs g (xv χ a) ≠ 0 ∧
        ∀ c : ℝ, CoxeterSystem.geometricRepresentation cs g (xv χ b) = c • CoxeterSystem.geometricRepresentation cs g (xv χ a) → a = b := by
    intro C hC g a ha b hb
    obtain ⟨e, he, rfl⟩ := F79.Kit.exists_enum cs χ hC
    obtain ⟨bb, hbb⟩ := F79.Kit.exists_labelBasis cs hM χ e hC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [← hbb, ← hbb]
    refine ⟨fun h0 => bb.ne_zero i (hker g (h0.trans (map_zero _).symm)), fun c hc => ?_⟩
    rw [← map_smul] at hc
    have h1 := hker g hc
    by_contra hne
    have hij : j ≠ i := fun h => hne (by rw [h])
    have h2 := congrArg (fun x => bb.repr x j) h1
    simp only [Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, smul_zero] at h2
    exact one_ne_zero h2
  unfold Xi at hs
  obtain ⟨f, hf, hsf⟩ := Finset.mem_biUnion.1 hs
  rw [← F76.facets_xi cs χ ω k] at hf
  obtain ⟨C, C', hC, hC', u, r, -, rfl⟩ := (F79.Facets.mem_facets_xi_iff cs χ ω k f).1 hf
  have h1 := Finset.mem_powerset.1 hsf hv
  have h2 := Finset.mem_powerset.1 hsf hv'
  simp only [Finset.mem_union, Finset.mem_image] at h1 h2
  rcases h1 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases h2 with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨h3, h4⟩ := core C hC u a ha b hb
    exact ⟨h3, fun c hc => by rw [h4 c hc]⟩
  · exact (Bool.false_ne_true hh).elim
  · exact (Bool.false_ne_true hh.symm).elim
  · obtain ⟨h3, h4⟩ := core C' hC' (u * r) a ha b hb
    exact ⟨h3, fun c hc => by rw [h4 c hc]⟩

omit [DecidableEq B] in
/-- Subsets of faces are faces. -/
theorem xi_sub (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    {s : Finset (XiVtx B)} (hs : s ∈ Xi cs χ ω k) {t : Finset (XiVtx B)} (hts : t ⊆ s) : t ∈ Xi cs χ ω k :=
  F74.SphPerm.mem_Xi_of_subset cs χ ω k hs hts

/-- An atom of `T(w)` whose points are fixed by `w` is one vertex on a real ray. -/
theorem real_atom (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) {A : Finset (XiVtx B)}
    (hA : A ∈ atoms (Xi cs χ ω k) (xiT χ w)) (hfix : ∀ v ∈ A, CoxeterSystem.geometricRepresentation cs w v.vtx.pt = v.vtx.pt) :
    ∃ v, A = {v} ∧ Real.sin (xiAngle χ k v) = 0 := by
  obtain ⟨hAX, ⟨v, hv⟩, hAT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hA
  have h1 := F16.OrbitApi.mem_of_image_eq hAT hv
  have hray := F74.xiRay_xiT cs χ ω k hk w A hAX v hv
  have h2 := congrArg Prod.fst hray
  have h3 := congrArg Prod.snd hray
  simp only [xiRay, sigmaW, LinearMap.prodMap_apply, LinearMap.neg_apply, map_smul, hfix v hv] at h2 h3
  set v' := xiT χ w v
  have hpt : v'.vtx.pt = (Real.cos (xiAngle χ k v') * Real.cos (xiAngle χ k v) - Real.sin (xiAngle χ k v') * Real.sin (xiAngle χ k v)) • v.vtx.pt := by
    have h4 : v'.vtx.pt = Real.cos (xiAngle χ k v') • (Real.cos (xiAngle χ k v') • v'.vtx.pt) + Real.sin (xiAngle χ k v') • (Real.sin (xiAngle χ k v') • v'.vtx.pt) := by
      rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    rw [h2, h3] at h4
    rw [h4]
    module
  have hhalf : v.half = v'.half := (F74.xiT_half cs χ w v).symm
  obtain ⟨hne, huniq⟩ := pt_facts cs hM χ ω k hAX hv h1 hhalf
  have hvv : v = v' := huniq _ hpt
  refine ⟨v, (hmin {v} (xi_sub cs χ ω k hAX (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    (by rw [Finset.image_singleton]; exact congrArg _ hvv.symm)).symm, ?_⟩
  have h3' : Real.sin (xiAngle χ k v) • v.vtx.pt = -(Real.sin (xiAngle χ k v) • v.vtx.pt) := by
    rw [← hvv, smul_neg] at h3
    exact h3
  have h5 : (2 * Real.sin (xiAngle χ k v)) • v.vtx.pt = 0 := by
    rw [two_mul, add_smul]
    exact add_eq_zero_iff_eq_neg.2 h3'
  have h6 := (smul_eq_zero.1 h5).resolve_right hne
  linarith

end Real

section Axis

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The star facts at the real axis (`emb x = (x, 0)`) or at the imaginary axis (`emb x = (0, x)`): `bv g i` is the one vertex on
the ray `emb (g ω_i)`; the vertices of one chamber form a face; two vertices of a facet on the axis lie in one chamber. -/
structure AxisStar (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)) (bv : W → B → XiVtx B) : Prop where
  inj : Function.Injective emb
  ray : ∀ g i, OnRay (xiRay χ k (bv g i)) (emb (CoxeterSystem.geometricRepresentation cs g (ω i)))
  uniq : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, ∀ g i, OnRay (xiRay χ k v) (emb (CoxeterSystem.geometricRepresentation cs g (ω i))) → v = bv g i
  face : ∀ (g : W) (T : Finset B), T.image (bv g) ∈ Xi cs χ ω k
  pairs : ∀ F ∈ xiFacets cs χ ω k, ∀ u ∈ F, ∀ v ∈ F, (∃ y, xiRay χ k u = emb y) → (∃ y, xiRay χ k v = emb y) →
    ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧ xiRay χ k u = emb (t • CoxeterSystem.geometricRepresentation cs g (ω i)) ∧
      xiRay χ k v = emb (t' • CoxeterSystem.geometricRepresentation cs g (ω j))

/-- What a flat `L` must satisfy for the axis `emb`: the map of `w` fixes `emb L`, the rays with positive coefficient of a point of
`L` lie in `L`, an atom with points in `L` is one vertex on the axis, and the points of the axis vertices over `L` lie in `L`. -/
structure AxisFlat (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)) (w : W) (L : Submodule ℝ (B →₀ ℝ)) : Prop where
  fix : ∀ y ∈ L, sigmaW cs w (emb y) = emb y
  wts : ∀ (g : W) (c : B → ℝ), (∀ i, 0 ≤ c i) → ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L →
    ∀ i, 0 < c i → CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L
  atom : ∀ A ∈ atoms (Xi cs χ ω k) (xiT χ w), (∀ v ∈ A, v.vtx.pt ∈ L) → ∃ v, A = {v} ∧ ∃ y, xiRay χ k v = emb y

/-- The atom on the ray `emb (g ω_i)`. -/
def axAtom (bv : W → B → XiVtx B) (g : W) (i : B) : AtomOf (XiVtx B) := ⟨{bv g i}⟩

omit [Fintype B] [Finite W] in
/-- A weight ray is not zero. -/
theorem weight_ne (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs g (ω i) ≠ 0 := by
  intro hz
  have h11 := congrArg (CoxeterSystem.geometricRepresentation cs g⁻¹) hz
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at h11
  have h12 := hω i i
  rw [h11, map_zero, ite_eq_left rfl] at h12
  exact zero_ne_one h12

/-- Positive multiples of two weight rays that agree belong to one node and have one coefficient. -/
theorem weight_eq (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g g' : W) (i j : B) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : s • CoxeterSystem.geometricRepresentation cs g (ω i) = t • CoxeterSystem.geometricRepresentation cs g' (ω j)) :
    i = j ∧ s = t ∧ CoxeterSystem.geometricRepresentation cs g (ω i) = CoxeterSystem.geometricRepresentation cs g' (ω j) := by
  have hsum : ∀ (g : W) (i : B) (s : ℝ), ∑ m, (Pi.single i s : B → ℝ) m • CoxeterSystem.geometricRepresentation cs g (ω m) =
      s • CoxeterSystem.geometricRepresentation cs g (ω i) := fun g i s => by
    rw [Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, zero_smul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have hnn : ∀ (i : B) (s : ℝ), 0 < s → ∀ m, 0 ≤ (Pi.single i s : B → ℝ) m := fun i s hs m => by
    by_cases hm : m = i
    · subst hm; rw [Pi.single_eq_same]; exact hs.le
    · rw [Pi.single_eq_of_ne hm]
  obtain ⟨h1, h2⟩ := comb_unique cs hω g g' _ _ (hnn i s hs) (hnn j t ht) (by rw [hsum, hsum]; exact h)
  have h3 := congrFun h1 i
  rw [Pi.single_eq_same] at h3
  have hij : i = j := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h3
    exact hs.ne' h3
  subst hij
  rw [Pi.single_eq_same] at h3
  exact ⟨rfl, h3, h2 i (by rw [Pi.single_eq_same]; exact hs)⟩

theorem axAtom_injective (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B}
    (hA : AxisStar cs χ ω k emb bv) (g : W) : Function.Injective (axAtom bv g) := by
  intro i j h
  have h1 : ({bv g i} : Finset (XiVtx B)) = {bv g j} := congrArg AtomOf.val h
  have h2 := Finset.singleton_injective h1
  obtain ⟨s, hs, h3⟩ := hA.ray g i
  obtain ⟨t, ht, h4⟩ := hA.ray g j
  have h5 : emb (t • CoxeterSystem.geometricRepresentation cs g (ω j)) = emb (s • CoxeterSystem.geometricRepresentation cs g (ω i)) := by
    rw [LinearMap.map_smul emb, LinearMap.map_smul emb, ← h4, ← h3, h2]
  exact (weight_eq cs hω g g j i t s ht hs (hA.inj h5)).1.symm

omit [DecidableEq B] in
/-- The ray of `axAtom g i` is a positive multiple of `emb (g ω_i)`. -/
theorem axAtom_ray (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B} (hA : AxisStar cs χ ω k emb bv) (g : W) (i : B) :
    ∃ t : ℝ, 0 < t ∧ orbitSum (xiRay χ k) (axAtom bv g i) = emb (t • CoxeterSystem.geometricRepresentation cs g (ω i)) := by
  obtain ⟨t, ht, h⟩ := hA.ray g i
  refine ⟨t, ht, ?_⟩
  unfold orbitSum axAtom
  rw [Finset.sum_singleton, h, map_smul]

/-- The faces of `T_L` are sets of axis atoms of one chamber. -/
theorem sect_sub_axis (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B} (hX : AxisStar cs χ ω k emb bv) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hF : AxisFlat cs χ ω k emb w L) {s : Finset (AtomOf (XiVtx B))} (hs : s ∈ sect cs χ ω k w L) :
    ∃ g : W, ∀ A ∈ s, ∃ i, A = axAtom bv g i := by
  classical
  unfold sect at hs
  obtain ⟨hsT, hsL⟩ := Finset.mem_filter.1 hs
  obtain ⟨hsa, hsX⟩ := F16.OrbitApi.mem_orbitC_iff.1 hsT
  have hatom : ∀ A ∈ s, ∃ v, A.val = {v} ∧ ∃ y, xiRay χ k v = emb y := by
    intro A hA
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hsa hA)
    exact hF.atom a ha fun v hv => hsL _ hA v hv
  set F0 := s.biUnion AtomOf.val with hF0
  have hax : ∀ v ∈ F0, ∃ y, xiRay χ k v = emb y := by
    intro v hv
    obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨v', h1, h2⟩ := hatom A hA
    rw [h1, Finset.mem_singleton] at hvA
    rw [hvA]; exact h2
  choose! Y hY using hax
  obtain ⟨F, hFm, hsub⟩ := Finset.mem_biUnion.1 hsX
  have hsub := Finset.mem_powerset.1 hsub
  obtain ⟨g, hg⟩ := F76.coxFlag B W M cs ω hω (F0.image Y) (by
    intro y hy y' hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hy'
    obtain ⟨g, i, j, t, t', ht, ht', h1, h2⟩ := hX.pairs F hFm v (hsub hv) v' (hsub hv') ⟨_, hY v hv⟩ ⟨_, hY v' hv'⟩
    exact ⟨g, i, j, t, t', ht, ht', hX.inj ((hY v hv).symm.trans h1), hX.inj ((hY v' hv').symm.trans h2)⟩)
  refine ⟨g, fun A hA => ?_⟩
  obtain ⟨v, h1, -⟩ := hatom A hA
  have hv : v ∈ F0 := Finset.mem_biUnion.2 ⟨A, hA, by rw [h1]; exact Finset.mem_singleton_self v⟩
  obtain ⟨i, t, ht, h3⟩ := hg _ (Finset.mem_image_of_mem _ hv)
  refine ⟨i, ?_⟩
  have h4 : v = bv g i := hX.uniq F hFm v (hsub hv) g i ⟨t, ht, by rw [hY v hv, h3, map_smul]⟩
  cases A with
  | mk val =>
    have h5 : val = {v} := h1
    rw [h5, h4]
    rfl

/-- The axis atoms of one chamber on rays in `L` form a face of `T_L`. -/
theorem axis_mem_sect (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B} (hX : AxisStar cs χ ω k emb bv)
    (hpt : ∀ (v : XiVtx B) (y : B →₀ ℝ), xiRay χ k v = emb y → ∃ c : ℝ, v.vtx.pt = c • y) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hF : AxisFlat cs χ ω k emb w L) (g : W) (T : Finset B)
    (hT : ∀ i ∈ T, CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L) :
    T.image (axAtom bv g) ∈ sect cs χ ω k w L := by
  classical
  have hsing : ∀ i, ({bv g i} : Finset (XiVtx B)) ∈ Xi cs χ ω k := fun i => by
    have := hX.face g {i}
    rwa [Finset.image_singleton] at this
  have hfix : ∀ i ∈ T, xiT χ w (bv g i) = bv g i := by
    intro i hi
    have hsym := F78.xiSym_glue B W M cs hM χ ω hω k hk w
    have h1 : ({xiT χ w (bv g i)} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
      unfold XiSymAt at hsym
      rw [← hsym]
      exact Finset.mem_image.2 ⟨_, hsing i, Finset.image_singleton _ _⟩
    obtain ⟨F, hFm, hsub⟩ := Finset.mem_biUnion.1 h1
    have h2 := Finset.mem_powerset.1 hsub (Finset.mem_singleton_self _)
    refine hX.uniq F hFm _ h2 g i ?_
    obtain ⟨t, ht, h3⟩ := hX.ray g i
    refine ⟨t, ht, ?_⟩
    rw [F74.xiRay_xiT cs χ ω k hk w _ (hsing i) _ (Finset.mem_singleton_self _), h3, map_smul, hF.fix _ (hT i hi)]
  have hpt' : ∀ i ∈ T, (bv g i).vtx.pt ∈ L := by
    intro i hi
    obtain ⟨t, ht, h3⟩ := hX.ray g i
    obtain ⟨c, hc⟩ := hpt (bv g i) _ (h3.trans (map_smul _ _ _).symm)
    rw [hc]
    exact L.smul_mem _ (L.smul_mem _ (hT i hi))
  unfold sect
  refine Finset.mem_filter.2 ⟨F16.OrbitApi.mem_orbitC_iff.2 ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
    refine Finset.mem_map.2 ⟨{bv g i}, F16.OrbitApi.mem_atoms_iff.2 ⟨hsing i, Finset.singleton_nonempty _, ?_, ?_⟩, rfl⟩
    · rw [Finset.image_singleton, hfix i hi]
    · intro t _ hts htne _
      exact (Finset.subset_singleton_iff.1 hts).resolve_left htne.ne_empty
  · have h1 : (T.image (axAtom bv g)).biUnion AtomOf.val = T.image (bv g) := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨A, hA, hv⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
        exact ⟨i, hi, (Finset.mem_singleton.1 hv).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, Finset.mem_singleton_self _⟩
    rw [h1]
    exact hX.face g T
  · intro A hA v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
    have h1 : v = bv g i := Finset.mem_singleton.1 hv
    rw [h1]
    exact hpt' i hi

/-- A combination over a set of axis atoms of one chamber, in the weight rays of the chamber. -/
theorem sum_axis (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B}
    (hX : AxisStar cs χ ω k emb bv) (g : W) (t : B → ℝ)
    (ht : ∀ i, orbitSum (xiRay χ k) (axAtom bv g i) = emb (t i • CoxeterSystem.geometricRepresentation cs g (ω i)))
    (s : Finset (AtomOf (XiVtx B))) (hs : ∀ A ∈ s, ∃ i, A = axAtom bv g i) (l : AtomOf (XiVtx B) → ℝ)
    (hl : ∀ A, A ∉ s → l A = 0) :
    ∑ A ∈ s, l A • orbitSum (xiRay χ k) A =
      emb (∑ i, (l (axAtom bv g i) * t i) • CoxeterSystem.geometricRepresentation cs g (ω i)) := by
  classical
  have h1 : ∑ A ∈ s, l A • orbitSum (xiRay χ k) A = ∑ A ∈ Finset.univ.image (axAtom bv g), l A • orbitSum (xiRay χ k) A := by
    refine Finset.sum_subset ?_ fun A _ hA => by rw [hl A hA, zero_smul]
    intro A hA
    obtain ⟨i, rfl⟩ := hs A hA
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [h1, Finset.sum_image fun i _ j _ h => axAtom_injective cs χ hω k hX g h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ht i, ← map_smul, smul_smul]

/-- **`T_L` is a complete fan in `emb L`** for a flat `L` on an axis. -/
theorem sect_fan_of_axis (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)} {bv : W → B → XiVtx B} (hX : AxisStar cs χ ω k emb bv)
    (hpt : ∀ (v : XiVtx B) (y : B →₀ ℝ), xiRay χ k v = emb y → ∃ c : ℝ, v.vtx.pt = c • y) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hF : AxisFlat cs χ ω k emb w L) :
    IsCompleteFan (L.map emb) (orbitSum (xiRay χ k)) (sect cs χ ω k w L) := by
  classical
  choose t ht0 ht using axAtom_ray cs χ ω k hX
  have hcx : IsComplex (sect cs χ ω k w L) := by
    have h1 := F16.OrbitApi.orbitC_isComplex _ (xiT χ w) (xi_complex cs hM χ ω hω k hk)
    unfold sect
    refine ⟨Finset.mem_filter.2 ⟨h1.1, fun A hA => absurd hA (Finset.notMem_empty A)⟩, fun s hs s' hs' => ?_⟩
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨h1.2 s h2 s' hs', fun A hA => h3 A (hs' hA)⟩
  have key : ∀ c1 ∈ sect cs χ ω k w L, ∀ c2 ∈ sect cs χ ω k w L, ∀ l1 l2 : AtomOf (XiVtx B) → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
      (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
      ∑ a ∈ c1, l1 a • orbitSum (xiRay χ k) a = ∑ a ∈ c2, l2 a • orbitSum (xiRay χ k) a → ∀ A, l1 A ≠ 0 → l2 A = l1 A := by
    intro c1 hc1 c2 hc2 l1 l2 n1 n2 s1 s2 he A hA
    obtain ⟨g1, hg1⟩ := sect_sub_axis cs χ ω hω k hX w L hF hc1
    obtain ⟨g2, hg2⟩ := sect_sub_axis cs χ ω hω k hX w L hF hc2
    rw [sum_axis cs χ hω k hX g1 (t g1) (ht g1) c1 hg1 l1 s1, sum_axis cs χ hω k hX g2 (t g2) (ht g2) c2 hg2 l2 s2] at he
    obtain ⟨h1, h2⟩ := comb_unique cs hω g1 g2 _ _ (fun i => mul_nonneg (n1 _) (ht0 g1 i).le) (fun i => mul_nonneg (n2 _) (ht0 g2 i).le)
      (hX.inj he)
    have hAc : A ∈ c1 := by
      by_contra h
      exact hA (s1 A h)
    obtain ⟨i, rfl⟩ := hg1 A hAc
    have hpos : 0 < l1 (axAtom bv g1 i) * t g1 i := mul_pos (lt_of_le_of_ne (n1 _) (Ne.symm hA)) (ht0 g1 i)
    have h3 := h2 i hpos
    have h4 : bv g1 i = bv g2 i := by
      have h5 := hX.face g1 {i}
      rw [Finset.image_singleton] at h5
      obtain ⟨F, hFm, hsub⟩ := Finset.mem_biUnion.1 h5
      refine hX.uniq F hFm _ (Finset.mem_powerset.1 hsub (Finset.mem_singleton_self _)) g2 i ?_
      rw [← h3]
      exact hX.ray g1 i
    have h6 : axAtom bv g1 i = axAtom bv g2 i := by
      unfold axAtom
      rw [h4]
    have h7 := congrFun h1 i
    have h8 : t g1 i = t g2 i := by
      have h9 := (ht g1 i).symm.trans ((congrArg _ h6).trans (ht g2 i))
      exact (weight_eq cs hω g1 g2 i i _ _ (ht0 g1 i) (ht0 g2 i) (hX.inj h9)).2.1
    beta_reduce at h7
    rw [← h6, ← h8] at h7
    exact (mul_right_cancel₀ (ht0 g1 i).ne' h7).symm
  refine ⟨hcx, fun c hc A hA => ?_, fun c hc => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨g, hg⟩ := sect_sub_axis cs χ ω hω k hX w L hF hc
    obtain ⟨i, rfl⟩ := hg A hA
    have h1 : (bv g i).vtx.pt ∈ L := (Finset.mem_filter.1 hc).2 _ hA _ (Finset.mem_singleton_self _)
    -- the weight ray itself is a multiple of the point
    obtain ⟨s, hs, h2⟩ := hX.ray g i
    obtain ⟨c0, hc0⟩ := hpt (bv g i) _ (h2.trans (map_smul _ _ _).symm)
    have hc1 : c0 ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc0
      have h3 : xiRay χ k (bv g i) = 0 := by
        unfold xiRay
        rw [hc0, smul_zero, smul_zero]
        rfl
      rw [h3, ← map_smul] at h2
      have h4 := hX.inj (h2.symm.trans (map_zero emb).symm)
      exact weight_ne cs hω g i ((smul_eq_zero.1 h4).resolve_left hs.ne')
    have h3 : CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L := by
      have h4 : CoxeterSystem.geometricRepresentation cs g (ω i) = (c0 * s)⁻¹ • (bv g i).vtx.pt := by
        rw [hc0, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc1 hs.ne'), one_smul]
      rw [h4]
      exact L.smul_mem _ h1
    rw [ht g i]
    exact Submodule.mem_map_of_mem (L.smul_mem _ h3)
  · obtain ⟨g, hg⟩ := sect_sub_axis cs χ ω hω k hX w L hF hc
    rw [Fintype.linearIndependent_iff]
    intro a ha A
    obtain ⟨i, hi⟩ := hg A A.2
    let l : AtomOf (XiVtx B) → ℝ := fun A => if h : A ∈ c then a ⟨A, h⟩ else 0
    have h1 : ∑ A ∈ c, l A • orbitSum (xiRay χ k) A = 0 := by
      rw [← ha, ← Finset.sum_coe_sort c]
      exact Finset.sum_congr rfl fun x _ => by simp only [l, x.2, ↓reduceDIte]
    rw [sum_axis cs χ hω k hX g (t g) (ht g) c hg l fun A hA => by simp only [l, hA, ↓reduceDIte]] at h1
    have h2 := hX.inj (h1.trans (map_zero emb).symm)
    have h3 := F76.Chamber.pair_weights cs hω g (fun i => l (axAtom bv g i) * t g i) i
    rw [h2, map_zero, map_zero] at h3
    have h4 : l A = a A := by simp only [l, A.2, ↓reduceDIte, Subtype.coe_eta]
    rw [← h4, hi]
    exact (mul_eq_zero.1 h3.symm).resolve_right (ht0 g i).ne'
  · refine HXT13.coneOf_inter_of_global_unique ?_
    intro c1 hc1 c2 hc2 l1 l2 n1 n2 s1 s2 he
    funext A
    by_cases hA : l1 A = 0
    · by_contra hne
      have h1 := key c2 hc2 c1 hc1 l2 l1 n2 n1 s2 s1 he.symm A (fun h => hne (hA.trans h.symm))
      exact hne h1
    · exact (key c1 hc1 c2 hc2 l1 l2 n1 n2 s1 s2 he A hA).symm
  · obtain ⟨x1, hx1, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨u, hu⟩ := F9.Glue.exists_mem_closedChamber cs x1
    let c : B → ℝ := fun i => CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs u x1)
    have hc : ∀ i, 0 ≤ c i := hu
    have hxc : x1 = ∑ i, c i • CoxeterSystem.geometricRepresentation cs u⁻¹ (ω i) := by
      have h1 := HXT28.coord_form ω hω (CoxeterSystem.geometricRepresentation cs u x1)
      have h2 := congrArg (CoxeterSystem.geometricRepresentation cs u⁻¹) h1
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have hx1' : x1 ∈ L := hx1
    rw [hxc] at hx1'
    let T : Finset B := Finset.univ.filter fun i => 0 < c i
    have hT : ∀ i ∈ T, CoxeterSystem.geometricRepresentation cs u⁻¹ (ω i) ∈ L := fun i hi =>
      hF.wts u⁻¹ c hc hx1' i (Finset.mem_filter.1 hi).2
    have hface := axis_mem_sect cs hM χ ω hω k hk hX hpt w L hF u⁻¹ T hT
    let l : AtomOf (XiVtx B) → ℝ := fun A => ∑ i ∈ T, if A = axAtom bv u⁻¹ i then c i / t u⁻¹ i else 0
    have hl : ∀ i ∈ T, l (axAtom bv u⁻¹ i) = c i / t u⁻¹ i := by
      intro i hi
      show ∑ j ∈ T, _ = _
      rw [Finset.sum_eq_single i, ite_eq_left rfl]
      · intro j _ hj
        exact ite_eq_right fun h => hj (axAtom_injective cs χ hω k hX u⁻¹ h).symm
      · exact fun h => absurd hi h
    refine ⟨_, hface, l, fun A hA => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
      rw [hl i hi]
      exact div_nonneg (hc i) (ht0 _ i).le
    · rw [Finset.sum_image fun i _ j _ h => axAtom_injective cs χ hω k hX u⁻¹ h]
      have h1 : ∀ i ∈ T, l (axAtom bv u⁻¹ i) • orbitSum (xiRay χ k) (axAtom bv u⁻¹ i) =
          emb (c i • CoxeterSystem.geometricRepresentation cs u⁻¹ (ω i)) := by
        intro i hi
        rw [hl i hi, ht, ← map_smul, smul_smul, div_mul_cancel₀ _ (ht0 _ i).ne']
      rw [Finset.sum_congr rfl h1, ← map_sum]
      congr 1
      conv_lhs => rw [hxc]
      refine (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
      refine lt_of_le_of_ne (hc i) fun h => hne ?_
      rw [← h, zero_smul]

/-- The base of the star of a chamber is a face. -/
theorem base_mem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hS : XiStar cs χ ω k) (g : W) (T : Finset B) : T.image (baseVtx cs χ g) ∈ Xi cs χ ω k := by
  have h := (hS g (starFacet cs χ g fun _ => true)).2 ⟨_, rfl⟩
  have h1 : starFacet cs χ g (fun _ => true) ∈ Xi cs χ ω k :=
    Finset.mem_biUnion.2 ⟨_, h.1, Finset.mem_powerset.2 (Finset.Subset.refl _)⟩
  refine xi_sub cs χ ω k h1 (Finset.Subset.trans ?_ h.2)
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  unfold starBase baseVtx
  cases hc : χ.colour i
  · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩)

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- A flat that meets `V-` in `0` lies in `V+`. -/
theorem flat_le_vP (cs : CoxeterSystem M W) (w : W) (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L)
    (h0 : L ⊓ vM cs w = ⊥) : L ≤ vP cs w := by
  obtain ⟨S, hS, hL⟩ := hL
  intro x hx
  obtain ⟨hx2, hxS⟩ := (hL x).1 hx
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx2
  have hqL : q ∈ L := by
    refine (hL q).2 ⟨Submodule.mem_sup_right hq, fun b hb => ?_⟩
    have h1 := hxS b hb
    rw [map_add] at h1
    rcases (hS b hb).2 with ⟨h2, -⟩ | ⟨h2, -⟩
    · rwa [h2 p hp, zero_add] at h1
    · exact h2 q hq
  have h1 : q ∈ L ⊓ vM cs w := ⟨hqL, hq⟩
  rw [h0, Submodule.mem_bot] at h1
  rw [h1, add_zero]
  exact hp

omit [Finite W] in
/-- A root that is zero on a nonnegative combination of the weight rays of a chamber is zero on each ray with positive
coefficient. -/
theorem root_zero_on_rays (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (g : W) (c : B → ℝ)
    (hc : ∀ i, 0 ≤ c i) (b : B →₀ ℝ) (hb : b ∈ F16.roots cs)
    (hx : CoxeterMatrix.geometricForm M b (∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i)) = 0) (i : B) (hi : 0 < c i) :
    CoxeterMatrix.geometricForm M b (CoxeterSystem.geometricRepresentation cs g (ω i)) = 0 := by
  set b' := CoxeterSystem.geometricRepresentation cs g⁻¹ b with hb'
  have hpair : ∀ j, CoxeterMatrix.geometricForm M b (CoxeterSystem.geometricRepresentation cs g (ω j)) = b' j := by
    intro j
    have h2 : CoxeterMatrix.geometricForm M b (CoxeterSystem.geometricRepresentation cs g (ω j)) = CoxeterMatrix.geometricForm M b' (ω j) := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs g b' (ω j), hb', F16.Glue.geometricRepresentation_apply_inv_apply]
    have h3 : b' = ∑ m, b' m • simpleRoot m := by
      ext x
      simp only [simpleRoot, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h2]
    conv_lhs => rw [h3]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, LinearMap.smul_apply, hω j j, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro m _ hm
      rw [map_smul, LinearMap.smul_apply, hω j m, ite_eq_right hm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hsum : ∑ j, c j * b' j = 0 := by
    have h2 := hx
    rw [map_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hpair, smul_eq_mul]
  have hroot : b' ∈ F9.roots cs := by
    obtain ⟨u, m, hu⟩ := hb
    refine ⟨g⁻¹ * u, m, ?_⟩
    rw [hb', ← hu]
    exact F16.Glue.geometricRepresentation_mul_apply cs g⁻¹ u _
  rw [hpair]
  rcases (F9.Glue.root_nonneg_or_nonpos cs b' hroot).1 with h2 | h2
  · have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hc j) (h2 j)).1 hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.1 h3).resolve_left hi.ne'
  · have h3 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hc j) (h2 j)).1 hsum i (Finset.mem_univ i)
    exact (mul_eq_zero.1 h3).resolve_left hi.ne'

/-- If a point of a flat inside `V+` is a nonnegative combination of the weight rays of a chamber, the rays with positive
coefficient lie in the flat. -/
theorem weights_mem_flat (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (hLP : L ≤ vP cs w) (g : W) (c : B → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hx : ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L) (i : B) (hi : 0 < c i) :
    CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L := by
  obtain ⟨S, hS, hL⟩ := hL
  have hfix : ∀ y ∈ vP cs w, CoxeterSystem.geometricRepresentation cs w y = y := fun y hy => by
    rwa [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hy
  have h1 : CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs g (ω i)) =
      CoxeterSystem.geometricRepresentation cs g (ω i) := by
    have h2 := hfix _ (hLP hx)
    rw [map_sum] at h2
    have h3 : ∑ i, c i • CoxeterSystem.geometricRepresentation cs (w * g) (ω i) = ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) := by
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, F16.Glue.geometricRepresentation_mul_apply]
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    exact (comb_unique cs hω (w * g) g c c hc hc h3).2 i hi
  refine (hL _).2 ⟨Submodule.mem_sup_left ?_, fun b hb => ?_⟩
  · rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, h1, sub_self]
  · exact root_zero_on_rays cs ω hω g c hc b (hS b hb).1 (((hL _).1 hx).2 b hb) i hi

/-- The real axis: -/
theorem real_axis (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    AxisStar cs χ ω k (LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ)) (baseVtx cs χ) := by
  obtain ⟨hS, hR, hP⟩ := star_facts cs hM χ ω hω k hk
  have hsin : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, (∃ y, xiRay χ k v = LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ) y) → Real.sin (xiAngle χ k v) = 0 := by
    rintro F hF v hv ⟨y, hy⟩
    have h1 : Real.sin (xiAngle χ k v) • v.vtx.pt = 0 := congrArg Prod.snd hy
    have h2 := (pt_facts cs hM χ ω k (Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_powerset.2 (Finset.Subset.refl F)⟩) hv hv rfl).1
    exact (smul_eq_zero.1 h1).resolve_right h2
  refine ⟨LinearMap.inl_injective, fun g i => (hR g).1 i, fun F hF v hv g i h => (hR g).2.2 F hF v hv i h, base_mem cs χ ω k hS, ?_⟩
  intro F hF u hu v hv h1 h2
  obtain ⟨g, i, j, t, t', ht, ht', h3, h4⟩ := hP F hF u hu v hv (hsin F hF u hu h1) (hsin F hF v hv h2)
  obtain ⟨y, hy⟩ := h1
  obtain ⟨y', hy'⟩ := h2
  refine ⟨g, i, j, t, t', ht, ht', ?_, ?_⟩
  · rw [← h3, hy]; rfl
  · rw [← h4, hy']; rfl

/-- A flat with `L ∩ V- = 0` is a flat on the real axis. -/
theorem real_flat (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (h0 : L ⊓ vM cs w = ⊥) :
    AxisFlat cs χ ω k (LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ)) w L := by
  have hLP := flat_le_vP cs w L hL h0
  have hfix : ∀ y ∈ L, CoxeterSystem.geometricRepresentation cs w y = y := fun y hy => by
    have h1 := hLP hy
    rwa [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1
  refine ⟨fun y hy => ?_, weights_mem_flat cs ω hω w L hL hLP, fun A hA hv => ?_⟩
  · exact Prod.ext (hfix y hy) (show (-CoxeterSystem.geometricRepresentation cs w) 0 = 0 from map_zero _)
  · obtain ⟨v, h1, h2⟩ := real_atom cs hM χ ω k hk w hA fun v hv' => hfix _ (hv v hv')
    refine ⟨v, h1, Real.cos (xiAngle χ k v) • v.vtx.pt, ?_⟩
    refine Prod.ext rfl ?_
    show Real.sin (xiAngle χ k v) • v.vtx.pt = 0
    rw [h2, zero_smul]

omit [DecidableEq B] [Finite W] in
/-- The point of a vertex on the real axis is a multiple of the ray. -/
theorem real_pt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) (y : B →₀ ℝ)
    (h : xiRay χ k v = LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ) y) : ∃ c : ℝ, v.vtx.pt = c • y := by
  have h4 : Real.cos (xiAngle χ k v) • v.vtx.pt = y := congrArg Prod.fst h
  have h5 : Real.sin (xiAngle χ k v) • v.vtx.pt = 0 := congrArg Prod.snd h
  refine ⟨Real.cos (xiAngle χ k v), ?_⟩
  have h7 : v.vtx.pt = Real.cos (xiAngle χ k v) • (Real.cos (xiAngle χ k v) • v.vtx.pt) + Real.sin (xiAngle χ k v) • (Real.sin (xiAngle χ k v) • v.vtx.pt) := by
    rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
  rw [h4, h5, smul_zero, add_zero] at h7
  exact h7

/-- **`T_L` is a complete fan when `L ∩ V- = 0`**: the Coxeter fan restricted to the flat `L`, for every `w`. -/
theorem sect_fan_of_real (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (h0 : L ⊓ vM cs w = ⊥) :
    IsCompleteFan (L.map (LinearMap.inl ℝ (B →₀ ℝ) (B →₀ ℝ))) (orbitSum (xiRay χ k)) (sect cs χ ω k w L) :=
  sect_fan_of_axis cs hM χ ω hω k hk (real_axis cs hM χ ω hω k hk) (real_pt cs χ k) w L (real_flat cs hM χ ω hω k hk w L hL h0)

end Axis

/-! ## 9. The flats without a positive direction -/

section Belt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The middle belt: at a level `m` the labels of the levels `m`, `m + 1` form a cluster, and their vectors `x_a` are half the weight
rays of one chamber `γ`, one for each node. -/
structure Belt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (lab : B → B →₀ ℝ) (γ : W) : Prop where
  clus : IsCluster χ (Finset.univ.image lab)
  pt : ∀ i, xv χ (lab i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs γ (ω i)
  mem : ∀ i, lab i ∈ lev χ m ∨ lab i ∈ lev χ (m + 1)
  all : ∀ a, a ∈ lev χ m ∨ a ∈ lev χ (m + 1) → ∃ i, a = lab i

omit [DecidableEq B] in
theorem lev_shift (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (r : ℕ) {a : B →₀ ℝ} (ha : a ∈ lev χ r) :
    ∀ q, r + 2 * q ≤ χ.order + 1 → CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ q) a ∈ lev χ (r + 2 * q)
  | 0, _ => by
    rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]
    exact ha
  | q + 1, hq => by
    have h1 := lev_shift cs hM χ r ha q (by omega)
    rw [show r + 2 * (q + 1) = (r + 2 * q) + 2 by ring, HXT42.lev_add_two cs hM χ (by omega)]
    rw [← F16.Glue.geometricRepresentation_mul_apply, pow_succ', inv_mul_cancel_left]
    exact h1

omit [Finite W] in
/-- `c_w` fixes the black weights, `c_b` the white ones. -/
theorem prod_fix (cs : CoxeterSystem M W) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) (e : Bool)
    (h : χ.colour i ≠ e) : CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i := by
  rw [HXT42.prod_weight cs χ hω i e, ite_eq_right h]

/-- One step of the rotation on a cluster in low levels. -/
theorem cluster_step (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (l l' : B → B →₀ ℝ)
    (hl : IsCluster χ (Finset.univ.image l)) (h : ∀ i, Rphi χ (l i) = l' i) : IsCluster χ (Finset.univ.image l') := by
  refine (HXT92.isCluster_rot_iff cs hM χ (Finset.univ.image l) (Finset.univ.image l') ?_ ?_).1 hl
  · intro a ha
    exact ((F16.CpfApi.mem_gammaC_iff χ _).1 hl.1).1 ha
  · intro b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, h]

theorem belt_even (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (q : ℕ) (hq : 2 * q + 1 ≤ χ.order + 1) :
    ∃ lab γ, Belt cs χ ω (2 * q) lab γ := by
  let base : B → B →₀ ℝ := fun i => if χ.colour i = true then simpleRoot i else -simpleRoot i
  have hbase : ∀ i, (χ.colour i = false ∧ base i = -simpleRoot i ∧ base i ∈ lev χ 0) ∨ (χ.colour i = true ∧ base i = simpleRoot i ∧ base i ∈ lev χ 1) := by
    intro i
    cases hc : χ.colour i
    · have h1 : base i = -simpleRoot i := by simp only [base, hc]; rfl
      exact Or.inl ⟨rfl, h1, h1 ▸ (HXT97.lev_zero_iff χ _).2 ⟨i, hc, rfl⟩⟩
    · have h1 : base i = simpleRoot i := by simp only [base, hc]; rfl
      refine Or.inr ⟨rfl, h1, h1 ▸ ?_⟩
      rw [HXT96.aux_lev_one χ]
      exact ⟨i, hc, rfl⟩
  have hlev : ∀ p, 2 * p + 1 ≤ χ.order + 1 → ∀ i, (χ.colour i = false ∧ CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (base i) ∈ lev χ (2 * p)) ∨
      (χ.colour i = true ∧ CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (base i) ∈ lev χ (2 * p + 1)) := by
    intro p hp i
    rcases hbase i with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · have h3 := lev_shift cs hM χ 0 h2 p (by omega)
      rw [zero_add] at h3
      exact Or.inl ⟨h1, h3⟩
    · have h3 := lev_shift cs hM χ 1 h2 p (by omega)
      rw [add_comm] at h3
      exact Or.inr ⟨h1, h3⟩
  have hclus : ∀ p, 2 * p + 1 ≤ χ.order + 1 →
      IsCluster χ (Finset.univ.image fun i => CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (base i)) := by
    intro p
    induction p with
    | zero =>
      intro _
      have h1 : (Finset.univ.image fun i => CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ 0) (base i)) =
          HXT45.starCluster χ (fun _ => true) true := by
        unfold HXT45.starCluster
        ext x
        simp only [Finset.mem_image]
        refine exists_congr fun i => and_congr_right fun _ => ?_
        rw [pow_zero, F16.Glue.geometricRepresentation_one_apply]
        simp only [base, ↓reduceIte]
      rw [h1]
      exact ⟨HXT45.starCluster_mem_gammaC cs hM χ _ _, fun D hD hs => (HXT45.starCluster_maximal cs hM χ _ _ hD hs).symm⟩
    | succ p ih =>
      intro hp
      refine cluster_step cs hM χ _ _ (ih (by omega)) fun i => ?_
      have h2 : ∀ r, r + 2 ≤ χ.order + 1 → CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (base i) ∈ lev χ r →
          Rphi χ (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (base i)) =
            CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (p + 1)) (base i) := by
        intro r hr hm
        rw [HXT42.rphi_eq_cox cs hM χ hr hm, ← F16.Glue.geometricRepresentation_mul_apply, pow_succ']
      rcases hlev p (by omega) i with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact h2 _ (by omega) h3
      · exact h2 _ (by omega) h3
  refine ⟨_, (χ.prod true * χ.prod false) ^ q * χ.prod false, hclus q hq, fun i => ?_, fun i => ?_, ?_⟩
  · rw [HXT42.xv_cox_pow, F16.Glue.geometricRepresentation_mul_apply, ← map_smul]
    congr 1
    rcases hbase i with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h2, HXT42.xv_neg_simpleRoot_white cs χ hω h1]
    · rw [h2, HXT42.xv_simpleRoot_black cs χ hω h1, prod_fix cs χ hω i false (by rw [h1]; decide)]
  · rcases hlev q hq i with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro a (ha | ha)
    · obtain ⟨i, h1, h2, -⟩ := HXT42.lev_even cs hM χ hω (by omega) ha
      refine ⟨i, ?_⟩
      rw [h2]
      simp only [base, h1]
      rfl
    · obtain ⟨i, h1, h2, -⟩ := HXT42.lev_odd cs hM χ hω hq ha
      refine ⟨i, ?_⟩
      rw [h2]
      simp only [base, h1]
      rfl

theorem belt_odd (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (q : ℕ) (hq : 2 * q + 2 ≤ χ.order + 1) :
    ∃ lab γ, Belt cs χ ω (2 * q + 1) lab γ := by
  let lab : ℕ → B → B →₀ ℝ := fun p i => if χ.colour i = true
    then CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (simpleRoot i)
    else CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (p + 1)) (-simpleRoot i)
  have hlab : ∀ p i, (χ.colour i = false ∧ lab p i = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (p + 1)) (-simpleRoot i)) ∨
      (χ.colour i = true ∧ lab p i = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ p) (simpleRoot i)) := by
    intro p i
    cases hc : χ.colour i
    · exact Or.inl ⟨rfl, by simp only [lab, hc]; rfl⟩
    · exact Or.inr ⟨rfl, by simp only [lab, hc]; rfl⟩
  have hw : ∀ i, χ.colour i = false → (-simpleRoot i : B →₀ ℝ) ∈ lev χ 0 := fun i hc => (HXT97.lev_zero_iff χ _).2 ⟨i, hc, rfl⟩
  have hb : ∀ i, χ.colour i = true → (simpleRoot i : B →₀ ℝ) ∈ lev χ 1 := fun i hc => by
    rw [HXT96.aux_lev_one χ]
    exact ⟨i, hc, rfl⟩
  have hlev : ∀ p, 2 * p + 2 ≤ χ.order + 1 → ∀ i, (χ.colour i = true ∧ lab p i ∈ lev χ (2 * p + 1)) ∨ (χ.colour i = false ∧ lab p i ∈ lev χ (2 * p + 1 + 1)) := by
    intro p hp i
    rcases hlab p i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := lev_shift cs hM χ 0 (hw i h1) (p + 1) (by omega)
      rw [show 0 + 2 * (p + 1) = 2 * p + 1 + 1 by ring] at h3
      exact Or.inr ⟨h1, h2 ▸ h3⟩
    · have h3 := lev_shift cs hM χ 1 (hb i h1) p (by omega)
      rw [add_comm] at h3
      exact Or.inl ⟨h1, h2 ▸ h3⟩
  have hclus : ∀ p, 2 * p + 2 ≤ χ.order + 1 → IsCluster χ (Finset.univ.image (lab p)) := by
    intro p
    induction p with
    | zero =>
      intro h0
      have h1 : IsCluster χ (Finset.univ.image fun i : B => (-simpleRoot i : B →₀ ℝ)) := by
        have h2 : (Finset.univ.image fun i : B => (-simpleRoot i : B →₀ ℝ)) = HXT45.starCluster χ (fun _ => false) true := by
          unfold HXT45.starCluster
          ext x
          simp only [Finset.mem_image]
          refine exists_congr fun i => and_congr_right fun _ => ?_
          simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
        rw [h2]
        exact ⟨HXT45.starCluster_mem_gammaC cs hM χ _ _, fun D hD hs => (HXT45.starCluster_maximal cs hM χ _ _ hD hs).symm⟩
      refine cluster_step cs hM χ _ _ h1 fun i => ?_
      rcases hlab 0 i with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h4, HXT42.rphi_eq_cox cs hM χ (by omega) (hw i h3), zero_add, pow_one]
      · rw [h4, pow_zero, F16.Glue.geometricRepresentation_one_apply]
        unfold Rphi
        split_ifs with h5 h6
        · exact neg_neg _
        · exact neg_neg _
        · exact absurd ⟨i, h3, rfl⟩ h6
    | succ p ih =>
      intro hp
      refine cluster_step cs hM χ _ _ (ih (by omega)) fun i => ?_
      have h2 : Rphi χ (lab p i) = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lab p i) := by
        rcases hlev p (by omega) i with ⟨-, h3⟩ | ⟨-, h3⟩
        · exact HXT42.rphi_eq_cox cs hM χ (by omega) h3
        · exact HXT42.rphi_eq_cox cs hM χ (by omega) h3
      rw [h2]
      rcases hlab p i with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hlab (p + 1) i with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [h4, h6, ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ']
      · rw [h3] at h5; exact absurd h5 (by decide)
      · rw [h3] at h5; exact absurd h5 (by decide)
      · rw [h4, h6, ← F16.Glue.geometricRepresentation_mul_apply, ← pow_succ']
  refine ⟨lab q, (χ.prod true * χ.prod false) ^ q, hclus q hq, fun i => ?_, fun i => ?_, ?_⟩
  · rcases hlab q i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, HXT42.xv_cox_pow, HXT42.xv_neg_simpleRoot_white cs χ hω h1, map_smul, pow_succ, F16.Glue.geometricRepresentation_mul_apply,
        ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false)]
      have h3 : χ.prod true * χ.prod false * χ.prod false = χ.prod true := by
        rw [mul_assoc, F39.SxSign.prod_mul_self cs χ, mul_one]
      rw [h3, prod_fix cs χ hω i true (by rw [h1]; decide)]
    · rw [h2, HXT42.xv_cox_pow, HXT42.xv_simpleRoot_black cs χ hω h1, map_smul]
  · rcases hlev q hq i with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro a (ha | ha)
    · obtain ⟨i, h1, h2, -⟩ := HXT42.lev_odd cs hM χ hω (by omega) ha
      refine ⟨i, ?_⟩
      rw [h2]
      simp only [lab, h1]
      rfl
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring] at ha
      obtain ⟨i, h1, h2, -⟩ := HXT42.lev_even cs hM χ hω (by omega) ha
      refine ⟨i, ?_⟩
      rw [h2]
      simp only [lab, h1]
      rfl

/-- The middle belt exists at `m = h / 2` when `h` is even. -/
theorem belt_mid (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (m : ℕ) (hm : χ.order = 2 * m) : ∃ lab γ, Belt cs χ ω m lab γ := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · exact belt_even cs hM χ hω q (by omega)
  · exact belt_odd cs hM χ hω q (by omega)

end Belt

section Imag

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The vertex on the ray `i g ω_i`, from the middle belt. -/
noncomputable def imVtx {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (lab : B → B →₀ ℝ) (g : W) (i : B) : XiVtx B :=
  open Classical in ⟨decide (lab i ∈ lev χ m), ⟨lab i, (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω i)⟩⟩

/-- The angle of a vertex of a facet, by its level, and its point. -/
theorem vtx_data (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k)
    {v : XiVtx B} (hv : v ∈ F) :
    levIdx χ v.vtx.root ≤ χ.order + 1 ∧ v.vtx.root ∈ lev χ (levIdx χ v.vtx.root) ∧
      xiAngle χ k v = Real.pi * ((levIdx χ v.vtx.root : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2) ∧ v.vtx.pt ≠ 0 := by
  have hX : F ∈ Xi cs χ ω k := Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_powerset.2 (Finset.Subset.refl F)⟩
  have h1 := ((F44.Vert.mem_verts_cpf cs χ v.vtx).1 (F74.Def.mem_verts_of_mem_Xi cs χ ω k hX hv)).1
  obtain ⟨h2, h3⟩ := HXT41.levIdx_spec cs hM χ h1
  refine ⟨h2, h3, ?_, (pt_facts cs hM χ ω k hX hv hv rfl).1⟩
  unfold xiAngle
  rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ h1]
  unfold HXT41.kDec
  rw [ZMod.val_natCast_of_lt (by omega)]

/-- On the imaginary axis the level is `m` in `X-` and `m + 1` in `X+`, `h = 2 m`, and the sine is `1`; for odd `h` there is no such
vertex. -/
theorem imag_level (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k)
    {v : XiVtx B} (hv : v ∈ F) (hcos : Real.cos (xiAngle χ k v) • v.vtx.pt = 0) :
    2 * (levIdx χ v.vtx.root + (if v.half then 1 else 0)) = χ.order + 2 ∧ Real.sin (xiAngle χ k v) = 1 := by
  obtain ⟨h1, -, h3, h4⟩ := vtx_data cs hM χ ω k hk hF hv
  have hc := (smul_eq_zero.1 hcos).resolve_right h4
  have hN : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  set n : ℕ := levIdx χ v.vtx.root + (if v.half then 1 else 0) with hn
  have hnc : (levIdx χ v.vtx.root : ℝ) + (if v.half then 1 else 0) = (n : ℝ) := by
    rw [hn]; cases v.half <;> simp
  have hnle : n ≤ χ.order + 2 := by
    rw [hn]; cases v.half <;> simp <;> omega
  rw [hnc] at h3
  have h5 : xiAngle χ k v = Real.pi / 2 := by
    refine Real.injOn_cos ⟨?_, ?_⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ (by rw [hc, Real.cos_pi_div_two])
    · rw [h3]; positivity
    · rw [h3, div_le_iff₀ hN]
      have : (n : ℝ) ≤ (χ.order : ℝ) + 2 := by exact_mod_cast hnle
      exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
  refine ⟨?_, by rw [h5, Real.sin_pi_div_two]⟩
  rw [h3, div_eq_div_iff hN.ne' two_ne_zero] at h5
  have h6 : (n : ℝ) * 2 = (χ.order : ℝ) + 2 := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
  have h7 : n * 2 = χ.order + 2 := by exact_mod_cast h6
  omega

/-- The two halves of a facet with their sheets. -/
theorem facet_data (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) :
    ∃ (f f' : Finset (B →₀ ℝ)) (u u' : W), f ⊆ aPos cs ∧ f' ⊆ aPos cs ∧
      (∀ v : XiVtx B, v ∈ F ↔
        (v.half = false ∧ v.vtx.root ∈ f ∧ v.vtx.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.vtx.root)) ∨
          (v.half = true ∧ v.vtx.root ∈ f' ∧ v.vtx.pt = CoxeterSystem.geometricRepresentation cs u' (xv χ v.vtx.root))) ∧
      ∀ a ∈ f, ∀ b ∈ f', mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩ := by
  unfold xiFacets at hF
  obtain ⟨⟨s1, s2⟩, hp, rfl⟩ := Finset.mem_image.1 hF
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨h1, h2⟩, hadj⟩ := hp
  obtain ⟨C, hC, u, rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s1).1 h1
  obtain ⟨C', hC', u', rfl⟩ := (F74.Act.mem_facets_cpf_iff cs χ s2).1 h2
  refine ⟨C, C', u, u', ((F16.CpfApi.mem_gammaC_iff χ _).1 hC.1).1, ((F16.CpfApi.mem_gammaC_iff χ _).1 hC'.1).1, fun v => ?_, ?_⟩
  · obtain ⟨half, root, pt⟩ := v
    simp only [Finset.mem_union, Finset.mem_image, exists_exists_and_eq_and, XiVtx.mk.injEq, CPFVtx.mk.injEq]
    constructor
    · rintro (⟨a, ha, rfl, rfl, rfl⟩ | ⟨a, ha, rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, ha, rfl⟩
      · exact Or.inr ⟨rfl, ha, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨root, h2, h1.symm, rfl, h3.symm⟩
      · exact Or.inr ⟨root, h2, h1.symm, rfl, h3.symm⟩
  · intro a ha b hb
    exact hadj _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)

/-- The imaginary axis for even `h`. -/
theorem imag_axis (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (m : ℕ) (hm : χ.order = 2 * m) (lab : B → B →₀ ℝ) (γ : W) (hB : Belt cs χ ω m lab γ) :
    AxisStar cs χ ω k (LinearMap.inr ℝ (B →₀ ℝ) (B →₀ ℝ)) (imVtx χ ω m lab) := by
  classical
  have hidx : ∀ p, p ≤ χ.order + 1 → ∀ a, a ∈ lev χ p → levIdx χ a = p := fun p hp a ha => HXT41.levIdx_eq cs hM χ hp ha
  have hlevb : ∀ i, (lab i ∈ lev χ m ∧ levIdx χ (lab i) = m) ∨ (lab i ∉ lev χ m ∧ levIdx χ (lab i) = m + 1) := by
    intro i
    by_cases h : lab i ∈ lev χ m
    · exact Or.inl ⟨h, hidx m (by omega) _ h⟩
    · exact Or.inr ⟨h, hidx (m + 1) (by omega) _ ((hB.mem i).resolve_left h)⟩
  -- a facet that holds the vertices of one chamber
  have hface : ∀ g, ∃ F ∈ facets (Xi cs χ ω k), ∀ i, imVtx χ ω m lab g i ∈ F := by
    intro g
    have hadj : SheetAdj cs χ ω k (Finset.univ.image lab) (Finset.univ.image lab) 1 := by
      intro a ha b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
      have hap : ∀ i, lab i ∈ aPos cs := fun i => ((F16.CpfApi.mem_gammaC_iff χ _).1 hB.clus.1).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h1 := (HXT43.mixedAdj_iff cs χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ)
        (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω) (hap i) (hap j) 1 1).2 ⟨1, rfl, by
          have h2 : ¬ (HXT43.levIdx χ (lab j) + 2 ≤ HXT43.levIdx χ (lab i)) := by
            show ¬ (levIdx χ (lab j) + 2 ≤ levIdx χ (lab i))
            rcases hlevb i with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rcases hlevb j with ⟨-, h4⟩ | ⟨-, h4⟩ <;> omega
          rw [ite_eq_right h2, pow_zero, F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]⟩
      rwa [F16.Glue.geometricRepresentation_one_apply cs (xv χ (lab i))] at h1
    refine ⟨_, (F79.Facets.mem_facets_xi_iff cs χ ω k _).2 ⟨_, _, hB.clus, hB.clus, g * γ⁻¹, 1, hadj, rfl⟩, fun i => ?_⟩
    have hp : (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω i) = CoxeterSystem.geometricRepresentation cs (g * γ⁻¹) (xv χ (lab i)) := by
      rw [hB.pt i, map_smul, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
    rcases hlevb i with ⟨h, -⟩ | ⟨h, -⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨lab i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩)
      simp only [imVtx, h, decide_true, mul_one, hp]
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨lab i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩)
      simp only [imVtx, h, decide_false, hp]
  have hinr : ∀ v : XiVtx B, (∃ y, xiRay χ k v = LinearMap.inr ℝ (B →₀ ℝ) (B →₀ ℝ) y) → Real.cos (xiAngle χ k v) • v.vtx.pt = 0 :=
    fun v ⟨y, hy⟩ => congrArg Prod.fst hy
  have hray : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, Real.cos (xiAngle χ k v) • v.vtx.pt = 0 → xiRay χ k v = LinearMap.inr ℝ (B →₀ ℝ) (B →₀ ℝ) v.vtx.pt := by
    intro F hF v hv hc
    refine Prod.ext hc ?_
    show Real.sin (xiAngle χ k v) • v.vtx.pt = v.vtx.pt
    rw [(imag_level cs hM χ ω k hk hF hv hc).2, one_smul]
  -- the label of an imaginary vertex
  have hlab : ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, Real.cos (xiAngle χ k v) • v.vtx.pt = 0 → ∃ j, v.vtx.root = lab j ∧ v.half = decide (lab j ∈ lev χ m) := by
    intro F hF v hv hc
    have h1 := (imag_level cs hM χ ω k hk hF hv hc).1
    obtain ⟨-, h2, -, -⟩ := vtx_data cs hM χ ω k hk hF hv
    cases hh : v.half
    · rw [hh] at h1
      have h3 : levIdx χ v.vtx.root = m + 1 := by simp at h1; omega
      rw [h3] at h2
      obtain ⟨j, hj⟩ := hB.all _ (Or.inr h2)
      refine ⟨j, hj, ?_⟩
      rcases hlevb j with ⟨-, h4⟩ | ⟨h4, -⟩
      · rw [hj, h4] at h3; omega
      · simp only [h4, decide_false]
    · rw [hh] at h1
      have h3 : levIdx χ v.vtx.root = m := by simp at h1; omega
      rw [h3] at h2
      obtain ⟨j, hj⟩ := hB.all _ (Or.inl h2)
      refine ⟨j, hj, ?_⟩
      simp only [← hj, h2, decide_true]
  refine ⟨LinearMap.inr_injective, fun g i => ?_, fun F hF v hv g i h => ?_, fun g T => ?_, fun F hF u hu v hv h1 h2 => ?_⟩
  · -- the ray
    obtain ⟨F, hF, h1⟩ := hface g
    rw [F76.facets_xi cs χ ω k] at hF
    obtain ⟨-, -, h3, -⟩ := vtx_data cs hM χ ω k hk hF (h1 i)
    have h4 : (levIdx χ (imVtx χ ω m lab g i).vtx.root : ℝ) + (if (imVtx χ ω m lab g i).half then 1 else 0) = (m : ℝ) + 1 := by
      have e1 : (imVtx χ ω m lab g i).vtx.root = lab i := rfl
      have e2 : (imVtx χ ω m lab g i).half = decide (lab i ∈ lev χ m) := by simp only [imVtx]
      rw [e1, e2]
      rcases hlevb i with ⟨h, h5⟩ | ⟨h, h5⟩
      · simp only [h, h5, decide_true, ↓reduceIte]
      · simp only [h, h5, decide_false, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
    have h5 : xiAngle χ k (imVtx χ ω m lab g i) = Real.pi / 2 := by
      rw [h3, h4, hm]
      push_cast
      have : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
    refine ⟨1 / 2, by norm_num, ?_⟩
    unfold xiRay
    rw [h5, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul]
    refine Prod.ext ?_ rfl
    exact (smul_zero _).symm
  · -- uniqueness
    obtain ⟨t, ht, h1⟩ := h
    rw [← map_smul] at h1
    have hc := hinr v ⟨_, h1⟩
    obtain ⟨j, h2, h3⟩ := hlab F hF v hv hc
    have h4 := LinearMap.inr_injective ((hray F hF v hv hc).symm.trans h1)
    obtain ⟨-, u, h5⟩ := (F44.Vert.mem_verts_cpf cs χ v.vtx).1 (F74.Def.mem_verts_of_mem_Xi cs χ ω k
      (Finset.mem_biUnion.2 ⟨F, hF, Finset.mem_powerset.2 (Finset.Subset.refl F)⟩) hv)
    rw [h2, hB.pt j, map_smul, ← F16.Glue.geometricRepresentation_mul_apply] at h5
    obtain ⟨h6, h7, h8⟩ := weight_eq cs hω (u * γ) g j i (1 / 2) t (by norm_num) ht (h5.symm.trans h4)
    subst h6
    have h9 : v.vtx.pt = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω j) := by rw [h5, h8]
    cases v with
    | mk half vtx =>
      cases vtx with
      | mk root pt =>
        simp only [imVtx]
        have e1 : root = lab j := h2
        have e2 : half = decide (lab j ∈ lev χ m) := h3
        have e3 : pt = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω j) := h9
        rw [e1, e2, e3]
  · -- faces
    obtain ⟨F, hF, h1⟩ := hface g
    refine xi_sub cs χ ω k (Finset.mem_filter.1 hF).1 fun v hv => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    exact h1 i
  · -- pairs
    have hcu := hinr u h1
    have hcv := hinr v h2
    rw [hray F hF u hu hcu, hray F hF v hv hcv]
    obtain ⟨i, hi1, hi2⟩ := hlab F hF u hu hcu
    obtain ⟨j, hj1, hj2⟩ := hlab F hF v hv hcv
    obtain ⟨f, f', w, w', hf, hf', hmem, hadj⟩ := facet_data cs χ ω k hF
    have hhalf : (1 / 2 : ℝ) > 0 := by norm_num
    have hsame : ∀ z : W, ∀ i, CoxeterSystem.geometricRepresentation cs z (xv χ (lab i)) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (z * γ) (ω i) := by
      intro z i
      rw [hB.pt i, map_smul, ← F16.Glue.geometricRepresentation_mul_apply]
    have hopp : ∀ a b : CPFVtx B, a.root ∈ aPos cs → b.root ∈ aPos cs → levIdx χ a.root = m + 1 → levIdx χ b.root = m → mixedAdj cs χ ω k a b →
        ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧ a.pt = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
          b.pt = t' • CoxeterSystem.geometricRepresentation cs g (ω j) := by
      rintro a b ha hb hla hlb ⟨g, i, j, t, s, ht, hs, h3, h4⟩
      have hdk : absDk χ k a b = 0 := by
        have hkd := HXT41.eq_kDec_of_isDecoration cs hM χ hk
        unfold absDk
        rw [hkd _ ha, hkd _ hb]
        unfold HXT41.kDec
        rw [hla, hlb]
        push_cast
        rw [sub_self, ZMod.val_zero]
        exact Nat.zero_min _
      rw [hdk] at h4
      have hback : ∀ y z : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs g y = z → y = CoxeterSystem.geometricRepresentation cs g⁻¹ z := by
        rintro y z rfl
        rw [F16.Glue.geometricRepresentation_inv_apply_apply]
      refine ⟨g⁻¹, i, j, t, s, ht, hs, ?_, ?_⟩
      · rw [hback _ _ h3, map_smul]
      · rw [hback _ _ h4, map_smul]
        have h5 : altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (0 - 2) = 1 := rfl
        rw [h5, F16.Glue.geometricRepresentation_one_apply]
    have hlu := (imag_level cs hM χ ω k hk hF hu hcu).1
    have hlv := (imag_level cs hM χ ω k hk hF hv hcv).1
    rcases (hmem u).1 hu with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases (hmem v).1 hv with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · refine ⟨w * γ, i, j, 1 / 2, 1 / 2, hhalf, hhalf, ?_, ?_⟩
      · rw [a3, hi1, hsame]
      · rw [b3, hj1, hsame]
    · have h3 := hadj _ a2 _ b2
      rw [← a3, ← b3] at h3
      rw [a1] at hlu; rw [b1] at hlv
      obtain ⟨g, i', j', t, t', ht, ht', h4, h5⟩ := hopp u.vtx v.vtx (hf a2) (hf' b2) (by simp at hlu; omega) (by simp at hlv; omega) h3
      exact ⟨g, i', j', t, t', ht, ht', by rw [h4], by rw [h5]⟩
    · have h3 := hadj _ b2 _ a2
      rw [← a3, ← b3] at h3
      rw [a1] at hlu; rw [b1] at hlv
      obtain ⟨g, i', j', t, t', ht, ht', h4, h5⟩ := hopp v.vtx u.vtx (hf b2) (hf' a2) (by simp at hlv; omega) (by simp at hlu; omega) h3
      exact ⟨g, j', i', t', t, ht', ht, by rw [h5], by rw [h4]⟩
    · refine ⟨w' * γ, i, j, 1 / 2, 1 / 2, hhalf, hhalf, ?_, ?_⟩
      · rw [a3, hi1, hsame]
      · rw [b3, hj1, hsame]

end Imag

section Neg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- A flat that meets `V+` in `0` lies in `V-`. -/
theorem flat_le_vM (cs : CoxeterSystem M W) (w : W) (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L)
    (h0 : L ⊓ vP cs w = ⊥) : L ≤ vM cs w := by
  obtain ⟨S, hS, hL⟩ := hL
  intro x hx
  obtain ⟨hx2, hxS⟩ := (hL x).1 hx
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx2
  have hpL : p ∈ L := by
    refine (hL p).2 ⟨Submodule.mem_sup_left hp, fun b hb => ?_⟩
    have h1 := hxS b hb
    rw [map_add] at h1
    rcases (hS b hb).2 with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact h2 p hp
    · rwa [h2 q hq, add_zero] at h1
  have h1 : p ∈ L ⊓ vP cs w := ⟨hpL, hp⟩
  rw [h0, Submodule.mem_bot] at h1
  rw [h1, zero_add]
  exact hq

omit [Fintype B] [DecidableEq B] [Finite W] in

theorem mem_vTwo_iff (cs : CoxeterSystem M W) (w : W) (x : B →₀ ℝ) :
    x ∈ vP cs w ⊔ vM cs w ↔ CoxeterSystem.geometricRepresentation cs (w * w) x = x := by
  have hP : ∀ y, y ∈ vP cs w ↔ CoxeterSystem.geometricRepresentation cs w y = y := fun y => by
    rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have hM : ∀ y, y ∈ vM cs w ↔ CoxeterSystem.geometricRepresentation cs w y = -y := fun y => by
    rw [vM, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]
  rw [F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, map_add, (hP p).1 hp, (hP p).1 hp, (hM q).1 hq, map_neg, (hM q).1 hq, neg_neg]
  · intro h
    refine Submodule.mem_sup.2 ⟨(1 / 2 : ℝ) • (x + CoxeterSystem.geometricRepresentation cs w x), ?_, (1 / 2 : ℝ) • (x - CoxeterSystem.geometricRepresentation cs w x), ?_, ?_⟩
    · rw [hP, map_smul, map_add, h, add_comm]
    · rw [hM, map_smul, map_sub, h, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
      norm_num

/-- In every flat: if a point is a nonnegative combination of the weight rays of a chamber, the rays with positive coefficient lie
in the flat. -/
theorem weights_mem_any_flat (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (g : W) (c : B → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hx : ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L) (i : B) (hi : 0 < c i) :
    CoxeterSystem.geometricRepresentation cs g (ω i) ∈ L := by
  -- `L` is a flat of `w²` that lies in its fixed space
  obtain ⟨S, hS, hL'⟩ := hL
  have hP : ∀ y, y ∈ vP cs (w * w) ↔ CoxeterSystem.geometricRepresentation cs (w * w) y = y := fun y => by
    rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have h1 : CoxeterSystem.geometricRepresentation cs (w * w) (CoxeterSystem.geometricRepresentation cs g (ω i)) =
      CoxeterSystem.geometricRepresentation cs g (ω i) := by
    have h2 := (mem_vTwo_iff cs w _).1 ((hL' _).1 hx).1
    rw [map_sum] at h2
    have h3 : ∑ i, c i • CoxeterSystem.geometricRepresentation cs (w * w * g) (ω i) = ∑ i, c i • CoxeterSystem.geometricRepresentation cs g (ω i) := by
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, F16.Glue.geometricRepresentation_mul_apply cs (w * w) g]
    rw [← F16.Glue.geometricRepresentation_mul_apply cs (w * w) g]
    exact (comb_unique cs hω (w * w * g) g c c hc hc h3).2 i hi
  refine (hL' _).2 ⟨(mem_vTwo_iff cs w _).2 h1, fun b hb => ?_⟩
  exact root_zero_on_rays cs ω hω g c hc b (hS b hb).1 (((hL' _).1 hx).2 b hb) i hi

/-- An atom of `T(w)` whose points are negated by `w` is one vertex on the imaginary axis. -/
theorem imag_atom (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) {A : Finset (XiVtx B)}
    (hA : A ∈ atoms (Xi cs χ ω k) (xiT χ w)) (hneg : ∀ v ∈ A, CoxeterSystem.geometricRepresentation cs w v.vtx.pt = -v.vtx.pt) :
    ∃ v, A = {v} ∧ Real.cos (xiAngle χ k v) = 0 := by
  obtain ⟨hAX, ⟨v, hv⟩, hAT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hA
  have h1 := F16.OrbitApi.mem_of_image_eq hAT hv
  have hray := F74.xiRay_xiT cs χ ω k hk w A hAX v hv
  have h2 := congrArg Prod.fst hray
  have h3 := congrArg Prod.snd hray
  simp only [xiRay, sigmaW, LinearMap.prodMap_apply, LinearMap.neg_apply, map_smul, hneg v hv, neg_neg, smul_neg] at h2 h3
  set v' := xiT χ w v
  have hpt : v'.vtx.pt = (-(Real.cos (xiAngle χ k v') * Real.cos (xiAngle χ k v)) + Real.sin (xiAngle χ k v') * Real.sin (xiAngle χ k v)) • v.vtx.pt := by
    have h4 : v'.vtx.pt = Real.cos (xiAngle χ k v') • (Real.cos (xiAngle χ k v') • v'.vtx.pt) + Real.sin (xiAngle χ k v') • (Real.sin (xiAngle χ k v') • v'.vtx.pt) := by
      rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
    rw [h2, h3] at h4
    rw [h4]
    module
  have hhalf : v.half = v'.half := (F74.xiT_half cs χ w v).symm
  obtain ⟨hne, huniq⟩ := pt_facts cs hM χ ω k hAX hv h1 hhalf
  have hvv : v = v' := huniq _ hpt
  refine ⟨v, (hmin {v} (xi_sub cs χ ω k hAX (Finset.singleton_subset_iff.2 hv)) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    (by rw [Finset.image_singleton]; exact congrArg _ hvv.symm)).symm, ?_⟩
  have h3' : Real.cos (xiAngle χ k v) • v.vtx.pt = -(Real.cos (xiAngle χ k v) • v.vtx.pt) := by
    rw [← hvv] at h2
    exact h2
  have h5 : (2 * Real.cos (xiAngle χ k v)) • v.vtx.pt = 0 := by
    rw [two_mul, add_smul]
    exact add_eq_zero_iff_eq_neg.2 h3'
  have h6 := (smul_eq_zero.1 h5).resolve_right hne
  linarith

/-- For odd `h` no weight ray is the negative of a weight ray of the same node. -/
theorem no_neg_of_odd (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (q : ℕ) (hq : χ.order + 1 = 2 * q) (u : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs u (ω i) ≠ -ω i := by
  -- each node has a partner of the other colour whose orbit holds the negative ray
  have hpart : ∃ j, χ.colour j ≠ χ.colour i ∧ ∃ z : W, CoxeterSystem.geometricRepresentation cs z (ω j) = -ω i := by
    cases hc : χ.colour i
    · -- white: rotate `-α_i` to the last level
      have h1 := lev_shift cs hM χ 0 ((HXT97.lev_zero_iff χ (-simpleRoot i)).2 ⟨i, hc, rfl⟩) q (by omega)
      rw [zero_add, ← hq, HXT97.lev_top_iff cs hM χ] at h1
      obtain ⟨j, hj, h2⟩ := h1
      refine ⟨j, by rw [hj]; decide, ((χ.prod true * χ.prod false) ^ q * χ.prod false)⁻¹, ?_⟩
      have h3 := congrArg (xv χ) h2
      rw [HXT42.xv_cox_pow, HXT42.xv_neg_simpleRoot_white cs χ hω hc, HXT97.xv_neg_black cs χ hω hj, map_smul,
        ← F16.Glue.geometricRepresentation_mul_apply, ← smul_neg] at h3
      have h4 := smul_right_injective (B →₀ ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) h3
      have h5 : ω j = CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ q * χ.prod false) (-ω i) := by
        rw [map_neg, h4, neg_neg]
      rw [h5, F16.Glue.geometricRepresentation_inv_apply_apply]
    · -- black: `-α_i` is in the last level
      have h1 : (-simpleRoot i : B →₀ ℝ) ∈ lev χ (2 * q) := by
        rw [← hq]
        exact (HXT97.lev_top_iff cs hM χ _).2 ⟨i, hc, rfl⟩
      obtain ⟨j, hj, -, h3⟩ := HXT42.lev_even cs hM χ hω (by omega) h1
      refine ⟨j, by rw [hj]; decide, (χ.prod true * χ.prod false) ^ q * χ.prod false, ?_⟩
      rw [HXT97.xv_neg_black cs χ hω hc, ← smul_neg] at h3
      exact (smul_right_injective (B →₀ ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) h3).symm
  obtain ⟨j, hj, z, hz⟩ := hpart
  intro hu
  have h1 := weight_eq cs hω u z i j 1 1 one_pos one_pos (by rw [one_smul, one_smul, hu, hz])
  exact hj (by rw [h1.1])

/-- **`T_L` is a complete fan when `L ∩ V+ = 0`**, for every `w`: the Coxeter fan of `L` on the imaginary axis. -/
theorem sect_fan_of_neg (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (h0 : L ⊓ vP cs w = ⊥) :
    IsCompleteFan (L.map (LinearMap.inr ℝ (B →₀ ℝ) (B →₀ ℝ))) (orbitSum (xiRay χ k)) (sect cs χ ω k w L) := by
  classical
  have hLM := flat_le_vM cs w L hL h0
  have hneg : ∀ y ∈ L, CoxeterSystem.geometricRepresentation cs w y = -y := fun y hy => by
    have h1 := hLM hy
    rwa [vM, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg] at h1
  have hw := weights_mem_any_flat cs ω hω w L hL
  rcases Nat.even_or_odd' χ.order with ⟨m, hm | hm⟩
  · obtain ⟨lab, γ, hB⟩ := belt_mid cs hM χ hω m hm
    refine sect_fan_of_axis cs hM χ ω hω k hk (imag_axis cs hM χ ω hω k hk m hm lab γ hB) (fun v y h => ?_) w L ⟨fun y hy => ?_, hw, fun A hA hv => ?_⟩
    · have h4 : Real.sin (xiAngle χ k v) • v.vtx.pt = y := congrArg Prod.snd h
      have h5 : Real.cos (xiAngle χ k v) • v.vtx.pt = 0 := congrArg Prod.fst h
      refine ⟨Real.sin (xiAngle χ k v), ?_⟩
      have h7 : v.vtx.pt = Real.cos (xiAngle χ k v) • (Real.cos (xiAngle χ k v) • v.vtx.pt) + Real.sin (xiAngle χ k v) • (Real.sin (xiAngle χ k v) • v.vtx.pt) := by
        rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.cos_sq_add_sin_sq, one_smul]
      rw [h4, h5, smul_zero, zero_add] at h7
      exact h7
    · refine Prod.ext (map_zero (CoxeterSystem.geometricRepresentation cs w)) ?_
      show (-CoxeterSystem.geometricRepresentation cs w) y = y
      rw [LinearMap.neg_apply, hneg y hy, neg_neg]
    · obtain ⟨v, h1, h2⟩ := imag_atom cs hM χ ω k hk w hA fun v hv' => hneg _ (hv v hv')
      refine ⟨v, h1, Real.sin (xiAngle χ k v) • v.vtx.pt, ?_⟩
      refine Prod.ext ?_ rfl
      show Real.cos (xiAngle χ k v) • v.vtx.pt = 0
      rw [h2, zero_smul]
  · -- odd `h`: the flat is `0`
    have hbot : L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      obtain ⟨u, hu⟩ := F9.Glue.exists_mem_closedChamber cs x
      let c : B → ℝ := fun i => CoxeterMatrix.geometricForm M (simpleRoot i) (CoxeterSystem.geometricRepresentation cs u x)
      have hc : ∀ i, 0 ≤ c i := hu
      have hxc : x = ∑ i, c i • CoxeterSystem.geometricRepresentation cs u⁻¹ (ω i) := by
        have h1 := HXT28.coord_form ω hω (CoxeterSystem.geometricRepresentation cs u x)
        have h2 := congrArg (CoxeterSystem.geometricRepresentation cs u⁻¹) h1
        rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at h2
        rw [h2]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      have hex : ∃ i, 0 < c i := by
        by_contra hall
        push Not at hall
        refine hne (hxc.trans (Finset.sum_eq_zero fun i _ => ?_))
        rw [le_antisymm (hall i) (hc i), zero_smul]
      obtain ⟨i, hi⟩ := hex
      rw [hxc] at hx
      have h3 := hneg _ (hw u⁻¹ c hc hx i hi)
      refine no_neg_of_odd cs hM χ hω (m + 1) (by omega) (u * w * u⁻¹) i ?_
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, h3, map_neg,
        F16.Glue.geometricRepresentation_apply_inv_apply]
    subst hbot
    have hs : ∀ s ∈ sect cs χ ω k w ⊥, s = ∅ := by
      intro s hs
      unfold sect at hs
      obtain ⟨hsT, hsL⟩ := Finset.mem_filter.1 hs
      refine Finset.eq_empty_of_forall_notMem fun A hA => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ((F16.OrbitApi.mem_orbitC_iff.1 hsT).1 hA)
      obtain ⟨haX, ⟨v, hv⟩, -, -⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
      exact (pt_facts cs hM χ ω k haX hv hv rfl).1 ((Submodule.mem_bot ℝ).1 (hsL _ hA v hv))
    have he : ∅ ∈ sect cs χ ω k w ⊥ := by
      unfold sect
      exact Finset.mem_filter.2 ⟨(F16.OrbitApi.orbitC_isComplex _ (xiT χ w) (xi_complex cs hM χ ω hω k hk)).1, fun A hA => absurd hA (Finset.notMem_empty A)⟩
    refine ⟨⟨he, fun s h1 t ht => ?_⟩, fun c hc a ha => ?_, fun c hc => ?_, fun c hc c' hc' => ?_, fun x hx => ⟨∅, he, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), ?_⟩⟩
    · rw [hs s h1] at ht
      rw [Finset.subset_empty.1 ht]
      exact he
    · rw [hs c hc] at ha
      exact absurd ha (Finset.notMem_empty a)
    · have h1 := hs c hc
      subst h1
      exact linearIndependent_empty_type
    · rw [hs c hc, hs c' hc', Finset.inter_self, Set.inter_self]
    · rw [Submodule.map_bot, Submodule.mem_bot] at hx
      rw [hx, Finset.sum_empty]

end Neg

/-! ## 10. What is left of the ridge route -/

section Left

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The section at a flat is a complex. -/
theorem sect_complex (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) : IsComplex (sect cs χ ω k w L) := by
  classical
  have h1 := F16.OrbitApi.orbitC_isComplex _ (xiT χ w) (xi_complex cs hM χ ω hω k hk)
  unfold sect
  refine ⟨Finset.mem_filter.2 ⟨h1.1, fun A hA => absurd hA (Finset.notMem_empty A)⟩, fun s hs s' hs' => ?_⟩
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hs
  exact Finset.mem_filter.2 ⟨h1.2 s h2 s' hs', fun A hA => h3 A (hs' hA)⟩

/-- A complete fan in an image of `L` of the same dimension gives (N) and (R) at `L`. -/
theorem gaps_of_fan (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (L : Submodule ℝ (B →₀ ℝ))
    (emb : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ)) (hinj : Function.Injective emb)
    (h : IsCompleteFan (L.map emb) (orbitSum (xiRay χ k)) (sect cs χ ω k w L)) : NAt cs χ ω k w L ∧ RAt cs χ ω k w L := by
  have hd : Module.finrank ℝ (L.map emb) = Module.finrank ℝ L := (Submodule.equivMapOfInjective emb hinj L).finrank_eq.symm
  have hcl := closed_of_fan h
  have hts := twoSided_of_fan h
  exact ⟨⟨fun c hc => (HXT6.card_facet h c hc).trans hd, indep_of_ridges hcl hts⟩, hcl, hts⟩

/-- **(N) and (R) hold at every flat on one side**: for every `w` and every flat `L` with `L ∩ V- = 0` or `L ∩ V+ = 0`. -/
theorem gaps_at_axis_flats (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (L : Submodule ℝ (B →₀ ℝ)) (hL : IsFlat cs w L) (h : L ⊓ vM cs w = ⊥ ∨ L ⊓ vP cs w = ⊥) :
    NAt cs χ ω k w L ∧ RAt cs χ ω k w L := by
  rcases h with h | h
  · exact gaps_of_fan cs χ ω k w L _ LinearMap.inl_injective (sect_fan_of_real cs hM χ ω hω k hk w L hL h)
  · exact gaps_of_fan cs χ ω k w L _ LinearMap.inr_injective (sect_fan_of_neg cs hM χ ω hω k hk w L hL h)

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- If `w` does not have both eigenvalues, one eigenspace is `0`. -/
theorem pure_cases (cs : CoxeterSystem M W) (w : W) (h : ¬ F71.BothEig cs w) : vM cs w = ⊥ ∨ vP cs w = ⊥ := by
  by_contra hne
  push Not at hne
  obtain ⟨hM, hP⟩ := hne
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hP
  rw [vM, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg] at hy
  rw [vP, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
  exact h ⟨⟨x, hx0, hx⟩, ⟨y, hy0, hy⟩⟩

/-- **The trace statement holds for every `w` without the eigenvalue `-1` or without the eigenvalue `1`**: the complete fan, the
sphere, and its colour classes `K(S, w)`, `K(SR, w)`. No hypothesis. -/
theorem traceAt_pure (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W)
    (h : ¬ F71.BothEig cs w) : TraceAt cs χ ω k w := by
  refine traceAt_of_fan cs hM χ ω hω k hk w ?_
  rw [← sect_top cs hM χ ω k hk w, F74.Def.fixSigma_eq_prod]
  rcases pure_cases cs w h with h0 | h0
  · have h1 := sect_fan_of_real cs hM χ ω hω k hk w _ (isFlat_top cs w) (by rw [h0, inf_bot_eq])
    rw [Submodule.map_inl] at h1
    have h2 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1) = ⊥ := h0
    rw [h2]
    have h3 : vP cs w ⊔ vM cs w = LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) := by rw [h0, sup_bot_eq]; rfl
    rw [← h3]
    exact h1
  · have h1 := sect_fan_of_neg cs hM χ ω hω k hk w _ (isFlat_top cs w) (by rw [h0, inf_bot_eq])
    rw [Submodule.map_inr] at h1
    have h2 : LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - 1) = ⊥ := h0
    rw [h2]
    have h3 : vP cs w ⊔ vM cs w = LinearMap.ker (CoxeterSystem.geometricRepresentation cs w + 1) := by rw [h0, bot_sup_eq]; rfl
    rw [← h3]
    exact h1

/-- The trace statement at one `w` is the four ridge conditions at the top flat. -/
theorem traceAt_iff (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (w : W) :
    TraceAt cs χ ω k w ↔ PureIn (fixSigma cs w) (traceC cs χ ω k w) ∧ RidgeClosed (traceC cs χ ω k w) ∧
      RidgeTwoSided (orbitSum (xiRay χ k)) (traceC cs χ ω k w) ∧
      CoveredOnce (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w) := by
  constructor
  · rintro ⟨π, hπ, h, -⟩
    rw [orbitC_congr _ _ _ hπ] at h
    exact (completeFan_iff (F16.OrbitApi.orbitC_isComplex _ _ (xi_complex cs hM χ ω hω k hk)) (orbitSum_mem cs χ ω k hk w)).1 h
  · rintro ⟨h1, h2, h3, h4⟩
    exact traceAt_of_ridges cs hM χ ω hω k hk w h1 h2 h3 h4

end Left

/-- **What is left of the route for the traces**: only the elements `w` with both eigenvalues `1` and `-1`, only the top flat, and
there exactly: purity, two facets at each ridge, on opposite sides, one point covered once. -/
theorem traces_iff_mixed : SIGFAN.TRACES ↔
    ForAllMembers fun _ _ _ _ _ _ _ cs χ ω k w => F71.BothEig cs w →
      PureIn (fixSigma cs w) (traceC cs χ ω k w) ∧ RidgeClosed (traceC cs χ ω k w) ∧
        RidgeTwoSided (orbitSum (xiRay χ k)) (traceC cs χ ω k w) ∧
        CoveredOnce (fixSigma cs w) (orbitSum (xiRay χ k)) (traceC cs χ ω k w) := by
  constructor
  · intro h B W _ _ M _ _ cs hM χ ω hω k hk w _
    exact (traceAt_iff cs hM χ ω hω k hk w).1 (h B W M cs hM χ ω hω k hk w)
  · intro h B W _ _ M _ _ cs hM χ ω hω k hk w
    by_cases hw : F71.BothEig cs w
    · exact (traceAt_iff cs hM χ ω hω k hk w).2 (h B W M cs hM χ ω hω k hk w hw)
    · exact traceAt_pure cs hM χ ω hω k hk w hw

end L88E

theorem L88ASM.unitProof_L88ASM : L88E.UNIT_L88ASM :=
  ⟨fun _ _ _ _ _ _ _ _ _ hΦ hE => ⟨L88E.completeFan_iff hΦ hE, L88E.indep_of_ridges⟩, L88E.fan_equivalences, L88E.goal2_of_fan,
    L88E.traces_of_gaps,
    fun B W _ _ M _ _ cs hM χ ω hω k hk w L hL h => L88E.gaps_at_axis_flats cs hM χ ω hω k hk w L hL h,
    fun B W _ _ M _ _ cs hM χ ω hω k hk w h => L88E.traceAt_pure cs hM χ ω hω k hk w h, L88E.traces_iff_mixed⟩
