/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base074.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F76

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Cert

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

structure FanCert (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) where
  complex   : IsComplex Φ
  card_eq   : ∀ c ∈ facets Φ, c.card = Module.finrank ℝ E
  indep     : ∀ c ∈ facets Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))
  mem       : ∀ c ∈ facets Φ, ∀ a ∈ c, ρ a ∈ E
  closed    : ∀ c ∈ facets Φ, ∀ a ∈ c, ∃! c', c' ∈ facets Φ ∧ c' ≠ c ∧ c.erase a ⊆ c'
  sep       : ∀ c ∈ facets Φ, ∀ a ∈ c, ∀ c' ∈ facets Φ, c' ≠ c → c.erase a ⊆ c' →
                ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (ρ b) = 0) ∧ ∀ b ∈ c', b ∉ c → ℓ (ρ b) < 0
  p         : U
  p_mem     : p ∈ E
  p_generic : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → p ∉ coneOf ρ s
  cover     : ∃! c, c ∈ facets Φ ∧ p ∈ coneOf ρ c

end Cert

/-- a fan certificate is a complete simplicial fan. -/
def FanCertSound : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)), FanCert E ρ Φ → IsCompleteFan E ρ Φ

def T36ExistsUniqueCone : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)), FanCert E ρ Φ →
      ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c

def T36ExistsCone : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)), FanCert E ρ Φ →
      ∀ x ∈ E, ∃ c ∈ facets Φ, x ∈ coneOf ρ c

def T37IsCompleteFanOfFanCert : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)), FanCert E ρ Φ →
    (∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c) →
    (∀ x ∈ E, ∃ c ∈ facets Φ, x ∈ coneOf ρ c) →
    (∀ {ρ : ι → U} {Φ : Finset (Finset ι)},
      (∀ c1 ∈ Φ, ∀ c2 ∈ Φ, ∀ l1 l2 : ι → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
        (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
        ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a → l1 = l2) →
      ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) →
    IsCompleteFan E ρ Φ

/-- `u` lies on the open ray through `v`: `u = t • v` with `t > 0`. -/
def OnRay {U : Type*} [AddCommGroup U] [Module ℝ U] (u v : U) : Prop :=
  ∃ t : ℝ, 0 < t ∧ u = t • v

/-- "the Coxeter complex is a flag complex"; not in proj, the infra
library or Mathlib; J. Tits; P. Abramenko, K. S. Brown, Buildings (Springer GTM 248, 2008): finitely many weight rays `t • σ(g) ω_i` (`t > 0`) that lie
pairwise in a common closed chamber lie in ONE closed chamber. sum the rays,
take a closed chamber `D` of the sum; a ray strictly beyond a wall of `D` forces another strictly inside it, and no closed
chamber meets both open sides of a reflecting hyperplane. -/
def CoxFlag : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ S : Finset (B →₀ ℝ),
      (∀ y ∈ S, ∀ y' ∈ S, ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧
        y = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
        y' = t' • CoxeterSystem.geometricRepresentation cs g (ω j)) →
      ∃ g : W, ∀ y ∈ S, ∃ (i : B) (t : ℝ), 0 < t ∧ y = t • CoxeterSystem.geometricRepresentation cs g (ω i)

section Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every ridge of a facet of `Ξ(W)` lies in exactly one other facet, i.e. in
exactly two facets: `FanCert.closed` for `Ξ(W)`, word for word. -/
def XiClosed [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, ∃! c', c' ∈ facets (Xi cs χ ω k) ∧ c' ≠ c ∧ c.erase a ⊆ c'

/-- the rays of every facet are linearly independent, and the two
facets at every ridge lie strictly on opposite sides of it: `FanCert.indep` and `FanCert.sep` for `Ξ(W)`, word for word. -/
def XiUnfolded [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ c ∈ facets (Xi cs χ ω k), LinearIndependent ℝ (fun a : c => xiRay χ k (a : XiVtx B))) ∧
    ∀ c ∈ facets (Xi cs χ ω k), ∀ a ∈ c, ∀ c' ∈ facets (Xi cs χ ω k), c' ≠ c → c.erase a ⊆ c' →
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ℓ (xiRay χ k a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (xiRay χ k b) = 0) ∧
        ∀ b ∈ c', b ∉ c → ℓ (xiRay χ k b) < 0

/-- on every facet, a nonnegative family whose
sine-weighted labels sum to `0` vanishes on the non-real vertices (`sin (xiAngle) ≠ 0`). -/
def XiPointed [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ F ∈ xiFacets cs χ ω k, ∀ l : XiVtx B → ℝ, (∀ v ∈ F, 0 ≤ l v) →
    ∑ v ∈ F, (l v * Real.sin (xiAngle χ k v)) • v.vtx.pt = 0 →
      ∀ v ∈ F, Real.sin (xiAngle χ k v) ≠ 0 → l v = 0

/-- the fork's Theorem ST (a), (b) with its rays):
for one chamber `g` there are vertices `τ i` on the real rays `σ(g) ω_i` and `vp i`, `vm i` on these rays turned by one
half step either way (`exp (± iπ/(h+2))`), such that the `2^n` sets `τ ∪ {vp i or vm i : i}` are facets of `Ξ(W)` and
every facet with a vertex on each of the `n` real rays of the chamber is one of them. -/
def XiRealStar [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∃ (g : W) (τ vp vm : B → XiVtx B),
    (∀ i, OnRay (xiRay χ k (τ i)) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ))) ∧
    (∀ i, OnRay (xiRay χ k (vp i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i))) ∧
    (∀ i, OnRay (xiRay χ k (vm i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        -(Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i)))) ∧
    (∀ e : B → Bool,
      Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i) ∈ xiFacets cs χ ω k) ∧
    ∀ F ∈ xiFacets cs χ ω k,
      (∀ i, ∃ v ∈ F, OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ))) →
        ∃ e : B → Bool, F = Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i)

/-- the real parts
of the rays of any two real vertices (`sin (xiAngle) = 0`) of a facet are weight rays of one common chamber. -/
def XiRealPairs [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ F ∈ xiFacets cs χ ω k, ∀ u ∈ F, ∀ v ∈ F, Real.sin (xiAngle χ k u) = 0 → Real.sin (xiAngle χ k v) = 0 →
    ∃ (g : W) (i j : B) (t t' : ℝ), 0 < t ∧ 0 < t' ∧
      (xiRay χ k u).1 = t • CoxeterSystem.geometricRepresentation cs g (ω i) ∧
      (xiRay χ k v).1 = t' • CoxeterSystem.geometricRepresentation cs g (ω j)

/-- X's `xi_oneSheet`, word for word as a Prop): every
pair of clusters has exactly one sheet. -/
def XiOneSheet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → IsCluster χ C' → ∃! r : W, SheetAdj cs χ ω k C C' r

end Props

section Star

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `side = true` is `C_ε` (`-α_i` on the white nodes, `ε` chooses
the sign on the black ones), `side = false` is `C'_ε'`. -/
noncomputable def starCluster [Fintype B] [DecidableEq B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : B → Bool) (side : Bool) :
    Finset (B →₀ ℝ) :=
  Finset.univ.image fun i => if χ.colour i = side then (if e i then simpleRoot i else -simpleRoot i) else -simpleRoot i

/-- `F_g(ε, ε') = (C_ε, g t+)+ ∪ (C'_ε', g t+)-`, `t+ = χ.prod false`. -/
noncomputable def starFacet [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (e : B → Bool) :
    Finset (XiVtx B) :=
  (starCluster χ e true).image
      (fun a => ⟨false, ⟨a, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ a)⟩⟩) ∪
    (starCluster χ e false).image
      (fun b => ⟨true, ⟨b, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ b)⟩⟩)

/-- `τ_g`, the vertices over the `-α` of the own colour. -/
noncomputable def starBase [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) : Finset (XiVtx B) :=
  (Finset.univ.filter (fun i => χ.colour i = false)).image
      (fun i => ⟨false, ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩) ∪
    (Finset.univ.filter (fun j => χ.colour j = true)).image
      (fun j => ⟨true, ⟨-simpleRoot j, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot j))⟩⟩)

/-- Theorem ST (a), (b): the facets
containing `τ_g` are exactly the `2^n` sets `starFacet g e`.  The fork's theorem plugs in as `fun g F => xi_star ...`. -/
def XiStar [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ (g : W) (F : Finset (XiVtx B)), (F ∈ xiFacets cs χ ω k ∧ starBase cs χ g ⊆ F) ↔ ∃ e : B → Bool, F = starFacet cs χ g e

/-- The vertex of node `i` in `starBase g` (`X+` for a white node, `X-` for a black one). -/
noncomputable def baseVtx [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (i : B) : XiVtx B :=
  ⟨χ.colour i, ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩

/-- The vertex of node `i` in `starFacet g e` outside `starBase g` (`X+` over `±α_i` for a black node, `X-` for a
white one; the sign is `e i`). -/
noncomputable def starVtx [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (e : B → Bool) (i : B) : XiVtx B :=
  ⟨!χ.colour i, ⟨if e i then simpleRoot i else -simpleRoot i,
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (if e i then simpleRoot i else -simpleRoot i))⟩⟩

/-- `τ_g`'s vertex of node `i`
lies on the real ray `σ(g) ω_i`; the other vertex of node `i` in `starFacet g e` on `exp(± iπ/(h+2)) σ(g) ω_i`, with `+`
iff `e i = χ.colour i`; and the vertex of a facet on the real ray `σ(g) ω_i` is `τ_g`'s (the type of a ray is `i`). -/
def XiStarRays [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ g : W,
    (∀ i, OnRay (xiRay χ k (baseVtx cs χ g i))
      (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ))) ∧
    (∀ (e : B → Bool) (i : B), OnRay (xiRay χ k (starVtx cs χ g e i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        (if e i = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
          else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) • CoxeterSystem.geometricRepresentation cs g (ω i))) ∧
    ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, ∀ i,
      OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)) → v = baseVtx cs χ g i

end Star

def XiChecks : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
        XiClosed cs χ ω k ∧ XiUnfolded cs χ ω k ∧ XiPointed cs χ ω k ∧ XiStar cs χ ω k ∧
          XiStarRays cs χ ω k ∧ XiRealPairs cs χ ω k

end F76
