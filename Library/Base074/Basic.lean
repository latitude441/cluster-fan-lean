/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F74

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

/--
every ray of a cone lies in `E`; the rays of a cone are linearly independent; two cones meet in the cone over their
common generators; every point of `E` lies in a cone. -/
def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

end Defs

section TraceDefs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

/-- the sum of the rays of its
members (for an atom of `orbitC Φ π`). -/
def orbitSum (ρ : ι → U) (A : AtomOf ι) : U :=
  ∑ a ∈ A.val, ρ a

def fixIn (E : Submodule ℝ U) (σ : U →ₗ[ℝ] U) : Submodule ℝ U :=
  E ⊓ LinearMap.ker (σ - 1)

end TraceDefs

section Props

/-- every complete simplicial fan in a
finite-dimensional `E` is a `ℤ`-homology sphere of dimension `dim E - 1`. -/
def FanSphere : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1)

/--
the orbit complex of a ray-compatible permutation of a complete simplicial fan is a complete simplicial fan in the
fixed space, on the orbit sums. -/
def TraceFan : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ → ∀ (σ : U →ₗ[ℝ] U) (π : ι ≃ ι),
    (∀ c ∈ Φ, ∀ a ∈ c, ρ (π a) = σ (ρ a)) → (∀ c ∈ Φ, c.image π ∈ Φ) →
    IsCompleteFan (fixIn E σ) (orbitSum ρ) (orbitC Φ π)

end Props

/-! ## 2. Weights and the decoration `ζ` (angle index `k`) -/

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights: -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/--  `Twist m y' y k' k` says
`ζ^(k') y' = ζ^k y` in `V ⊗ ℂ` for `ζ = exp(iπ/m)` and `y' = ± y` (the sign `s_F(a)` absorbed as a half turn
`+ m`): either `y' = y` and `k' = k`, or `y' = -y` and `k' = k + m`. -/
def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

/--  `k : Φ_{≥-1} → ℤ/2(h+2)` is the angle index of `ζ(a) = exp(iπ k_a/(h+2))`
(values off `aPos` unused): `k(-α_i) = 0` for `i` white (`ζ = 1`), `k(α_j) = 1` for `j` black (`ζ = ν`);
* (R):
* (S):
Each rule is required at the base vertex `(a, x_a)`; a sign other than `±1` makes the predicate false. -/
def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

/-- every finite irreducible `(W, χ)` has a decoration. -/
def DecorationExists : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, ∃ k, IsDecoration cs χ k

/-- unique once normalised: two decorations agree on `Φ_{≥-1}`. -/
def DecorationUnique : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (k k' : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))),
      IsDecoration cs χ k → IsDecoration cs χ k' → ∀ a ∈ aPos cs, k a = k' a

end Decoration

/-! ## 3. The vertex type, the ray map, the Coxeter-plane rule, `Ξ(W)` -/

/-- a vertex `vtx` of `X = CPF(W)` in the copy `X+`
(`half = false`, placed at `Φ(v) = ζ(a) y`) or `X-` (`half = true`, placed at `ν Φ(v)`, one half step on). -/
structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

/-- A linear order on `XiVtx B` (any would do). -/
@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `π (k_a + half) / (h + 2)` (`k_a` read in `0 ..< 2(h+2)`). -/
noncomputable def xiAngle [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : ℝ :=
  Real.pi * (((k v.vtx.root).val : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2)

/-- `V ⊗ ℂ = V × V` (real part, imaginary part);
the vertex `(half, (a, y))` goes to `exp(iθ) y = (cos θ • y, sin θ • y)`, `θ = xiAngle`. -/
noncomputable def xiRay [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (xiAngle χ k v) • v.vtx.pt, Real.sin (xiAngle χ k v) • v.vtx.pt)

/-- `dk = (k_b + 1) - k_a` taken
in `(-(h+2), h+2]`, so `|dk| = min d (2(h+2) - d)` with `d ∈ 0 ..< 2(h+2)` the residue. -/
noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

/-- the vertex `v = (a, y)` of `X+` and the
vertex `w = (b, y')` of `X-` are adjacent iff the pair of rays `(y, y')` is `W`-conjugate to
`(ω_i, u ω_j)`, `u = t_e t_{-e} t_e ⋯` with `max(|dk| - 2, 0)` factors (`ℕ` subtraction), `e` the colour of `i`
(`t_e = χ.prod e`).  Rays, not vectors: positive multiples `t`, `s` are allowed (the labels `y ∈ W x_a` are
`W`-translates of positive multiples of fundamental weights). -/
def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

open Classical in
/-- `s+ ∪ s-` with `s+` a facet of `X = CPF(W)` in the copy `X+`,
`s-` a facet of `X` in the copy `X-`, and every vertex of `s+` `mixedAdj` to every vertex of `s-`. -/
noncomputable def xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  ((F1.facets (cpf cs χ) ×ˢ F1.facets (cpf cs χ)).filter
      (fun p => ∀ v ∈ p.1, ∀ w ∈ p.2, mixedAdj cs χ ω k v w)).image
    fun p => p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)

/-- every subset of a facet. -/
noncomputable def Xi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  (xiFacets cs χ ω k).biUnion Finset.powerset

/-- on `V × V`, `(p, q) ↦ (σ(w) p, -σ(w) q)`. -/
noncomputable def sigmaW (cs : CoxeterSystem M W) (w : W) :
    ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs w) (-CoxeterSystem.geometricRepresentation cs w)

noncomputable def fixSigma (cs : CoxeterSystem M W) (w : W) : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)) :=
  fixIn ⊤ (sigmaW cs w)

noncomputable def xiT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (w : W) (v : XiVtx B) : XiVtx B :=
  ⟨v.half, Tmap χ (if v.half then Refl.SR else Refl.S) w v.vtx⟩

/-- A cluster: -/
def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

/-- every `(a, x_a)`, `a ∈ C`, is
`mixedAdj` to every `(b, σ(r) x_b)`, `b ∈ C'`. -/
def SheetAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C C' : Finset (B →₀ ℝ)) (r : W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩

/-- Reflection length `ℓ_T(u)`: the least number of reflections with product `u`. -/
noncomputable def reflLength (cs : CoxeterSystem M W) (u : W) : ℕ :=
  sInf {n | ∃ l : List W, l.length = n ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = u}

/-- `u ∈ [1, c]` (noncrossing): `ℓ_T(u) + ℓ_T(u⁻¹ c) = ℓ_T(c)`. -/
def IsNoncrossing (cs : CoxeterSystem M W) (c u : W) : Prop :=
  reflLength cs u + reflLength cs (u⁻¹ * c) = reflLength cs c

/-- The two colour classes of the trace: the atoms all of whose vertices lie in the copy `half = b`. -/
noncomputable def halfAtoms (Φ : Finset (Finset (AtomOf (XiVtx B)))) (b : Bool) : Finset (AtomOf (XiVtx B)) :=
  (verts Φ).filter fun A => ∀ v ∈ A.val, v.half = b

def TraceIsRowAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) (π : XiVtx B ≃ XiVtx B) : Prop :=
  SimpIso (induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) false)) (Kfw cs χ Refl.S w) ∧
    SimpIso (induced (orbitC (Xi cs χ ω k) π) (halfAtoms (orbitC (Xi cs χ ω k) π) true)) (Kfw cs χ Refl.SR w)

/-- `Ξ(W)` is a complete simplicial fan in `V ⊗ ℂ`. -/
def XIAt [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k)

end Xi

/-! ## 4. The statements -/

/-- for every finite irreducible `(W, χ)`, fundamental weights `ω` and decoration
`k`, `Ξ(W)` is a complete simplicial fan. -/
def XI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XIAt cs χ ω k

/-- for every row, some permutation extending `xiT` on the
vertices of `Ξ` makes the trace's two classes `K(S, w)` and `K(SR, w)`. -/
def TraceIsRow : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XIAt cs χ ω k → ∀ w : W,
        ∃ π : XiVtx B ≃ XiVtx B, (∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) ∧ TraceIsRowAt cs χ ω k w π

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def XiSymAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (w : W) : Prop :=
  (Xi cs χ ω k).image (fun c => c.image (xiT χ w)) = Xi cs χ ω k

end Inputs

/-- for every finite irreducible `(W, χ)`, fundamental weights `ω` and decoration `k`,
every `σ_w` is a symmetry of `Ξ(W)`. -/
def XiSym : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ w : W, XiSymAt cs χ ω k w

/-- w-free: `conj = σ_1` is a symmetry of `Ξ(W)`. -/
def XiConj : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiSymAt cs χ ω k 1

/-- every pair of clusters has a sheet. -/
def U1E : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
        ∀ C C', IsCluster χ C → IsCluster χ C' → ∃ r : W, SheetAdj cs χ ω k C C' r

end F74
