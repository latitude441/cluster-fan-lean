/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base018.Basic
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 0. Word-for-word copies (each names its source) -/

section Copied

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays
`ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

/-- every ray of a cone lies in `E`; the rays of a cone are linearly
independent; two cones meet in the cone over their common generators; every point of `E` lies in a cone. -/
def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

end Copied

section CopiedProps

/-- every complete simplicial fan in a
finite-dimensional `E` is a `ℤ`-homology sphere of dimension `dim E - 1`. -/
def FanSphere : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1)

end CopiedProps

section CopiedCox

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `ω` is a family of fundamental weights:
`B(α_j, ω_i) = 1` if `j = i` and `0` otherwise. -/
def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

/-- The automorphism `δ` of `W` induced by a
permutation `d` of the nodes keeping `M`: `s_i ↦ s_{d i}` (`CoxeterSystem.lift`). -/
noncomputable def diagHom (cs : CoxeterSystem M W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) :
    W →* W :=
  cs.lift ⟨fun i => cs.simple (d i), by
    intro i j
    have h := cs.simple_mul_simple_pow (d i) (d j)
    rwa [hd i j] at h⟩

/-- The action of `(u, d)` on the vertices of the Coxeter complex:
`⟨t, z W_t⟩ ↦ ⟨d t, u δ(z) W_{d t}⟩`. -/
noncomputable def coxAct (cs : CoxeterSystem M W) (u : W) (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j)
    (v : CoxVertex cs) : CoxVertex cs :=
  ⟨d v.1, (QuotientGroup.mk (u * diagHom cs d hd v.2.out) : W ⧸ maxParabolic cs (d v.1))⟩

end CopiedCox

section New

noncomputable def jCol (Q : CoxFactor) : Refl → Q.B → Bool
  | Refl.S => fun t => !Q.chi.colour t
  | Refl.SR => fun t => Q.chi.colour (opp Q.cs Set.univ t)

/-- The `J(F)`-atoms of the fixed sphere `Sg = O_{coxAct u d}(Σ(W))`: -/
noncomputable def jAtoms (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (hd : ∀ i j, Q.M (d i) (d j) = Q.M i j) : Finset (AtomOf (CoxVertex Q.cs)) :=
  ((atoms (coxeterComplex Q.cs) (coxAct Q.cs u d hd)).filter (fun s => ∀ v ∈ s, jCol Q F v.1 = true)).map
    (AtomOf.emb _)

/-- a piece `(u, d)` with `d`
a colour-preserving involutive diagram automorphism commuting with `ι` and `σ(u) ∘ d` without eigenvalue `-1` is
Cohen-Macaulay. -/
def PieceNoNegCM : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B), IsColDiag Q d → d * d = 1 →
    (∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i)) →
    (∀ x : Q.B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) →
    IsCM (piece Q (some F) u d)

/-- (a named `Prop`): Type} [Fintype B] [DecidableEq B] [Group W]
[Finite W] {M : -/
def RidgeColourEq : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (K : Finset B) (g : W) (hg : g ∈ F2.parabolic cs (K : Set B))
    (d : Equiv.Perm B) (hd : ∀ i j, M (d i) (d j) = M i j) (hdK : ∀ i, i ∉ K → d i = i)
    (hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t))
    (hneg : ∀ x : B →₀ ℝ,
      CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d x) = -x → x = 0)
    (hfix : Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs g).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) =
      Kᶜ.card + 1)
    (ta tb : B) (hta : ta ∈ K) (htb : tb ∈ K) (y : W) (hy : y ∈ F2.parabolic cs (K : Set B))
    (ha : CoxeterSystem.geometricRepresentation cs g (Finsupp.mapDomain d (ω ta)) = ω ta)
    (hb : CoxeterSystem.geometricRepresentation cs g
        (Finsupp.mapDomain d (CoxeterSystem.geometricRepresentation cs y (ω tb))) =
      CoxeterSystem.geometricRepresentation cs y (ω tb))
    (hab : CoxeterSystem.geometricRepresentation cs y (ω tb) ≠ ω ta),
    χ.colour ta = χ.colour tb

end New

end F75
