/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base071.Dim
public import Library.Base071.Duality
public import Library.Base071.Bridge
public import Library.Base071.WitBothEig
public import Library.Base071.WitNotBothEig

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bridge

/-- record:  Hand proof: -/
theorem ad_node {V : Type*} [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (A : Finset V) (i : ℤ) :
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i)) := by
  exact Duality.ad_node Δ d hΔ A i

/-- record:  Hand proof: Type`). -/
theorem dim_eq_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (h : SimpIso X Y) : dim X = dim Y := by
  exact Dim.dim_eq_of_simpIso X Y h

/-- the coloured sphere at `N` is exactly `SphAt` plus `DimLe`.  Hand proof:
unfold; -/
theorem colouredSphereAt_iff {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ) :
    ColouredSphereAt cs χ w N ↔ SphAt cs χ w N ∧ DimLe cs χ w N := by
  constructor
  · rintro ⟨V, lo, ft, Sg, A, h⟩
    obtain ⟨hS, hD⟩ := (Bridge.isColouredSphereFor_iff cs χ w Sg N A).1 h
    exact ⟨⟨V, lo, ft, Sg, A, hS⟩, hD⟩
  · rintro ⟨⟨V, lo, ft, Sg, A, hS⟩, hD⟩
    exact ⟨V, lo, ft, Sg, A, (Bridge.isColouredSphereFor_iff cs χ w Sg N A).2 ⟨hS, hD⟩⟩

/-- record: `SphAt` and `DimLe` at `N` make both rows Cohen-Macaulay over `ℤ`.  Hand proof: take
`Sg, A`; -/
theorem isCM_of_sphAt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (hS : SphAt cs χ w N) (hD : DimLe cs χ w N) :
    IsCM (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.SR w) := by
  obtain ⟨V, lo, ft, Sg, A, h⟩ := hS
  exact Bridge.isCM_of_isSphereFor cs χ w Sg N A h hD

/-- record: the lower bound is automatic: hand proof: -/
theorem dimEq_of_sphAt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (hS : SphAt cs χ w N) (hD : DimLe cs χ w N) : DimEq cs χ w N := by
  obtain ⟨V, lo, ft, Sg, A, h⟩ := hS
  exact Bridge.dimEq_of_isSphereFor cs χ w Sg N A h hD

/-- record:  Hand proof:  (Directly by duality: `ad_node` on `Sg, A`
gives `H~_i(Sg[A]) ≅ H~^{N-1-i}(Sg[Aᶜ])`, zero for `i < dim Sg[A]` since `N - 1 - i > dim Sg[Aᶜ]` by `DimLe`.) -/
theorem lowerVanishing_of_sphAt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (hS : SphAt cs χ w N) (hD : DimLe cs χ w N) :
    LowerVanishing (Kfw cs χ Refl.S w) ∧ LowerVanishing (Kfw cs χ Refl.SR w) := by
  obtain ⟨h1, h2⟩ := isCM_of_sphAt cs χ w N hS hD
  exact ⟨Bridge.lowerVanishing_of_isCM _ h1, Bridge.lowerVanishing_of_isCM _ h2⟩

/-- record: a coloured `N`-sphere is a coloured sphere.  Hand proof: `⟨N, h⟩`. -/
theorem colouredSphere_of_at {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (h : ColouredSphereAt cs χ w N) : ColouredSphere cs χ w := by
  exact ⟨N, h⟩

/-- record:  Hand proof: -/
theorem dualDim_of_colouredSphereAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
    [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ)
    (h : ColouredSphereAt cs χ w N) :
    dim (Kfw cs χ Refl.S w) + dim (Kfw cs χ Refl.SR w) = N - 1 := by
  obtain ⟨hS, hD⟩ := (colouredSphereAt_iff cs χ w N).1 h
  exact dimEq_of_sphAt cs χ w N hS hD

/-- record:  Hand proof: -/
theorem isCM_of_colouredSphere {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (h : ColouredSphere cs χ w) :
    IsCM (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.SR w) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨hS, hD⟩ := (colouredSphereAt_iff cs χ w N).1 hN
  exact isCM_of_sphAt cs χ w N hS hD

/-- record:  Hand proof: fix the data; by cases on
`BothEig cs w`; -/
theorem mainTheorem_of_sphere
    (hS : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), BothEig cs w → ColouredSphere cs χ w)
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ BothEig cs w → IsCM (Kfw cs χ F w)) :
    MainTheorem := by
  unfold MainTheorem
  intro B W _ _ M _ _ cs hirr χ F w
  by_cases hb : BothEig cs w
  · have h := isCM_of_colouredSphere cs χ w (hS B W M cs hirr χ w hb)
    cases F
    · exact h.1
    · exact h.2
  · exact hEdge B W M cs hirr χ F w hb

/-- record:  Hand proof: -/
theorem mainTheorem_of_sph
    (hS : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), BothEig cs w → SphAt cs χ w ((eDim cs w : ℤ) - 1))
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), BothEig cs w → DimLe cs χ w ((eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ BothEig cs w → IsCM (Kfw cs χ F w)) :
    MainTheorem := by
  unfold MainTheorem
  intro B W _ _ M _ _ cs hirr χ F w
  by_cases hb : BothEig cs w
  · have h := isCM_of_sphAt cs χ w _ (hS B W M cs hirr χ w hb) (hD B W M cs hirr χ w hb)
    cases F
    · exact h.1
    · exact h.2
  · exact hEdge B W M cs hirr χ F w hb

/-- record:
Hand proof: rewrite `hfix`, unfold `DimLe`, `eDim`; `omega`. -/
theorem dimLe_of_fixSq {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (hfix : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) =
      ePlus cs w + eMinus cs w)
    (hU : (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ)) :
    DimLe cs χ w ((eDim cs w : ℤ) - 1) := by
  exact Bridge.dimLe_of_fixSq cs χ w hfix hU

end Bridge

section Witness

/-- record: -/
theorem wit_bothEig_A2 :
    BothEig (CoxeterMatrix.A 2).toCoxeterSystem ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0) := by
  exact WitBothEig.wit_bothEig_A2

/-- record: the hypothesis is not trivial. -/
theorem wit_not_bothEig_A2 :
    ¬ BothEig (CoxeterMatrix.A 2).toCoxeterSystem (1 : (CoxeterMatrix.A 2).Group) := by
  exact WitNotBothEig.wit_not_bothEig_A2

end Witness

end F71
