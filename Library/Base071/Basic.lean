/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-! ## 1. Vocabulary: the eigen data and the named hypotheses -/

section Vocab

noncomputable def ePlus {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1))

noncomputable def eMinus {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w + 1))

noncomputable def eDim {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : ℕ :=
  ePlus cs w + eMinus cs w

/-- `σ(w)` has both eigenvalues `+1` and `-1`. -/
def BothEig {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : Prop :=
  (∃ v : B →₀ ℝ, v ≠ 0 ∧ F16.CoxeterSystem.geometricRepresentation cs w v = v) ∧
    (∃ v : B →₀ ℝ, v ≠ 0 ∧ F16.CoxeterSystem.geometricRepresentation cs w v = -v)

/-- No dimension
clause: that is `DimLe`. -/
def IsSphereFor {B W : Type} [Group W] {M : CoxeterMatrix B} {V : Type} [LinearOrder V] [Fintype V] [Fintype B]
    [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (Sg : Finset (Finset V)) (N : ℤ) (A : Finset V) : Prop :=
  IsHomologySphere Sg N ∧
    SimpIso (induced Sg A) (Kfw cs χ Refl.S w) ∧
    SimpIso (induced Sg Aᶜ) (Kfw cs χ Refl.SR w)

/-- the row pair `(K(S, w), K(SR, w))` sits as the two complementary induced
subcomplexes of one `ℤ`-homology `N`-sphere. -/
def SphAt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (w : W) (N : ℤ) : Prop :=
  ∃ (V : Type) (_ : LinearOrder V) (_ : Fintype V) (Sg : Finset (Finset V)) (A : Finset V),
    IsSphereFor cs χ w Sg N A

/--
`dim K(S, w) + dim K(SR, w) ≤ N - 1`. -/
def DimLe {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (w : W) (N : ℤ) : Prop :=
  dim (Kfw cs χ Refl.S w) + dim (Kfw cs χ Refl.SR w) ≤ N - 1

/-- `dim K(S, w) + dim K(SR, w) = N - 1`. -/
def DimEq {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (w : W) (N : ℤ) : Prop :=
  dim (Kfw cs χ Refl.S w) + dim (Kfw cs χ Refl.SR w) = N - 1

/-- `(Sg, N, A)` is a coloured sphere of the row pair
(sphere, the dimension clause on the classes, the two `SimpIso`s). -/
def IsColouredSphereFor {B W : Type} [Group W] {M : CoxeterMatrix B} {V : Type} [LinearOrder V] [Fintype V]
    [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (Sg : Finset (Finset V)) (N : ℤ) (A : Finset V) : Prop :=
  IsHomologySphere Sg N ∧
    dim (induced Sg A) + dim (induced Sg Aᶜ) ≤ N - 1 ∧
    SimpIso (induced Sg A) (Kfw cs χ Refl.S w) ∧
    SimpIso (induced Sg Aᶜ) (Kfw cs χ Refl.SR w)

def ColouredSphereAt {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (N : ℤ) : Prop :=
  ∃ (V : Type) (_ : LinearOrder V) (_ : Fintype V) (Sg : Finset (Finset V)) (A : Finset V),
    IsColouredSphereFor cs χ w Sg N A

/-- `N` existential. -/
def ColouredSphere {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : Prop :=
  ∃ N : ℤ, ColouredSphereAt cs χ w N

end Vocab

end F71
