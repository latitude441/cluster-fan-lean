/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base071.Dim
public import Library.Base004.Main
public import Library.Base016.Glue
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace Bridge

theorem isColouredSphereFor_iff {B W : Type} [Group W] {M : CoxeterMatrix B} {V : Type} [LinearOrder V]
    [Fintype V] [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (Sg : Finset (Finset V)) (N : ℤ) (A : Finset V) :
    IsColouredSphereFor cs χ w Sg N A ↔ IsSphereFor cs χ w Sg N A ∧ DimLe cs χ w N := by
  unfold IsColouredSphereFor IsSphereFor DimLe
  constructor
  · rintro ⟨hSph, hdim, hA, hB⟩
    refine ⟨⟨hSph, hA, hB⟩, ?_⟩
    rw [← Dim.dim_eq_of_simpIso _ _ hA, ← Dim.dim_eq_of_simpIso _ _ hB]
    exact hdim
  · rintro ⟨⟨hSph, hA, hB⟩, hdim⟩
    refine ⟨hSph, ?_, hA, hB⟩
    rw [Dim.dim_eq_of_simpIso _ _ hA, Dim.dim_eq_of_simpIso _ _ hB]
    exact hdim

/-- a sphere `(Sg, N, A)` for the row pair and the upper
bound `DimLe` at `N` make both rows Cohen-Macaulay over `ℤ`. -/
theorem isCM_of_isSphereFor {B W : Type} [Group W] {M : CoxeterMatrix B} {V : Type} [LinearOrder V]
    [Fintype V] [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (Sg : Finset (Finset V)) (N : ℤ) (A : Finset V)
    (hS : IsSphereFor cs χ w Sg N A) (hD : DimLe cs χ w N) :
    IsCM (Kfw cs χ Refl.S w) ∧ IsCM (Kfw cs χ Refl.SR w) := by
  obtain ⟨hSph, hA, hB⟩ := hS
  have hdim : dim (induced Sg A) + dim (induced Sg Aᶜ) ≤ N - 1 := by
    rw [Dim.dim_eq_of_simpIso _ _ hA, Dim.dim_eq_of_simpIso _ _ hB]
    exact hD
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := F4.completion_isCM Sg N A hSph hdim
  exact ⟨(F16.Glue.simpIso_isCM _ _ hA).mp h1, (F16.Glue.simpIso_isCM _ _ hB).mp h2⟩

theorem dimEq_of_isSphereFor {B W : Type} [Group W] {M : CoxeterMatrix B} {V : Type} [LinearOrder V]
    [Fintype V] [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (Sg : Finset (Finset V)) (N : ℤ) (A : Finset V)
    (hS : IsSphereFor cs χ w Sg N A) (hD : DimLe cs χ w N) :
    DimEq cs χ w N := by
  obtain ⟨hSph, hA, hB⟩ := hS
  have hdim : dim (induced Sg A) + dim (induced Sg Aᶜ) ≤ N - 1 := by
    rw [Dim.dim_eq_of_simpIso _ _ hA, Dim.dim_eq_of_simpIso _ _ hB]
    exact hD
  have h3 := (F4.completion_facets Sg N A hSph hdim).2.2.1
  rw [Dim.dim_eq_of_simpIso _ _ hA, Dim.dim_eq_of_simpIso _ _ hB] at h3
  unfold DimEq
  exact h3

/-- Reisner's clause of `IsCM X` at the empty face is `LowerVanishing X`
(`link X ∅ = X`). -/
theorem lowerVanishing_of_isCM {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (h : IsCM X) :
    LowerVanishing X := by
  have h0 := h.2 ∅ h.1.1
  rw [F1.Sphere.link_empty] at h0
  exact h0

/-- the statement of record's `dimLe_of_fixSq`, word for word. -/
theorem dimLe_of_fixSq {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (hfix : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) =
      ePlus cs w + eMinus cs w)
    (hU : (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ)) :
    DimLe cs χ w ((eDim cs w : ℤ) - 1) := by
  unfold DimLe eDim
  rw [hfix] at hU
  push_cast at hU ⊢
  omega

end Bridge

end F71
