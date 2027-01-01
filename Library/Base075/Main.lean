/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Base075.Fan
public import Library.Base075.Sph
public import Library.Base075.Rows
public import Library.Base075.OrbIso
public import Library.Base075.Bal
public import Library.Base016.Glue
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

/-- every complete simplicial fan is a
`ℤ`-homology `(dim E - 1)`-sphere.  Proof: -/
theorem fanSphere : FanSphere := by
  exact Fan.fanSphere

/-- hand: the fixed sphere.
`fixIn ⊤ σ = ker (σ - 1)`. -/
theorem fixedFan_isHomologySphere {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [LinearOrder (CoxVertex cs)] (u : W) (d : Equiv.Perm B)
    (hd : ∀ i j, M (d i) (d j) = M i j) :
    IsHomologySphere (orbitC (coxeterComplex cs) (coxAct cs u d hd))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1) := by
  exact Sph.fixedFan_of_fanSphere fanSphere cs u d hd

/-- an edge row with `e₋(w) = 0` is CM, relative to `PieceNoNegCM`.
Proof: -/
theorem edge_isCM_of_eMinus (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W)
    (h : F71.eMinus cs w = 0) : IsCM (Kfw cs χ F w) := by
  exact Rows.edge_isCM_of_eMinus hP cs hirr χ F w h

/-- an edge row with `e₊(w) = 0` and `h` even is CM, relative to
`PieceNoNegCM`.  Proof: -/
theorem edge_isCM_of_ePlus_even (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (heven : χ.order % 2 = 0) (F : Refl) (w : W) (h : F71.ePlus cs w = 0) : IsCM (Kfw cs χ F w) := by
  exact Rows.edge_isCM_of_ePlus_even hP cs hirr χ heven F w h

/--  Proof: `e₋ = 0`:
edge_isCM_of_eMinus; `e₊ = 0`, `h` odd: `h` even:
edge_isCM_of_ePlus_even. -/
theorem edge_isCM_of_pieceNoNegCM (hP : PieceNoNegCM) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W)
    (h : ¬ F71.BothEig cs w) : IsCM (Kfw cs χ F w) := by
  exact Rows.edge_isCM_of_pieceNoNegCM hP cs hirr χ F w h

end CORE1

section CORE2

/-- hand: a piece
without eigenvalue `-1` is simplicially isomorphic to the `J(F)`-part of the fixed sphere.  Proof: -/
theorem piece_simpIso_fixedSphere (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (d : Equiv.Perm Q.B) (hd : IsColDiag Q d) (hdd : d * d = 1)
    (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i))
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    SimpIso (piece Q (some F) u d)
      (induced (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1)) (jAtoms Q F u d hd.1)) := by
  exact OrbIso.piece_simpIso_fixedSphere Q F u d hd hdd hiota hneg

/-- hand: the
`J(F)`-part of the fixed sphere is CM.  Proof: -/
theorem fixedSphere_induced_isCM (hT32 : RidgeColourEq) (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl)
    (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d) (hdd : d * d = 1)
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    IsCM (induced (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1)) (jAtoms Q F u d hd.1)) := by
  exact Bal.fixedSphere_induced_isCM_of_sph hT32 Q F u d hd hdd hneg (fixedFan_isHomologySphere Q.cs u d hd.1)

/-- hand: a piece
without eigenvalue `-1` is CM.  Proof: -/
theorem piece_isCM_noNeg (hT32 : RidgeColourEq) (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B)
    (hd : IsColDiag Q d) (hdd : d * d = 1) (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i))
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    IsCM (piece Q (some F) u d) := by
  let inst : LinearOrder (CoxVertex Q.cs) := F2.coxVertexOrder Q.cs
  exact (F16.Glue.simpIso_isCM _ _ (piece_simpIso_fixedSphere Q F u d hd hdd hiota hneg)).2
    (fixedSphere_induced_isCM hT32 Q F u d hd hdd hneg)

theorem pieceNoNegCM (hT32 : RidgeColourEq) : PieceNoNegCM := by
  intro Q F u d hd hdd hiota hneg
  exact piece_isCM_noNeg hT32 Q F u d hd hdd hiota hneg

/--  Proof: edge_isCM_of_pieceNoNegCM
with pieceNoNegCM. -/
theorem edge_isCM (hT32 : RidgeColourEq) {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
    [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (F : Refl) (w : W)
    (h : ¬ F71.BothEig cs w) : IsCM (Kfw cs χ F w) := by
  exact edge_isCM_of_pieceNoNegCM (pieceNoNegCM hT32) cs hirr χ F w h

end CORE2

end F75
