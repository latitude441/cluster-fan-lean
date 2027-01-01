/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Base080.Core1
public import Library.Base080.Dim
public import Library.Base080.Sph
public import Library.Base080.Asm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section CORE1

/--  Proof: equal by unfolding. -/
theorem ridgeColourEq : F75.RidgeColourEq := by
  exact F80.Core1.ridgeColourEq

/-- every row `K(F, w)` of a finite irreducible `W` with `σ(w)` lacking eigenvalue `+1` or `-1` is
Cohen-Macaulay.  Proof: -/
theorem edge_all :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w) := by
  exact F80.Core1.edge_all

/--  Proof: -/
theorem mainTheorem_of_sph_dim
    (hS : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.SphAt cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1)) :
    MainTheorem := by
  exact F80.Core1.mainTheorem_of_sph_dim hS hD

/--  Proof: -/
theorem mainTheorem_of_xi_dim (hXI : F74.XI) (hDec : F74.DecorationExists) (hU1 : F74.U1E) (hSym : F74.XiSym)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1)) :
    MainTheorem := by
  exact F80.Core1.mainTheorem_of_xi_dim hXI hDec hU1 hSym hD

end CORE1

section CORE2

theorem hD_named (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart) :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1) := by
  exact F80.Dim.hD_named hmulti hR1 hR2 hR3

/--  Proof: -/
theorem mainTheorem_sph_edge (hU3 : F78.XiUnfoldedAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hF78 : HXF78) :
    MainTheorem := by
  exact F80.Sph.mainTheorem_sph_edge hU3 hMID hD hT96 hT97 hT91 hT92 hT93 hT94 hT95 hF78

/-- the plug is definitional. -/
theorem mainTheorem_u3 (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hF78 : HXF78) (hF79 : HXF79) :
    MainTheorem := by
  exact F80.Sph.mainTheorem_u3 hORG hFZF hMID hD hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97 hF78 hF79

/--
discharged by the final glue).  Proof: -/
theorem mainTheorem_asm (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart)
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hF78 : HXF78) (hF79 : HXF79) :
    MainTheorem := by
  exact F80.Asm.mainTheorem_asm hORG hFZF hMID hmulti hR1 hR2 hR3 hT77 hT79 hT91 hT92 hT93 hT94 hT95 hT96 hT97 hF78 hF79

end CORE2

end F80
