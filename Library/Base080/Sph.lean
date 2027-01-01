/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Base080.Core1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Sph

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem mainTheorem_sph_edge (hU3 : F78.XiUnfoldedAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hF78 : HXF78) :
    MainTheorem := by
  exact hF78 hU3 hMID hD F80.Core1.edge_all hT96 hT97 hT91 hT92 hT93 hT94 hT95

theorem mainTheorem_u3 (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hT77 : F79.HX77) (hT79 : F79.HX79)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95)
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hF78 : HXF78) (hF79 : HXF79) :
    MainTheorem := by

  exact hF78 (hF79 hORG hFZF hT77 hT79) hMID hD F80.Core1.edge_all hT96 hT97 hT91 hT92 hT93 hT94 hT95

end F80.Sph
