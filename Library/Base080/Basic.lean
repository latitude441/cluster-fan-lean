/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base077.Basic
public import Library.Base078.Basic
public import Library.Base079.Basic
public import Library.Base074.Basic
public import Library.Base075.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section BUNDLES

def HXF78 : Prop :=
  ∀ (hU3 : F78.XiUnfoldedAll) (hMID : F78.G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w))
    (hT96 : F78.HX96) (hT97 : F78.HX97)
    (hT91 : F78.HX91) (hT92 : F78.HX92) (hT93 : F78.HX93) (hT94 : F78.HX94) (hT95 : F78.HX95),
    MainTheorem

def HXF79 : Prop :=
  ∀ (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hT77 : F79.HX77) (hT79 : F79.HX79), F79.XiUnfoldedAll

end BUNDLES

end F80
