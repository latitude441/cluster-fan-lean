/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Base078.PointedGlue
public import Library.Base078.OneSheetGlue
public import Library.Base078.SymGlue
public import Library.Base078.XiRel
public import Library.Base074.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78.SphMain

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- each one is dropped
when its import exists. -/
theorem mainTheorem_sph (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll)
    (hD : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (w : W), F71.BothEig cs w → F71.DimLe cs χ w ((F71.eDim cs w : ℤ) - 1))
    (hEdge : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W), IsIrreducible M →
        ∀ (χ : Bicolouring cs) (F : Refl) (w : W), ¬ F71.BothEig cs w → IsCM (Kfw cs χ F w))
    (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) (hT95 : HX95) :
    MainTheorem := by
  exact F74.mainTheorem_of_xi_named (F78.XiRel.xi_rel hU3 hMID hT96 hT97 hT91 hT92 hT93 hT94 hT95)
    F78.PointedGlue.decorationExists_glue (F78.OneSheetGlue.u1e_glue hT91 hT92 hT93 hT94 hMID)
    F78.SymGlue.xiSym_glue hD hEdge

end F78.SphMain
