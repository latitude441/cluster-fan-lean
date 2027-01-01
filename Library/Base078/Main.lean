/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Base078.ClusterGlue
public import Library.Base078.FanPlug
public import Library.Base078.PointedGlue
public import Library.Base078.StarGlue
public import Library.Base078.SymGlue
public import Library.Base078.GramGlue
public import Library.Base078.OneSheetGlue
public import Library.Base078.ClosedGlue
public import Library.Base078.XiRel
public import Library.Base078.SphMain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `Iff.rfl` after unfolding. -/
theorem decorationExists_glue : DecorationExists := by
  exact F78.PointedGlue.decorationExists_glue

theorem xiPointed_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiPointed cs χ ω k := by
  exact F78.PointedGlue.xiPointed_glue cs hM χ ω hω k hk

theorem xiStar_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiStar cs χ ω k := by
  exact F78.StarGlue.xiStar_glue cs hM χ ω hω k hk

/-- a cluster is a maximal face, and every face lies in a face with
`|B|` roots. -/
theorem clusterPure_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ClusterPure (cs := cs) χ := by
  exact F78.ClusterGlue.clusterPure_glue cs χ

/-- two clusters are joined by a chain of `|B|`-faces, consecutive ones
sharing `|B| - 1` roots, i.e. by flips. -/
theorem flipConnected_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  exact F78.ClusterGlue.flipConnected_glue cs χ

/-- the certificate transported field for field. -/
theorem fanCert_plug : T36ExistsUniqueCone ∧ T36ExistsCone ∧ T37IsCompleteFanOfFanCert := by
  exact F78.FanPlug.fanCert_plug

/--  No hypothesis. -/
theorem xiSym_glue : XiSym := by
  exact F78.SymGlue.xiSym_glue

theorem gramLabel_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    GramLabel cs χ := by
  exact F78.GramGlue.gramLabel_glue hT91 hT92 hT93 hT94 hMID cs hM χ

theorem oneSheet_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    XiOneSheet cs χ ω k := by
  exact F78.OneSheetGlue.oneSheet_glue hT91 hT92 hT93 hT94 hMID cs hM χ ω hω k hk

theorem xiClosed_glue (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (hU1 : XiOneSheet cs χ ω k) : XiClosed cs χ ω k := by
  exact F78.ClosedGlue.xiClosed_glue cs hM χ ω hω k hk hU1

end Glue

theorem u1e_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) : U1E := by
  exact F78.OneSheetGlue.u1e_glue hT91 hT92 hT93 hT94 hMID

theorem xiChecks_rel (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll) (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) :
    XiChecks := by
  exact F78.XiRel.xiChecks_rel hU3 hMID hT96 hT97 hT91 hT92 hT93 hT94

theorem xi_rel (hU3 : XiUnfoldedAll) (hMID : G2MiddleAll) (hT96 : HX96) (hT97 : HX97)
    (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94) (hT95 : HX95) :
    XI := by
  exact F78.XiRel.xi_rel hU3 hMID hT96 hT97 hT91 hT92 hT93 hT94 hT95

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
  exact F78.SphMain.mainTheorem_sph hU3 hMID hD hEdge hT96 hT97 hT91 hT92 hT93 hT94 hT95

end F78
