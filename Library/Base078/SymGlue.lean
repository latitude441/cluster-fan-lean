/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Base078.SymPair
public import Library.Base078.SymTransport

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78.SymGlue

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/--  No hypothesis. -/
theorem xiSym_glue : XiSym := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk w
  have hC73 : HXT73.XiConj := by
    refine HXT73.xiConj ?_
    intro B W _ _ M _ _ cs hM χ ω hω k hk v w hv hw hadj
    exact F78.SymPair.pair_lemma cs hM χ ω hω k hk hv hw hadj
  have hC74 : HXT74.XiConj := by
    intro B W _ _ M _ _ cs hM χ ω hω k hk
    exact (F78.SymTransport.xiSymAt_hxt74_iff cs χ ω k 1).2
      ((F78.SymTransport.xiSymAt_hxt73_iff cs χ ω k 1).1 (hC73 B W M cs hM χ ω hω k hk))
  exact (F78.SymTransport.xiSymAt_hxt74_iff cs χ ω k w).1
    (HXT74.xiSym_of_xiConj hC74 B W M cs hM χ ω hω k hk w)

end Glue

end F78.SymGlue
