/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Base078.ClusterGlue
public import Library.Tools062.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78.GramGlue

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem gramLabel_glue (hT91 : HX91) (hT92 : HX92) (hT93 : HX93) (hT94 : HX94)
    (hMID : G2MiddleAll) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    GramLabel cs χ := by
  obtain ⟨h3, hL, hR, h4⟩ := hT91
  obtain ⟨hRot, hGRot⟩ := hT92
  have hCP : ClusterPairwise cs χ := HXT62.cluster_pairwise cs hM χ
  have hEC : FormXvCompat cs χ := fun _ _ he hf hef _ _ hp hqp hep hfq =>
    HXT90.form_xv_eq_zero_of_compat cs χ hCP he hf hef hp hqp hep hfq
  have hBV : BeltVanish cs χ := fun _ _ _ _ hp hqp hpq ha hb hab =>
    HXT90.form_xv_eq_zero_of_lev_adj cs hM χ hCP hp hqp hpq ha hb hab
  have hROT : ClusterRot cs χ := fun C C' hCa hRC => hRot cs hM χ C C' hCa hRC
  refine hT94 cs hM χ ?_ ?_ ?_ ?_ ?_ hROT ?_ (hMID B W M cs hM χ)
  · exact fun C hC _ _ he hf hef _ _ hp h1 h2 hep hfq =>
      h3 cs hM χ hCP hEC hBV C hC he hf hef hp h1 h2 hep hfq
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC =>
      hL cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq heC
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq hFC =>
      hR cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq hFC
  · exact fun C hC _ _ he hf hef _ _ hp h1 hep hfq heC hFC hcore =>
      h4 cs hM χ hCP hEC hBV C hC he hf hef hp h1 hep hfq heC hFC hcore
  · exact fun C hC _ _ _ he hf hef _ hqh hep hfq haC haq hne =>
      hT93 cs hM χ hROT C hC he hf hef hqh hep hfq haC haq hne
  · exact fun C C' hC hRC _ _ he hf hef _ _ hp hq hep hfq =>
      hGRot cs hM χ (F78.ClusterGlue.clusterPure_core cs χ) hEC hBV C C' hC hRC he hf hef hp hq hep hfq

end Glue

end F78.GramGlue
