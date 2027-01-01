/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base078.Basic
public import Library.Base060.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F78.ClusterGlue

open F1 F16 F74 F76
open HXT41 (levIdx kDec)
open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster
  RidgeReflection LabelUnique)
open HXT63 (ClusterPairwise BaseAdjacent)
open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

open Classical in
/-- every face lies in a face
with `|B|` roots, and a cluster is a maximal face. -/
theorem clusterPure_core {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ClusterPure (cs := cs) χ := by
  intro C hC
  obtain ⟨g, hg, hCg, hcard⟩ := ((F60.gamma_pure cs χ) C hC.1).2
  rw [hC.2 g hg hCg]
  exact hcard

open Classical in
/-- (kit bridge `flipConnected_core`):
a `|B|`-face is a cluster by `gamma_pure`; consecutive faces share `|B| - 1` roots. -/
theorem flipConnected_core {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  have hpure := clusterPure_core cs χ
  have hcl : ∀ g ∈ gammaC χ, g.card = Fintype.card B → HXT61.IsCluster χ g := by
    intro g hg hgc
    refine ⟨hg, fun D hD hgD => ?_⟩
    have hD' := ((F60.gamma_pure cs χ) D hD).1
    exact Finset.eq_of_subset_of_card_le hgD (by omega)
  have step : ∀ g g' : Finset (B →₀ ℝ), (g ∈ gammaC χ ∧ g' ∈ gammaC χ ∧ g.card = Fintype.card B ∧
      g'.card = Fintype.card B ∧ (g ∩ g').card + 1 = Fintype.card B) → IsFlip χ g g' := by
    rintro g g' ⟨hg, hg', hgc, hg'c, hint⟩
    refine ⟨hcl g hg hgc, hcl g' hg' hg'c, ?_, ?_⟩
    · have h1 := Finset.card_sdiff_add_card_inter g g'
      omega
    · have h1 := Finset.card_sdiff_add_card_inter g' g
      rw [Finset.inter_comm] at h1
      omega
  intro C C' hC hC'
  have key := F60.gamma_strongConn cs χ C hC.1 C' hC'.1 (hpure C hC) (hpure C' hC')
  clear hC'
  induction key with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (step _ _ hbc)

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- a cluster is a maximal face, and every face lies in a face with
`|B|` roots. -/
theorem clusterPure_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ClusterPure (cs := cs) χ := by
  exact clusterPure_core cs χ

/-- two clusters are joined by a chain of `|B|`-faces, consecutive ones
sharing `|B| - 1` roots, i.e. by flips. -/
theorem flipConnected_glue (cs : CoxeterSystem M W) (χ : Bicolouring cs) : FlipConnected (cs := cs) χ := by
  exact flipConnected_core cs χ

end Glue

end F78.ClusterGlue
