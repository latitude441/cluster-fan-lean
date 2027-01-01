/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1ex22
public import Library.Steps.P1eqf
public import Library.Steps.P1blcz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1EX22B

open F1 F16 FUSS P1OF

open Classical in
/-- Example 5.4 of the earlier paper on shellings: the positive clusters and the blocks per flat of `A_2`, `m = 2`. -/
def EX22B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), Fintype.card B = 2 → (∀ i j : B, i ≠ j → M i j = 3) →
      ((gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs)).card = 7 ∧
      (∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 2 ρ' →
        ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
          (P1BLK.Dpos χ 2 ρ' C).card = 0)).card = 1 ∧
        ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
          (P1BLK.Dpos χ 2 ρ' C).card = 1)).card = 4 ∧
        ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
          (P1BLK.Dpos χ 2 ρ' C).card = 2)).card = 2) ∧
      ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 2 ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 2 ρ' →
        (∀ Z : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Z →
          (Module.finrank ℝ Z = 0 → P1EQF.bFull cs χ 2 ρ Z = 1 ∧ P1EQF.bPos cs χ 2 ρ' Z = 1) ∧
          (Module.finrank ℝ Z = 1 → P1EQF.bFull cs χ 2 ρ Z = 6 ∧ P1EQF.bPos cs χ 2 ρ' Z = 4) ∧
          (Module.finrank ℝ Z = 2 → P1EQF.bFull cs χ 2 ρ Z = 30 ∧ P1EQF.bPos cs χ 2 ρ' Z = 12)) ∧
        ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z), P1EQF.bFull cs χ 2 ρ Z = 49 ∧
        ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z), P1EQF.bPos cs χ 2 ρ' Z = 25

/-- the positive clusters and the blocks per flat of the example `A_2`, `m = 2`. -/
def UNIT_P1EX22B : Prop := EX22B

end P1EX22B

namespace HXP1EX22BAux

open F1 F16 F16.Glue FUSS P1OF P1T51B
open scoped BigOperators

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.mk HXP1EX22Aux.OrderedNodes.a
  HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.OrderedNodes.ne HXP1EX22Aux.OrderedNodes.cover
  HXP1EX22Aux.OrderedNodes.black HXP1EX22Aux.OrderedNodes.white HXP1EX22Aux.OrderedNodes.three
  HXP1EX22Aux.colour_prods
  HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.point HXP1EX22Aux.point_inj
  HXP1EX22Aux.point_pos HXP1EX22Aux.expand HXP1EX22Aux.neg_a HXP1EX22Aux.neg_b
  HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflect_a HXP1EX22Aux.action
  HXP1EX22Aux.sixWords HXP1EX22Aux.word_action HXP1EX22Aux.all_actions
  HXP1EX22Aux.positives HXP1EX22Aux.rootCode HXP1EX22Aux.colourCode HXP1EX22Aux.label
  HXP1EX22Aux.labEmb HXP1EX22Aux.faceEmb HXP1EX22Aux.labels_eq HXP1EX22Aux.edges
  HXP1EX22Aux.clusters_eq HXP1EX22Aux.restriction HXP1EX22Aux.restriction_eq
  HXP1EX22Aux.edgeAt HXP1EX22Aux.edgeEmb HXP1EX22Aux.edges_listed
  HXP1EX22Aux.earlier HXP1EX22Aux.earlier_eq from Library.Steps.P1ex22
open private HXP1BLKAux.dposImage HXP1BLKAux.dposSubset from Library.Steps.P1blk
open private HXP1EQFAux.cluster_base_flat from Library.Steps.P1eqf
open private HXP1BLCAAux.flatsBelow HXP1BLCAAux.memFlatsBelow
  HXP1BLCAAux.characteristicSum from Library.Steps.P1blc

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => B →₀ ℝ
local notation "Labels" => Finset (V × ℕ)
local notation "Space" => Submodule ℝ V

private def swapped (F : HXP1EX22Aux.OrderedNodes χ) : HXP1EX22Aux.OrderedNodes (swapC χ) :=
  HXP1EX22Aux.OrderedNodes.mk (HXP1EX22Aux.OrderedNodes.b F) (HXP1EX22Aux.OrderedNodes.a F)
    (HXP1EX22Aux.OrderedNodes.ne F).symm (fun i => (HXP1EX22Aux.OrderedNodes.cover F i).symm)
    (by simp [swapC, HXP1EX22Aux.OrderedNodes.white F])
    (by simp [swapC, HXP1EX22Aux.OrderedNodes.black F])
    ((M.symmetric _ _).trans (HXP1EX22Aux.OrderedNodes.three F))

private theorem swap_point (F : HXP1EX22Aux.OrderedNodes χ) (x y : ℤ) :
    HXP1EX22Aux.point (swapped F) (x, y) = HXP1EX22Aux.point F (y, x) := by
  simp [HXP1EX22Aux.point, HXP1EX22Aux.plane, swapped, add_comm]

private def halfStepIndex : Fin 8 ↪ Fin 8 :=
  ⟨fun i => i + 7, (by decide : ∀ i j : Fin 8, i + 7 = j + 7 → i = j)⟩

private theorem half_step_label (F : HXP1EX22Aux.OrderedNodes χ) (i : Fin 8) :
    H χ 2 (HXP1EX22Aux.labEmb F i) = HXP1EX22Aux.labEmb (swapped F) (halfStepIndex i) := by
  have ha : HXP1EX22Aux.point F (1, 0) = simpleRoot (HXP1EX22Aux.OrderedNodes.a F) := by
    simp [HXP1EX22Aux.point, HXP1EX22Aux.plane]
  have ordinary (z : ℤ × ℤ) (hz : z ≠ (1, 0)) :
      ¬ ∃ j, χ.colour j = true ∧ HXP1EX22Aux.point F z = simpleRoot j := by
    rintro ⟨j, hj, he⟩
    rcases HXP1EX22Aux.OrderedNodes.cover F j with rfl | rfl
    · exact hz (HXP1EX22Aux.point_inj F (he.trans ha.symm))
    · simp [HXP1EX22Aux.OrderedNodes.white F] at hj
  have step (z : ℤ × ℤ) (hp : z ∈ HXP1EX22Aux.positives) (hz : z ≠ (1, 0)) (k : ℕ) :
      H χ 2 (HXP1EX22Aux.point F z, k) = (HXP1EX22Aux.point F (HXP1EX22Aux.reflectBlack z), k) := by
    rw [HXP1T51BAux.Half.H_ord χ 2 ((HXP1EX22Aux.point_pos F z).2 hp) (ordinary z hz) k]
    change (cs.geometricRepresentation (χ.prod true) (HXP1EX22Aux.point F z), k) = _
    rw [(HXP1EX22Aux.colour_prods F).1, HXP1EX22Aux.reflect_a]
  have target (j : Fin 8) : HXP1EX22Aux.label (swapped F) j =
      (HXP1EX22Aux.point F ((HXP1EX22Aux.rootCode j).2, (HXP1EX22Aux.rootCode j).1), HXP1EX22Aux.colourCode j) := by
    change (HXP1EX22Aux.point (swapped F) ((HXP1EX22Aux.rootCode j).1, (HXP1EX22Aux.rootCode j).2), _) = _
    rw [swap_point]
  change H χ 2 (HXP1EX22Aux.label F i) = HXP1EX22Aux.label (swapped F) (halfStepIndex i)
  rw [target]
  fin_cases i
  · change H χ 2 (HXP1EX22Aux.point F (0, -1), 1) = (HXP1EX22Aux.point F (0, -1), 1)
    simp [HXP1EX22Aux.neg_b, HXP1T51BAux.Half.H_neg, HXP1EX22Aux.OrderedNodes.white F]
  · change H χ 2 (HXP1EX22Aux.point F (1, 0), 1) = (HXP1EX22Aux.point F (-1, 0), 1)
    simp [ha, HXP1EX22Aux.neg_a, HXP1T51BAux.Half.H_simple χ 2 _ (HXP1EX22Aux.OrderedNodes.black F)]
  · exact step (1, 1) (by decide) (by decide) 1
  · exact step (0, 1) (by decide) (by decide) 1
  · change H χ 2 (HXP1EX22Aux.point F (1, 0), 2) = (HXP1EX22Aux.point F (1, 0), 1)
    simp [ha, HXP1T51BAux.Half.H_simple χ 2 _ (HXP1EX22Aux.OrderedNodes.black F)]
  · exact step (1, 1) (by decide) (by decide) 2
  · exact step (0, 1) (by decide) (by decide) 2
  · change H χ 2 (HXP1EX22Aux.point F (-1, 0), 1) = (HXP1EX22Aux.point F (1, 0), 2)
    simp [ha, HXP1EX22Aux.neg_a, HXP1T51BAux.Half.H_neg, HXP1EX22Aux.OrderedNodes.black F]

open Classical in
private theorem half_step_face (F : HXP1EX22Aux.OrderedNodes χ) (s : Finset (Fin 8)) :
    (s.map (HXP1EX22Aux.labEmb F)).image (H χ 2) =
      (s.map halfStepIndex).map (HXP1EX22Aux.labEmb (swapped F)) := by
  rw [Finset.map_map, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun i _ => half_step_label F i

private theorem dpos_card_image (ρ' : V × ℕ → ℕ) {C : Labels}
    (hC : C ⊆ labelsM cs 2) :
    (Dset (swapC χ) 2 ρ' (C.image (H χ 2))).card = (P1BLK.Dpos χ 2 ρ' C).card := by
  classical
  have hinj : Set.InjOn (H χ 2) ↑(P1BLK.Dpos χ 2 ρ' C) :=
    (HXP1T51BAux.halfStep_injOn χ (by decide : 1 ≤ 2)).mono
      (fun _ h => hC (HXP1BLKAux.dposSubset χ 2 ρ' C h))
  rw [← HXP1BLKAux.dposImage χ, Finset.card_image_of_injOn hinj]

private theorem dpos_card (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ' : V × ℕ → ℕ) (hρ' : IsLabOrd cs (swapC χ) 2 ρ') (s : Finset (Fin 8)) :
    (P1BLK.Dpos χ 2 ρ' (s.map (HXP1EX22Aux.labEmb F))).card =
      (HXP1EX22Aux.restriction (s.map halfStepIndex)).card := by
  classical
  have hs : s.map (HXP1EX22Aux.labEmb F) ⊆ labelsM cs 2 := by
    rw [HXP1EX22Aux.labels_eq F]
    exact Finset.map_subset_map.2 (Finset.subset_univ _)
  rw [← dpos_card_image ρ' hs, half_step_face F, HXP1EX22Aux.restriction_eq (swapped F) hc ρ' hρ',
    Finset.card_map]

private def positiveEdges : Finset (Finset (Fin 8)) :=
  HXP1EX22Aux.edges.filter fun s => ∀ i ∈ s, HXP1EX22Aux.rootCode i ∈ HXP1EX22Aux.positives

open Classical in
private theorem positive_clusters (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2) :
    (gammaP χ 2).filter (fun C => IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) =
      positiveEdges.map (HXP1EX22Aux.faceEmb F) := by
  rw [← Finset.filter_filter, HXP1EX22Aux.clusters_eq F hc, Finset.filter_map]
  apply congrArg (Finset.map (HXP1EX22Aux.faceEmb F))
  apply Finset.filter_congr
  intro s _
  change (∀ a ∈ s.map (HXP1EX22Aux.labEmb F), a.1 ∈ positiveRoots cs) ↔ _
  simp only [Finset.forall_mem_map]
  change (∀ i ∈ s, HXP1EX22Aux.point F (HXP1EX22Aux.rootCode i) ∈ positiveRoots cs) ↔ _
  simp only [HXP1EX22Aux.point_pos]

open Classical in
private theorem positive_distribution (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ' : V × ℕ → ℕ) (hρ' : IsLabOrd cs (swapC χ) 2 ρ') (k : ℕ) :
    ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
      (P1BLK.Dpos χ 2 ρ' C).card = k)).card =
      (positiveEdges.filter fun s => (HXP1EX22Aux.restriction (s.map halfStepIndex)).card = k).card := by
  rw [← Finset.filter_filter, positive_clusters F hc, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro s _
  change ((P1BLK.Dpos χ 2 ρ' (s.map (HXP1EX22Aux.labEmb F))).card = k) ↔ _
  rw [dpos_card F hc ρ' hρ']

private def shiftedEdge (i : Fin 12) : Fin 12 := ![2, 8, 11, 0, 1, 3, 4, 5, 6, 7, 9, 10] i

private theorem shift_edge (i : Fin 12) :
    (HXP1EX22Aux.edgeAt i).map halfStepIndex = HXP1EX22Aux.edgeAt (shiftedEdge i) :=
  (by decide : ∀ i : Fin 12, (HXP1EX22Aux.edgeAt i).map halfStepIndex = HXP1EX22Aux.edgeAt (shiftedEdge i)) i

private theorem coded_count (k : ℕ) :
    (positiveEdges.filter fun s => (HXP1EX22Aux.restriction (s.map halfStepIndex)).card = k).card =
      (Finset.univ.filter fun i : Fin 12 => (∀ j ∈ HXP1EX22Aux.edgeAt i, HXP1EX22Aux.rootCode j ∈ HXP1EX22Aux.positives) ∧
        (HXP1EX22Aux.earlier (shiftedEdge i)).card = k).card := by
  rw [positiveEdges, Finset.filter_filter, HXP1EX22Aux.edges_listed, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  change ((∀ j ∈ HXP1EX22Aux.edgeAt i, HXP1EX22Aux.rootCode j ∈ HXP1EX22Aux.positives) ∧
    (HXP1EX22Aux.restriction ((HXP1EX22Aux.edgeAt i).map halfStepIndex)).card = k) ↔ _
  rw [shift_edge, HXP1EX22Aux.earlier_eq]

open Classical in
private theorem positive_multiplicities (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2)
    (ρ' : V × ℕ → ℕ) (hρ' : IsLabOrd cs (swapC χ) 2 ρ') :
    ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
      (P1BLK.Dpos χ 2 ρ' C).card = 0)).card = 1 ∧
    ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
      (P1BLK.Dpos χ 2 ρ' C).card = 1)).card = 4 ∧
    ((gammaP χ 2).filter (fun C => (IsCl χ 2 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
      (P1BLK.Dpos χ 2 ρ' C).card = 2)).card = 2 := by
  simp only [positive_distribution F hc ρ' hρ', coded_count]
  decide

private theorem irreducible (F : HXP1EX22Aux.OrderedNodes χ) (hm : ∀ i j : B, i ≠ j → M i j = 3) :
    F16.IsIrreducible M := by
  let _ : Nonempty B := ⟨HXP1EX22Aux.OrderedNodes.a F⟩
  have reachable (i j : B) : (F16.coxeterGraph M).Reachable i j := by
    by_cases h : i = j
    · subst j
      exact ⟨SimpleGraph.Walk.nil⟩
    · have ha : (F16.coxeterGraph M).Adj i j := ⟨h, Or.inl (by
        change M i j ≠ 2
        rw [hm i j h]
        decide)⟩
      exact ha.reachable
  exact ⟨inferInstance, ⟨reachable⟩⟩

variable [Fintype W] [DecidableEq W]

private theorem group_card (F : HXP1EX22Aux.OrderedNodes χ) : Fintype.card W = 6 := by
  have hi : Function.Injective (HXP1EX22Aux.sixWords F) := by
    intro i j h
    have he : HXP1EX22Aux.point F (HXP1EX22Aux.action i (1, 3)) = HXP1EX22Aux.point F (HXP1EX22Aux.action j (1, 3)) := by
      rw [← HXP1EX22Aux.word_action F i, ← HXP1EX22Aux.word_action F j, h]
    exact (by decide : ∀ i j : Fin 6, HXP1EX22Aux.action i (1, 3) = HXP1EX22Aux.action j (1, 3) → i = j)
      i j (HXP1EX22Aux.point_inj F he)
  have hs : Function.Surjective (HXP1EX22Aux.sixWords F) := by
    intro w
    obtain ⟨k, hk⟩ := HXP1EX22Aux.all_actions F w
    refine ⟨k, geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)⟩
    have ha : cs.geometricRepresentation (HXP1EX22Aux.sixWords F k)
        (simpleRoot (HXP1EX22Aux.OrderedNodes.a F)) =
        cs.geometricRepresentation w (simpleRoot (HXP1EX22Aux.OrderedNodes.a F)) := by
      simpa [HXP1EX22Aux.point, HXP1EX22Aux.plane] using (HXP1EX22Aux.word_action F k (1, 0)).trans (hk (1, 0)).symm
    have hb : cs.geometricRepresentation (HXP1EX22Aux.sixWords F k)
        (simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) =
        cs.geometricRepresentation w (simpleRoot (HXP1EX22Aux.OrderedNodes.b F)) := by
      simpa [HXP1EX22Aux.point, HXP1EX22Aux.plane] using (HXP1EX22Aux.word_action F k (0, 1)).trans (hk (0, 1)).symm
    rw [← HXP1EX22Aux.expand F v]
    simp only [HXP1EX22Aux.plane, map_add, map_smul, ha, hb]
  simpa using (Fintype.card_congr (Equiv.ofBijective (HXP1EX22Aux.sixWords F) ⟨hi, hs⟩)).symm

private theorem map_top (w : W) : (⊤ : Space).map (cs.geometricRepresentation w) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact fun v => ⟨cs.geometricRepresentation w⁻¹ v, geometricRepresentation_apply_inv_apply cs w v⟩

private theorem same_top_iff (Z : Space) : P2L2.SameType cs ⊤ Z ↔ Z = ⊤ := by
  exact ⟨fun ⟨w, h⟩ => h.trans (map_top w), fun h => ⟨1, h.trans (map_top (1 : W)).symm⟩⟩

private theorem rank_top (hc : Fintype.card B = 2) : Module.finrank ℝ (⊤ : Space) = 2 := by
  rw [finrank_top, Module.finrank_finsupp_self, hc]

private theorem top_of_rank (hc : Fintype.card B = 2) (Z : Space)
    (hZ : Module.finrank ℝ Z = 2) : Z = ⊤ :=
  Submodule.eq_of_le_of_finrank_le le_top (by rw [rank_top hc, hZ])

private theorem top_stabilizers (F : HXP1EX22Aux.OrderedNodes χ) :
    P2T1.cardN cs (⊤ : Space) = 6 ∧ P2T1.cardWX cs (⊤ : Space) = 1 := by
  have normalizer : {u : W | (⊤ : Space).map (cs.geometricRepresentation u) = ⊤} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact map_top (cs := cs) u
  have fixers : {u : W | ∀ x ∈ (⊤ : Space), cs.geometricRepresentation u x = x} = {1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Submodule.mem_top, true_implies, Set.mem_singleton_iff]
    constructor
    · intro hu
      apply geometricRepresentation_injective cs
      apply LinearMap.ext
      intro x
      rw [hu x, geometricRepresentation_one_apply]
    · rintro rfl
      exact geometricRepresentation_one_apply cs
  constructor
  · rw [P2T1.cardN, normalizer, Set.ncard_univ, Nat.card_eq_fintype_card, group_card F]
    rfl
  · rw [P2T1.cardWX, fixers]
    simp

open Classical in
private theorem ncard_clusters (P : Labels → Prop) (hP : ∀ C, P C → IsCl χ 2 C) :
    {C | P C}.ncard = ((gammaP χ 2).filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun h => ⟨(hP C h).1, h⟩, And.right⟩

private theorem top_full_blocks (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2)
    (hm : ∀ i j : B, i ≠ j → M i j = 3) (ρ ρ' : V × ℕ → ℕ)
    (hρ : IsLabOrd cs χ 2 ρ) (hρ' : IsLabOrd cs (swapC χ) 2 ρ')
    (hTop : P2T1.IsFlat cs (⊤ : Space)) :
    P1EQF.bFull cs χ 2 ρ ⊤ = 30 := by
  classical
  have hir := irreducible F hm
  have hm2 : 1 ≤ (2 : ℕ) := by decide
  have rank_criterion {ψ : Bicolouring cs} {C : Labels} (D : Labels)
      (hC : IsCl ψ 2 C) (hD : D ⊆ C) :
      P2L2.SameType cs (⊤ : Space) (Submodule.span ℝ (lamL ψ '' (D : Set (V × ℕ)))) ↔ D.card = 2 := by
    rw [same_top_iff]
    have hd : Module.finrank ℝ (Submodule.span ℝ (lamL ψ '' (D : Set (V × ℕ)))) = D.card := by
      have hSpan : Submodule.span ℝ (lamL ψ '' (D : Set (V × ℕ))) =
          Submodule.span ℝ ((D.image (lamL ψ) : Finset V) : Set V) := by rw [Finset.coe_image]
      rw [hSpan]
      exact (HXP1EQFAux.cluster_base_flat cs ψ hir hm2 hC hD).2
    exact ⟨fun h => by rw [← hd, h, rank_top hc], fun h => top_of_rank hc _ (hd.trans h)⟩
  have qFull : P1K57.QF cs χ 2 ρ ⊤ = 5 := by
    unfold P1K57.QF
    calc
      _ = {C : Labels | IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = 2}.ncard := by
        apply congrArg Set.ncard
        ext C
        simp only [Set.mem_ofPred_eq, Finset.coe_image]
        apply and_congr_right
        intro hC
        exact rank_criterion (Dset χ 2 ρ C) hC (P1F3R.Dset_sub' χ 2 ρ C)
      _ = _ := by
        rw [ncard_clusters (χ := χ) (fun C => IsCl χ 2 C ∧ (Dset χ 2 ρ C).card = 2) (fun _ h => h.1)]
        refine Eq.trans ?_ ((P1EX22.unitProof_P1EX22 B W M cs χ hc hm).2.1 ρ hρ).2.2
        apply congrArg Finset.card
        ext C
        simp only [Finset.mem_filter]
  have h := (P1K57Z.unitProof_P1K57Z.1 B W M cs hir χ 2 hm2 ρ hρ ρ' hρ' ⊤ hTop).1
  change (P1EQF.bFull cs χ 2 ρ ⊤ : ℤ) * P2T1.cardWX cs ⊤ =
    P2T1.cardN cs ⊤ * (P1K57.QF cs χ 2 ρ ⊤ : ℤ) at h
  obtain ⟨hn, hw⟩ := top_stabilizers F
  norm_num [hn, hw, qFull] at h
  exact_mod_cast h

private theorem counts_from_flat_sums (hc : Fintype.card B = 2) (b : Space → ℕ)
    (t : ℕ) (hBot : P2T1.IsFlat cs (⊥ : Space)) (hTop : P2T1.IsFlat cs (⊤ : Space))
    (h : ∀ Y : Space, P2T1.IsFlat cs Y → ∑ X ∈ HXP1BLCAAux.flatsBelow cs Y, b X = t ^ Module.finrank ℝ Y) :
    (∀ Z : Space, P2T1.IsFlat cs Z →
      (Module.finrank ℝ Z = 0 → b Z = 1) ∧
      (Module.finrank ℝ Z = 1 → b Z = t - 1) ∧
      (Module.finrank ℝ Z = 2 → b Z = b ⊤)) ∧
    ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z), b Z = t ^ 2 := by
  classical
  have bot_only : HXP1BLCAAux.flatsBelow cs (⊥ : Space) = {⊥} := by
    ext Z
    simp only [HXP1BLCAAux.memFlatsBelow, le_bot_iff, Finset.mem_singleton]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hBot, e⟩⟩
  have hb : b ⊥ = 1 := by simpa [bot_only] using h ⊥ hBot
  constructor
  · intro Z hZ
    refine ⟨fun hz => (Submodule.finrank_eq_zero.mp hz).symm ▸ hb, ?_,
      fun hz => congrArg b (top_of_rank hc Z hz)⟩
    intro hz
    have hne : (⊥ : Space) ≠ Z := by intro e; subst Z; simp at hz
    have hpair : HXP1BLCAAux.flatsBelow cs Z = {⊥, Z} := by
      ext X
      simp only [HXP1BLCAAux.memFlatsBelow, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hle⟩
        by_cases hx : Module.finrank ℝ X = 0
        · exact Or.inl (Submodule.finrank_eq_zero.mp hx)
        · exact Or.inr (Submodule.eq_of_le_of_finrank_le hle (by omega))
      · rintro (rfl | rfl)
        · exact ⟨hBot, bot_le⟩
        · exact ⟨hZ, le_rfl⟩
    have hline := h Z hZ
    rw [hpair, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
      Finset.sum_singleton, hb, hz, pow_one] at hline
    omega
  · have mem_top (Z : Space) : Z ∈ HXP1BLCAAux.flatsBelow cs ⊤ ↔ P2T1.IsFlat cs Z := by
      simp only [HXP1BLCAAux.memFlatsBelow, le_top, and_true]
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => (mem_top Z).symm), h ⊤ hTop, rank_top hc]

private theorem block_counts (F : HXP1EX22Aux.OrderedNodes χ) (hc : Fintype.card B = 2)
    (hm : ∀ i j : B, i ≠ j → M i j = 3) (ρ : V × ℕ → ℕ) (hρ : IsLabOrd cs χ 2 ρ)
    (ρ' : V × ℕ → ℕ) (hρ' : IsLabOrd cs (swapC χ) 2 ρ') :
    (∀ Z : Space, P2T1.IsFlat cs Z →
      (Module.finrank ℝ Z = 0 → P1EQF.bFull cs χ 2 ρ Z = 1 ∧ P1EQF.bPos cs χ 2 ρ' Z = 1) ∧
      (Module.finrank ℝ Z = 1 → P1EQF.bFull cs χ 2 ρ Z = 6 ∧ P1EQF.bPos cs χ 2 ρ' Z = 4) ∧
      (Module.finrank ℝ Z = 2 → P1EQF.bFull cs χ 2 ρ Z = 30 ∧ P1EQF.bPos cs χ 2 ρ' Z = 12)) ∧
    ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z), P1EQF.bFull cs χ 2 ρ Z = 49 ∧
    ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z), P1EQF.bPos cs χ 2 ρ' Z = 25 := by
  classical
  have hBot : P2T1.IsFlat cs (⊥ : Space) := by
    have hn : ((gammaP χ 2).filter (IsCl χ 2)).Nonempty := by
      apply Finset.card_pos.mp
      rw [(P1EX22.unitProof_P1EX22 B W M cs χ hc hm).1]
      decide
    obtain ⟨C, hC⟩ := hn
    have hf := HXP1EQFAux.cluster_base_flat cs χ (irreducible F hm) (by decide : 1 ≤ (2 : ℕ))
      (Finset.mem_filter.mp hC).2 (Finset.empty_subset C)
    simpa using hf.1
  have hTop : P2T1.IsFlat cs (⊤ : Space) := ⟨∅, by simp, by simp⟩
  have bFull_top := top_full_blocks F hc hm ρ ρ' hρ hρ' hTop
  obtain ⟨μ, hμ, hsum⟩ := HXP1BLCAAux.characteristicSum cs
  have hCox : P2L2.hC χ = 3 := HXP1EX22Aux.order_three F
  have hc53 := P1BLCZ.unitProof_P1BLCZ.1.1 B W M cs (irreducible F hm) χ 2
    (by decide) ρ hρ ρ' hρ' μ hμ
  have counts (Z : Space) (hZ : P2T1.IsFlat cs Z) :
      (P1EQF.bFull cs χ 2 ρ Z : ℤ) = P2T1.chiX cs μ Z 7 ∧
      (P1EQF.bPos cs χ 2 ρ' Z : ℤ) = P2T1.chiX cs μ Z 5 := by
    have h := hc53 Z hZ
    norm_num [hCox] at h
    simpa only [P1EQF.bFull, P1EQF.bPos, P1BLC.blkF, P1BLC.blkP, P1BLC.spanPts, Finset.coe_image] using h
  have full_sum (Y : Space) (hY : P2T1.IsFlat cs Y) :
      ∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, P1EQF.bFull cs χ 2 ρ Z = 7 ^ Module.finrank ℝ Y := by
    have he : (∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, (P1EQF.bFull cs χ 2 ρ Z : ℤ)) = 7 ^ Module.finrank ℝ Y := by
      rw [← hsum Y hY 7]
      exact Finset.sum_congr rfl fun Z hZ => (counts Z ((HXP1BLCAAux.memFlatsBelow cs Z Y).1 hZ).1).1
    exact_mod_cast he
  have pos_sum (Y : Space) (hY : P2T1.IsFlat cs Y) :
      ∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, P1EQF.bPos cs χ 2 ρ' Z = 5 ^ Module.finrank ℝ Y := by
    have he : (∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, (P1EQF.bPos cs χ 2 ρ' Z : ℤ)) = 5 ^ Module.finrank ℝ Y := by
      rw [← hsum Y hY 5]
      exact Finset.sum_congr rfl fun Z hZ => (counts Z ((HXP1BLCAAux.memFlatsBelow cs Z Y).1 hZ).1).2
    exact_mod_cast he
  obtain ⟨hf, full_total⟩ := counts_from_flat_sums hc _ 7 hBot hTop full_sum
  obtain ⟨hp, pos_total⟩ := counts_from_flat_sums hc _ 5 hBot hTop pos_sum
  let flats := HXP1BLCAAux.flatsBelow cs (⊤ : Space)
  let lines := (flats.erase ⊤).erase ⊥
  have htop_mem : (⊤ : Space) ∈ flats := (HXP1BLCAAux.memFlatsBelow cs ⊤ ⊤).2 ⟨hTop, le_rfl⟩
  have hbot_mem : (⊥ : Space) ∈ flats.erase ⊤ := by
    apply Finset.mem_erase.2
    refine ⟨?_, (HXP1BLCAAux.memFlatsBelow cs ⊥ ⊤).2 ⟨hBot, bot_le⟩⟩
    intro h
    have e := congrArg (fun Z : Space => Module.finrank ℝ Z) h
    simp [rank_top hc] at e
  have decompose (b : Space → ℕ) (n : ℕ)
      (eval : ∀ Z : Space, P2T1.IsFlat cs Z → Module.finrank ℝ Z = 1 → b Z = n) :
      (∑ Z ∈ flats, b Z) = lines.card * n + b ⊥ + b ⊤ := by
    have line_sum : (∑ Z ∈ lines, b Z) = lines.card * n := by
      calc
        _ = ∑ _ ∈ lines, n := by
          apply Finset.sum_congr rfl
          intro Z hZ
          obtain ⟨hne_bot, hZ⟩ := Finset.mem_erase.1 hZ
          obtain ⟨hne_top, hZ⟩ := Finset.mem_erase.1 hZ
          have hZflat := ((HXP1BLCAAux.memFlatsBelow cs Z ⊤).1 hZ).1
          have hle : Module.finrank ℝ Z ≤ 2 := by
            rw [← rank_top hc]
            exact Submodule.finrank_mono le_top
          have h0 : Module.finrank ℝ Z ≠ 0 := fun e => hne_bot (Submodule.finrank_eq_zero.mp e)
          have h2 : Module.finrank ℝ Z ≠ 2 := fun e => hne_top (top_of_rank hc Z e)
          exact eval Z hZflat (by omega)
        _ = _ := by simp
    rw [← Finset.sum_erase_add flats b htop_mem, ← Finset.sum_erase_add (flats.erase ⊤) b hbot_mem]
    exact congrArg (fun k => k + b ⊥ + b ⊤) line_sum
  have full_at_top : (∑ Z ∈ flats, P1EQF.bFull cs χ 2 ρ Z) = 49 := by
    simpa [rank_top hc] using full_sum ⊤ hTop
  have pos_at_top : (∑ Z ∈ flats, P1EQF.bPos cs χ 2 ρ' Z) = 25 := by
    simpa [rank_top hc] using pos_sum ⊤ hTop
  rw [decompose (P1EQF.bFull cs χ 2 ρ) 6 (fun Z hZ h => (hf Z hZ).2.1 h),
    (hf ⊥ hBot).1 (by simp), bFull_top] at full_at_top
  have line_number : lines.card = 3 := by omega
  rw [decompose (P1EQF.bPos cs χ 2 ρ') 4 (fun Z hZ h => (hp Z hZ).2.1 h),
    (hp ⊥ hBot).1 (by simp), line_number] at pos_at_top
  have bPos_top : P1EQF.bPos cs χ 2 ρ' ⊤ = 12 := by omega
  refine ⟨?_, by simpa using full_total, by simpa using pos_total⟩
  intro Z hZ
  obtain ⟨hf0, hf1, hf2⟩ := hf Z hZ
  obtain ⟨hp0, hp1, hp2⟩ := hp Z hZ
  exact ⟨fun h => ⟨hf0 h, hp0 h⟩, fun h => ⟨hf1 h, hp1 h⟩,
    fun h => ⟨(hf2 h).trans bFull_top, (hp2 h).trans bPos_top⟩⟩

end HXP1EX22BAux

open private HXP1EX22Aux.frame_exists from Library.Steps.P1ex22

theorem P1EX22B.unitProof_P1EX22B : P1EX22B.UNIT_P1EX22B := by
  classical
  intro B W _ _ M _ _ _ cs χ hc hm
  obtain ⟨F⟩ := HXP1EX22Aux.frame_exists χ hc hm
  refine ⟨?_, HXP1EX22BAux.positive_multiplicities F hc, HXP1EX22BAux.block_counts F hc hm⟩
  rw [HXP1EX22BAux.positive_clusters F hc, Finset.card_map]
  decide
