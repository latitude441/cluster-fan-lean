/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blk
public import Library.Steps.P1t51bt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7L24D

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- Definition 2.2 of the earlier paper on parabolic geometry and homology, the equality: -/
def UNIT_P7L24D : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ,
      IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) →
        P1BLK.Dpos χ m ρ' C =
          C.filter fun a => ∃ a' : (B →₀ ℝ) × ℕ, a'.1 ∈ positiveRoots cs ∧
            IsCl χ m (insert a' (C.erase a)) ∧ ρ' (P1T51B.H χ m a') < ρ' (P1T51B.H χ m a)

end P7L24D

namespace HXP7L24DAux

open F1 F16 FUSS P1OF

open Classical in
private theorem lexLt_exchange_iff {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ)
    {S : Finset ((B →₀ ℝ) × ℕ)} {x y : (B →₀ ℝ) × ℕ}
    (hX : IsCl χ m (insert x S)) (hY : IsCl χ m (insert y S))
    (hx : x ∉ S) (hy : y ∉ S) :
    lexLt ρ (insert x S) (insert y S) ↔ ρ x < ρ y := by
  classical
  have hxL := P1F3R.cl_sub_labels χ m hX
  have hyL := P1F3R.cl_sub_labels χ m hY
  have hinj : Set.InjOn ρ ↑(insert x (insert y S)) := by
    apply hρ.1.mono
    apply Finset.coe_subset.mpr
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hxL (Finset.mem_insert_self _ _)
    · exact hyL hu
  refine ⟨?_, P1F3R.lexLt_exchange ρ S x y hx hy hinj⟩
  intro hlex
  rcases lt_trichotomy (ρ x) (ρ y) with hlt | heq | hgt
  · exact hlt
  · have hxy : x = y := hinj (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) heq
    subst y
    exact (P1F1.lexLt_irrefl ρ _ hlex).elim
  · have hinj' : Set.InjOn ρ ↑(insert y (insert x S)) := by
      rwa [Finset.insert_comm y x S]
    exact (HXP1T51BAux.P1MIN3.lexLt_asymm ρ _ _ hlex
      (P1F3R.lexLt_exchange ρ S y x hy hx hinj' hgt)).elim

end HXP7L24DAux

theorem P7L24D.unitProof_P7L24D : P7L24D.UNIT_P7L24D := by
  intro B W _ decB M _ _ cs hirr χ m hm ρ hρ C hC hpC
  classical
  have hDec : decB = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst decB
  ext a
  simp only [P1BLK.Dpos, Finset.mem_filter]
  refine and_congr_right fun ha => ?_
  let half := P1T51B.H χ m
  let ridge := C.erase a
  change half a ∈ P1OF.Dset (P1T51B.swapC χ) m ρ (C.image half) ↔
    ∃ b, b.1 ∈ F16.positiveRoots cs ∧ P1OF.IsCl χ m (insert b ridge) ∧ ρ (half b) < ρ (half a)
  have hCL := P1F3R.cl_sub_labels χ m hC
  have hRC : ridge ⊆ C := Finset.erase_subset a C
  have hRcard : ridge.card + 1 = C.card := Finset.card_erase_add_one ha
  have hFreshImage {b : (B →₀ ℝ) × ℕ} (hbL : b ∈ FUSS.labelsM cs m) (hb : b ∉ ridge) :
      half b ∉ ridge.image half := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hxb := HXP1T51BAux.halfStep_injOn χ hm (hCL (hRC hx)) hbL he
    exact hb (hxb ▸ hx)
  have haHalf : half a ∉ ridge.image half :=
    hFreshImage (hCL ha) (Finset.notMem_erase a C)
  have hCeq : C.image half = insert (half a) (ridge.image half) := by
    rw [← Finset.image_insert, Finset.insert_erase ha]
  have hErase : (C.image half).erase (half a) = ridge.image half := by
    rw [hCeq, Finset.erase_insert haHalf]
  have hHC : P1OF.IsCl (P1T51B.swapC χ) m (C.image half) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hExchange {b : (B →₀ ℝ) × ℕ} (hB : P1OF.IsCl χ m (insert b ridge)) :
      P1OF.lexLt ρ ((insert b ridge).image half) (C.image half) ↔ ρ (half b) < ρ (half a) := by
    have hBL := P1F3R.cl_sub_labels χ m hB
    have hb : b ∉ ridge := by
      intro hb
      have hSize := hB.2.trans hC.2.symm
      rw [Finset.insert_eq_of_mem hb] at hSize
      omega
    have hbHalf := hFreshImage (hBL (Finset.mem_insert_self b ridge)) hb
    have hHB := (HXP1T51BAux.halfStep_cluster_iff χ hm hBL).2 hB
    change P1OF.IsCl (P1T51B.swapC χ) m ((insert b ridge).image half) at hHB
    rw [Finset.image_insert] at hHB
    rw [Finset.image_insert, hCeq]
    exact HXP7L24DAux.lexLt_exchange_iff (P1T51B.swapC χ) m ρ hρ hHB (hCeq ▸ hHC) hbHalf haHalf
  constructor
  · intro hDset
    have hR := P1FCP.gammaP_sub χ m hC.1 hRC
    obtain ⟨D, hD, hpD, hRD, hFirst⟩ :=
      HXP1T51BAux.firstPositiveLift χ hirr hm hρ hR (fun x hx => hpC x (hRC hx))
    change P1OF.IsFirst (P1T51B.swapC χ) m ρ (D.image half) (ridge.image half) at hFirst
    have hNe : C.image half ≠ D.image half := by
      intro he
      rw [← he] at hFirst
      exact haHalf (P1F3R.D_of_first (P1T51B.swapC χ) m ρ _ _ hFirst.2.1 hFirst hDset)
    have hEarlier := hFirst.2.2 _ hHC (Finset.image_subset_image hRC) hNe
    obtain ⟨b, _, hb⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hRD, hRcard.trans (hC.2.trans hD.2.symm)⟩
    have hB : P1OF.IsCl χ m (insert b ridge) := hb.symm ▸ hD
    refine ⟨b, hpD b (hb ▸ Finset.mem_insert_self b ridge), hB, (hExchange hB).mp ?_⟩
    rwa [hb]
  · rintro ⟨b, _, hB, hlt⟩
    unfold P1OF.Dset
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem half ha, (insert b ridge).image half,
      (HXP1T51BAux.halfStep_cluster_iff χ hm (P1F3R.cl_sub_labels χ m hB)).2 hB,
      ?_, (hExchange hB).mpr hlt⟩
    rw [hErase]
    exact Finset.image_subset_image (Finset.subset_insert b ridge)
