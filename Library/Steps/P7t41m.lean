/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap41r
public import Library.Steps.P1flm
public import Library.Steps.P1blc
public import Library.StepsTwo.P2t1
public import Library.Steps.P1blcz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7T41M

open F1 F16 FUSS P1OF

open Classical in
/-- Theorem 4.1 (ii) and (iv) for both parking complexes, every `m >= 1`. -/
def PROP41M : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
          (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) ∧
        (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ) =
          (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1))) ∧
      (∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ)) = ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            (-1) ^ Module.finrank ℝ X * (((cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ)) =
          (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            ((P1BLC.blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ)) = ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ^ Module.finrank ℝ Y ∧
        (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
            (-1) ^ Module.finrank ℝ X * (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ)) =
          (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) ^ Module.finrank ℝ Y)

/-- Theorem 4.1 (ii) and (iv) and Theorem B (b2). -/
def UNIT_P7T41M : Prop := PROP41M

end P7T41M

namespace HXP7T41MAux

open F16
open scoped BigOperators

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "Space" => Submodule ℝ (B →₀ ℝ)

private theorem sumChi (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (Y : Space) (hY : P2T1.IsFlat cs Y) (t : ℤ) :
    (∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), P2T1.chiX cs μ X t) =
      t ^ Module.finrank ℝ Y := by
  classical
  let flats := HXP2MOBDAux.Fl cs
  have row (X : Space) : P2T1.chiX cs μ X t =
      ∑ Z ∈ flats, if Z ≤ X then μ X Z * t ^ Module.finrank ℝ Z else 0 :=
    HXP2MOBDAux.fsum cs (· ≤ X) _
  have interval (Z : Space) (hZ : Z ∈ flats) :
      (∑ X ∈ flats, if Z ≤ X ∧ X ≤ Y then μ X Z else 0) =
        if Z = Y then 1 else 0 := by
    by_cases he : Z = Y
    · subst Z
      rw [ite_eq_left rfl, Finset.sum_eq_single Y]
      · rw [ite_eq_left ⟨le_rfl, le_rfl⟩, hμ.1 Y hY]
      · intro X _ hne
        exact ite_eq_right fun h => hne (le_antisymm h.2 h.1)
      · exact fun hn => (hn hZ).elim
    · rw [ite_eq_right he]
      change (∑ X ∈ HXP2MOBDAux.Fl cs, if Z ≤ X ∧ X ≤ Y then μ X Z else 0) = 0
      rw [← HXP2MOBDAux.fsum cs (fun X => Z ≤ X ∧ X ≤ Y) (fun X => μ X Z)]
      exact HXP2MOBDAux.mobdual cs μ hμ Z Y ((HXP2MOBDAux.mem_Fl cs Z).mp hZ) hY he
  calc
    _ = ∑ X ∈ flats, if X ≤ Y then P2T1.chiX cs μ X t else 0 :=
      HXP2MOBDAux.fsum cs (· ≤ Y) _
    _ = ∑ X ∈ flats, ∑ Z ∈ flats,
          (if Z ≤ X ∧ X ≤ Y then μ X Z else 0) * t ^ Module.finrank ℝ Z := by
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hXY : X ≤ Y
      · simp only [hXY, ite_true, row, and_true, ite_mul, zero_mul]
      · simp [hXY]
    _ = ∑ Z ∈ flats, ∑ X ∈ flats,
          (if Z ≤ X ∧ X ≤ Y then μ X Z else 0) * t ^ Module.finrank ℝ Z :=
      Finset.sum_comm
    _ = ∑ Z ∈ flats, (if Z = Y then (1 : ℤ) else 0) * t ^ Module.finrank ℝ Z := by
      refine Finset.sum_congr rfl fun Z hZ => ?_
      rw [← Finset.sum_mul, interval Z hZ]
    _ = _ := by
      have hmem : Y ∈ flats := (HXP2MOBDAux.mem_Fl cs Y).mpr hY
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hmem]

private theorem flatMeasures (μ : Space → Space → ℤ) (hμ : P2T1.IsMobius cs μ)
    (t : ℤ) (blocks faces : Space → ℤ) (htri : P1FLM.HTRI cs blocks faces)
    (hblock : ∀ X, P2T1.IsFlat cs X → blocks X = P2T1.chiX cs μ X t) :
    (∀ X, P2T1.IsFlat cs X →
      faces X = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-t)) ∧
    (∀ Y, P2T1.IsFlat cs Y →
      (∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), blocks X) =
        t ^ Module.finrank ℝ Y ∧
      (∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
        (-1) ^ Module.finrank ℝ X * faces X) = (-t) ^ Module.finrank ℝ Y) := by
  have hface (Y : Space) (hY : P2T1.IsFlat cs Y) :
      faces Y = (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-t) := by
    calc
      faces Y = ∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
          blocks X * (P1FLM.rXY cs X Y : ℤ) := htri Y hY
      _ = ∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y),
          P2T1.chiX cs μ X t * (P1FLM.rXY cs X Y : ℤ) := by
        refine finsum_mem_congr (s := {X : Space | P2T1.IsFlat cs X ∧ X ≤ Y}) rfl ?_
        intro X hX
        rw [hblock X hX.1]
      _ = _ := (HKZC.unitProof_HKZALL B W M cs μ hμ Y hY t).symm
  refine ⟨hface, ?_⟩
  intro Y hY
  constructor
  · calc
      _ = ∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), P2T1.chiX cs μ X t :=
        finsum_mem_congr (s := {X : Space | P2T1.IsFlat cs X ∧ X ≤ Y}) rfl
          (fun X hX => hblock X hX.1)
      _ = _ := sumChi cs μ hμ Y hY t
  · calc
      _ = ∑ᶠ (X : Space) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), P2T1.chiX cs μ X (-t) := by
        refine finsum_mem_congr (s := {X : Space | P2T1.IsFlat cs X ∧ X ≤ Y}) rfl ?_
        intro X hX
        rw [hface X hX.1, ← mul_assoc, ← mul_pow]
        norm_num
      _ = _ := sumChi cs μ hμ Y hY (-t)

end HXP7T41MAux

theorem P7T41M.unitProof_P7T41M : P7T41M.UNIT_P7T41M := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm μ hμ ρ hρ ρ' hρ'
  have blockCount : P1BLC.THM53D := P1BLCZ.unitProof_P1BLCZ.1.1
  have blocks := blockCount B W M cs hir χ m hm ρ hρ ρ' hρ' μ hμ
  have regions := CAP41R.unitProof_CAP41R B W M cs hir χ m hm ρ hρ ρ' hρ'
  have full := HXP7T41MAux.flatMeasures cs μ hμ ((m : ℤ) * (P2L2.hC χ : ℤ) + 1)
    (fun X => ((P1BLC.blkF cs χ m ρ (fun Z => Z = X)).ncard : ℤ))
    (fun X => (((P1OF.cpfL cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ))
    (fun Y hY => (regions Y hY).1) (fun X hX => (blocks X hX).1)
  have positive := HXP7T41MAux.flatMeasures cs μ hμ ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)
    (fun X => ((P1BLC.blkP cs χ m ρ' (fun Z => Z = X)).ncard : ℤ))
    (fun X => (((P1T51B.cpfPos cs χ m).filter fun S => P1BLC.spanPts S = X).card : ℤ))
    (fun Y hY => (regions Y hY).2) (fun X hX => (blocks X hX).2)
  refine ⟨fun X hX => ⟨full.1 X hX, positive.1 X hX⟩, ?_⟩
  intro Y hY
  obtain ⟨fullBlocks, fullFaces⟩ := full.2 Y hY
  obtain ⟨posBlocks, posFaces⟩ := positive.2 Y hY
  exact ⟨fullBlocks, fullFaces, posBlocks, posFaces⟩
