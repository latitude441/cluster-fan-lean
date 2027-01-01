/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.Steps.P5p91

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6CYC

open F16

open Classical in
/-- The compatibility relation of `I₂(m)` is a cycle on its `m + 2` labels. -/
def CYC : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
    (χ : Bicolouring cs),
    (aPos cs).card = m + 2 ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
    (∀ a ∈ aPos cs, ¬ Compat χ a a) ∧
    (∀ a ∈ aPos cs, ((aPos cs).filter (fun b => Compat χ a b)).card = 2) ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
      Relation.ReflTransGen (fun x y => x ∈ aPos cs ∧ y ∈ aPos cs ∧ Compat χ x y) a b)

def UNIT_P6CYC : Prop := CYC

end P6CYC

namespace HXP6CYCAux

open F16 HXP5P91Aux

variable {m : ℕ} {W : Type} [Group W] [Finite W]
variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)

local notation "Z" => ZMod (m + 2)
local notation "V" => Fin 2 →₀ ℝ

/-- Consecutive residues give precisely the compatible pairs of almost positive roots. -/
theorem exists_cycle_labelling (hm : 3 ≤ m) :
    ∃ L : Z → V, Function.Injective L ∧ (∀ x, L x ∈ aPos cs) ∧
      (∀ a ∈ aPos cs, ∃ x, L x = a) ∧
      (∀ x y, Compat χ (L x) (L y) ↔ y = x + 1 ∨ y = x - 1) := by
  obtain ⟨w, hw⟩ := exists_colour hm cs χ false
  obtain ⟨b, hb⟩ := exists_colour hm cs χ true
  have hwb : w ≠ b := by rintro rfl; simp [hw] at hb
  obtain ⟨L, hinj, hmem, hsurj, hrot, hzero, hone, hneg⟩ :=
    cycle_coordinates cs χ hm hw hb
  refine ⟨L, hinj, hmem, hsurj, ?_⟩
  have hwhite : L (-2) = simpleRoot w := by
    apply (F44.Bridge.rphi_bijOn cs χ).injOn (hmem _) (F44.Vert.simpleRoot_mem_aPos cs w)
    rw [hrot, neg_add_cancel, hzero, F44.Vert.rphi_white χ hw]
  let P (x : Z) := ∀ y, Compat χ (L x) (L y) ↔ y = x + 1 ∨ y = x - 1
  have white : P 0 := by
    intro y
    rw [hzero, neighbours_negative cs χ hm hwb (hmem y), ← hneg, ← hone,
      hinj.eq_iff, hinj.eq_iff]
    simp
  have black : P (-1) := by
    intro y
    rw [hneg, neighbours_negative cs χ hm hwb.symm (hmem y), ← hzero, ← hwhite,
      hinj.eq_iff, hinj.eq_iff, show (-1 : Z) + 1 = 0 by ring,
      show (-1 : Z) - 1 = -2 by ring]
    exact or_comm
  have shift (x y : Z) :
      Compat χ (L (x + 2)) (L (y + 2)) ↔ Compat χ (L x) (L y) := by
    by_cases h : x = y
    · subst y
      simp [F44.Bridge.not_compat_self cs (irred hm)]
    · rw [← hrot x, ← hrot y]
      exact F44.Bridge.compat_rphi cs (irred hm) χ (hmem x) (hmem y) (hinj.ne h)
  have step (x : Z) (hx : P x) : P (x + 2) := by
    intro y
    have h := (shift x (y - 2)).trans (hx (y - 2))
    simpa only [sub_add_cancel, sub_eq_iff_eq_add,
      show x + 1 + 2 = x + 2 + 1 by ring,
      show x - 1 + 2 = x + 2 - 1 by ring] using h
  -- Two consecutive starting residues cover both parities under the shift by two.
  have rows (k : ℕ) : P (k : Z) ∧ P ((k : Z) - 1) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_sub] using And.intro white black
    | succ k ih =>
      have next := step _ ih.2
      rw [show (k : Z) - 1 + 2 = (k : Z) + 1 by ring] at next
      simpa only [Nat.cast_succ, add_sub_cancel_right] using And.intro next ih.1
  intro x
  simpa only [ZMod.natCast_zmod_val] using (rows x.val).1

open Classical in
theorem degree_two_in_coordinates (hm : 3 ≤ m) (L : Z → V) (hinj : Function.Injective L)
    (hmem : ∀ x, L x ∈ aPos cs) (hsurj : ∀ a ∈ aPos cs, ∃ x, L x = a)
    (hadj : ∀ x y, Compat χ (L x) (L y) ↔ y = x + 1 ∨ y = x - 1) (x : Z) :
    ((aPos cs).filter (fun b => Compat χ (L x) b)).card = 2 := by
  classical
  have neighbours : (aPos cs).filter (fun b => Compat χ (L x) b) =
      {L (x + 1), L (x - 1)} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hc⟩
      obtain ⟨y, rfl⟩ := hsurj b hb
      exact ((hadj x y).1 hc).imp (congrArg L) (congrArg L)
    · rintro (rfl | rfl)
      · exact ⟨hmem _, (hadj _ _).2 (Or.inl rfl)⟩
      · exact ⟨hmem _, (hadj _ _).2 (Or.inr rfl)⟩
  rw [neighbours]
  apply Finset.card_pair
  intro h
  have he := hinj h
  have htwo : (2 : Z) ≠ 0 := small_cast_ne_zero hm (k := 2) (by decide) (by decide)
  apply htwo
  linear_combination he

theorem chain_in_coordinates (L : Z → V) (hmem : ∀ x, L x ∈ aPos cs)
    (hadj : ∀ x, Compat χ (L x) (L (x + 1))) (x y : Z) :
    Relation.ReflTransGen (fun a b => a ∈ aPos cs ∧ b ∈ aPos cs ∧ Compat χ a b) (L x) (L y) := by
  let edge (a b : V) := a ∈ aPos cs ∧ b ∈ aPos cs ∧ Compat χ a b
  have walk (k : ℕ) : Relation.ReflTransGen edge (L x) (L (x + (k : Z))) := by
    induction k with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.tail ⟨hmem _, hmem _, hadj _⟩
  simpa only [ZMod.natCast_zmod_val, show x + (y - x) = y by ring] using walk (y - x).val

end HXP6CYCAux

theorem P6CYC.unitProof_P6CYC : P6CYC.UNIT_P6CYC := by
  classical
  intro m hm W _ _ cs χ
  obtain ⟨L, hinj, hmem, hsurj, hadj⟩ := HXP6CYCAux.exists_cycle_labelling cs χ hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have himage : Finset.univ.image L = F16.aPos cs := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ hmem x, hsurj a⟩
    rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  · intro a ha b hb
    by_cases h : a = b
    · subst b
      rfl
    · exact F44.Bridge.compat_symm cs (HXP5P91Aux.irred hm) χ ha hb h
  · exact fun a _ => F44.Bridge.not_compat_self cs (HXP5P91Aux.irred hm) χ a
  · intro a ha
    obtain ⟨x, rfl⟩ := hsurj a ha
    exact HXP6CYCAux.degree_two_in_coordinates cs χ hm L hinj hmem hsurj hadj x
  · intro a ha b hb
    obtain ⟨x, rfl⟩ := hsurj a ha
    obtain ⟨y, rfl⟩ := hsurj b hb
    exact HXP6CYCAux.chain_in_coordinates cs χ L hmem (fun z => (hadj z _).2 (Or.inl rfl)) x y
