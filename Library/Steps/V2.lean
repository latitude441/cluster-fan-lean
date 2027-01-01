/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E3a
public import Library.Steps.V1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace V2

open F16

def UNIT_V2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs),
      ∃ (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ)),
        ∀ S ∈ gammaC χ, (∀ b ∈ S, ℓ S b = v b) ∧ (∀ b ∈ aPos cs, b ∉ S → ℓ S b < v b)

end V2

namespace HXV2Aux

open F16 HXV1Aux

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} (χ : Bicolouring cs)

/-- Lemma 4.1 for a set of labels given as a `Set`. -/
theorem pivot (S : Set (B →₀ ℝ)) (hS : S ⊆ (aPos cs : Set (B →₀ ℝ))) (hne : S.Nonempty) : HasPivot χ S := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨n, i, hni⟩ := (F49.rot_neg cs χ).1 b (hS hb)
  exact pivot_iter χ n S hS b hb i hni

/-- The paper's induction: the statement for the labels of a set `T` of labels only (all cluster faces `S`). -/
theorem values_on (n : ℕ) : ∀ T : Finset (B →₀ ℝ), T.card = n → T ⊆ aPos cs →
    ∃ (v : (B →₀ ℝ) → ℝ) (ℓ : Finset (B →₀ ℝ) → ((B →₀ ℝ) →ₗ[ℝ] ℝ)),
      ∀ S ∈ gammaC χ, (∀ b ∈ S, b ∈ T → ℓ S b = v b) ∧ (∀ b ∈ T, b ∉ S → ℓ S b < v b) := by
  classical
  induction n with
  | zero =>
    intro T hT _
    rw [Finset.card_eq_zero] at hT
    subst hT
    refine ⟨0, 0, fun S _ => ⟨fun b _ hb => by simp at hb, fun b hb => by simp at hb⟩⟩
  | succ n ih =>
    intro T hT hTs
    have hne : (↑T : Set (B →₀ ℝ)).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨x, hx⟩
    obtain ⟨a, haT, d, hd1, hd2, hd3⟩ := pivot χ (↑T) (fun x hx => hTs hx) hne
    have haT' : a ∈ T := haT
    obtain ⟨v, ℓ, h⟩ := ih (T.erase a) (by rw [Finset.card_erase_of_mem haT', hT]; rfl)
      (fun x hx => hTs (Finset.mem_of_mem_erase hx))
    set Mv : ℝ := 1 + ∑ S ∈ gammaC χ, |ℓ S a| with hMv
    have hMa : ∀ S ∈ gammaC χ, ℓ S a < Mv := by
      intro S hS
      have h1 : |ℓ S a| ≤ ∑ S ∈ gammaC χ, |ℓ S a| :=
        Finset.single_le_sum (f := fun S => |ℓ S a|) (fun _ _ => abs_nonneg _) hS
      have h2 := le_abs_self (ℓ S a)
      linarith
    refine ⟨fun b => if b = a then Mv else v b,
      fun S => if a ∈ S then ℓ S + (Mv - ℓ S a) • d else ℓ S, ?_⟩
    intro S hS
    have hcomp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Compat χ x y := (Finset.mem_filter.mp hS).2
    obtain ⟨h1, h2⟩ := h S hS
    constructor
    · intro b hbS hbT
      beta_reduce
      by_cases hba : b = a
      · subst hba
        rw [if_pos hbS, if_pos rfl, LinearMap.add_apply, LinearMap.smul_apply, hd1, smul_eq_mul]
        ring
      · have hbT' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hbT⟩
        rw [if_neg hba]
        by_cases haS : a ∈ S
        · have hdb : d b = 0 := hd3 b hbT hba (hcomp a haS b hbS (Ne.symm hba))
          rw [if_pos haS, LinearMap.add_apply, LinearMap.smul_apply, hdb, smul_eq_mul, mul_zero, add_zero]
          exact h1 b hbS hbT'
        · rw [if_neg haS]
          exact h1 b hbS hbT'
    · intro b hbT hbS
      beta_reduce
      by_cases hba : b = a
      · subst hba
        rw [if_neg hbS, if_pos rfl]
        exact hMa S hS
      · have hbT' : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hbT⟩
        have hlt := h2 b hbT' hbS
        rw [if_neg hba]
        by_cases haS : a ∈ S
        · have hdb : d b ≤ 0 := hd2 b hbT hba
          have hpos : 0 < Mv - ℓ S a := by linarith [hMa S hS]
          rw [if_pos haS, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
          nlinarith
        · rw [if_neg haS]
          exact hlt

end HXV2Aux

theorem V2.unitProof_V2 : V2.UNIT_V2 := by
  intro B W _ M _ _ cs χ
  classical
  obtain ⟨v, ℓ, h⟩ := HXV2Aux.values_on χ (F16.aPos cs).card (F16.aPos cs) rfl (subset_refl _)
  refine ⟨v, ℓ, fun S hS => ⟨fun b hb => (h S hS).1 b hb ?_, fun b hb hbS => (h S hS).2 b hb hbS⟩⟩
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hb
