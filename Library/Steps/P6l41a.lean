/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6s3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6L41A

open F1 F16 P6V Classical

/-- Lemma 4.1 (1): the two partner elements agree on the ridge, and ρ(C, D)⁻¹ ρ(C, D') ∈ {1, σ_r}. -/
def UNIT_P6L41A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → IsCryst M → ∀ (χ : Bicolouring cs),
      ∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∀ D' ∈ clusters χ, ∀ r : B →₀ ℝ, IsWall χ D D' r →
        ∀ ρ ρ' : W, Partner χ C D ρ → Partner χ C D' ρ' →
          (∀ a ∈ D ∩ D', CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) =
              CoxeterSystem.geometricRepresentation cs ρ' (lpt χ a)) ∧
          (ρ⁻¹ * ρ' = 1 ∨ IsRootReflection cs r (ρ⁻¹ * ρ'))

end P6L41A

theorem P6L41A.unitProof_P6L41A : P6L41A.UNIT_P6L41A := by
  intro B W _ _ M _ _ cs hirr _ χ C hC D hD D' _ r hwall ρ ρ' hρ hρ'
  classical
  have agree (a : B →₀ ℝ) (ha : a ∈ D) (ha' : a ∈ D') :
      F16.CoxeterSystem.geometricRepresentation cs ρ (P6V.lpt χ a) =
        F16.CoxeterSystem.geometricRepresentation cs ρ' (P6V.lpt χ a) := by
    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
    intro b hb
    have pairings := (hρ b hb a ha).trans (hρ' b hb a ha').symm
    exact (F16.Glue.geometricForm_comm _ _).trans
      (pairings.trans (F16.Glue.geometricForm_comm _ _))
  constructor
  · intro a ha
    obtain ⟨haD, haD'⟩ : a ∈ D ∧ a ∈ D' := by simpa only [Finset.mem_inter] using ha
    exact agree a haD haD'
  · apply HXP6S3Aux.wall_stabilizer hD hwall
    intro a ha
    obtain ⟨haD, haD'⟩ : a ∈ D ∧ a ∈ D' := by simpa only [Finset.mem_inter] using ha
    rw [F16.Glue.geometricRepresentation_mul_apply, ← agree a haD haD',
      F16.Glue.geometricRepresentation_inv_apply_apply]
