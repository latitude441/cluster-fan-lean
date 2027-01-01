/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP11A

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (a): the three identities of the Wall form. -/
def UNIT_CAP11A : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
      (∀ x y : V, eulerForm γ x y + eulerForm γ y x = ⟪x, y⟫_ℝ) ∧
      (∀ x : V, eulerForm γ x x = ‖x‖ ^ 2 / 2) ∧
      (∀ x y : V, eulerForm γ (γ x) y = - eulerForm γ y x)

end CAP11A

theorem CAP11A.unitProof_CAP11A : CAP11A.UNIT_CAP11A := by
  intro V _ _ _ γ hγ
  rcases RSV1.unitProof_RSV1 V γ hγ with ⟨_, hSymm, hDiag⟩
  refine ⟨hSymm, hDiag, ?_⟩
  intro x y
  have hInv : RSV1.resolvent γ * (1 - γ.toLinearEquiv.toLinearMap) = 1 :=
    Ring.inverse_mul_cancel _ (RSV1.isUnit_one_sub γ hγ)
  have hVector : RSV1.resolvent γ (x - γ x) = x := by
    change (RSV1.resolvent γ * (1 - γ.toLinearEquiv.toLinearMap)) x = (1 : Module.End ℝ V) x
    rw [hInv]
  rw [map_sub] at hVector
  have hDifference : RSV1.eulerForm γ x y - RSV1.eulerForm γ (γ x) y = inner ℝ x y := by
    unfold RSV1.eulerForm
    rw [← inner_sub_left, hVector]
  linarith only [hDifference, hSymm x y]
