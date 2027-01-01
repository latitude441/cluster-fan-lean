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

namespace CAP11C

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (c), first clause: T = U ⊕ (T \_E U) for U ⊆ T. -/
def UNIT_CAP11C : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) → ∀ (U T : Submodule ℝ V), U ≤ T →
      (∀ x ∈ T, ∃ u ∈ U, ∃ k ∈ T, (∀ w ∈ U, eulerForm γ k w = 0) ∧ x = u + k) ∧
      (∀ x ∈ U, (∀ w ∈ U, eulerForm γ x w = 0) → x = 0)

end CAP11C

theorem CAP11C.unitProof_CAP11C : CAP11C.UNIT_CAP11C := by
  intro V _ _ _ γ hγ U T hUT

  have hdiag : ∀ x : V, RSV1.eulerForm γ x x = ‖x‖ ^ 2 / 2 :=
    (RSV1.unitProof_RSV1 V γ hγ).2.2
  have eq_zero_of_diagonal (x : V) (hx : RSV1.eulerForm γ x x = 0) : x = 0 := by
    rw [hdiag x] at hx
    have hsq : ‖x‖ ^ 2 = 0 := by linarith only [hx]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  let form : LinearMap.BilinForm ℝ V := (innerₗ V).comp (RSV1.resolvent γ)
  let onU := form.restrict U
  have eq_zero_of_restricted_diagonal (v : U) (hv : onU v v = 0) : v = 0 :=
    Subtype.ext (eq_zero_of_diagonal (v : V) hv)
  have hOnU : onU.Nondegenerate :=
    ⟨fun v hv => eq_zero_of_restricted_diagonal v (hv v),
      fun v hv => eq_zero_of_restricted_diagonal v (hv v)⟩
  constructor
  · intro x hx
    let functional : Module.Dual ℝ U := (form x).domRestrict U
    let u := (onU.toDual hOnU).symm functional
    have hu (w : U) : onU u w = functional w :=
      LinearMap.BilinForm.apply_toDual_symm_apply (B := onU) (hB := hOnU) functional w
    refine ⟨(u : V), u.property, x - (u : V), T.sub_mem hx (hUT u.property), ?_, ?_⟩
    · intro w hw
      change form (x - (u : V)) w = 0
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact (hu ⟨w, hw⟩).symm
    · exact (add_sub_cancel (u : V) x).symm
  · intro x hx horth
    exact eq_zero_of_diagonal x (horth x hx)
