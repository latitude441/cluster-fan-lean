/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace RSV1

open scoped InnerProductSpace

/-- The resolvent `B = (1 - γ)⁻¹` of a linear isometry `γ` of `V`, as `Ring.inverse` in `Module.End ℝ V`: the
two-sided inverse of `1 - γ` whenever `1 - γ` is invertible (in finite dimension: whenever `γ` has no eigenvalue 1). -/
noncomputable def resolvent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (γ : V ≃ₗᵢ[ℝ] V) : Module.End ℝ V :=
  Ring.inverse (1 - γ.toLinearEquiv.toLinearMap)

/-- The Euler form `E(x, y) = (B x, y)`, `B = (1 - γ)⁻¹`. -/
noncomputable def eulerForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (γ : V ≃ₗᵢ[ℝ] V) (x y : V) : ℝ :=
  ⟪resolvent γ x, y⟫_ℝ

/-- `B + B* = 1`, `E(x, y) + E(y, x) = (x, y)`, `E(x, x) = ‖x‖² / 2`. -/
def UNIT_RSV1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
      resolvent γ + LinearMap.adjoint (resolvent γ) = 1 ∧
      (∀ x y : V, eulerForm γ x y + eulerForm γ y x = ⟪x, y⟫_ℝ) ∧
      (∀ x : V, eulerForm γ x x = ‖x‖ ^ 2 / 2)

section Proofs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem isUnit_one_sub (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    IsUnit (1 - γ.toLinearEquiv.toLinearMap) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  apply h1 m
  have h : m - γ m = 0 := by simpa using hm
  exact (sub_eq_zero.mp h).symm

theorem res_left (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    resolvent γ x - γ (resolvent γ x) = x := by
  have h := congrArg (fun f : Module.End ℝ V => f x)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub γ h1))
  simpa [resolvent] using h

theorem res_key (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x y : V) :
    ⟪resolvent γ x, y⟫_ℝ + ⟪x, resolvent γ y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hx := res_left γ h1 x
  have hy := res_left γ h1 y
  set p := resolvent γ x
  set q := resolvent γ y
  calc ⟪p, y⟫_ℝ + ⟪x, q⟫_ℝ = ⟪p, q - γ q⟫_ℝ + ⟪p - γ p, q⟫_ℝ := by rw [hx, hy]
    _ = ⟪p - γ p, q - γ q⟫_ℝ := by
        simp only [inner_sub_left, inner_sub_right, LinearIsometryEquiv.inner_map_map]; ring
    _ = ⟪x, y⟫_ℝ := by rw [hx, hy]

theorem res_self (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) (x : V) :
    ⟪resolvent γ x, x⟫_ℝ = ‖x‖ ^ 2 / 2 := by
  have h := res_key γ h1 x x
  have h2 : ⟪x, resolvent γ x⟫_ℝ = ⟪resolvent γ x, x⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  linarith

theorem res_add_adjoint (γ : V ≃ₗᵢ[ℝ] V) (h1 : ∀ v : V, γ v = v → v = 0) :
    resolvent γ + LinearMap.adjoint (resolvent γ) = 1 := by
  apply LinearMap.ext; intro x
  apply ext_inner_right ℝ; intro y
  rw [LinearMap.add_apply, inner_add_left, LinearMap.adjoint_inner_left]
  exact res_key γ h1 x y

end Proofs

theorem unitProof_RSV1 : UNIT_RSV1 := by
  intro V _ _ _ γ h1
  refine ⟨res_add_adjoint γ h1, ?_, ?_⟩
  · intro x y
    simp only [eulerForm]
    rw [real_inner_comm x (resolvent γ y)]
    exact res_key γ h1 x y
  · intro x
    simp only [eulerForm]
    exact res_self γ h1 x

end RSV1
