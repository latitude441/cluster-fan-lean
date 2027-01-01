/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP14A

open RSV2
open scoped InnerProductSpace

/-- Theorem 1.4 (a), first clauses: L_f = K_L(span f) = X_f^⊥ and Kr_f = γ u(f)⁻¹ is the compression of γ to L_f. -/
def UNIT_CAP14A : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      (∀ x : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ x a = 0) ↔
          x ∈ (Submodule.span ℝ (Set.range fun i => LinearMap.adjoint (resolvent γ) (b i)))ᗮ) ∧
      (∀ x : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ (x - (γ * (prodR b)⁻¹) x) a = 0) ∧
        ∀ w : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ w a = 0) →
          eulerForm γ (x - (γ * (prodR b)⁻¹) x) w = ⟪x, w⟫_ℝ)

end CAP14A

namespace HXCAP14AAux

open RSV2
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem left_annihilator_iff_orthogonal_map (γ : V ≃ₗᵢ[ℝ] V)
    (U : Submodule ℝ V) (x : V) :
    (∀ a ∈ U, eulerForm γ x a = 0) ↔ x ∈ (U.map (LinearMap.adjoint (resolvent γ)))ᗮ := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h z hz
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hz
    exact (LinearMap.adjoint_inner_right (resolvent γ) x a).trans (h a ha)
  · intro h a ha
    exact (LinearMap.adjoint_inner_right (resolvent γ) x a).symm.trans
      (h _ (Submodule.mem_map_of_mem ha))

private theorem eulerForm_displacement (γ : V ≃ₗᵢ[ℝ] V)
    (hγ : ∀ v : V, γ v = v → v = 0) (x z w : V) :
    eulerForm γ (x - γ z) w = ⟪x, w⟫_ℝ - eulerForm γ w (x - z) := by
  have hInv := congrArg (fun f : Module.End ℝ V => f z)
    (Ring.inverse_mul_cancel _ (isUnit_one_sub γ hγ))
  change resolvent γ (z - γ z) = z at hInv
  have hsplit : x - γ z = (x - z) + (z - γ z) := by abel
  have hsum := res_key γ hγ (x - z) w
  rw [real_inner_comm (resolvent γ w) (x - z), inner_sub_left] at hsum
  unfold eulerForm
  rw [hsplit, map_add, hInv, inner_add_left]
  linear_combination hsum

private theorem compression_of_moved_fixed (γ : V ≃ₗᵢ[ℝ] V)
    (hγ : ∀ v : V, γ v = v → v = 0) (u : V ≃ₗᵢ[ℝ] V) (U : Submodule ℝ V)
    (hMov : movSp u = U) (hFix : fixSp (γ * u⁻¹) = U.map (LinearMap.adjoint (resolvent γ)))
    (x : V) :
    (∀ a ∈ U, eulerForm γ (x - (γ * u⁻¹) x) a = 0) ∧
      ∀ w : V, (∀ a ∈ U, eulerForm γ w a = 0) →
        eulerForm γ (x - (γ * u⁻¹) x) w = ⟪x, w⟫_ℝ := by
  constructor
  · apply (left_annihilator_iff_orthogonal_map γ U _).2
    rw [← hFix]
    apply Submodule.sub_mem_orthogonal_of_inner_left
    intro z
    have hz := (mem_fixSp (γ * u⁻¹) (z : V)).1 z.property
    calc
      ⟪x, (z : V)⟫_ℝ = ⟪(γ * u⁻¹) x, (γ * u⁻¹) (z : V)⟫_ℝ :=
        ((γ * u⁻¹).inner_map_map x (z : V)).symm
      _ = ⟪(γ * u⁻¹) x, (z : V)⟫_ℝ := by rw [hz]
  · intro w hw
    have hDiff : x - u.symm x ∈ U := by
      rw [← hMov]
      refine ⟨u.symm x, ?_⟩
      change u (u.symm x) - u.symm x = x - u.symm x
      rw [u.apply_symm_apply]
    change eulerForm γ (x - γ (u.symm x)) w = ⟪x, w⟫_ℝ
    rw [eulerForm_displacement γ hγ, hw _ hDiff, sub_zero]

end HXCAP14AAux

theorem CAP14A.unitProof_CAP14A : CAP14A.UNIT_CAP14A := by
  intro V _ _ _ γ k b hγ hb hE
  obtain ⟨-, -, -, -, hMov, -, hFix⟩ := RSV2.unitProof_RSV2 V γ k b hγ hb hE
  refine ⟨?_, HXCAP14AAux.compression_of_moved_fixed γ hγ (RSV2.prodR b)
    (Submodule.span ℝ (Set.range b)) hMov hFix⟩
  intro x
  have h := HXCAP14AAux.left_annihilator_iff_orthogonal_map γ (Submodule.span ℝ (Set.range b)) x
  rw [Submodule.map_span, ← Set.range_comp' (LinearMap.adjoint (RSV2.resolvent γ)) b] at h
  exact h
