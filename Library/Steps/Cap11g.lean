/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Rsv5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP11G

open RSV5
open scoped InnerProductSpace

/-- Theorem 1.1 (d): the Kreweras complements are one-sided perpendiculars for the Wall form. -/
def UNIT_CAP11G : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V),
    (∀ v : V, γ v = v → v = 0) →
      (∀ (U : Submodule ℝ V) (x : V),
        (∀ y ∈ U, eulerForm γ x y = 0) ↔ x ∈ (U.map (LinearMap.adjoint (resolvent γ)))ᗮ) ∧
      (∀ (U : Submodule ℝ V) (x : V), (∀ y ∈ U, eulerForm γ y x = 0) ↔ x ∈ (U.map (resolvent γ))ᗮ) ∧
      (∀ (U : Submodule ℝ V) (x : V),
        (∀ y : V, (∀ z ∈ U, eulerForm γ y z = 0) → eulerForm γ x y = 0) ↔ x ∈ U.map γ.toLinearEquiv.toLinearMap) ∧
      (∀ (U : Submodule ℝ V) (x : V), (∀ y : V, (∀ z ∈ U, eulerForm γ y z = 0) → eulerForm γ y x = 0) ↔ x ∈ U) ∧
      (∀ (U : Submodule ℝ V) (x : V), (∀ y : V, (∀ z ∈ U, eulerForm γ z y = 0) → eulerForm γ x y = 0) ↔ x ∈ U) ∧
      (∀ u : V ≃ₗᵢ[ℝ] V,
        Module.finrank ℝ (movSp u) + Module.finrank ℝ (movSp (u⁻¹ * γ)) = Module.finrank ℝ (movSp γ) →
          (∀ x : V, (∀ y ∈ movSp u, eulerForm γ x y = 0) ↔ x ∈ movSp (γ * u⁻¹)) ∧
          (∀ x : V, (∀ y ∈ movSp u, eulerForm γ y x = 0) ↔ x ∈ movSp (u⁻¹ * γ)))

end CAP11G

namespace HXCAP11GAux

open RSV5
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ v : V, γ v = v → v = 0)

private theorem right_perp (U : Submodule ℝ V) (x : V) :
    (∀ y ∈ U, eulerForm γ y x = 0) ↔ x ∈ (U.map (resolvent γ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    exact h y hy
  · intro h y hy
    exact h (resolvent γ y) (Submodule.mem_map_of_mem hy)

private theorem mem_moved_iff (w : V ≃ₗᵢ[ℝ] V) (x : V) :
    x ∈ movSp w ↔ ∃ z, w z - z = x := by
  simp [movSp, LinearMap.mem_range]

private theorem inverse_fixes_of_moved_perp (u : V ≃ₗᵢ[ℝ] V) (x : V)
    (hx : x ∈ (movSp u)ᗮ) : u.symm x = x := by
  apply ext_inner_left ℝ
  intro z
  have hz := (Submodule.mem_orthogonal (movSp u) x).mp hx (u z - z)
    ((mem_moved_iff u _).mpr ⟨z, rfl⟩)
  rw [inner_sub_left, sub_eq_zero] at hz
  calc
    ⟪z, u.symm x⟫_ℝ = ⟪u z, u (u.symm x)⟫_ℝ :=
      (LinearIsometryEquiv.inner_map_map u z (u.symm x)).symm
    _ = ⟪z, x⟫_ℝ := by rw [LinearIsometryEquiv.apply_symm_apply, hz]

private theorem mem_left_product_iff (u : V ≃ₗᵢ[ℝ] V) (x : V) :
    γ.symm x ∈ movSp (u⁻¹ * γ) ↔ x ∈ movSp (γ * u⁻¹) := by
  rw [mem_moved_iff, mem_moved_iff]
  constructor
  · rintro ⟨y, hy⟩
    change u.symm (γ y) - y = γ.symm x at hy
    refine ⟨γ y, ?_⟩
    change γ (u.symm (γ y)) - γ y = x
    simpa only [map_sub, LinearIsometryEquiv.apply_symm_apply] using congrArg γ hy
  · rintro ⟨y, hy⟩
    change γ (u.symm y) - y = x at hy
    refine ⟨γ.symm y, ?_⟩
    change u.symm (γ (γ.symm y)) - γ.symm y = γ.symm x
    simpa only [map_sub, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply] using congrArg γ.symm hy

variable [FiniteDimensional ℝ V]

private theorem left_perp (U : Submodule ℝ V) (x : V) :
    (∀ y ∈ U, eulerForm γ x y = 0) ↔
      x ∈ (U.map (LinearMap.adjoint (resolvent γ)))ᗮ := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    rw [LinearMap.adjoint_inner_right]
    exact h y hy
  · intro h y hy
    simpa only [LinearMap.adjoint_inner_right, eulerForm] using
      h (LinearMap.adjoint (resolvent γ) y) (Submodule.mem_map_of_mem hy)

include hγ

private theorem right_after_left (U : Submodule ℝ V) (x : V) :
    (∀ y ∈ (U.map (LinearMap.adjoint (resolvent γ)))ᗮ, eulerForm γ y x = 0) ↔
      x ∈ U := by
  simp only [eulerForm, ← LinearMap.adjoint_inner_right (resolvent γ)]
  rw [← Submodule.mem_orthogonal, Submodule.orthogonal_orthogonal]
  change x ∈ (U.map (LinearMap.adjoint (resolvent γ))).comap
    (LinearMap.adjoint (resolvent γ)) ↔ x ∈ U
  rw [Submodule.comap_map_eq_of_injective (LinearMap.ker_eq_bot.mp (RSV5.ker_adj γ hγ))]

private theorem left_after_right (U : Submodule ℝ V) (x : V) :
    (∀ y ∈ (U.map (resolvent γ))ᗮ, eulerForm γ x y = 0) ↔ x ∈ U := by
  change (∀ y ∈ (U.map (resolvent γ))ᗮ, ⟪resolvent γ x, y⟫_ℝ = 0) ↔ x ∈ U
  rw [← Submodule.mem_orthogonal', Submodule.orthogonal_orthogonal]
  change x ∈ (U.map (resolvent γ)).comap (resolvent γ) ↔ x ∈ U
  rw [Submodule.comap_map_eq_of_injective (LinearMap.ker_eq_bot.mp (RSV5.ker_res γ hγ))]

private theorem adjoint_resolvent (x : V) :
    LinearMap.adjoint (resolvent γ) x = -(γ (resolvent γ x)) := by
  rw [RSV5.adj_apply γ hγ, RSV5.res_gamma γ hγ, neg_sub]

private theorem left_iff_right_at_inverse (U : Submodule ℝ V) (x : V) :
    (∀ y ∈ U, eulerForm γ x y = 0) ↔ (∀ y ∈ U, eulerForm γ y (γ.symm x) = 0) := by
  have he (y : V) : eulerForm γ x y = -eulerForm γ y (γ.symm x) := by
    calc
      eulerForm γ x y = ⟪x, LinearMap.adjoint (resolvent γ) y⟫_ℝ :=
        (LinearMap.adjoint_inner_right (resolvent γ) x y).symm
      _ = -⟪γ (resolvent γ y), γ (γ.symm x)⟫_ℝ := by
        rw [adjoint_resolvent γ hγ, inner_neg_right,
          LinearIsometryEquiv.apply_symm_apply, real_inner_comm x (γ (resolvent γ y))]
      _ = -eulerForm γ y (γ.symm x) := by rw [LinearIsometryEquiv.inner_map_map, eulerForm]
  simp only [he, neg_eq_zero]

private theorem moved_top : movSp γ = ⊤ := by
  apply top_unique
  intro x _
  refine (mem_moved_iff γ x).mpr ⟨-(resolvent γ x), ?_⟩
  calc
    γ (-(resolvent γ x)) - -(resolvent γ x) =
        resolvent γ x - γ (resolvent γ x) := by
      rw [map_neg]
      abel
    _ = x := RSV5.res_left γ hγ x

private theorem right_moved_perp (u : V ≃ₗᵢ[ℝ] V)
    (hu : Module.finrank ℝ (movSp u) + Module.finrank ℝ (movSp (u⁻¹ * γ)) =
      Module.finrank ℝ (movSp γ)) :
    ((movSp u).map (resolvent γ))ᗮ = movSp (u⁻¹ * γ) := by
  have hle : ((movSp u).map (resolvent γ))ᗮ ≤ movSp (u⁻¹ * γ) := by
    intro x hx
    have hp : LinearMap.adjoint (resolvent γ) x ∈ (movSp u)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [LinearMap.adjoint_inner_right]
      exact (right_perp γ (movSp u) x).mpr hx y hy
    have hfix := inverse_fixes_of_moved_perp u (LinearMap.adjoint (resolvent γ) x) hp
    refine (mem_moved_iff _ x).mpr ⟨-(resolvent γ x), ?_⟩
    change u.symm (γ (-(resolvent γ x))) - -(resolvent γ x) = x
    rw [map_neg γ, ← adjoint_resolvent γ hγ x, hfix, RSV5.adj_apply γ hγ]
    abel
  have hB := LinearMap.ker_eq_bot.mp (RSV5.ker_res γ hγ)
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective (resolvent γ)
    ⟨hB, LinearMap.injective_iff_surjective.mp hB⟩
  have hmap : Module.finrank ℝ ((movSp u).map (resolvent γ)) =
      Module.finrank ℝ (movSp u) :=
    e.finrank_map_eq (movSp u)
  have hdim := Submodule.finrank_add_finrank_orthogonal ((movSp u).map (resolvent γ))
  rw [hmap] at hdim
  rw [moved_top γ hγ, finrank_top] at hu
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

end HXCAP11GAux

theorem CAP11G.unitProof_CAP11G : CAP11G.UNIT_CAP11G := by
  intro V _ _ _ γ hγ
  refine ⟨HXCAP11GAux.left_perp γ, HXCAP11GAux.right_perp γ, ?_, ?_, ?_, ?_⟩
  · intro U x
    simp only [HXCAP11GAux.left_perp γ U]
    rw [HXCAP11GAux.left_iff_right_at_inverse γ hγ, HXCAP11GAux.right_after_left γ hγ]
    exact (Submodule.mem_map_equiv (e := γ.toLinearEquiv) (x := x) U).symm
  · intro U x
    simpa only [HXCAP11GAux.left_perp γ U] using HXCAP11GAux.right_after_left γ hγ U x
  · intro U x
    simpa only [HXCAP11GAux.right_perp γ U] using HXCAP11GAux.left_after_right γ hγ U x
  · intro u hu
    have hright (x : V) :
        (∀ y ∈ RSV5.movSp u, RSV5.eulerForm γ y x = 0) ↔ x ∈ RSV5.movSp (u⁻¹ * γ) := by
      rw [HXCAP11GAux.right_perp, HXCAP11GAux.right_moved_perp γ hγ u hu]
    refine ⟨?_, hright⟩
    intro x
    exact (HXCAP11GAux.left_iff_right_at_inverse γ hγ (RSV5.movSp u) x).trans
      ((hright (γ.symm x)).trans (HXCAP11GAux.mem_left_product_iff γ u x))
