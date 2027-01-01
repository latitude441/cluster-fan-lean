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

namespace CAP11H

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (b'): `γ_U ∈ W` iff `U = Mov(u)` for some `u ∈ [1, γ]_W`, and then `γ_U = u`. -/
def UNIT_CAP11H : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (U : Submodule ℝ V), (∀ v : V, γ v = v → v = 0) →
      ∀ W : Subgroup (V ≃ₗᵢ[ℝ] V), γ ∈ W →
      ∀ c : V →ₗ[ℝ] V, (∀ x : V, x - c x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - c x) w = ⟪x, w⟫_ℝ) →
        ((∃ g ∈ W, ∀ x : V, g x = c x) ↔
          ∃ u ∈ W, Module.finrank ℝ (LinearMap.range (u.toLinearEquiv.toLinearMap - 1)) +
              Module.finrank ℝ (LinearMap.range ((u⁻¹ * γ).toLinearEquiv.toLinearMap - 1)) =
                Module.finrank ℝ (LinearMap.range (γ.toLinearEquiv.toLinearMap - 1)) ∧
            LinearMap.range (u.toLinearEquiv.toLinearMap - 1) = U) ∧
        ∀ u ∈ W, Module.finrank ℝ (LinearMap.range (u.toLinearEquiv.toLinearMap - 1)) +
              Module.finrank ℝ (LinearMap.range ((u⁻¹ * γ).toLinearEquiv.toLinearMap - 1)) =
                Module.finrank ℝ (LinearMap.range (γ.toLinearEquiv.toLinearMap - 1)) →
            LinearMap.range (u.toLinearEquiv.toLinearMap - 1) = U → ∀ x : V, c x = u x

end CAP11H

namespace HXCAP11HAux

open RSV1
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem euler_ext_on_subspace (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {U : Submodule ℝ V} {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (h : ∀ w ∈ U, eulerForm γ u w = eulerForm γ v w) : u = v := by
  have hzero : eulerForm γ (u - v) (u - v) = 0 := by
    rw [eulerForm, map_sub, inner_sub_left, sub_eq_zero]
    exact h (u - v) (U.sub_mem hu hv)
  change ⟪resolvent γ (u - v), u - v⟫_ℝ = 0 at hzero
  have hself := res_key γ hγ (u - v) (u - v)
  rw [real_inner_comm (resolvent γ (u - v)) (u - v), hzero, add_zero] at hself
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself.symm)

theorem euler_pairing_at_agreement (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    (q : V ≃ₗᵢ[ℝ] V) (x y : V) (hy : q y = γ y) :
    eulerForm γ (x - q x) (y - γ y) = ⟪x, y - γ y⟫_ℝ := by
  let z := resolvent γ (x - q x)
  have hz : z - γ z = x - q x := res_left γ hγ _
  change ⟪z, y - γ y⟫_ℝ = _
  calc
    ⟪z, y - γ y⟫_ℝ = -⟪z - γ z, γ y⟫_ℝ := by
      simp only [inner_sub_right, inner_sub_left, LinearIsometryEquiv.inner_map_map]
      ring
    _ = -⟪x - q x, γ y⟫_ℝ := by rw [hz]
    _ = ⟪x, y - γ y⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, ← hy, q.inner_map_map]
      ring

theorem compression_iff_movedSpace (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    (q : V ≃ₗᵢ[ℝ] V) (U : Submodule ℝ V) :
    (∀ x : V, x - q x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - q x) w = ⟪x, w⟫_ℝ) ↔
      Module.finrank ℝ (LinearMap.range (q.toLinearEquiv.toLinearMap - 1)) +
        Module.finrank ℝ (LinearMap.range ((q⁻¹ * γ).toLinearEquiv.toLinearMap - 1)) =
        Module.finrank ℝ (LinearMap.range (γ.toLinearEquiv.toLinearMap - 1)) ∧
      LinearMap.range (q.toLinearEquiv.toLinearMap - 1) = U := by
  let A : Module.End ℝ V := 1 - γ.toLinearEquiv.toLinearMap
  let D : Module.End ℝ V := (q⁻¹ * γ).toLinearEquiv.toLinearMap - 1
  let K := LinearMap.ker D
  let M := LinearMap.range (q.toLinearEquiv.toLinearMap - 1)
  have hA : Function.Injective A := LinearMap.ker_eq_bot.mp
    ((LinearMap.isUnit_iff_ker_eq_bot A).mp (isUnit_one_sub γ hγ))
  have hdimγ : Module.finrank ℝ (LinearMap.range (γ.toLinearEquiv.toLinearMap - 1)) =
      Module.finrank ℝ V := by
    rw [← neg_sub (1 : Module.End ℝ V) γ.toLinearEquiv.toLinearMap, LinearMap.range_neg]
    exact LinearMap.finrank_range_of_inj hA
  have hagree (y : V) : y ∈ K ↔ q y = γ y := by
    change y ∈ LinearMap.ker D ↔ _
    rw [LinearMap.mem_ker]
    change q.symm (γ y) - y = 0 ↔ q y = γ y
    rw [sub_eq_zero, q.symm_apply_eq]
    exact eq_comm
  have hmov (y : V) : y - q y ∈ M := by
    have hy : q y - y ∈ M :=
      LinearMap.mem_range_self (q.toLinearEquiv.toLinearMap - 1) y
    simpa only [neg_sub] using M.neg_mem hy
  have hsub : K.map A ≤ M := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    change y - γ y ∈ M
    rw [← (hagree y).mp hy]
    exact hmov y
  have hdimK : Module.finrank ℝ (K.map A) = Module.finrank ℝ K :=
    (Submodule.equivMapOfInjective A hA K).finrank_eq.symm
  have hrankD : Module.finrank ℝ (LinearMap.range D) + Module.finrank ℝ K =
      Module.finrank ℝ V := LinearMap.finrank_range_add_finrank_ker D
  constructor
  · intro h
    have hM : M ≤ U := by
      rintro _ ⟨y, rfl⟩
      change q y - y ∈ U
      simpa only [neg_sub] using U.neg_mem (h y).1
    have hK : K.map A = U := by
      apply le_antisymm (hsub.trans hM)
      intro w hw
      let y := resolvent γ w
      have hyw : y - γ y = w := res_left γ hγ w
      have hmove : y - q y = w := euler_ext_on_subspace γ hγ (h y).1 hw (h y).2
      have hqy : q y = γ y := by
        have hs : y - q y = y - γ y := hmove.trans hyw.symm
        simpa only [sub_sub_cancel] using congrArg (fun z : V => y - z) hs
      exact Submodule.mem_map.mpr ⟨y, (hagree y).mpr hqy, hyw⟩
    have hMU : M = U := by
      apply le_antisymm hM
      rw [← hK]
      exact hsub
    refine ⟨?_, hMU⟩
    change Module.finrank ℝ M + Module.finrank ℝ (LinearMap.range D) = _
    rw [hMU, ← hK, hdimK, hdimγ, add_comm]
    exact hrankD
  · rintro ⟨hlen, hMU⟩
    change M = U at hMU
    change Module.finrank ℝ M + Module.finrank ℝ (LinearMap.range D) = _ at hlen
    rw [hdimγ] at hlen
    have hKU : K.map A = U := by
      rw [← hMU]
      apply Submodule.eq_of_le_of_finrank_le hsub
      rw [hdimK]
      omega
    intro x
    refine ⟨hMU ▸ hmov x, ?_⟩
    intro w hw
    have hw' : w ∈ K.map A := by rwa [hKU]
    obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hw'
    change y - γ y = w at hyw
    rw [← hyw]
    exact euler_pairing_at_agreement γ hγ q x y ((hagree y).mp hy)

end HXCAP11HAux

theorem CAP11H.unitProof_CAP11H : CAP11H.UNIT_CAP11H := by
  intro V _ _ _ γ U hγ W _hγW c hc
  have hagrees (u : V ≃ₗᵢ[ℝ] V)
      (hu : Module.finrank ℝ (LinearMap.range (u.toLinearEquiv.toLinearMap - 1)) +
          Module.finrank ℝ (LinearMap.range ((u⁻¹ * γ).toLinearEquiv.toLinearMap - 1)) =
          Module.finrank ℝ (LinearMap.range (γ.toLinearEquiv.toLinearMap - 1)) ∧
        LinearMap.range (u.toLinearEquiv.toLinearMap - 1) = U)
      (x : V) : c x = u x := by
    have hu' := (HXCAP11HAux.compression_iff_movedSpace γ hγ u U).mpr hu
    have hdiff := HXCAP11HAux.euler_ext_on_subspace γ hγ (hc x).1 (hu' x).1
      (fun w hw => ((hc x).2 w hw).trans ((hu' x).2 w hw).symm)
    simpa only [sub_sub_cancel] using congrArg (fun z : V => x - z) hdiff
  refine ⟨?_, fun u _ hlen hU => hagrees u ⟨hlen, hU⟩⟩
  constructor
  · rintro ⟨g, hg, hgc⟩
    refine ⟨g, hg, (HXCAP11HAux.compression_iff_movedSpace γ hγ g U).mp ?_⟩
    intro x
    rw [hgc x]
    exact hc x
  · rintro ⟨u, hu, hlen, hU⟩
    exact ⟨u, hu, fun x => (hagrees u ⟨hlen, hU⟩ x).symm⟩
