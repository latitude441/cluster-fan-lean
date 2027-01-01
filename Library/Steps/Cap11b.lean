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

namespace CAP11B

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (b), first sentence. -/
def UNIT_CAP11B : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (U : Submodule ℝ V), (∀ v : V, γ v = v → v = 0) →
      ∀ c : V →ₗ[ℝ] V, (∀ x : V, x - c x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - c x) w = ⟪x, w⟫_ℝ) →
        (∀ x : V, ‖c x‖ = ‖x‖) ∧ LinearMap.range (c - 1) = U ∧
        Module.finrank ℝ (LinearMap.range (1 - c)) +
            Module.finrank ℝ (LinearMap.range (c - γ.toLinearEquiv.toLinearMap)) = Module.finrank ℝ V ∧
        (∀ c' : V ≃ₗᵢ[ℝ] V, LinearMap.range (c'.toLinearEquiv.toLinearMap - 1) = U →
          Module.finrank ℝ (LinearMap.range (1 - c'.toLinearEquiv.toLinearMap)) +
              Module.finrank ℝ (LinearMap.range (c'.toLinearEquiv.toLinearMap - γ.toLinearEquiv.toLinearMap)) =
            Module.finrank ℝ V →
          ∀ x : V, c' x = c x)

end CAP11B

open scoped InnerProductSpace

namespace HXCAP11BAux

open RSV1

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

theorem compression_norm (γ : V ≃ₗᵢ[ℝ] V) (hγ : ∀ x : V, γ x = x → x = 0)
    {U : Submodule ℝ V} {c : V →ₗ[ℝ] V}
    (hc : ∀ x : V, x - c x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - c x) w = ⟪x, w⟫_ℝ)
    (x : V) : ‖c x‖ = ‖x‖ := by
  let d := x - c x
  have hcx : c x = x - d := (sub_sub_cancel x (c x)).symm
  have hright : ⟪x, d⟫_ℝ = ‖d‖ ^ 2 / 2 :=
    ((hc x).2 d (hc x).1).symm.trans (res_self γ hγ d)
  have hleft : ⟪d, x⟫_ℝ = ‖d‖ ^ 2 / 2 := (real_inner_comm x d).trans hright
  have hsq : ‖c x‖ ^ 2 = ‖x‖ ^ 2 := calc
    ‖c x‖ ^ 2 = ⟪x - d, x - d⟫_ℝ := by rw [real_inner_self_eq_norm_sq, ← hcx]
    _ = ‖x‖ ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, hleft, hright]
      ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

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

end HXCAP11BAux

theorem CAP11B.unitProof_CAP11B : CAP11B.UNIT_CAP11B := by
  intro V _ _ _ γ U hγ c hc
  let A : Module.End ℝ V := 1 - γ.toLinearEquiv.toLinearMap
  have hA : Function.Injective A := LinearMap.ker_eq_bot.mp
    ((LinearMap.isUnit_iff_ker_eq_bot A).mp (RSV1.isUnit_one_sub γ hγ))
  have hdim (P : Submodule ℝ V) : Module.finrank ℝ (P.map A) = Module.finrank ℝ P :=
    (Submodule.equivMapOfInjective A hA P).finrank_eq.symm
  have hranges (f : Module.End ℝ V) : LinearMap.range (1 - f) = LinearMap.range (f - 1) := by
    rw [← neg_sub f 1, LinearMap.range_neg]
  have hagree (f : Module.End ℝ V) (y : V) :
      y ∈ LinearMap.ker (f - γ.toLinearEquiv.toLinearMap) ↔ f y = γ y := by
    rw [LinearMap.mem_ker]
    change f y - γ y = 0 ↔ f y = γ y
    exact sub_eq_zero
  have himage (f : Module.End ℝ V) (hf : ∀ y, y - f y ∈ U) :
      (LinearMap.ker (f - γ.toLinearEquiv.toLinearMap)).map A ≤ U := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    change y - γ y ∈ U
    simpa only [(hagree f y).mp hy] using hf y

  -- The resolvent gives a preimage in the coincidence kernel for each vector of U.
  have hpreimage (w : V) (hw : w ∈ U) : ∃ y : V, c y = γ y ∧ y - c y = w := by
    let y := RSV1.resolvent γ w
    have hmove : y - c y = w :=
      HXCAP11BAux.euler_ext_on_subspace γ hγ (hc y).1 hw ((hc y).2)
    have heq : y - c y = y - γ y := hmove.trans (RSV1.res_left γ hγ w).symm
    refine ⟨y, ?_, hmove⟩
    simpa only [sub_sub_cancel] using congrArg (fun z : V => y - z) heq
  have hr : LinearMap.range (1 - c) = U := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact (hc y).1
    · intro w hw
      obtain ⟨y, _, hy⟩ := hpreimage w hw
      exact ⟨y, hy⟩
  have hmap : (LinearMap.ker (c - γ.toLinearEquiv.toLinearMap)).map A = U := by
    apply le_antisymm (himage c fun y => (hc y).1)
    intro w hw
    obtain ⟨y, he, hy⟩ := hpreimage w hw
    refine Submodule.mem_map.mpr ⟨y, (hagree c y).mpr he, ?_⟩
    change y - γ y = w
    rwa [← he]
  have hker := hdim (LinearMap.ker (c - γ.toLinearEquiv.toLinearMap))
  rw [hmap] at hker

  refine ⟨HXCAP11BAux.compression_norm γ hγ hc, (hranges c).symm.trans hr, ?_, ?_⟩
  · rw [hr, hker, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker _
  · intro c' hmov hrank x
    let f := c'.toLinearEquiv.toLinearMap
    let K := LinearMap.ker (f - γ.toLinearEquiv.toLinearMap)
    have hfr : LinearMap.range (1 - f) = U := (hranges f).trans hmov
    have hf (y : V) : y - f y ∈ U := by
      rw [← hfr]
      exact LinearMap.mem_range_self (1 - f) y
    change Module.finrank ℝ (LinearMap.range (1 - f)) +
      Module.finrank ℝ (LinearMap.range (f - γ.toLinearEquiv.toLinearMap)) = _ at hrank
    rw [hfr] at hrank
    have hrk : Module.finrank ℝ (LinearMap.range (f - γ.toLinearEquiv.toLinearMap)) +
        Module.finrank ℝ K = Module.finrank ℝ V := LinearMap.finrank_range_add_finrank_ker _
    -- Rank-nullity gives equality in the image inclusion for the competitor.
    have hK : K.map A = U := by
      apply Submodule.eq_of_le_of_finrank_le (himage f hf)
      rw [hdim K]
      omega
    have heuler (w : V) (hw : w ∈ U) : RSV1.eulerForm γ (x - f x) w = ⟪x, w⟫_ℝ := by
      have hw' : w ∈ K.map A := by rwa [hK]
      obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hw'
      change y - γ y = w at hyw
      rw [← hyw]
      exact HXCAP11BAux.euler_pairing_at_agreement γ hγ c' x y ((hagree f y).mp hy)
    have heq := HXCAP11BAux.euler_ext_on_subspace γ hγ (hf x) (hc x).1
      (fun w hw => (heuler w hw).trans ((hc x).2 w hw).symm)
    change f x = c x
    simpa only [sub_sub_cancel] using congrArg (fun z : V => x - z) heq
