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

namespace CAP14W

open RSV2
open scoped InnerProductSpace

/-- Theorem 1.4 (a): the Wall form of `Kr_f = γ u(f)⁻¹` on `L_f = K_L(span f)` is `E|_{L_f}`. -/
def UNIT_CAP14W : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (k : ℕ) (b : Fin k → V),
    (∀ v : V, γ v = v → v = 0) → (∀ i, b i ≠ 0) → (∀ i j, i < j → eulerForm γ (b i) (b j) = 0) →
      ∀ x : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ x a = 0) →
        (∃! z : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ z a = 0) ∧ z - (γ * (prodR b)⁻¹) z = x) ∧
        ∀ z : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ z a = 0) → z - (γ * (prodR b)⁻¹) z = x →
          ∀ y : V, (∀ a ∈ Submodule.span ℝ (Set.range b), eulerForm γ y a = 0) → ⟪z, y⟫_ℝ = eulerForm γ x y

end CAP14W

open RSV2
open scoped InnerProductSpace

namespace HXCAP14WAux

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
    (hγ : ∀ v : V, γ v = v → v = 0) (x z y : V) :
    eulerForm γ (x - γ z) y = ⟪x, y⟫_ℝ - eulerForm γ y (x - z) := by
  have hInv := congrArg (fun f : Module.End ℝ V => f z)
    (Ring.inverse_mul_cancel _ (isUnit_one_sub γ hγ))
  change resolvent γ (z - γ z) = z at hInv
  have hsplit : x - γ z = (x - z) + (z - γ z) := by abel
  have hsum := res_key γ hγ (x - z) y
  rw [real_inner_comm (resolvent γ y) (x - z), inner_sub_left] at hsum
  unfold eulerForm
  rw [hsplit, map_add, hInv, inner_add_left]
  linear_combination hsum

end HXCAP14WAux

theorem CAP14W.unitProof_CAP14W : CAP14W.UNIT_CAP14W := by
  intro V _ _ _ γ k b hγ hb hE x hx
  obtain ⟨-, -, -, -, hMov, -, hFix⟩ := RSV2.unitProof_RSV2 V γ k b hγ hb hE
  let U := Submodule.span ℝ (Set.range b)
  let u := prodR b
  let r := γ * u⁻¹
  let L := (fixSp r)ᗮ
  change movSp u = U at hMov
  change fixSp r = U.map (LinearMap.adjoint (resolvent γ)) at hFix

  have hL (v : V) : (∀ a ∈ U, eulerForm γ v a = 0) ↔ v ∈ L := by
    change _ ↔ v ∈ (fixSp r)ᗮ
    rw [hFix]
    exact HXCAP14WAux.left_annihilator_iff_orthogonal_map γ U v
  have hDisp (v : V) : v - r v ∈ L := by
    change v - r v ∈ (fixSp r)ᗮ
    apply Submodule.sub_mem_orthogonal_of_inner_left
    intro w
    have hw := (mem_fixSp r (w : V)).1 w.property
    calc
      ⟪v, (w : V)⟫_ℝ = ⟪r v, r (w : V)⟫_ℝ := (r.inner_map_map v (w : V)).symm
      _ = ⟪r v, (w : V)⟫_ℝ := by rw [hw]
  have hEuler (v y : V) (hy : y ∈ L) : eulerForm γ (v - r v) y = ⟪v, y⟫_ℝ := by
    have hDiff : v - u.symm v ∈ U := by
      rw [← hMov]
      refine ⟨u.symm v, ?_⟩
      change u (u.symm v) - u.symm v = v - u.symm v
      rw [u.apply_symm_apply]
    change eulerForm γ (v - γ (u.symm v)) y = ⟪v, y⟫_ℝ
    rw [HXCAP14WAux.eulerForm_displacement γ hγ, (hL y).2 hy _ hDiff, sub_zero]

  let D : L →ₗ[ℝ] L :=
    ((1 : Module.End ℝ V) - r.toLinearEquiv.toLinearMap).restrict
      (p := L) (q := L) (fun v _ => hDisp v)
  have hInjective : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hd : (z : V) - r (z : V) = 0 := congrArg (fun w : L => (w : V)) hz
    have hSelf := hEuler (z : V) (z : V) z.property
    rw [hd, eulerForm, map_zero, inner_zero_left] at hSelf
    exact Subtype.ext (inner_self_eq_zero.mp hSelf.symm)
  have hSurjective : Function.Surjective D := LinearMap.injective_iff_surjective.mp hInjective
  obtain ⟨z, hz⟩ := hSurjective ⟨x, (hL x).1 hx⟩
  have hzValue : (z : V) - r (z : V) = x := congrArg (fun w : L => (w : V)) hz
  refine ⟨⟨(z : V), ⟨(hL _).2 z.property, hzValue⟩, ?_⟩, ?_⟩
  · intro z' hz'
    let zL : L := ⟨z', (hL z').1 hz'.1⟩
    have hEq : D zL = D z := Subtype.ext (hz'.2.trans hzValue.symm)
    exact congrArg (fun w : L => (w : V)) (hInjective hEq)
  · intro w _ hw y hy
    rw [← hw]
    exact (hEuler w y ((hL y).1 hy)).symm
