/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7V

/-- The core of Proposition 5.9, for a finite group acting on a finite-dimensional complex space with an equivariant involution. -/
def UNIT_P7TWOM : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (S : V →ₗ[ℂ] V), S * S = 1 → (∀ g, S * ρ g = ρ g * S) →
      IsCompl (LinearMap.ker (S - 1)) (LinearMap.ker (S + 1)) ∧
      (∀ g, ∀ hp : ∀ x ∈ LinearMap.ker (S - 1), ρ g x ∈ LinearMap.ker (S - 1),
        ∀ hm : ∀ x ∈ LinearMap.ker (S + 1), ρ g x ∈ LinearMap.ker (S + 1),
          LinearMap.trace ℂ V (ρ g * S) =
            LinearMap.trace ℂ (LinearMap.ker (S - 1)) ((ρ g).restrict hp) -
              LinearMap.trace ℂ (LinearMap.ker (S + 1)) ((ρ g).restrict hm)) ∧
      ((∃ e : LinearMap.ker (S - 1) ≃ₗ[ℂ] LinearMap.ker (S + 1),
          ∀ (g : G) (x : LinearMap.ker (S - 1)) (hx : ρ g x ∈ LinearMap.ker (S - 1)),
            ρ g (e x : V) = (e ⟨ρ g x, hx⟩ : V)) →
        ∀ g, LinearMap.trace ℂ V (ρ g * S) = 0)

end P7V

theorem P7V.unitProof_P7TWOM : P7V.UNIT_P7TWOM := by
  unfold P7V.UNIT_P7TWOM
  intro G _ _ V _ _ _ ρ S hInvolution hComm
  let plus := LinearMap.ker (S - 1)
  let minus := LinearMap.ker (S + 1)
  have memPlus (x : V) : x ∈ plus ↔ S x = x := by
    simp only [plus, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have memMinus (x : V) : x ∈ minus ↔ S x = -x := by
    simp only [minus, LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply,
      add_eq_zero_iff_eq_neg]
  have involution (x : V) : S (S x) = x := DFunLike.congr_fun hInvolution x
  have twoNonzero : (2 : ℂ) ≠ 0 := by norm_num
  have hCompl : IsCompl plus minus := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hp hm
      have hx : x = -x := ((memPlus x).mp hp).symm.trans ((memMinus x).mp hm)
      have hZero : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr hx
      exact (smul_eq_zero.mp hZero).resolve_left twoNonzero
    · apply codisjoint_iff.mpr
      apply Submodule.eq_top_iff'.mpr
      intro x
      let half : ℂ := (2 : ℂ)⁻¹
      have hp : half • (x + S x) ∈ plus := by
        apply plus.smul_mem
        apply (memPlus _).mpr
        rw [map_add, involution, add_comm]
      have hm : half • (x - S x) ∈ minus := by
        apply minus.smul_mem
        apply (memMinus _).mpr
        rw [map_sub, involution]
        abel
      have hAdd : x + S x + (x - S x) = x + x := by abel
      have hSum : half • (x + S x) + half • (x - S x) = x := by
        rw [← smul_add, hAdd, ← two_smul ℂ x, smul_smul]
        change ((2 : ℂ)⁻¹ * 2) • x = x
        rw [inv_mul_cancel₀ twoNonzero, one_smul]
      simpa only [hSum] using Submodule.add_mem_sup hp hm
  have commutes (g : G) (x : V) : S (ρ g x) = ρ g (S x) :=
    DFunLike.congr_fun (hComm g) x
  have preservesPlus (g : G) : ∀ x ∈ plus, ρ g x ∈ plus := by
    intro x hx
    apply (memPlus _).mpr
    rw [commutes, (memPlus x).mp hx]
  have preservesMinus (g : G) : ∀ x ∈ minus, ρ g x ∈ minus := by
    intro x hx
    apply (memMinus _).mpr
    rw [commutes, (memMinus x).mp hx, map_neg]
  have traceFormula (g : G) (hp : ∀ x ∈ plus, ρ g x ∈ plus)
      (hm : ∀ x ∈ minus, ρ g x ∈ minus) :
      LinearMap.trace ℂ V (ρ g * S) =
        LinearMap.trace ℂ plus ((ρ g).restrict hp) -
          LinearMap.trace ℂ minus ((ρ g).restrict hm) := by
    let sumEquiv := Submodule.prodEquivOfIsCompl plus minus hCompl
    let onPlus := (ρ g).restrict hp
    let onMinus := (ρ g).restrict hm
    have hBlock : sumEquiv.conj (onPlus.prodMap (-onMinus)) = ρ g * S := by
      apply LinearMap.ext
      intro v
      obtain ⟨⟨x, y⟩, rfl⟩ := sumEquiv.surjective v
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      change ρ g (x : V) + -(ρ g (y : V)) = ρ g (S ((x : V) + (y : V)))
      rw [map_add S, (memPlus _).mp x.property, (memMinus _).mp y.property, map_add, map_neg]
    rw [← hBlock, LinearMap.trace_conj', LinearMap.trace_prodMap', map_neg, sub_eq_add_neg]
  refine ⟨hCompl, traceFormula, ?_⟩
  rintro ⟨e, hEquiv⟩ g
  let onPlus := (ρ g).restrict (preservesPlus g)
  let onMinus := (ρ g).restrict (preservesMinus g)
  have hConj : e.conj onPlus = onMinus := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change (e ⟨ρ g x, preservesPlus g x x.property⟩ : V) = ρ g (e x : V)
    exact (hEquiv g x (preservesPlus g x x.property)).symm
  have hTrace : LinearMap.trace ℂ minus onMinus = LinearMap.trace ℂ plus onPlus := by
    rw [← hConj, LinearMap.trace_conj']
  calc
    LinearMap.trace ℂ V (ρ g * S) =
        LinearMap.trace ℂ plus onPlus - LinearMap.trace ℂ minus onMinus :=
      traceFormula g (preservesPlus g) (preservesMinus g)
    _ = 0 := by rw [hTrace, sub_self]
