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

namespace CAP11E

open RSV1
open scoped InnerProductSpace

/-- Theorem 1.1 (b): the Wall form of the compression `γ_U` is `E|_U`. -/
def UNIT_CAP11E : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (γ : V ≃ₗᵢ[ℝ] V)
    (U : Submodule ℝ V), (∀ v : V, γ v = v → v = 0) →
      ∀ c : V →ₗ[ℝ] V, (∀ x : V, x - c x ∈ U ∧ ∀ w ∈ U, eulerForm γ (x - c x) w = ⟪x, w⟫_ℝ) →
        ∀ x ∈ U, (∃! z : V, z ∈ U ∧ z - c z = x) ∧
          ∀ z ∈ U, z - c z = x → ∀ y ∈ U, ⟪z, y⟫_ℝ = eulerForm γ x y

end CAP11E

theorem CAP11E.unitProof_CAP11E : CAP11E.UNIT_CAP11E := by
  intro V _ _ _ γ U _ c hc x hx
  let d : U →ₗ[ℝ] U :=
    ((LinearMap.id - c).domRestrict U).codRestrict U fun z => (hc z).1
  have hd : Function.Injective d := by
    apply (injective_iff_map_eq_zero d).2
    intro z hz
    have hz' : (z : V) - c z = 0 := congrArg (fun v : U => (v : V)) hz
    have hself := (hc z).2 z z.property
    rw [hz', RSV1.eulerForm, map_zero, inner_zero_left] at hself
    exact Subtype.ext (inner_self_eq_zero.mp hself.symm)
  have hsurj : Function.Surjective d := LinearMap.injective_iff_surjective.mp hd
  obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
  have hz' : (z : V) - c z = x := congrArg (fun v : U => (v : V)) hz
  refine ⟨⟨(z : V), ⟨z.property, hz'⟩, ?_⟩, ?_⟩
  · intro w hw
    have heq : d ⟨w, hw.1⟩ = d z := Subtype.ext (hw.2.trans hz'.symm)
    exact congrArg (fun v : U => (v : V)) (hd heq)
  · intro w _ hw y hy
    rw [← hw]
    exact ((hc w).2 y hy).symm
