/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Corpus: Mathlib only.

namespace P6C44

/-- The class computation of (4.4), case a not in C_0 (the earlier paper on twisted integral duality), as one Prop. -/
def UNIT_P6C44 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (c' L : V →ₗ[ℝ] V),
    (∀ v : V, L (v - c' v) = v) →
    ∀ (S : Submodule ℝ V) (z t e m : V),
      m = t + e → L e ∈ S → L (c' z) ∈ S →
        L (c' (z + t)) = (L z - z) + (L t - t) ∧ L (c' (z + t)) - (L m - t) ∈ S

theorem shift_rule (V : Type) [AddCommGroup V] [Module ℝ V] (c' L : V →ₗ[ℝ] V)
    (hL : ∀ v : V, L (v - c' v) = v) (v : V) : L (c' v) = L v - v := by
  have h := hL v
  rw [map_sub] at h
  calc L (c' v) = L v - (L v - L (c' v)) := by abel
    _ = L v - v := by rw [h]

theorem class_computation (V : Type) [AddCommGroup V] [Module ℝ V] (c' L : V →ₗ[ℝ] V)
    (hL : ∀ v : V, L (v - c' v) = v) (S : Submodule ℝ V) (z t e m : V)
    (hm : m = t + e) (he : L e ∈ S) (hz : L (c' z) ∈ S) :
    L (c' (z + t)) = (L z - z) + (L t - t) ∧ L (c' (z + t)) - (L m - t) ∈ S := by
  have ha : L (c' (z + t)) = (L z - z) + (L t - t) := by
    rw [shift_rule V c' L hL (z + t), map_add]
    abel
  refine ⟨ha, ?_⟩
  have hkey : L (c' (z + t)) - (L m - t) = L (c' z) - L e := by
    rw [ha, hm, map_add, shift_rule V c' L hL z]
    abel
  rw [hkey]
  exact S.sub_mem hz he

theorem unitProof_P6C44 : UNIT_P6C44 := by
  intro V _ _ c' L hL S z t e m hm he hz
  exact class_computation V c' L hL S z t e m hm he hz

end P6C44
