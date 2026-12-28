/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Homotopy.Path

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti. Changed here: the module names, and what the Lean version of this repository needs. -/

-- The original project sets these two options for all its files.
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Names of Mathlib v4.37 and of newer TauCeti modules that the library toolchain does not have. -/

@[expose] public section

open scoped unitInterval

theorem continuous_subtypeVal {X : Type*} [TopologicalSpace X] {p : X → Prop} : Continuous (Subtype.val : Subtype p → X) :=
  continuous_subtype_val

theorem nhdsWithin_eq_map_subtypeVal {X : Type*} [TopologicalSpace X] {s : Set X} {a : X} (h : a ∈ s) :
    nhdsWithin a s = Filter.map (Subtype.val : s → X) (nhds ⟨a, h⟩) := nhdsWithin_eq_map_subtype_coe h

/-- A homeomorphism as a continuous map. -/
def Homeomorph.toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) := ⟨e, e.continuous⟩

@[simp] theorem Homeomorph.coe_toContinuousMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ⇑e.toContinuousMap = e := rfl

@[simp] theorem Homeomorph.toContinuousMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e.toContinuousMap x = e x := rfl

namespace Path
variable {X : Type*} [TopologicalSpace X]

theorem trans_apply_of_le {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (hu : (u : ℝ) ≤ 1 / 2) (v : I) (hv : (v : ℝ) = 2 * u) : γ.trans δ u = γ v := by
  rw [trans_apply]
  split_ifs
  exact congrArg γ (Subtype.ext hv.symm)

theorem trans_apply_of_ge {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (hu : 1 / 2 ≤ (u : ℝ)) (v : I) (hv : (v : ℝ) = 2 * u - 1) : γ.trans δ u = δ v := by
  rw [trans_apply]
  split_ifs with h
  · have hu' : (u : ℝ) = 1 / 2 := le_antisymm h hu
    have hv_zero : v = 0 := Subtype.ext (by rw [hv, hu']; norm_num)
    rw [hv_zero, δ.source]
    convert γ.target using 2
    exact Subtype.ext (by norm_num [hu'])
  · exact congrArg δ (Subtype.ext hv.symm)

end Path

theorem ZerothHomotopy.mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {x y : X} :
    (Quotient.mk (pathSetoid X) x : ZerothHomotopy X) = Quotient.mk (pathSetoid X) y ↔ Joined x y := Quotient.eq
