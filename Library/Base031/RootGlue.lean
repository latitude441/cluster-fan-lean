/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Basic
public import Library.Base019.Glue
public import Library.Base019.Supp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

namespace RootGlue

section Cox

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F19.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F19.Glue.geometricForm_simpleRoot_self (M := M) i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F19.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

/-- `σ(s_i)` is an involution. -/
theorem simple_apply_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i)
        (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) = v :=
  F19.Glue.simple_apply_simple_apply cs i v

/-- Each `σ w` is injective. -/
theorem geometricRepresentation_apply_injective (cs : CoxeterSystem M W) (w : W) :
    Function.Injective (CoxeterSystem.geometricRepresentation cs w) :=
  F19.Glue.geometricRepresentation_apply_injective cs w

/-- `α_i i = 1`. -/
theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F19.Glue.simpleRoot_apply_self i

/-- `α_i l = 0` for `l ≠ i`. -/
theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 :=
  F19.Glue.simpleRoot_apply_of_ne h

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

/-- `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F19.Glue.simple_apply_mem_positiveRoots cs i hβ hne

/-- Simple roots are positive roots. -/
theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F19.Glue.simpleRoot_mem_positiveRoots cs i

theorem positiveRoots_finite [Finite W] (cs : CoxeterSystem M W) : (positiveRoots cs).Finite :=
  F19.Supp.positiveRoots_finite cs

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F19.Glue.form_eq_sum v x

end Cox

end RootGlue

end F31
