/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace EUCLV

open F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The geometric representation of a finite Coxeter system is a Euclidean space: the canonical form is the inner product of a core, and every `ρ(w)` preserves it. -/
def UNIT_EUCLV : Prop :=
  ∀ Q : CoxFactor, ∃ c : InnerProductSpace.Core ℝ (Q.B →₀ ℝ),
    (∀ x y : Q.B →₀ ℝ, c.inner x y = CoxeterMatrix.geometricForm Q.M x y) ∧
    ∀ (w : Q.G) (x y : Q.B →₀ ℝ),
      c.inner (CoxeterSystem.geometricRepresentation Q.cs w x) (CoxeterSystem.geometricRepresentation Q.cs w y) = c.inner x y

end EUCLV

theorem EUCLV.unitProof_EUCLV : EUCLV.UNIT_EUCLV := by
  classical
  unfold EUCLV.UNIT_EUCLV
  intro Q
  let : Group Q.G := Q.instGroup
  let : Finite Q.G := Q.instFinite
  let form := F16.CoxeterMatrix.geometricForm Q.M
  let core : InnerProductSpace.Core ℝ (Q.B →₀ ℝ) :=
    { inner := fun x y => form x y
      conj_inner_symm := by
        intro x y
        change form y x = form x y
        exact F16.Glue.geometricForm_comm (M := Q.M) y x
      re_inner_nonneg := by
        intro x
        change 0 ≤ form x x
        by_cases hx : x = 0
        · subst x
          simp
        · exact (F16.Glue.geometricForm_pos Q.cs x hx).le
      add_left := by
        intro x y z
        rw [form.map_add, LinearMap.add_apply]
      smul_left := by
        intro x y r
        change form (r • x) y = r * form x y
        simp only [form.map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := by
        intro x hx
        by_contra hne
        exact (ne_of_gt (F16.Glue.geometricForm_pos Q.cs x hne)) hx }
  refine ⟨core, fun _ _ => rfl, ?_⟩
  intro w x y
  exact F16.Glue.geometricForm_geometricRepresentation Q.cs w x y
