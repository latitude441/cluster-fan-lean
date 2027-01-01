/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base049.Basic
public import Library.Base049.BaseApi
public import Library.Base016.Main
public import Library.Base020.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F49

namespace StabApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` and every `J ⊆ B`, `w` fixes every vector orthogonal to all
`α_j` (`j ∈ J`) iff `w ∈ W_J`.  No named hypothesis. -/
theorem stab_perp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    (∀ x : B →₀ ℝ, (∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) →
        F16.CoxeterSystem.geometricRepresentation cs w x = x) ↔ w ∈ parabolic cs J := by
  classical
  constructor
  · intro h
    have : Finite B := F16.Glue.finite_index cs
    obtain ⟨ω, hω⟩ := F20.Glue.exists_isFundamentalWeights cs
    have key := (F20.Glue.fixer_fundamentalWeights cs hω Jᶜ w).1 (by
      intro t ht
      refine h (ω t) ?_
      intro j hj
      have hjt : j ≠ t := fun e => ht (e ▸ hj)
      have := hω t j
      simp only [hjt, ite_false] at this
      exact this)
    have key' : w ∈ F16.parabolic cs Jᶜᶜ := key
    rwa [compl_compl] at key'
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨j, hj, rfl⟩ := hg
      intro x hx
      rw [F16.Glue.geometricRepresentation_simple_apply, hx j hj]
      simp
    | one =>
      intro x _
      simp
    | mul a b _ _ iha ihb =>
      intro x hx
      rw [map_mul, Module.End.mul_apply, ihb x hx, iha x hx]
    | inv a _ iha =>
      intro x hx
      have h1 := F16.Glue.geometricRepresentation_inv_apply_apply cs a x
      rwa [iha x hx] at h1

end Exports

end StabApi

end F49
