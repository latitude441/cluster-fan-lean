/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base002.CoxParabolicLongest

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.CoxParabolic

open F2

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- the parabolic facts, given injectivity of the simple reflections. -/
theorem parabolicFacts (cs : CoxeterSystem M W) (hinj : Function.Injective cs.simple) :
    ParabolicFacts cs := by
  have hpar : ∀ J : Set B, F2.parabolic cs J = F2.CoxParabolic.parabolic cs J := fun _ => rfl
  have hmin : ∀ (J : Set B) (u : W), F2.IsMinRep cs J u ↔ IsMinimalCosetRep cs J u := fun _ _ => Iff.rfl
  refine ⟨fun I J => ?_, fun J w => ?_, fun J u u' hu hu' hmem => ?_, fun J u => ?_, fun hfin K => ?_⟩
  · rw [hpar, hpar, hpar]
    exact parabolic_inf_eq cs hinj I J
  · rw [hpar]
    exact exists_isMinimalCosetRep cs J w
  · rw [hmin] at hu hu'
    rw [hpar] at hmem
    obtain ⟨p, -, huniq⟩ := existsUnique_isMinimalCosetRep_mul cs J u'
    have h1 := huniq (u', 1) ⟨hu', one_mem _, (mul_one u').symm⟩
    have h2 := huniq (u, u⁻¹ * u') ⟨hu, hmem, (mul_inv_cancel_left u u').symm⟩
    exact congrArg Prod.fst (h2.trans h1.symm)
  · rw [hmin, isMinimalCosetRep_iff cs]
    refine forall₂_congr fun j _ => ?_
    rw [cs.not_isRightDescent_iff]
    have h := cs.length_mul_simple u j
    constructor
    · intro h'
      omega
    · intro h'
      omega
  · have : Finite W := hfin
    rw [hpar]
    exact existsUnique_isRightDescent_of_finite cs K

end F2.CoxParabolic
