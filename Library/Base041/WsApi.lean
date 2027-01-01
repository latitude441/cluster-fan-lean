/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base041.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F41

namespace WsApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- route: (a) rewrite the hypothesis, `Bridge.xv_cb`; -/
theorem xv_Sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) ∧
      ∀ i, χ.colour i = true → ∀ a, (a = simpleRoot i ∨ a = -simpleRoot i) →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  refine ⟨fun a _ h => by rw [h, Bridge.xv_cb], ?_⟩
  intro i hi a ha
  have hS : Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
    apply Bridge.Sphi_of_not_negWhite cs χ a
    rintro ⟨j, hj, haj⟩
    rcases ha with rfl | rfl
    · have h1 : (simpleRoot i) i = (-simpleRoot j) i := by rw [haj]
      rw [Bridge.simpleRoot_apply_self] at h1
      by_cases hij : i = j
      · subst hij
        rw [Bridge.neg_simpleRoot_apply_self] at h1
        norm_num at h1
      · rw [Finsupp.neg_apply, Bridge.simpleRoot_apply_of_ne hij] at h1
        norm_num at h1
    · have hij := Bridge.neg_simpleRoot_inj haj
      subst hij
      rw [hi] at hj
      exact absurd hj (by decide)
  rw [hS, Bridge.xv_cb]

/-- route: `Sphi`'s first branch (`if_pos`); `Bridge.exists_isFundamentalWeights` (classical), `Bridge.baseVec` (white, first and third forms), `Bridge.geometricRepresentation_mul_apply`, `Bridge.prod_prod_apply`, `Bridge.geometricRepresentation_simple_apply`, the weight pairing. -/
theorem sphi_white_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ i, χ.colour i = false →
      Sphi χ (-simpleRoot i) = -simpleRoot i ∧
        CoxeterSystem.geometricRepresentation cs (cs.simple i * χ.prod false) (xv χ (-simpleRoot i)) =
          xv χ (-simpleRoot i) := by
  classical
  intro i hi
  refine ⟨?_, ?_⟩
  · unfold Sphi
    exact ite_eq_left ⟨i, hi, rfl⟩
  · obtain ⟨ω, hω⟩ := Bridge.exists_isFundamentalWeights cs
    obtain ⟨h1, -, h3⟩ := (Bridge.baseVec cs χ ω hω).1 i hi
    rw [Bridge.geometricRepresentation_mul_apply]
    conv_lhs => rw [h1]
    rw [map_smul, Bridge.prod_prod_apply, map_smul, Bridge.geometricRepresentation_simple_apply, hω i i,
      ite_eq_left rfl, h3]
    module

end Exports

end WsApi

end F41
