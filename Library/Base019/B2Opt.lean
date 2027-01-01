/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs
public import Library.Base019.B2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace B2Opt

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The
first conjunct is `hW` itself. -/
theorem b2_form [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hT : Defs.TProdFacts cs c) (hN : Defs.NCLocalA M c p) (hW : Defs.WPFacts cs p) :
    CoxeterSystem.geometricRepresentation cs (b2wP cs p) (simpleRoot (p 0)) = b2cStar p ∧
      b2Fc cs c p = b2cStar p - simpleRoot (p 0) +
        (∑ s : Fin (2 * q + 2), ∑ k : B,
          if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
            (2 * Real.cos (Real.pi / M (p s) k)) • simpleRoot k
          else 0) ∧
      b2Fc cs c p ≠ b2cStar p ∧ b2Fc cs c p ≠ -b2cStar p ∧
      ∀ i, c i ≠ c (p 0) → b2Fc cs c p i = b2cStar p i := by

  -- `Fc*_{p 0} = 1 - 1 + 0 = 0` against `c*_{p 0} = 1`; (5) is the formula (C) off the colour `c (p 0)`.
  have h0 : b2Fc cs c p (p 0) = 0 := by
    rw [B2.Fc_apply cs hp hc hT hN, B2.cStar_apply_self hp.1, Glue.simpleRoot_apply_self, B2.nC_path]
    norm_num
  refine ⟨hW, B2.Fc_eq_formula cs hp hc hT hN, fun h => ?_, fun h => ?_,
    fun i hi => B2.Fc_apply_of_ne cs hT hi⟩
  · have h' := DFunLike.congr_fun h (p 0)
    rw [h0, B2.cStar_apply_self hp.1] at h'
    norm_num at h'
  · have h' := DFunLike.congr_fun h (p 0)
    rw [h0, Finsupp.neg_apply, B2.cStar_apply_self hp.1] at h'
    norm_num at h'

end Exports

end B2Opt

end F19
