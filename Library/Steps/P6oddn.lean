/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6ODDN

open F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The earlier paper on twisted integral duality, "h odd implies n even": for every finite irreducible Coxeter system with a bicolouring, if the Coxeter number `h = Q.chi.order` is odd, the rank `n = |Q.B|` is even. -/
def UNIT_P6ODDN : Prop :=
  ∀ (Q : CoxFactor), Odd Q.chi.order → Even (Fintype.card Q.B)

end P6ODDN

theorem P6ODDN.unitProof_P6ODDN : P6ODDN.UNIT_P6ODDN := by
  intro Q hOdd
  let _ : Fintype Q.B := Q.instFintype
  let _ : Group Q.G := Q.instGroup
  have colourParity (b : Bool) :
      Q.cs.lengthParity (Q.chi.prod b) =
        Multiplicative.ofAdd (1 : ZMod 2) ^
          (Finset.univ.filter fun i : Q.B => Q.chi.colour i = b).card := by
    refine (Finset.map_noncommProd _ _ _ Q.cs.lengthParity).trans ?_
    exact Finset.noncommProd_eq_pow_card _ _ _ _ (fun i _ => Q.cs.lengthParity_simple i)
  have colourCounts :
      (Finset.univ.filter fun i : Q.B => Q.chi.colour i = true).card +
        (Finset.univ.filter fun i : Q.B => Q.chi.colour i = false).card =
        Fintype.card Q.B := by
    have white :
        (Finset.univ.filter fun i : Q.B => ¬ Q.chi.colour i = true) =
          (Finset.univ.filter fun i : Q.B => Q.chi.colour i = false) := by
      ext i
      cases h : Q.chi.colour i <;> simp [h]
    rw [← white, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  let c := Q.chi.prod true * Q.chi.prod false
  have productParity :
      Q.cs.lengthParity c = Multiplicative.ofAdd (1 : ZMod 2) ^ Fintype.card Q.B := by
    dsimp only [c]
    rw [map_mul, colourParity true, colourParity false, ← pow_add, colourCounts]
  have orderPow : c ^ Q.chi.order = 1 := pow_orderOf_eq_one c
  have parityPow :
      Multiplicative.ofAdd (1 : ZMod 2) ^ (Fintype.card Q.B * Q.chi.order) = 1 := by
    rw [pow_mul, ← productParity, ← map_pow, orderPow, map_one]
  have evenProduct : Even (Fintype.card Q.B * Q.chi.order) := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one] using
      congrArg Multiplicative.toAdd parityPow
  exact (Nat.even_mul.mp evenProduct).resolve_right (Nat.not_even_iff_odd.mpr hOdd)
