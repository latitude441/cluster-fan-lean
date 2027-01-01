/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sg3n
public import Library.Steps.Oddsph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L37W

open Finset F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The claim at `Q`, `F`, `w`: `N_F(w) ≡ (h + 1)^(dim ker(w^2 - 1)) (mod 2)`, `h` the Coxeter number. -/
def PAR (Q : CoxFactor) (F : Refl) (w : Q.G) : Prop :=
  ∃ m : ℤ, SG3N.NF Q F w -
    (((orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℕ) : ℚ) = 2 * m

def FULL : Prop := ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), PAR Q F w

def UNIT_P4L37W : Prop :=
  ODDSPH.DJCHAR → ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    Even (orderOf (Q.chi.prod true * Q.chi.prod false)) → PAR Q F w

end P4L37W

open Finset F1 F16 F18

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem P4L37W.unitProof_P4L37W : P4L37W.UNIT_P4L37W := by
  intro hDJ Q F w hh
  obtain ⟨m, hm⟩ := (ODDSPH.unitProof_ODDSPH hDJ Q F w).2.2 hh
  obtain ⟨t, ht⟩ := (Even.add_one hh).pow (n := Module.finrank ℝ
    (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)))
  refine ⟨m - t, ?_⟩
  rw [show SG3N.NF Q F w = SG2.NF Q F w from rfl, hm, ht]
  push_cast
  ring
