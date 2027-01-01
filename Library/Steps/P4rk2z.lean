/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P4thiv
public import Library.Steps.P4thivz
public import Library.Steps.P4rkz
public import Library.Steps.P4rk2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4RK2Z

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Corollary 5.3 (the rank of `g - 1` mod 2), no cited hypothesis. -/
def RK2Z : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G), w * w = 1 →
    ∀ gH : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)) →ₗ[ℤ]
        LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1)),
      (∀ z, ((gH z : LinearMap.ker (bd (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (dim (cpf Q.cs Q.chi) - 1))) :
          Chains (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi))) =
          P4THIV.pushC (cpf Q.cs Q.chi) (dim (cpf Q.cs Q.chi)) (Tmap Q.chi F w) z) →
      SG3N.NF Q F w =
        ((orderOf (Q.chi.prod true * Q.chi.prod false) + 1) ^ Fintype.card Q.B : ℚ) -
          2 * (Module.finrank (ZMod 2) (LinearMap.range ((gH - LinearMap.id).baseChange (ZMod 2))) : ℚ)

def UNIT_P4RK2Z : Prop := RK2Z

end P4RK2Z

theorem P4RK2Z.unitProof_P4RK2Z : P4RK2Z.UNIT_P4RK2Z := by
  intro Q F w hw gH hChain
  obtain ⟨hStable, N, c, hN, hDim, e, he⟩ :=
    P4THIVZ.unitProof_P4THIVZ P4RKZ.unitProof_P4RKZ Q F w hw
  have hgz : ∀ z, gH z = ⟨_, hStable z.1 z.2⟩ := fun z => Subtype.ext (hChain z)
  have hAction := fun z => (congrArg e (hgz z)).trans (he z (hStable z.1 z.2))
  have hRank :
      Module.finrank (ZMod 2) (LinearMap.range ((gH - LinearMap.id).baseChange (ZMod 2))) = c := by
    refine HXP4RK2Aux.finrank_baseChange_sub_id_of_swap_pairs gH e hAction ?_
    split <;> simp
  rw [← hN, hRank]
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast hDim
