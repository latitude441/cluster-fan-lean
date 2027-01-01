/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.GenFac
public import Library.Base060.StabAux4

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace Gen

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gen [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hcard : f.card = Fintype.card B) :
    Subgroup.closure (rootRefl cs '' (f : Set (B →₀ ℝ))) = ⊤ := by
  exact StabAux.gen_aux cs χ f hf hcard

end Exports

end Gen

end F60
