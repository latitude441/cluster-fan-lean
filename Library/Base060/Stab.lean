/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base060.StabFac
public import Library.Base060.Gamma
public import Library.Base060.StabAux3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F60

namespace Stab

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in

theorem cluster_stab [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaC χ) (hcard : f.card = Fintype.card B) :
    (∀ u : W, (∀ a ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = xv χ a) → u = 1) ∧
      ∀ a ∈ f, ∃ t : W, cs.IsReflection t ∧ ∀ u : W,
        ((∀ b ∈ f.erase a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ b) = xv χ b) ↔ (u = 1 ∨ u = t)) := by
  refine ⟨StabAux.triv_stab cs χ f hf hcard, fun a ha => ?_⟩
  obtain ⟨t, ht, hiff, -⟩ := StabAux.ridge_data cs χ f hf hcard a ha
  exact ⟨t, ht, hiff⟩

end Exports

end Stab

end F60
