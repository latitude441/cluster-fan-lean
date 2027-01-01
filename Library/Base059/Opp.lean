/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Orb
public import Library.Base059.OppAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Opp

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a system (P, colouring, F, theta) -- P a finite
Coxeter group, possibly reducible, bicoloured, theta a colour-preserving diagram involution of P ... j a node with
nu j != j.  There is a cap label pair {c, d} of the row ... both labels of sign -1, and v in P with (x^P_c, x^P_d) =
v (om^P_j, om^P_{nu j})"; one positive factor `κ` for both vectors; -/
theorem opp_cap [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') (hθc : ∀ i, χ.colour (θ i) = χ.colour i)
    (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω) (j : B) (hj : F16.opp cs Set.univ (θ j) ≠ j) :
    ∃ (c d : B →₀ ℝ) (v : W) (κ : ℝ), 0 < κ ∧ IsCapLabelPair χ F θ c d ∧ labSign χ F c = -1 ∧
      labSign χ F d = -1 ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ c) = κ • ω j ∧
      F16.CoxeterSystem.geometricRepresentation cs v (F16.xv χ d) = κ • ω (F16.opp cs Set.univ (θ j)) := by
  by_cases hθj : θ j ∈ F59.OppAux.compSet M j
  · exact F59.OppAux.opp_cap_Y cs χ F θ hθM hθc hθ2 ω hω j hj hθj
  · exact F59.OppAux.opp_cap_X cs χ F θ hθM hθc hθ2 ω hω j hj hθj

end Exports

end F59.Opp
