/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main
public import Library.Base016.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact Opt.one_sub_cox_bijective cs χ

/-- A map `col : B → Bool`
is the colour function of a `Bicolouring` iff it is a proper 2-colouring of the Coxeter graph (adjacent nodes,
`m_ij ≠ 2`, get different colours). -/
theorem bicolouring_iff (cs : CoxeterSystem M W) (col : B → Bool) :
    (∃ χ : Bicolouring cs, χ.colour = col) ↔ ∀ i j, (coxeterGraph M).Adj i j → col i ≠ col j := by
  exact Opt.bicolouring_iff cs col

/-- there is a bicolouring `χ`, and every bicolouring has
the colour function of `χ` or of its complement -- the two colourings of the Coxeter tree (in rank one: the
node black or white). -/
theorem bicolouring_two [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    ∃ χ : Bicolouring cs, ∀ χ' : Bicolouring cs, χ'.colour = χ.colour ∨ χ'.colour = fun i => !χ.colour i := by
  exact Opt.bicolouring_two cs hirr

end OPT

end F16
