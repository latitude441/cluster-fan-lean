/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F62

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- black and white exchanged, `colour i := !χ.colour i`; the colour classes are the same two sets, so the
commutation field is `χ`'s. -/
def swapChi {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour := fun i => !χ.colour i
  comm := fun i j h => χ.comm i j (Bool.not_inj h)

/-- (a, y) -> (a, -y)": the root is kept and the point
is negated, on every element of the vertex type (values off the vertex set are not used). -/
noncomputable def negPt (v : CPFVtx B) : CPFVtx B :=
  ⟨v.root, -v.pt⟩

end Defs

/-- `Q` with `chi := swapChi Q.chi`; `B`, `M`, `G`, `cs` and `irr` are `Q`'s (irreducibility is a property of
`M`). -/
def qSwap (Q : CoxFactor) : CoxFactor :=
  { Q with chi := swapChi Q.chi }

end F62
