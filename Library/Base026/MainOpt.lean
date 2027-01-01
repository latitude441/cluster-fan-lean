/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base026.Main
public import Library.Base026.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite irreducible `W` and every
bicolouring `χ`, the number of roots is the rank times `h = χ.order`. the two words have `n h` letters together
and `ℓ(w₀) = |Φ⁺|` letters each, and `Φ = Φ⁺ ⊔ -Φ⁺`. Record: -/
theorem coxnum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    (roots cs).ncard = Fintype.card B * χ.order := by
  exact Opt.coxnum cs hirr χ (hred cs hirr χ)

end OPT

end F26
