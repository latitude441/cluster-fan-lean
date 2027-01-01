/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Tools005.Main
public import Library.Tools098.Main
public import Library.Tools099.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.MultiA

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem multiAFace_in : F77.MultiAFace := by
  have hMA : HXT99.MultiAFace := HXT99.multiAFace HXT98.canonVanish (by
    intro B W _ M _ _ _ cs χ f hf J0 hz
    exact HXT5.neg_simple_ext cs χ f hf J0 hz)
  intro Q w s hs fr C hC hkept J0 hJ0 b hb hbC hne j hj
  exact hMA Q w s hs ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩ C hC hkept J0 hJ0 b hb hbC hne j hj

end F81.MultiA
