/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base065.PJRev
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base044.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Master

theorem jLess_of_oneAtomR (hOne : OneAtomR) : JLess AV AX Ar :=
  F18.jLess_of_PJ (PJRev.pj_of_oneAtomR hOne)

theorem mainTheorem_of_oneAtomR (hOne : OneAtomR) (hV : VLess AV AX Ar) : MainTheorem :=
  F18.mainTheorem_of_PJ (PJRev.pj_of_oneAtomR hOne) hV F44.jvtgt

end Master

end F65
