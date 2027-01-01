/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Main
public import Library.Base043.StepZero
public import Library.Base018.Main
public import Library.Base018.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem mainTheorem_of_oneAtom (hOne : OneAtom) (hV : VLess AV AX Ar) (hT : JVTGT) : MainTheorem := by
  exact F18.mainTheorem_of_PJ (pj_of hOne) hV hT

end F43
