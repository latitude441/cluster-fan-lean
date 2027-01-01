/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Base080.Asm
public import Library.Base080.Opt77
public import Library.Base080.Opt79
public import Library.Base080.Opt9x

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.OptOpen

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem mainTheorem_open (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart)
    (hF78 : HXF78) (hF79 : HXF79) :
    MainTheorem := by
  exact F80.Asm.mainTheorem_asm hORG hFZF hMID hmulti hR1 hR2 hR3 F80.Opt77.hx77 F80.Opt79.hx79
    F80.Opt9x.hx9x.1 F80.Opt9x.hx9x.2.1 F80.Opt9x.hx9x.2.2.1 F80.Opt9x.hx9x.2.2.2.1 F80.Opt9x.hx9x.2.2.2.2.1
    F80.Opt9x.hx9x.2.2.2.2.2.1 F80.Opt9x.hx9x.2.2.2.2.2.2 hF78 hF79

end F80.OptOpen
