/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Main
public import Library.Base080.Opt77
public import Library.Base080.Opt9x
public import Library.Base080.OptOpen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section OPT

theorem hx77 : F79.HX77 := by
  exact F80.Opt77.hx77

theorem hx9x : F78.HX91 ∧ F78.HX92 ∧ F78.HX93 ∧ F78.HX94 ∧ F78.HX95 ∧ F78.HX96 ∧ F78.HX97 := by
  exact F80.Opt9x.hx9x

theorem mainTheorem_open (hORG : F79.OrGAll) (hFZF : F79.FlipSignAll) (hMID : F78.G2MiddleAll)
    (hmulti : F77.MultiAFace) (hR1 : F77.R1Tripod) (hR2 : F77.R2Inner) (hR3 : F77.R3Bipart)
    (hF78 : HXF78) (hF79 : HXF79) :
    MainTheorem := by
  exact F80.OptOpen.mainTheorem_open hORG hFZF hMID hmulti hR1 hR2 hR3 hF78 hF79

end OPT

end F80
