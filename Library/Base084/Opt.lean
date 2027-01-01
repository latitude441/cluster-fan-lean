/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base084.Glue
public import Library.Base081.Main
public import Library.Base081.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F84.Opt

open F1 F16

theorem g2MiddleAll : F78.G2MiddleAll :=
  F81.g2MiddleAll_rel F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx88 F81.hx89 F81.hx103 F81.hx104 F81.hx105 F81.hx106
    F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122 F81.hx123 F81.hx124

theorem hx81 : F82.HX81 := by
  unfold F82.HX81 F82.F81_mainTheorem_asm2 F82.F81_g2MiddleAll_rel
  exact ⟨fun hORG hFZF => F80.mainTheorem_open hORG hFZF g2MiddleAll F81.multiAFace_in F81.r1Tripod_in F81.r2Inner_in
    F81.r3Bipart_in F78.mainTheorem_sph F79.xiUnfoldedAll_rel, g2MiddleAll⟩

theorem mainTheorem_of_openClasses (hOpen : F83.NondegCosOpenClasses) : MainTheorem := by
  exact F84.Glue.mainTheorem_of_openClasses_rel hOpen g2MiddleAll F81.multiAFace_in F81.r1Tripod_in F81.r2Inner_in
    F81.r3Bipart_in

end F84.Opt
