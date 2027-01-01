/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base084.Main
public import Library.Base084.Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F84

open F1 F16

theorem hx81 : F82.HX81 := by
  exact F84.Opt.hx81

theorem mainTheorem_of_openClasses (hOpen : F83.NondegCosOpenClasses) : MainTheorem := by
  exact F84.Opt.mainTheorem_of_openClasses hOpen

end F84
