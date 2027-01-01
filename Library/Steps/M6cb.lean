/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.O3rb
public import Library.Steps.M5b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1MIN6C

theorem cor46_proved : P1F3R.COR46 := P1F3R.unitProof_COR46R P1MIN5.lem45_proved

end P1MIN6C
