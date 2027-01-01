/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Main
public import Library.Base081.PlugBru
public import Library.Base081.PlugBrl
public import Library.Base081.PlugN1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section OPT

/-- the copies of `gLev` agree by induction on the level, `posRoot` by funext, then the Props are
transported. -/
theorem hx84 : HX84 := by
  exact F81.PlugBru.hx84

/--  Needs its flag. -/
theorem hx85 : HX85 := by
  exact F81.PlugBru.hx85

/--  Needs its flag. -/
theorem hx86 : HX86 := by
  exact F81.PlugBru.hx86

/--  Needs its flag. -/
theorem hx87 : HX87 := by
  exact F81.PlugBru.hx87

/--  Needs its flag. -/
theorem hx88 : HX88 := by
  exact F81.PlugBru.hx88

/--  Needs its flag. -/
theorem hx89 : HX89 := by
  exact F81.PlugBru.hx89

/--  Needs its flag. -/
theorem hx103 : HX103 := by
  exact F81.PlugBrl.hx103

/--  Needs its flag. -/
theorem hx104 : HX104 := by
  exact F81.PlugBrl.hx104

/--  Needs its flag. -/
theorem hx105 : HX105 := by
  exact F81.PlugBrl.hx105

/--  Needs its flag. -/
theorem hx106 : HX106 := by
  exact F81.PlugBrl.hx106

/--  Needs its flag. -/
theorem hx107 : HX107 := by
  exact F81.PlugBrl.hx107

/--  Needs its flag. -/
theorem hx108 : HX108 := by
  exact F81.PlugBrl.hx108

/--  Needs its flag. -/
theorem hx120 : HX120 := by
  exact F81.PlugN1.hx120

/--  Needs its flag. -/
theorem hx121 : HX121 := by
  exact F81.PlugN1.hx121

/--  Needs its flag. -/
theorem hx122 : HX122 := by
  exact F81.PlugN1.hx122

/--  Needs its flag. -/
theorem hx123 : HX123 := by
  exact F81.PlugN1.hx123

/--  Needs its flag. -/
theorem hx124 : HX124 := by
  exact F81.PlugN1.hx124

end OPT

end F81
