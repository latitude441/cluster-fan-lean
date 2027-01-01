/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base081.Basic
public import Library.Tools103.Main
public import Library.Tools104.Main
public import Library.Tools105.Main
public import Library.Tools106.Main
public import Library.Tools107.Main
public import Library.Tools108.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F81.PlugBrl

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/--  Needs its flag. -/
theorem hx103 : HX103 := by
  exact @HXT103.steinbergWord

/--  Needs its flag. -/
theorem hx104 : HX104 := by
  exact @HXT104.dcosetMinUnique

/--  Needs its flag. -/
theorem hx105 : HX105 := by
  exact @HXT105.subwordToChain

/--  Needs its flag. -/
theorem hx106 : HX106 := by
  exact And.intro @HXT106.chainToSubword (And.intro @HXT106.subwordProperty @HXT106.bruhatTrans)

/--  Needs its flag. -/
theorem hx107 : HX107 := by
  exact @HXT107.bruhatW0

/--  Needs its flag. -/
theorem hx108 : HX108 := by
  exact @HXT108.projMono

end F81.PlugBrl
