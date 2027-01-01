/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base083.Basic
public import Library.Base083.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F83

open F1 F16 F83

open scoped Polynomial

theorem nondegCosAllU3_of_open (hOpen : NondegCosOpenClasses) (hDet : DetU3All) (hW3 : WindowRangeU3)
    (hT141 : HX141) (hT145 : HX145) (hT199 : HX199) (hT200 : HX200) (hT202 : HX202) (hT203 : HX203)
    (hT204 : HX204) : NondegCosAllU3 := by
  exact F83.Bridge.nondegCosAllU3_of_open hOpen hDet hW3 hT141 hT145 hT199 hT200 hT202 hT203 hT204

theorem openClasses_of_all (hT203 : HX203) (hND : NondegCosAllU3) : NondegCosOpenClasses := by
  exact F83.Bridge.openClasses_of_all hT203 hND

end F83
