/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base082.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F82.Close

open F1 F16 F82

open scoped Polynomial

theorem mainTheorem_close (hND : NondegCosAllU3) (hT198 : HX198) (hT81 : HX81)
    (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT194 : HX194) (hT195 : HX195) (hT196 : HX196) (hT115 : HX115)
    (hT197 : HX197) :
    MainTheorem :=
  hT81.1
    (F82.Glue.orGAll_rel hND hT198 hT81.2 hFRWF hT192 hT193 hT194 hT195 hT196 hT115 hT197)
    (F82.Glue.flipSignAll_rel hT198 hFRWF hT192 hT193 hT197)

end F82.Close
