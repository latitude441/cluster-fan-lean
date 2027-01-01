/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base082.Basic
public import Library.Base082.Close

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F82

open F1 F16 F82

open scoped Polynomial

/-- `LevBeltWrap` (levels `h + 1` and `0`): -/
theorem projAll_holds : ProjAll := by
  exact F82.Proj.projAll_holds

theorem gramLabelAll_of_middle (hMID : F78.G2MiddleAll) : GramLabelAll := by
  exact F82.Gram.gramLabelAll_of_middle hMID

/--  No literature input: the
classification-dependent route (Reading 2007, Props 7.2 / 7.3) is no longer used. -/
theorem flipSignAll_rel (hT198 : HX198) (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT197 : HX197) :
    F79.FlipSignAll := by
  exact F82.Glue.flipSignAll_rel hT198 hFRWF hT192 hT193 hT197

theorem orGAll_rel (hND : NondegCosAllU3) (hT198 : HX198) (hMID : F78.G2MiddleAll)
    (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT194 : HX194) (hT195 : HX195) (hT196 : HX196) (hT115 : HX115)
    (hT197 : HX197) :
    F79.OrGAll := by
  exact F82.Glue.orGAll_rel hND hT198 hMID hFRWF hT192 hT193 hT194 hT195 hT196 hT115 hT197

theorem mainTheorem_close (hND : NondegCosAllU3) (hT198 : HX198) (hT81 : HX81)
    (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT194 : HX194) (hT195 : HX195) (hT196 : HX196) (hT115 : HX115)
    (hT197 : HX197) :
    MainTheorem := by
  exact F82.Close.mainTheorem_close hND hT198 hT81 hFRWF hT192 hT193 hT194 hT195 hT196 hT115 hT197

end F82
