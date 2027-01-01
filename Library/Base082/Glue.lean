/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base082.Proj
public import Library.Base082.Gram

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F82.Glue

open F1 F16 F82

open scoped Polynomial

/--  No literature input: the
classification-dependent route (Reading 2007, Props 7.2 / 7.3) is no longer used. -/
theorem flipSignAll_rel (hT198 : HX198) (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT197 : HX197) :
    F79.FlipSignAll :=
  hT197.1 hT198 F82.Proj.projAll_holds hFRWF hT192.1 hT192.2.1 hT193.2.1

theorem orGAll_rel (hND : NondegCosAllU3) (hT198 : HX198) (hMID : F78.G2MiddleAll)
    (hFRWF : FRWFAll) (hT192 : HX192) (hT193 : HX193) (hT194 : HX194) (hT195 : HX195) (hT196 : HX196) (hT115 : HX115)
    (hT197 : HX197) :
    F79.OrGAll := by
  intro B W _ _ M _ _ cs hM χ
  exact hT197.2.1 cs hM χ hT115 (hND B W M cs hM χ)
    (hT197.2.2 cs hM χ (hT198 B W M cs hM χ) (F82.Gram.gramLabelAll_of_middle hMID B W M cs hM χ)
      (F82.Proj.projAll_holds B W M cs hM χ) (hFRWF B W M cs hM χ)
      hT192.1 hT192.2.1 hT192.2.2 hT193.1 hT193.2.2 hT194 hT195 hT196.1 hT196.2)

end F82.Glue
