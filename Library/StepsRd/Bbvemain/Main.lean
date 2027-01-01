/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Bbvemain.Stitched

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXBBVE

theorem bbve : HXT490.BBVE := by
  exact HXBBVE.bbve_glue

end HXBBVE
