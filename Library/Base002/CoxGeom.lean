/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base002.Defs
public import Library.Base002.CoxGeomRep

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F2.CoxGeom

open F2

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- distinct indices give distinct simple reflections. -/
theorem simple_injective (cs : CoxeterSystem M W) : Function.Injective cs.simple := by
  exact F2.CoxGeom.CoxeterSystem.simple_injective cs

end F2.CoxGeom
