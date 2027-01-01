/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Tools092.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Opt92

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx92 : F78.HX92 := by
  unfold F78.HX92
  exact ⟨@HXT92.isCluster_rot_iff, @HXT92.gram_rot_iff⟩

end F80.Opt92
