/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Basic
public import Library.Tools091.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Opt91

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx91 : F78.HX91 := by
  unfold F78.HX91
  exact ⟨@HXT91.gram_of_gap_le_three, @HXT91.gram_of_mem_left, @HXT91.gram_of_mem_right, @HXT91.gram_gap_four_core⟩

end F80.Opt91
