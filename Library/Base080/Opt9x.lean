/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base080.Opt91
public import Library.Base080.Opt92
public import Library.Base080.Opt93
public import Library.Base080.Opt94
public import Library.Base080.Opt95
public import Library.Base080.Opt96
public import Library.Base080.Opt97

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F80.Opt9x

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem hx9x : F78.HX91 ∧ F78.HX92 ∧ F78.HX93 ∧ F78.HX94 ∧ F78.HX95 ∧ F78.HX96 ∧ F78.HX97 := by
  exact ⟨F80.Opt91.hx91, F80.Opt92.hx92, F80.Opt93.hx93, F80.Opt94.hx94, F80.Opt95.hx95, F80.Opt96.hx96,
    F80.Opt97.hx97⟩

end F80.Opt9x
