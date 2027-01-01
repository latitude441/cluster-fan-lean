/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace Dim

theorem dim_eq_of_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (h : SimpIso X Y) : dim X = dim Y := by
  exact (F16.Glue.simpIso_homIso X Y h).1

end Dim

end F71
