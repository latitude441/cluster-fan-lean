/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base031.Basic
import Library.Base012.Dim

namespace F31

namespace PureGlue

open F1

variable {V : Type} [LinearOrder V]

theorem isPure_of_isCM (Δ : Finset (Finset V)) (h : IsCM Δ) : IsPure Δ :=
  F10.isPure_of_isCM Δ h

end PureGlue

end F31
