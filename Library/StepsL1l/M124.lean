/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Base001.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Library.Base002.JoinLinks
import Library.Base011.Main
import Library.Base010.Glueing
import Library.Base010.PureConn
import Library.StepsL1l.M027
import Library.StepsL1l.M123

namespace ZEE0Aux

theorem row_of_ze0 {p n z : List ℕ} (h : L40ZE0.IsZE0Row p n z) :
    EEQAux.Row p n [] z := by
  obtain ⟨po, no, ne, even, par, rank⟩ := h
  exact ⟨po, no, by simp, ne, even, par, by omega⟩

end ZEE0Aux

theorem unitProof_ZEE0 : L40ZE0.ZEE0 := by
  intro p n z h
  have cm := EEQAux.full
    (fun _ _ _ _ row => EEQAux.cut_of_fixed (EEQAux.fixed_chart row))
    (ZEE0Aux.row_of_ze0 h)
  simpa only [CMADMAux.CMdim, EEQAux.rowDim, List.length_nil, Nat.cast_zero, add_zero] using cm
