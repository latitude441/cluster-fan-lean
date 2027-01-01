/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Library.Base002.JoinLinks
public import Library.Base011.Main
public import Library.Base010.Glueing
public import Library.Base010.PureConn
public import Library.StepsL1l.M027
public import Library.StepsL1l.M123

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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
