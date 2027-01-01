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
public import Library.Base010.Main
public import Library.Base010.Links
public import Library.StepsL1l.M078
public import Library.StepsL1l.M125

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ZVVNAux

theorem row_of_zvn {p n e g : List ℕ} (h : L40ZVN.IsZVNRow p n e g) :
    VVQEAux.Row p n e g := by
  obtain ⟨po, no, ev, neg, par, _, ne, _⟩ := h
  refine ⟨po, no, ev, ?_, par⟩
  cases g with
  | nil => simp at ne
  | cons x xs =>
    have := neg x (List.mem_cons_self ..)
    simp only [List.sum_cons]
    omega

end ZVVNAux

theorem unitProof_ZVVN : L40ZVN.ZVVN := by
  intro p n e g row
  have eq : L40VVNQ.QVN p n e g =
      VVQAux.flag (L40VVNQ.nverts p n e g) (L40VVNQ.vadj p n e g) := by
    classical
    ext C
    simp [L40VVNQ.QVN, VVQAux.mem_flag]
  rw [eq]
  apply VVQEAux.stages_of_base _ p n e g (ZVVNAux.row_of_zvn row) _ VVQEAux.all_initE
  intro p' n' e' g' row'
  apply VVQEAux.Base.transfer row'
  simpa only [Nat.cast_add] using
    (VVQEAux.Base.base_build p'.length n'.length e'.length).cm_of_decEq
