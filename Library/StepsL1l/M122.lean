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
public import Library.Base031.PureGlue
public import Library.StepsL1l.M025
public import Library.StepsL1l.M121

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace ZMSR0Aux

open L40MSQ L40MSR MSRAux

theorem noCaps (p n : List ℕ) : rverts p n [] = cutVerts p n [] := by
  ext v
  cases v with
  | N => rw [mem_cut]; exact (and_iff_left rfl).symm
  | C al I =>
    rw [mem_cut, capFacts]
    simp [capU]

end ZMSR0Aux

theorem unitProof_ZMSR0 : L40ZR0.ZMSR0 := by
  intro p n h
  obtain ⟨hp, hn, ha, hb, hr⟩ := h
  have row : MSRAux.Row p n [] :=
    ⟨hp, hn, by simp, ha, hb, by omega⟩
  have cuts := MSRAux.baseOfOpen row (by
    simpa [MSRAux.targetDim, MSQAux.rowDim] using
      MSRAux.openCutsZero p.length n.length ha hb)
  rw [← ZMSR0Aux.noCaps, MSRAux.flag_qmsr] at cuts
  exact ⟨cuts.1, cuts.2.1, cuts.2.2.trans (by simp [MSRAux.targetDim, MSQAux.rowDim])⟩
