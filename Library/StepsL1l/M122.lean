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
import Library.Base031.PureGlue
import Library.StepsL1l.M025
import Library.StepsL1l.M121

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
