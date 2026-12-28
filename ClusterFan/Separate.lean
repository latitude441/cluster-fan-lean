/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Steps.Fanexch
import Library.Steps.Fangapc
import Library.Steps.Fanone
import Library.Steps.Fanposfac
import Library.Steps.Fcjoinf
import Library.Steps.Join7a

/-!
# The other statements

The statements of the paper whose proofs are in modules that cannot be imported together with the modules of `Statements.lean`, because some auxiliary names occur in both.
-/

namespace ClusterFan

/-- Example 8.10 (type $A_3$), part 31 of 35. -/
theorem Example_8_10_ze : JOIN7A.UNIT_JOIN7A :=
  JOIN7A.unitProof_JOIN7A

/-- Example 8.10 (type $A_3$), part 33 of 35. -/
theorem Example_8_10_zg : FANONE.UNIT_FANONE :=
  FANONE.unitProof_FANONE

/-- Theorem 9.4, part 2 of 3. -/
theorem Theorem_9_4_b : FANGAPC.FANS :=
  FANGAPC.unitProof_FANGAPC.1

/-- Theorem 9.4, part 3 of 3. Here: the clause `P12` of this theorem; the clause `P3` of this theorem; the clause `P4` of this theorem. -/
theorem Theorem_9_4_c : FANGAPC.UNIT_FANGAPC :=
  FANGAPC.unitProof_FANGAPC

/-- Example 11.28, part 1 of 3. -/
theorem Example_11_28_a : FANONE.RANKONE :=
  FANONE.unitProof_FANONE.2.2

/-- Theorem 11.35, part 1 of 3. -/
theorem Theorem_11_35_a : FCJOINF.NOPOLY :=
  FCJOINF.unitProof_FCJOINF.1

/-- Theorem 11.35, part 3 of 3. -/
theorem Theorem_11_35_c : FANGAPC.FANS :=
  FANGAPC.unitProof_FANGAPC.1

/-- Theorem 12.3 (uniqueness), part 2 of 3. -/
theorem Theorem_12_3_b : FCJOINF.LABELLED :=
  FCJOINF.unitProof_FCJOINF.2.2.2

/-- Theorem 12.3 (uniqueness), part 3 of 3. -/
theorem Theorem_12_3_c : FANONE.EXACTLYONE :=
  FANONE.unitProof_FANONE.1

/-! ## Wider forms

These theorems are for statements that the two papers print in a wider form than the earlier version of the text. The hand proof and the comparison with the printed text are in the comments of the file that has the proof. -/

/-- Exchange relation for all m >= 1. -/
theorem Exchange_lemma : FANEXCH.UNIT_FANEXCH :=
  FANEXCH.unitProof_FANEXCH

/-- Labelled fans with arbitrary positive factors, m >= 1. -/
theorem Positive_factors : FANPOSFAC.UNIT_FANPOSFAC :=
  FANPOSFAC.unitProof_FANPOSFAC

end ClusterFan
