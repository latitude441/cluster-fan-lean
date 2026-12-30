/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Steps.Wallwalk
import Library.Steps.PrintPhase
import Library.Steps.PrintSteps
import Library.Steps.PrintPair
import Library.Steps.PrintFan
import Library.Steps.PrintFive
import Library.Steps.PrintCmp
import Library.Steps.PrintRad
import Library.Steps.PrintTrn

/-!
# The nine new statements of `ClusterFan/Separate.lean`, without the proofs

As in `NewStatements.lean`; these theorems are apart because their files cannot be imported together with the others. Each `sorry` stands in the place of a proof, on purpose.
-/

namespace ClusterFan

section
open F1 F16 F74 FUSSNP SYMPOLYEQ FANGAP

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]
variable {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ}


/-- Fact (C1) of Section 5.1 of the geometry paper, by the printed proof: along a generic line of the wall crossings the linear forms increase. The statement is that of `Convexity_C1`. -/
theorem Convexity_C1_printed (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') : StrictlyConvexOnFan r Φ f :=
  sorry

/-- The same with one order of the two facets at each wall. The statement is that of `Convexity_C1_one_order`. -/
theorem Convexity_C1_one_order_printed (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ' ∨ Below r H f τ' τ) :
    StrictlyConvexOnFan r Φ f :=
  sorry

end

/-- Theorem 4.11 (the phase law) for every `m ≥ 1`, and Theorem A, which is its case with one label of each sheet, in the order of the printed proofs. -/
theorem Printed_Theorem_4_11_and_Theorem_A : PRINTPHASE.UNIT_PRINTPHASE := sorry

/-- Theorem 4.10 (the bound for the eigenvalues), for every `m ≥ 1`. -/
theorem Printed_Theorem_4_10 : PRINTRAD.UNIT_PRINTRAD := sorry

/-- The second equation of Proposition 4.4 for every `q`, Lemma 4.6, Proposition 4.7, Lemma 4.8 and Lemma 5.6, each for every `m ≥ 1`; the case `m = 1` is included. -/
theorem Printed_steps_of_Sections_4_and_5 : PRINTSTEPS.UNIT_PRINTSTEPS := sorry

/-- Proposition 5.7 for every `s`. -/
theorem Printed_Proposition_5_7 : PRINTTRN.UNIT_PRINTTRN := sorry

/-- Propositions 5.7 (for `s = 0`), 5.8, 5.9 and 5.10 for `m = 1`. -/
theorem Printed_Propositions_5_7_to_5_10 : PRINTFIVE.UNIT_PRINTFIVE := sorry

/-- Theorem B(1): the doubled cluster fan. -/
theorem Printed_Theorem_B_1 : PRINTFAN.UNIT_PRINTFAN := sorry

/-- Section 10.1: the complex `CPF^(m)(W)` and the poset of `m`-cluster parking functions of Douvropoulos and Josuat-Vergès, for every `m ≥ 1`. -/
theorem Section_10_1_complexes : PRINTCMP.UNIT_PRINTCMP := sorry

end ClusterFan
