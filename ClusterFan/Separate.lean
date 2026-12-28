/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.Steps.Fanexch
import Library.Steps.Fangapc
import Library.Steps.Fanone
import Library.Steps.Fanposfac
import Library.Steps.Fcjoinf
import Library.Steps.Fussa1poly
import Library.Steps.Fussclass
import Library.Steps.Fussi2poly
import Library.Steps.Fusstorus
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

/-! ## Theorems of release cluster-fan-v1.1

These theorems are for statements that are new or stronger in the present text of the two papers. The hand proof and the comparison with the text are in the comments of the file that has the proof. -/

/-- The classification of the polytopal fans, all finite irreducible groups, all m >= 1. -/
theorem Classification : FUSSCLASS.UNIT_FUSSCLASS :=
  FUSSCLASS.unitProof_FUSSCLASS

section

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- The same classification as three equivalences. -/
theorem Classification_equivalences : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ), 1 ≤ m → ∃ Φ, FANONE.IsFan cs χ m Φ ∧
      ((∃ P, FANATYPEA.IsPolytope0 P ∧ FUSSNP.IsFaceFan (FUSSNP.rays χ m) Φ P) ↔ FUSSCLASS.Listed M m) ∧
      ((∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ FUSSNP.IsNormalFan (FUSSNP.rays χ m) Φ (convexHull ℝ S)) ↔ FUSSCLASS.Listed M m) ∧
      ((∀ f, FUSSNP.LinearOnFan (FUSSNP.rays χ m) Φ f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ↔ ¬ FUSSCLASS.Listed M m) :=
  fun _ _ _ _ _ _ _ _ hM χ _ hm => FUSSCLASS.classification _ hM χ hm

end

/-- Rank one, m >= 1: the regular polygon with 4m + 4 vertices. -/
theorem Rank_one_polytopal : FUSSA1P.UNIT_FUSSA1POLY :=
  FUSSA1P.unitProof_FUSSA1POLY

/-- Rank two, m >= 1: the convex hull of the ray vectors. -/
theorem Rank_two_polytopal : FUSSI2P.UNIT_FUSSI2POLY :=
  FUSSI2P.unitProof_FUSSI2POLY

/-- The same for the Coxeter matrix of I_2(h), h >= 3. -/
theorem Dihedral_polytopal : FUSSI2P.DIHEDRAL :=
  FUSSI2P.dihedral

/-- Rank two, m >= 1: in suitable real linear coordinates the ray vectors are a finite subgroup of the torus, of order 2h(mh + 2). -/
theorem Rank_two_torus : FUSSTORUS.UNIT_FUSSTORUS :=
  FUSSTORUS.unitProof_FUSSTORUS

end ClusterFan
