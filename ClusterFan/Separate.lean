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
import Library.Steps.Geoconv
import Library.Steps.Geolastq
import Library.Steps.Geoqpoly
import Library.Steps.Georankone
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

/-! ## Theorems of release cluster-fan-v1.2

These theorems are for printed statements, or parts of them, that had no Lean theorem in the earlier releases. The hand proof and the comparison with the text are in the comments of the file that has the proof. -/

section
open F1 F16 F74 FUSSNP SYMPOLYEQ FANGAP

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]
variable {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ}

/-- Geometry paper, Section 5.1: the function with given positive values on the rays exists and is unique. -/
theorem Support_function (hF : IsCompleteFan (⊤ : Submodule ℝ X) r Φ) (hH : ∀ v, {v} ∈ Φ → 0 < H v) : ∃! f : X → ℝ, Heights r Φ H f :=
  FANGAP.heights_exist hF hH

/-- Geometry paper, Section 5.1: Q is a convex polytope with 0 in its interior. -/
theorem Support_polytope (S : Heights r Φ H f) : (∀ l ∈ polyQ r Φ H, ∀ z, l z ≤ f z) ∧ IsPolytope (polyQ r Φ H) ∧ ZeroInside (polyQ r Φ H) :=
  FANGAP.Q_polytope S

/-- Geometry paper, Section 5.1: (C1), first sentence. -/
theorem Convexity_C1 (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') : StrictlyConvexOnFan r Φ f :=
  FANGAP.cond_C1 S h

/-- Geometry paper, Section 5.1: (C1), last sentence: one order for each wall. -/
theorem Convexity_C1_one_order (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ' ∨ Below r H f τ' τ) :
    StrictlyConvexOnFan r Φ f :=
  FANGAP.cond_C1_one_order S h

/-- Geometry paper, Section 5.1: the inequality of (C1) for one order of a wall gives it for the other order. -/
theorem Wall_orders (S : Heights r Φ H f) {τ τ' : Finset ι} (hτ : τ ∈ facets Φ) (hτ' : τ' ∈ facets Φ) (hw : CommonWall X τ τ') (h : Below r H f τ τ') : Below r H f τ' τ :=
  FANGAP.other_order S hτ hτ' hw h

/-- Geometry paper, Section 5.1: (C2). -/
theorem Convexity_C2 (S : Heights r Φ H f)
    (h : ∀ l ∈ polyQ r Φ H, Submodule.span ℝ (r '' {v | {v} ∈ Φ ∧ l (r v) = H v}) = ⊤ → ∃ c ∈ Φ, ∀ v, v ∈ c ↔ {v} ∈ Φ ∧ l (r v) = H v) :
    StrictlyConvexOnFan r Φ f :=
  FANGAP.cond_C2 S h

/-- Geometry paper, Section 5.1: (C3), for a space that is not zero. -/
theorem Normal_fan_C3 [Nontrivial X] (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) :
    (IsPolytope (polyQ r Φ H) ∧ ZeroInside (polyQ r Φ H) ∧ normalFan (polyQ r Φ H) = {K | ∃ c ∈ Φ, K = coneOf r c}) ∧
    IsPolytope {z | f z ≤ 1} ∧ ZeroInside {z | f z ≤ 1} ∧ {z | f z ≤ 1}.extremePoints ℝ = {x | ∃ v, {v} ∈ Φ ∧ x = (H v)⁻¹ • r v} ∧
    faceFan {z | f z ≤ 1} = {K | ∃ c ∈ Φ, K = coneOf r c} :=
  FANGAP.cond_C3 S hs

end

section
open F1 F16 F74 FUSS P1OF ROTCM FUSSRAY FUSSRED FUSSI2P

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder

/-- Rank one, m >= 1, with the printed vectors: geometry paper Proposition 5.1. -/
theorem Rank_one_weight (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hB : Fintype.card B = 1) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (ω : B → B →₀ ℝ) (hω : ∀ i j, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (i : B) :
    χ.order = 2 ∧
    Set.InjOn (fun j : ℕ => rotL B (Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) (ω i, 0)) {j | j < 4 * m + 4} ∧
    rayset cs χ m = (fun j : ℕ => rotL B (Real.pi * (j : ℝ) / ((m : ℝ) * χ.order + 2)) (ω i, 0)) '' {j | j < 4 * m + 4} ∧
    (∃! Φ, FANONE.IsFan cs χ m Φ) ∧
    ∀ Φ, FANONE.IsFan cs χ m Φ → PolyAtRays cs χ m Φ ∧
      SYMPOLYEQ.IsPolytope (convexHull ℝ (rayset cs χ m)) ∧ SYMPOLYEQ.ZeroInside (convexHull ℝ (rayset cs χ m)) ∧
      SYMPOLYEQ.faceFan (convexHull ℝ (rayset cs χ m)) = {K | ∃ c ∈ Φ, K = coneOf (FUSSNP.rays χ m) c} :=
  FANGAP.rank_one_weight B W M cs hM hB χ m hm ω hω i

end

section
open F1 F16 F74 FANZETA FANPOLY SYMPOLY SYMPOLYEQ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The last sentence of Question 7.1 of the geometry paper. -/
theorem No_symmetric_polytope (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hn : 3 ≤ Fintype.card B) (hA3 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.A 3)) (hA4 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.A 4))
    (hB3 : ¬ FUSSCLASS.OfType M (_root_.CoxeterMatrix.B 3)) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (X : Type) [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] (φ : XiVtx B → X) (P : Set X) (hP : IsBoundaryIso (Xi cs χ ω k) φ P) :
    ¬ ∃ (S : W → X →ᵃ[ℝ] X) (Z C : X →ᵃ[ℝ] X), (∀ w, ActsAs cs χ ω k φ (wmul cs w) (S w)) ∧
        ActsAs cs χ ω k φ (fun z => zmul χ (zmul χ z)) Z ∧ ActsAs cs χ ω k φ conj C :=
  FANGAP.question_last_sentence B W M cs hM hn hA3 hA4 hB3 χ ω hω k hk X φ P hP

/-- The data in the hypotheses of No_symmetric_polytope exist. -/
theorem No_symmetric_polytope_data (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) :
    Nonempty (Bicolouring cs) ∧ (∃ ω, IsFundamentalWeights M ω) ∧ ∀ χ : Bicolouring cs, ∃ k, IsDecoration cs χ k :=
  FANGAP.data_exist B W M cs hM

end

end ClusterFan
