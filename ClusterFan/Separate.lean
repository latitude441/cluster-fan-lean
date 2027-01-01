/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Solution
public import Library.Steps.Fanexch
public import Library.Steps.Fangapc
public import Library.Steps.Fanone
public import Library.Steps.Fanposfac
public import Library.Steps.Fcjoinf
public import Library.Steps.Fussa1poly
public import Library.Steps.Fussclass
public import Library.Steps.Fussi2poly
public import Library.Steps.Fusstorus
public import Library.Steps.Geoconv
public import Library.Steps.Geolastq
public import Library.Steps.Geoqpoly
public import Library.Steps.Georankone
public import Library.Steps.Join7a
public import Library.Steps.Wallwalk
public import Library.Steps.PrintPhase
public import Library.Steps.PrintSteps
public import Library.Steps.PrintPair
public import Library.Steps.PrintFan
public import Library.Steps.PrintFive
public import Library.Steps.PrintCmp
public import Library.Steps.PrintRad
public import Library.Steps.PrintTrn
public import Library.Uniform.AllLevels
public import Library.Uniform.Distance
public import Library.Uniform.Shape

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The other statements

The statements of the paper whose proofs are in modules that cannot be imported together with the modules of `Statements.lean`, because some auxiliary names occur in both.
`Solution.lean` cannot be imported together with `Statements.lean` either, for the same reason; it is imported here so that `check.sh` lists its theorems in this group.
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

/-- Fact (C1) of Section 5.1 of the geometry paper, by the printed proof: along a generic line of the wall crossings the linear forms increase. The statement is that of `Convexity_C1`. -/
theorem Convexity_C1_printed (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') : StrictlyConvexOnFan r Φ f :=
  WALLWALK.C1_walk S h

/-- The same with one order of the two facets at each wall. The statement is that of `Convexity_C1_one_order`. -/
theorem Convexity_C1_one_order_printed (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ' ∨ Below r H f τ' τ) :
    StrictlyConvexOnFan r Φ f :=
  WALLWALK.C1_walk_one_order S h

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

/-! ## Theorems of release cluster-fan-v1.3

`Small_diagrams` and `Distance_test` are for printed statements that are new. The others are second proofs, without a list of types, for statements that have a theorem above. All the files are in `Library/Uniform/`. `Distance_test` is for the paths of simple edges of every rank, `Uniform_A3` is for the type A_3, and the others are for rank at least 3. The files repeat some definitions of `Library/Steps/` in the namespace `UniformBC`, with the same text. The hand proof and the comparison with the text are in the comments of the file that has the proof. -/

/-- Geometry paper, Lemma 6.4: the diagrams of rank at least 3 with n h <= 20. -/
theorem Small_diagrams (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : F16.Bicolouring cs) :
    (Fintype.card B * χ.order ≤ 20 ↔ (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    (Fintype.card B * χ.order ≤ 20 ↔ ∃ r d e, UniformFan.IsEndPath M r d e ∧ r + d ≤ 2) ∧
    4 ≤ χ.order ∧
    ∀ r d e, UniformFan.IsEndPath M r d e → r + d ≤ 2 →
      χ.order = r + 3 + d * (r + 1) ∧ (Fintype.card B - 2) * (χ.order - 4) = 2 * (r + d - 1) :=
  UniformFan.small_diagrams B W M cs hM hc χ

section
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight O1 Below)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- Geometry paper, Theorem A in the form (1.1), for m = 1 and rank at least 3. -/
theorem Uniform_first_level (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) :
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ 1 * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) :=
  UniformFan.level_one_criterion B W M cs hM hc χ ω hω k hk N hN

/-- Geometry paper, Theorem 6.2, for all groups of rank at least 3 with at most 10 reflections: the two polytopes. -/
theorem Uniform_polytopes (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (h10 : Nat.card {t : W // cs.IsReflection t} ≤ 10) :
    (∃ P : Set ((B →₀ ℝ) × (B →₀ ℝ)),
        ((∃ S : Set ((B →₀ ℝ) × (B →₀ ℝ)), S.Finite ∧ P = convexHull ℝ S) ∧ ∀ z, ∃ t : ℝ, 0 < t ∧ t • z ∈ P) ∧ IsFaceFanOf cs χ ω k P) ∧
      ∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFanOf cs χ ω k (convexHull ℝ S) :=
  UniformFan.polytope_exists B W M cs hM hc χ ω hω k hk h10

/-- Geometry paper, proof of Theorem 6.2: one positive vector f with N f < 2 f, for every colouring. -/
theorem Uniform_heights (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (hr : Nat.card {t : W // cs.IsReflection t} ≤ 10) :
    ∃ (N : Matrix B B ℝ) (f : B → ℝ), (∀ i, 0 < f i) ∧ (∀ i, ∑ j, N i j * f j < 2 * f i) ∧ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 ∧
      ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → (∀ A, IsFanMatrix cs χ ω A ↔ A = N) ∧ IsHeight cs ω N f :=
  UniformFan.common_vector cs hM hc hr

/-- Geometry paper, Proposition 6.3, for rank at least 3. -/
theorem Uniform_sufficiency (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N) :
    (∀ H, IsHeight cs ω N H → FANTHM2.ConvexHeight cs χ ω k H) ∧
    ((∃ H, IsHeight cs ω N H) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) ∧
    ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) :=
  ⟨fun H hH => (UniformSuff.sufficiency B W M cs hM hc χ ω hω k hk N hN H hH).2.2.2, (UniformSuff.criterion B W M cs hM hc χ ω hω k hk N hN).2⟩

end

section
open F1 F16 F74 FUSS FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-- Geometry paper, Theorem A in the form (1.1), for m >= 2 and rank at least 3. -/
theorem Uniform_higher_levels (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (hc : 3 ≤ Fintype.card B) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    (∃! Φ, UniformBC.FANONE.IsFan cs χ m Φ) ∧ ∀ Φ, UniformBC.FANONE.IsFan cs χ m Φ →
      (UniformBC.Geometry.Polytopal (UniformBC.FUSSNP.rays χ m) Φ ↔ m * (Fintype.card B - 2) * (χ.order - 4) ≤ 2) ∧
      (UniformBC.FUSSNP.NotPolytopal (UniformBC.FUSSNP.rays χ m) Φ ↔ 2 < m * (Fintype.card B - 2) * (χ.order - 4)) :=
  UniformFan.higher_level_criterion B W M cs hM hc χ m hm

end

/-- Geometry paper, Theorem 4.1 for m = 1, with the spectral radius of N. -/
theorem Uniform_rigidity_first : UniformBC.FANRAD.UNIT_FANRAD :=
  UniformBC.FANRAD.uniform_rigidity

/-- Geometry paper, Theorem 4.1 for m >= 2, with the spectral radius of N. -/
theorem Uniform_rigidity_higher : UniformBC.FUSSNP.UNIT_FUSSNP :=
  UniformBC.FUSSNP.higher_rigidity

/-- Geometry paper, Proposition 4.10, all m >= 1. -/
theorem Uniform_test_vector : UniformBC.FANMONE.P1144 :=
  UniformBC.FANMONE.uniform_test_vector

/-- Geometry paper, Theorem 5.3. -/
theorem Uniform_A3 : UniformBC.PathRealization.PathHeights :=
  UniformBC.PathRealization.path_heights

section
open F16 FUSSRED UniformBC.FUSSNP UniformBC.Distance

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-- Geometry paper, Lemma 5.4: the distance test for a path of simple edges, m >= 2. The function with the prescribed heights exists, is unique, and is strictly convex. -/
theorem Distance_test (n : ℕ) (hn : 1 ≤ n) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m)
    (H : ℕ → ℝ) (hpos : ∀ i, 1 ≤ i → i < n + 1 → 0 < H i) (hsym : ∀ i, 1 ≤ i → i < n + 1 → H i = H (n + 1 - i)) (hd : DistanceRule n m H)
    (Φ : Finset (Finset (Cop Bool (FUSS.FussVtx (Fin n))))) (hΦ : IsClusterFan cs χ m Φ) :
    ∃ f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ,
      (LinearOnFan (rays χ m) Φ f ∧ ∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → ∀ k : ℤ, f (zS m k S) = H S.card) ∧
      (∀ f', LinearOnFan (rays χ m) Φ f' → (∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → ∀ k : ℤ, f' (zS m k S) = H S.card) → f' = f) ∧
      StrictlyConvexOnFan (rays χ m) Φ f :=
  UniformBC.Distance.distance_test n hn W cs χ m hm H hpos hsym hd Φ hΦ

end

/-!
## Statements of the fan paper whose formal proofs have the steps of the printed proofs

The hand proof and the differences from the printed text are in the comment at the definition of each statement (the name after the colon). The numbers in the names are those of the present text of *Cluster parking functions and the doubled cluster fan*.
-/

/-- Theorem 4.11 (the phase law) for every `m ≥ 1`, and Theorem A, which is its case with one label of each sheet, in the order of the printed proofs. -/
theorem Printed_Theorem_4_11_and_Theorem_A : PRINTPHASE.UNIT_PRINTPHASE := PRINTPHASE.unitProof_PRINTPHASE

/-- Theorem 4.10 (the bound for the eigenvalues), for every `m ≥ 1`. -/
theorem Printed_Theorem_4_10 : PRINTRAD.UNIT_PRINTRAD := PRINTRAD.unitProof_PRINTRAD

/-- The second equation of Proposition 4.4 for every `q`, Lemma 4.6, Proposition 4.7, Lemma 4.8 and Lemma 5.6, each for every `m ≥ 1`; the case `m = 1` is included. -/
theorem Printed_steps_of_Sections_4_and_5 : PRINTSTEPS.UNIT_PRINTSTEPS := PRINTSTEPS.unitProof_PRINTSTEPS

/-- Proposition 5.7 for every `s`. -/
theorem Printed_Proposition_5_7 : PRINTTRN.UNIT_PRINTTRN := PRINTTRN.unitProof_PRINTTRN

/-- Propositions 5.7 (for `s = 0`), 5.8, 5.9 and 5.10 for `m = 1`. -/
theorem Printed_Propositions_5_7_to_5_10 : PRINTFIVE.UNIT_PRINTFIVE := PRINTFIVE.unitProof_PRINTFIVE

/-- Theorem B(1): the doubled cluster fan. -/
theorem Printed_Theorem_B_1 : PRINTFAN.UNIT_PRINTFAN := PRINTFAN.unitProof_PRINTFAN

/-- Section 10.1: the complex `CPF^(m)(W)` and the poset of `m`-cluster parking functions of Douvropoulos and Josuat-Vergès, for every `m ≥ 1`. -/
theorem Section_10_1_complexes : PRINTCMP.UNIT_PRINTCMP := PRINTCMP.unitProof_PRINTCMP

end ClusterFan

/-!
# The theorems of this file with the numbers of the present texts

The other names of this kind are in `PresentNumbers.lean`, which also explains them.
-/

alias FanPaper.Main_Theorem_part6 := ClusterFan.Solution.Theorem_Main
alias FanPaper.Theorem_A_part2 := ClusterFan.Solution.Theorem_A
alias FanPaper.Theorem_A_part3 := ClusterFan.Printed_Theorem_4_11_and_Theorem_A
alias FanPaper.Theorem_B_part5 := ClusterFan.Solution.Theorem_B
alias FanPaper.Theorem_B_part6 := ClusterFan.Printed_Theorem_B_1
alias FanPaper.Theorem_C_part3 := ClusterFan.Solution.Theorem_C
alias FanPaper.Theorem_D_part3 := ClusterFan.Solution.Theorem_D
alias FanPaper.Lemma_2_8 := ClusterFan.Exchange_lemma
alias FanPaper.Lemma_3_14_part7 := ClusterFan.Exchange_lemma
alias FanPaper.Proposition_4_4_part7 := ClusterFan.Printed_steps_of_Sections_4_and_5
alias FanPaper.Lemma_4_6_part7 := ClusterFan.Printed_steps_of_Sections_4_and_5
alias FanPaper.Proposition_4_7_part7 := ClusterFan.Printed_steps_of_Sections_4_and_5
alias FanPaper.Lemma_4_8_part4 := ClusterFan.Printed_steps_of_Sections_4_and_5
alias FanPaper.Theorem_4_10_part4 := ClusterFan.Printed_Theorem_4_10
alias FanPaper.Theorem_4_11_part4 := ClusterFan.Printed_Theorem_4_11_and_Theorem_A
alias FanPaper.Lemma_5_6_part2 := ClusterFan.Printed_steps_of_Sections_4_and_5
alias FanPaper.Proposition_5_7_part2 := ClusterFan.Printed_Proposition_5_7
alias FanPaper.Proposition_5_7_part3 := ClusterFan.Printed_Propositions_5_7_to_5_10
alias FanPaper.Proposition_5_8_part2 := ClusterFan.Printed_Propositions_5_7_to_5_10
alias FanPaper.Proposition_5_9_part2 := ClusterFan.Printed_Propositions_5_7_to_5_10
alias FanPaper.Proposition_5_10_part3 := ClusterFan.Printed_Propositions_5_7_to_5_10
alias FanPaper.Lemma_6_5_part2 := ClusterFan.Exchange_lemma
alias FanPaper.Example_8_10_part1 := ClusterFan.Example_11_28_a
alias FanPaper.Section_10_1 := ClusterFan.Section_10_1_complexes
alias FanPaper.Theorem_11_3_part2 := ClusterFan.Theorem_12_3_b
alias FanPaper.Theorem_11_3_part3 := ClusterFan.Theorem_12_3_c
alias FanPaper.Theorem_11_3_part4 := ClusterFan.Positive_factors
alias FanPaper.Corollary_12_1_part2 := ClusterFan.Theorem_9_4_b
alias FanPaper.Corollary_12_1_part3 := ClusterFan.Theorem_9_4_c
alias FanPaper.Example_13_6_part31 := ClusterFan.Example_8_10_ze
alias FanPaper.Example_13_6_part33 := ClusterFan.Example_8_10_zg
alias GeometryPaper.Theorem_A_part1 := ClusterFan.Classification
alias GeometryPaper.Theorem_A_part2 := ClusterFan.Classification_equivalences
alias GeometryPaper.Theorem_A_part14 := ClusterFan.Theorem_11_35_a
alias GeometryPaper.Theorem_A_part16 := ClusterFan.Theorem_11_35_c
alias GeometryPaper.Theorem_A_part17 := ClusterFan.Uniform_first_level
alias GeometryPaper.Theorem_A_part18 := ClusterFan.Uniform_higher_levels
alias GeometryPaper.Theorem_A_part19 := ClusterFan.Solution.Theorem_GeoA
alias GeometryPaper.Theorem_B_part2 := ClusterFan.Solution.Theorem_GeoB
alias GeometryPaper.Theorem_C_part6 := ClusterFan.Solution.Theorem_GeoC
alias GeometryPaper.Lemma_2_18 := ClusterFan.Exchange_lemma
alias GeometryPaper.Lemma_2_19_part7 := ClusterFan.Exchange_lemma
alias GeometryPaper.Theorem_4_1_part1 := ClusterFan.Theorem_11_35_a
alias GeometryPaper.Theorem_4_1_part3 := ClusterFan.Theorem_11_35_c
alias GeometryPaper.Theorem_4_1_part6 := ClusterFan.Uniform_rigidity_first
alias GeometryPaper.Theorem_4_1_part7 := ClusterFan.Uniform_rigidity_higher
alias GeometryPaper.Proposition_4_10_part3 := ClusterFan.Uniform_test_vector
alias GeometryPaper.Facts_5_1_C_part1 := ClusterFan.Support_function
alias GeometryPaper.Facts_5_1_C_part2 := ClusterFan.Support_polytope
alias GeometryPaper.Facts_5_1_C_part3 := ClusterFan.Convexity_C1
alias GeometryPaper.Facts_5_1_C_part4 := ClusterFan.Convexity_C1_one_order
alias GeometryPaper.Facts_5_1_C_part5 := ClusterFan.Wall_orders
alias GeometryPaper.Facts_5_1_C_part6 := ClusterFan.Convexity_C2
alias GeometryPaper.Facts_5_1_C_part7 := ClusterFan.Normal_fan_C3
alias GeometryPaper.Facts_5_1_C_part8 := ClusterFan.Convexity_C1_printed
alias GeometryPaper.Facts_5_1_C_part9 := ClusterFan.Convexity_C1_one_order_printed
alias GeometryPaper.Proposition_5_1_part1 := ClusterFan.Rank_one_weight
alias GeometryPaper.Proposition_5_1_part2 := ClusterFan.Rank_one_polytopal
alias GeometryPaper.Theorem_5_2_part1 := ClusterFan.Rank_two_polytopal
alias GeometryPaper.Theorem_5_2_part2 := ClusterFan.Dihedral_polytopal
alias GeometryPaper.Theorem_5_3_part2 := ClusterFan.Uniform_A3
alias GeometryPaper.Lemma_5_4 := ClusterFan.Distance_test
alias GeometryPaper.Theorem_6_2_part5 := ClusterFan.Uniform_polytopes
alias GeometryPaper.Theorem_6_2_part6 := ClusterFan.Uniform_heights
alias GeometryPaper.Proposition_6_3_part3 := ClusterFan.Uniform_sufficiency
alias GeometryPaper.Lemma_6_4 := ClusterFan.Small_diagrams
alias GeometryPaper.Question_7_1_part1 := ClusterFan.No_symmetric_polytope
alias GeometryPaper.Question_7_1_part2 := ClusterFan.No_symmetric_polytope_data
