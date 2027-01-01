/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3s91
import all Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
public import Library.ThirdParty.TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Basic
public import Library.ThirdParty.TauCeti.AlgebraicTopology.Singular.Contractible
public import Library.ThirdParty.PaperLib.AlgebraicTopology.Sphere.BouquetCohomology

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SkelH

open Finset F1 F16 S91 Topology CategoryTheory CategoryTheory.Limits TauCeti
open Topology.RelCWComplex
open scoped ContinuousMap unitInterval

/-- The reduced singular homology `H̃_i(X)` with integer coefficients. -/
noncomputable abbrev Hred (i : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj (TopCat.of X)

/-- Douvropoulos and Josuat-Vergès, *Cluster parking functions*, arXiv 2402.03052v2, Section 2.1, Proposition 2.1, for finite complexes. Let `L` be
a simplicial complex of dimension `d ≥ 2` that is simply connected, with `H̃_d(L) ≅ ℤⁿ` and all other reduced homology groups zero. Then `L` is homotopy
equivalent to the wedge of `n` spheres of dimension `d`. -/
def CITED_DJV21 : Prop :=
  ∀ (V : Type) (L : Finset (Finset V)) (d n : ℕ), 2 ≤ d → IsComplex L → (∀ s ∈ L, s.card ≤ d + 1) → (∃ s ∈ L, s.card = d + 1) →
    SimplyConnectedSpace (S9Top.R L) → Nonempty (Hred d (S9Top.R L) ≃ₗ[ℤ] (Fin n → ℤ)) → (∀ i, i ≠ d → IsZero (Hred i (S9Top.R L))) →
    Nonempty (S9Top.R L ≃ₕ P7C55S.SphereWedge (d : ℤ) n)

/-- Then `H̃_i(L) = 0` for `i ≠ k`, `H̃_k(L) ≅ ℤ^N`; for `k ≥ 2`, `L` is simply connected; and for `k ≤ 1`, `L` is
homotopy equivalent to the wedge of `N` spheres of dimension `k`. -/
def UNIT_COUNT : Prop :=
  ∀ (V : Type) (K : Finset (Finset V)) (k : ℕ), IsComplex K → (∀ s ∈ K, s.card ≤ k + 2) → ContractibleSpace (S9Top.R K) →
    (∀ i, i ≠ k → IsZero (Hred i (S9Top.R (K.filter fun s => s.card ≤ k + 1)))) ∧
    Nonempty (Hred k (S9Top.R (K.filter fun s => s.card ≤ k + 1)) ≃ₗ[ℤ] (Fin (K.filter fun s => s.card = k + 2).card → ℤ)) ∧
    (2 ≤ k → SimplyConnectedSpace (S9Top.R (K.filter fun s => s.card ≤ k + 1))) ∧
    (k ≤ 1 → Nonempty (S9Top.R (K.filter fun s => s.card ≤ k + 1) ≃ₕ P7C55S.SphereWedge (k : ℤ) (K.filter fun s => s.card = k + 2).card))

def UNIT_SKELETON : Prop := CITED_DJV21 → S91.CITED_SKELETON

open Classical in
/-- **Theorem 9.1 of the earlier paper on the shellability of reflection-fixed complexes**, from the published theorem only. -/
def UNIT_THM91_DJV : Prop :=
  CITED_DJV21 →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (Neg cs g).Nonempty → ∀ f0, IsFacetOf cs χ π f0 → ∀ [Fintype (Ig cs χ π g)],
      Nonempty (P7C55S.Realization (S9Top.chains (Ig cs χ π g)) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2)
        ((gammaC χ).filter fun f => (∀ b ∈ f, b ∈ Neg cs g) ∧ f.card = d ∧ Disjoint f f0 ∧ f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs).card)

open Classical in
/-- **Corollary 9.2 of the earlier paper on the shellability of reflection-fixed complexes**, from the published theorem only. -/
def UNIT_COR92_DJV : Prop :=
  CITED_DJV21 →
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (K : Set B), ∀ π ∈ PRINTBR.NC cs χ, ∀ (m : W) (d : ℕ), d = Module.finrank ℝ (PRINTBR.fixSp cs π) → 2 ≤ d →
      (∀ v, v ∈ PRINTBR.fixSp cs π ↔ ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0) →
      (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar cs π), cs.length m ≤ cs.length x) → m ≠ 1 → ∀ [Fintype (IP cs χ π (Inv cs m))],
        Nonempty (IP cs χ π (Inv cs m)) ∧
        ∃ N : ℕ, Nonempty (P7C55S.Realization (S9Top.chains (IP cs χ π (Inv cs m))) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2) N)

end SkelH

namespace SkelH

open Finset F1 Topology CategoryTheory CategoryTheory.Limits TauCeti
open Topology.RelCWComplex
open scoped ContinuousMap unitInterval

variable {V : Type} [DecidableEq V]

/-- The faces of dimension at most `k`. -/
def skel (K : Finset (Finset V)) (k : ℕ) : Finset (Finset V) := K.filter fun s => s.card ≤ k + 1

omit [DecidableEq V] in
theorem skel_cx {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) : IsComplex (skel K k) :=
  ⟨Finset.mem_filter.2 ⟨hK.1, by simp⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t ht,
      (Finset.card_le_card ht).trans (Finset.mem_filter.1 hs).2⟩⟩

section CW

/-- The support of a point, as a face of `K`. -/
theorem supp_face {K : Finset (Finset V)} (hK : IsComplex K) (x : P7C55S.Realization K) :
    x.val.support.map (Function.Embedding.subtype _) ∈ K := by
  obtain ⟨-, u, hu, h⟩ := AbstractSimplicialComplex.support_mem _ x
  refine hK.2 u hu _ fun a ha => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
  exact h w hw

theorem mem_sub_iff {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) (x : P7C55S.Realization K) :
    S9Top.crd K x ∈ P5C511S.Realization L ↔ x.val.support.map (Function.Embedding.subtype _) ∈ L := by
  have hx := (S9Top.mem_R_iff hK _).1 (S9Top.realHomeo hK x).2
  rw [S9Top.realHomeo_val] at hx
  obtain ⟨h0, s, hs, hz, h1⟩ := hx
  have hsupp : x.val.support.map (Function.Embedding.subtype _) = s := by
    ext a
    rw [← hz, S9Top.crd_supp, Finset.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨h2, h3⟩
      exact ⟨_, h3, rfl⟩
  rw [S9Top.mem_R_iff hL, hsupp]
  constructor
  · rintro ⟨-, s', hs', hz', -⟩
    have : s' = s := by ext a; rw [← hz, ← hz']
    rwa [← this]
  · exact fun h2 => ⟨h0, s, h2, hz, h1⟩

noncomputable def skelHomeo {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) :
    ({x : P7C55S.Realization K | x.val.support.card ≤ k + 1} : Set _) ≃ₜ S9Top.R (skel K k) :=
  ((S9Top.realHomeo hK).subtype (q := fun y : S9Top.R K => y.1 ∈ P5C511S.Realization (skel K k)) fun x => by
    change _ ↔ S9Top.crd K x ∈ _
    rw [mem_sub_iff hK (skel_cx hK k), skel, Finset.mem_filter, Finset.card_map]
    exact ⟨fun h => ⟨supp_face hK x, h⟩, fun h => h.2⟩).trans
  (S9Top.subHomeo (Finset.filter_subset _ _))

end CW

section Hom

open AbstractSimplicialComplex

theorem hom_lib {ι : Type} [LinearOrder ι] (A : AbstractSimplicialComplex ι) (k : ℕ) (hA : ∀ s ∈ A, s.card ≤ k + 2)
    [ContractibleSpace A.Realization] :
    (∀ i, i ≠ k → IsZero (Hred i ({x : A.Realization | x.val.support.card ≤ k + 1} : Set _))) ∧
    Nonempty ((Hred k ({x : A.Realization | x.val.support.card ≤ k + 1} : Set _)) ≃ₗ[ℤ] (RealizationCell A (k + 1) →₀ ℤ)) := by
  classical
  let _ : CWComplex (Set.univ : Set A.Realization) := realizationCWComplex A
  let P := skeletonPair (Set.univ : Set A.Realization) (k + 1)
  have e1 : (skeletonLT (Set.univ : Set A.Realization) ((k + 1 + 1 : ℕ) : ℕ∞) : Set A.Realization) = Set.univ := by
    rw [skeletonLT_realizationCWComplex]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact_mod_cast hA _ (support_mem A x)
  have e2 : (skeletonLT (Set.univ : Set A.Realization) ((k + 1 : ℕ) : ℕ∞) : Set A.Realization) =
      {x : A.Realization | x.val.support.card ≤ k + 1} := by
    rw [skeletonLT_realizationCWComplex]
    ext x
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  have hc : ContractibleSpace P.fst :=
    ((Homeomorph.setCongr e1).trans (Homeomorph.Set.univ _)).contractibleSpace
  let f (i : ℕ) : P.singularHomology (ModuleCat.of ℤ ℤ) (i + 1) ≅
      Hred i ({x : A.Realization | x.val.support.card ≤ k + 1} : Set _) :=
    asIso (P.reducedSingularHomologyδ (ModuleCat.of ℤ ℤ) i) ≪≫
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).mapIso (TopCat.isoOfHomeo (Homeomorph.setCongr e2))
  refine ⟨fun i hi => ?_, ⟨?_⟩⟩
  · exact (isZero_singularHomology_skeletonPair_of_ne (C := (Set.univ : Set A.Realization)) (n := k + 1) (k := i + 1)
      (ModuleCat.of ℤ ℤ) (by omega)).of_iso (f i).symm
  · exact (f k).symm.toLinearEquiv ≪≫ₗ
      (cellularChainGroupIso (Set.univ : Set A.Realization) (ModuleCat.of ℤ ℤ) (k + 1) ≪≫ ModuleCat.coprodIsoDirectSum _).toLinearEquiv ≪≫ₗ
      (finsuppLEquivDirectSum ℤ ℤ _).symm

/-- The number of cells is the number of faces. -/
theorem card_cells {K : Finset (Finset V)} (hK : IsComplex K) (n : ℕ) :
    Nonempty (RealizationCell (P7C55S.complexOf K) n ≃ Fin (K.filter fun s => s.card = n + 1).card) := by
  let g : RealizationCell (P7C55S.complexOf K) n → {s // s ∈ K.filter fun s => s.card = n + 1} := fun c =>
    ⟨c.1.1.map (Function.Embedding.subtype _), Finset.mem_filter.2 ⟨by
      obtain ⟨-, u, hu, h⟩ := c.1.2
      refine hK.2 u hu _ fun a ha => ?_
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
      exact h w hw, by rw [Finset.card_map]; exact c.2⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro c d h
      exact RealizationCell.ext (Finset.map_injective _ (congrArg Subtype.val h))
    · rintro ⟨s, hs⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      have hm : (s.subtype (· ∈ K.biUnion id)).map (Function.Embedding.subtype _) = s := by
        rw [Finset.subtype_map, Finset.filter_eq_self]
        exact fun a ha => Finset.mem_biUnion.2 ⟨s, h1, ha⟩
      have hc : (s.subtype (· ∈ K.biUnion id)).card = n + 1 := by rw [← h2, ← Finset.card_map, hm]
      exact ⟨⟨⟨s.subtype (· ∈ K.biUnion id), Finset.card_pos.1 (by omega), s, h1, fun v hv => Finset.mem_subtype.1 hv⟩, hc⟩,
        Subtype.ext hm⟩
  exact ⟨(Equiv.ofBijective g hg).trans (Finset.equivFin _)⟩

/-- **The homology count**: `K` contractible of dimension at most `k + 1`. -/
theorem hom_skel {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) (hd : ∀ s ∈ K, s.card ≤ k + 2)
    (hc : ContractibleSpace (S9Top.R K)) :
    (∀ i, i ≠ k → IsZero (Hred i (S9Top.R (skel K k)))) ∧
    Nonempty (Hred k (S9Top.R (skel K k)) ≃ₗ[ℤ] (Fin (K.filter fun s => s.card = k + 2).card → ℤ)) := by
  classical
  let _ : LinearOrder {v // v ∈ K.biUnion id} := linearOrderOfSTO WellOrderingRel
  have hc' : ContractibleSpace (P7C55S.complexOf K).Realization := (S9Top.realHomeo hK).contractibleSpace
  obtain ⟨h1, ⟨h2⟩⟩ := hom_lib (P7C55S.complexOf K) k (by
    rintro s ⟨-, u, hu, h⟩
    refine le_trans ?_ (hd u hu)
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
    exact h w hw)
  let e (i : ℕ) := (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).mapIso (TopCat.isoOfHomeo (X := TopCat.of ({x : P7C55S.Realization K | x.val.support.card ≤ k + 1} : Set _))
    (Y := TopCat.of (S9Top.R (skel K k))) (skelHomeo hK k))
  obtain ⟨c⟩ := card_cells hK (k + 1)
  exact ⟨fun i hi => (h1 i hi).of_iso (e i).symm,
    ⟨(e k).symm.toLinearEquiv ≪≫ₗ h2 ≪≫ₗ Finsupp.domLCongr c ≪≫ₗ Finsupp.linearEquivFunOnFinite ℤ ℤ _⟩⟩

end Hom

section Pi1

open AbstractSimplicialComplex

theorem loop_lib {ι : Type} [LinearOrder ι] (A : AbstractSimplicialComplex ι) (k : ℕ) (hk : 2 ≤ k)
    [ContractibleSpace A.Realization] (x : A.Realization) (p : Path x x) (hp : ∀ t, (p t).val.support.card ≤ k + 1) :
    ∃ F : p.Homotopy (.refl x), ∀ t, (F t).val.support.card ≤ k + 1 := by
  let _ : CWComplex (Set.univ : Set A.Realization) := realizationCWComplex A
  have e2 (y : A.Realization) : y ∈ (skeletonLT (Set.univ : Set A.Realization) ((k + 1 : ℕ) : ℕ∞) : Set A.Realization) ↔
      y.val.support.card ≤ k + 1 := by
    rw [skeletonLT_realizationCWComplex]
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  obtain ⟨F0⟩ : p.Homotopic (.refl x) := (simply_connected_iff_loops_nullhomotopic.1 inferInstance).2 x p
  let Q : Set (ℝ × ℝ) := I ×ˢ I
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  let f : C(Q, (Set.univ : Set A.Realization)) :=
    ⟨fun q => ⟨F0 (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩), trivial⟩, by fun_prop⟩
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopicRel_skeletonLT_finrank (C := (Set.univ : Set A.Realization)) hQ (n := k)
    (by rw [Module.finrank_prod]; simpa using hk) f
  let G : C(I × I, A.Realization) := ⟨fun q => (g ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩).1, by fun_prop⟩
  have hG (q : I × I) (hq : (F0 q).val.support.card ≤ k + 1) : G q = F0 q := by
    have := H.fst_eq_snd (x := ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩) ((e2 _).2 hq)
    exact (congrArg Subtype.val this).symm
  have hx : x.val.support.card ≤ k + 1 := by simpa using hp 0
  refine ⟨⟨⟨G, fun t => ?_, fun t => ?_⟩, fun t s hs => ?_⟩, fun q => (e2 _).1 (hg _)⟩
  · refine (hG (0, t) ?_).trans (F0.apply_zero t)
    rw [F0.apply_zero]; exact hp t
  · refine (hG (1, t) ?_).trans (F0.apply_one t)
    rw [F0.apply_one]; exact hx
  · have h1 : F0 (t, s) = p s := F0.eq_fst t hs
    refine (hG (t, s) ?_).trans h1
    rw [h1]; exact hp s

theorem pathConn_of_hom {X : Type} [TopologicalSpace X] [Nonempty X] (h : IsZero (Hred 0 X)) : PathConnectedSpace X :=
  pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (K := ℤ) (X := TopCat.of X) h

theorem simply_skel {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) (hk : 2 ≤ k) (hc : ContractibleSpace (S9Top.R K))
    (hpc : PathConnectedSpace (S9Top.R (skel K k))) : SimplyConnectedSpace (S9Top.R (skel K k)) := by
  classical
  let _ : LinearOrder {v // v ∈ K.biUnion id} := linearOrderOfSTO WellOrderingRel
  have hc' : ContractibleSpace (P7C55S.complexOf K).Realization := (S9Top.realHomeo hK).contractibleSpace
  have h1 : PathConnectedSpace ({x : P7C55S.Realization K | x.val.support.card ≤ k + 1} : Set _) :=
    (skelHomeo hK k).symm.surjective.pathConnectedSpace (skelHomeo hK k).symm.continuous
  have h : IsSimplyConnected ({x : P7C55S.Realization K | x.val.support.card ≤ k + 1} : Set _) :=
    isSimplyConnected_iff_exists_homotopy_refl_forall_mem.2 ⟨isPathConnected_iff_pathConnectedSpace.2 h1,
      fun x p hp => loop_lib (P7C55S.complexOf K) k hk x p hp⟩
  have := h.simplyConnectedSpace
  exact (skelHomeo hK k).symm.toHomotopyEquiv.simplyConnectedSpace

end Pi1

section Rank

theorem wedge_eq (k n : ℕ) : P7C55S.sphereWedgeTop (k : ℤ) n = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin n) => k) := by
  unfold P7C55S.sphereWedgeTop
  rw [ite_eq_right (by omega), Int.toNat_natCast]

/-- `H̃_k` of a wedge of `n` spheres of dimension `k` has rank `n`. -/
theorem wedge_rank (k n : ℕ) : Module.finrank ℤ (Hred k (P7C55S.SphereWedge (k : ℤ) n)) = n := by
  change Module.finrank ℤ ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) k).obj (P7C55S.sphereWedgeTop (k : ℤ) n)) = n
  rw [wedge_eq, TopCat.finrank_reducedSingularHomology_sphereWedge]
  simp

theorem wedge_zero (k : ℕ) : ContractibleSpace (P7C55S.SphereWedge (k : ℤ) 0) := by
  change ContractibleSpace (P7C55S.sphereWedgeTop (k : ℤ) 0)
  rw [wedge_eq]
  have : Subsingleton (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => k)) :=
    inferInstanceAs (Subsingleton (WedgeSum (fun _ : ULift.{0} (Fin 0) => TopCat.sphereBasepoint.{0} k)))
  have : Unique (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => k)) := ⟨⟨Classical.arbitrary _⟩, fun _ => Subsingleton.elim _ _⟩
  infer_instance

/-- The number of spheres is the rank of the homology. -/
theorem count_eq {X : Type} [TopologicalSpace X] {k n N : ℕ} (e : X ≃ₕ P7C55S.SphereWedge (k : ℤ) n)
    (h : Hred k X ≃ₗ[ℤ] (Fin N → ℤ)) : n = N := by
  have h1 := (e.reducedSingularHomologyIso (ModuleCat.of ℤ ℤ) k).toLinearEquiv.finrank_eq
  have h2 := h.finrank_eq
  rw [Module.finrank_fin_fun] at h2
  exact (wedge_rank k n).symm.trans (h1.symm.trans h2)

end Rank

section Order

/-- An order of a finite nonempty set in which each member after the first is adjacent to an earlier one. -/
theorem order {α : Type} [Inhabited α] [DecidableEq α] (F : Finset α) (hF : F.Nonempty) (adj : α → α → Prop)
    (hP : ∀ A ⊆ F, A.Nonempty → A ≠ F → ∃ e ∈ F, e ∉ A ∧ ∃ a ∈ A, adj a e) :
    ∃ C : ℕ → α, (∀ s, s ∈ F ↔ ∃ i < F.card, C i = s) ∧ (∀ i < F.card, ∀ j < F.card, C i = C j → i = j) ∧
      ∀ j < F.card, 0 < j → ∃ k < j, adj (C k) (C j) := by
  have key : ∀ m, 1 ≤ m → m ≤ F.card → ∃ C : ℕ → α, (∀ i < m, C i ∈ F) ∧ (∀ i < m, ∀ j < m, C i = C j → i = j) ∧
      ∀ j < m, 0 < j → ∃ k < j, adj (C k) (C j) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨a, ha⟩ := hF
      exact ⟨fun _ => a, fun _ _ => ha, fun i hi j hj _ => by omega, fun j hj h0 => by omega⟩
    | succ m hm ih =>
      intro hmc
      obtain ⟨C, h1, h2, h3⟩ := ih (by omega)
      have hcard : ((Finset.range m).image C).card = m := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        exact h2 i (by simpa using hi) j (by simpa using hj) h
      obtain ⟨e, he, heA, a, ha, hae⟩ := hP ((Finset.range m).image C)
        (by intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact h1 i (Finset.mem_range.1 hi))
        ⟨C 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm, rfl⟩⟩
        (by intro h; rw [h] at hcard; omega)
      obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_range] at hi0
      have hne : ∀ i < m, C i ≠ e := fun i hi h => heA (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, h⟩)
      have hold : ∀ i < m, Function.update C m e i = C i := fun i hi => Function.update_of_ne (by omega) _ _
      have hnew : Function.update C m e m = e := Function.update_self _ _ _
      refine ⟨Function.update C m e, fun i hi => ?_, fun i hi j hj h => ?_, fun j hj h0 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [hold i h]; exact h1 i h
        · rw [hnew]; exact he
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · rw [hold i hi', hold j hj'] at h; exact h2 i hi' j hj' h
        · rw [hold i hi', hnew] at h; exact absurd h (hne i hi')
        · rw [hold j hj', hnew] at h; exact absurd h.symm (hne j hj')
        · rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · obtain ⟨k, hk, h⟩ := h3 j hj' h0
          exact ⟨k, hk, by rw [hold k (by omega), hold j hj']; exact h⟩
        · exact ⟨i0, hi0, by rw [hold i0 hi0, hnew]; exact hae⟩
  obtain ⟨C, h1, h2, h3⟩ := key F.card (Finset.card_pos.2 hF) le_rfl
  refine ⟨C, fun s => ⟨fun hs => ?_, ?_⟩, h2, h3⟩
  · have him : (Finset.range F.card).image C = F := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact h1 i (Finset.mem_range.1 hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj h
        exact h2 i (by simpa using hi) j (by simpa using hj) h
    rw [← him] at hs
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 hs
    exact ⟨i, Finset.mem_range.1 hi, h⟩
  · rintro ⟨i, hi, rfl⟩; exact h1 i hi

end Order

section Shell

variable {V : Type} [LinearOrder V]

/-- A complex with a path-connected realization is not the union of two nonempty parts on disjoint vertex sets. -/
theorem no_sep {L : Finset (Finset V)} (hL : IsComplex L) (hpc : PathConnectedSpace (S9Top.R L)) (U : Finset V)
    (hU : ∀ s ∈ L, s ⊆ U ∨ Disjoint s U) (a b : V) (ha : {a} ∈ L) (haU : a ∈ U) (hb : {b} ∈ L) (hbU : b ∉ U) : False := by
  have c1 : IsComplex (L.filter (· ⊆ U)) := ⟨Finset.mem_filter.2 ⟨hL.1, Finset.empty_subset _⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hL.2 s (Finset.mem_filter.1 hs).1 t ht, ht.trans (Finset.mem_filter.1 hs).2⟩⟩
  have c2 : IsComplex (L.filter (Disjoint · U)) := ⟨Finset.mem_filter.2 ⟨hL.1, Finset.disjoint_empty_left _⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hL.2 s (Finset.mem_filter.1 hs).1 t ht, (Finset.mem_filter.1 hs).2.mono_left ht⟩⟩
  have z1 := S9Top.R_closed hL c1
  have z2 := S9Top.R_closed hL c2
  have hcompl : {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))}ᶜ =
      {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (Disjoint · U))} := by
    ext x
    obtain ⟨h0, s, hs, hz, h1⟩ := (S9Top.mem_R_iff hL _).1 x.2
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
    constructor
    · intro h
      refine (S9Top.mem_R_iff c2 _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, ?_⟩, hz, h1⟩
      refine (hU s hs).resolve_left fun h' => h ?_
      exact (S9Top.mem_R_iff c1 _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, h'⟩, hz, h1⟩
    · intro h h'
      obtain ⟨-, s1, hs1, hz1, -⟩ := (S9Top.mem_R_iff c1 _).1 h'
      obtain ⟨-, s2, hs2, hz2, -⟩ := (S9Top.mem_R_iff c2 _).1 h
      obtain ⟨v, hv⟩ := hne
      have v1 := (Finset.mem_filter.1 hs1).2 ((hz1 v).1 ((hz v).2 hv))
      exact Finset.disjoint_left.1 (Finset.mem_filter.1 hs2).2 ((hz2 v).1 ((hz v).2 hv)) v1
  have hclopen : IsClopen {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))} :=
    ⟨z1, by rw [← isClosed_compl_iff, hcompl]; exact z2⟩
  have pt (v : V) (M : Finset (Finset V)) (hv : {v} ∈ M) : (Pi.single v 1 : V → ℝ) ∈ P5C511S.Realization M := by
    refine ⟨fun a => ?_, {v}, hv, fun a ha => ?_, by simp⟩
    · by_cases h : a = v
      · subst h; simp
      · simp [h]
    · simp [Finset.notMem_singleton.1 ha]
  rcases isClopen_iff.1 hclopen with h | h
  · have : (⟨_, pt a L ha⟩ : S9Top.R L) ∈ {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))} :=
      pt a _ (Finset.mem_filter.2 ⟨ha, by simpa using haU⟩)
    rw [h] at this; exact this
  · have : (⟨_, pt b L hb⟩ : S9Top.R L) ∈ {x : S9Top.R L | x.1 ∈ P5C511S.Realization (L.filter (· ⊆ U))}ᶜ := by
      rw [hcompl]
      exact pt b _ (Finset.mem_filter.2 ⟨hb, by simpa using hbU⟩)
    rw [h] at this; exact this trivial

theorem erase_of_card {a e : Finset V} {k : ℕ} (ha : a.card = k + 1) (he : e.card = k + 1) (hne : a ≠ e)
    (h : k ≤ (a ∩ e).card) : ∃ x ∈ e, a ∩ e = e.erase x := by
  have h1 : a ∩ e ⊂ e := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_right, fun h' => hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_right.1 h') (by omega)).symm
  obtain ⟨x, hx, hxn⟩ := Finset.exists_of_ssubset h1
  refine ⟨x, hx, Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2 ⟨?_, h1.1 hy⟩) ?_⟩
  · rintro rfl; exact hxn hy
  · rw [Finset.card_erase_of_mem hx]; omega

/-- A complex of dimension `k ≤ 1` is shellable, if for `k = 1` it is path-connected. -/
theorem shell_low {L : Finset (Finset V)} (hL : IsComplex L) (k : ℕ) (hk : k ≤ 1) (hd : ∀ s ∈ L, s.card ≤ k + 1)
    (hex : ∃ s ∈ L, s.card = k + 1) (hpc : k = 1 → PathConnectedSpace (S9Top.R L)) :
    F1.dim L = k ∧ ∃ (t : ℕ) (C : ℕ → Finset V), SHL.IsShelling L t C := by
  have hdim : F1.dim L = k := by
    unfold F1.dim
    obtain ⟨s, hs, hc⟩ := hex
    have h1 := Finset.le_sup (f := Finset.card) hs
    have h2 : L.sup Finset.card ≤ k + 1 := Finset.sup_le hd
    omega
  refine ⟨hdim, ?_⟩
  let F := L.filter fun s => s.card = k + 1
  have hF : F.Nonempty := by obtain ⟨s, hs, hc⟩ := hex; exact ⟨s, Finset.mem_filter.2 ⟨hs, hc⟩⟩
  have small (s : Finset V) (hs : s ∈ L) (hn : s.card ≠ k + 1) (hne : s ≠ ∅) : k = 1 ∧ ∃ v, s = {v} := by
    have := hd s hs
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    exact ⟨by omega, Finset.card_eq_one.1 (by omega)⟩
  obtain ⟨C, h1, h2, h3⟩ := order F hF (fun a e => k ≤ (a ∩ e).card) (by
    intro A hA hAne hAF
    obtain ⟨e, he, heA⟩ : ∃ e ∈ F, e ∉ A := by
      by_contra h
      push Not at h
      exact hAF (Finset.Subset.antisymm hA h)
    by_contra hcon
    push Not at hcon
    have hk1 : k = 1 := by
      obtain ⟨a, ha⟩ := hAne
      have := hcon e he heA a ha
      omega
    subst hk1
    have hdis : ∀ e ∈ F, e ∉ A → Disjoint e (A.biUnion id) := by
      intro e he heA
      rw [Finset.disjoint_biUnion_right]
      intro a ha
      have := hcon e he heA a ha
      rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      exact Nat.lt_one_iff.1 this
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨haL, hac⟩ := Finset.mem_filter.1 (hA ha)
    obtain ⟨heL, hec⟩ := Finset.mem_filter.1 he
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < a.card by omega)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
    refine no_sep hL (hpc rfl) (A.biUnion id) (fun s hs => ?_) v w (hL.2 a haL _ (by simpa using hv))
      (Finset.mem_biUnion.2 ⟨a, ha, hv⟩) (hL.2 e heL _ (by simpa using hw)) (Finset.disjoint_left.1 (hdis e he heA) hw)
    by_cases hsc : s.card = 1 + 1
    · by_cases hsA : s ∈ A
      · exact Or.inl fun x hx => Finset.mem_biUnion.2 ⟨s, hsA, hx⟩
      · exact Or.inr (hdis s (Finset.mem_filter.2 ⟨hs, hsc⟩) hsA)
    · by_cases hs0 : s = ∅
      · subst hs0; exact Or.inl (Finset.empty_subset _)
      · obtain ⟨-, u, rfl⟩ := small s hs hsc hs0
        by_cases hu : u ∈ A.biUnion id
        · exact Or.inl (Finset.singleton_subset_iff.2 hu)
        · exact Or.inr (Finset.disjoint_singleton_left.2 hu))
  have hC (i : ℕ) (hi : i < F.card) : C i ∈ L ∧ (C i).card = k + 1 := Finset.mem_filter.1 ((h1 _).2 ⟨i, hi, rfl⟩)
  refine ⟨F.card, C, Finset.card_pos.2 hF, fun s => ⟨fun hs => ?_, ?_⟩, fun i hi => ?_, fun i j hij hj => ?_⟩
  · by_cases hsc : s.card = k + 1
    · obtain ⟨i, hi, h⟩ := (h1 s).1 (Finset.mem_filter.2 ⟨hs, hsc⟩)
      exact ⟨i, hi, h ▸ subset_rfl⟩
    · by_cases hs0 : s = ∅
      · exact ⟨0, Finset.card_pos.2 hF, hs0 ▸ Finset.empty_subset _⟩
      · obtain ⟨rfl, v, rfl⟩ := small s hs hsc hs0
        by_contra hcon
        push Not at hcon
        obtain ⟨a, ha⟩ := hF
        obtain ⟨haL, hac⟩ := Finset.mem_filter.1 ha
        obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < a.card by omega)
        have hno : ∀ s ∈ L, s.card = 1 + 1 → v ∉ s := by
          intro s hs hc hv
          obtain ⟨i, hi, h⟩ := (h1 s).1 (Finset.mem_filter.2 ⟨hs, hc⟩)
          exact hcon i hi (Finset.singleton_subset_iff.2 (h ▸ hv))
        refine no_sep hL (hpc rfl) {v} (fun s hs' => ?_) v w hs (Finset.mem_singleton_self v)
          (hL.2 a haL _ (Finset.singleton_subset_iff.2 hw)) (fun h => hno a haL hac (Finset.mem_singleton.1 h ▸ hw))
        by_cases hsc' : s.card = 1 + 1
        · exact Or.inr (Finset.disjoint_singleton_right.2 (hno s hs' hsc'))
        · by_cases hs0' : s = ∅
          · subst hs0'; exact Or.inl (Finset.empty_subset _)
          · obtain ⟨-, u, rfl⟩ := small s hs' hsc' hs0'
            by_cases huv : u = v
            · exact Or.inl (by rw [huv])
            · exact Or.inr (by simpa using huv)
  · rintro ⟨i, hi, h⟩; exact hL.2 _ (hC i hi).1 _ h
  · rw [hdim, (hC i hi).2]; push_cast; rfl
  · have hne : C i ≠ C j := fun h => by have := h2 i (by omega) j hj h; omega
    refine ⟨hne, ?_⟩
    by_cases hcard : k ≤ (C i ∩ C j).card
    · exact ⟨i, hij, Finset.inter_subset_left, erase_of_card (hC i (by omega)).2 (hC j hj).2 hne hcard⟩
    · obtain ⟨l, hl, hadj⟩ := h3 j hj (by omega)
      have h0 : C i ∩ C j = ∅ := Finset.card_eq_zero.1 (by omega)
      refine ⟨l, hl, h0 ▸ Finset.empty_subset _, erase_of_card (hC l (by omega)).2 (hC j hj).2 (fun h => ?_) hadj⟩
      have := h2 l (by omega) j hj h; omega

/-- A complex of dimension `k ≤ 1`, path-connected if `k = 1`, is a wedge of spheres of dimension `k`. -/
theorem wedge_low {L : Finset (Finset V)} (hL : IsComplex L) (k : ℕ) (hk : k ≤ 1) (hd : ∀ s ∈ L, s.card ≤ k + 1)
    (hex : ∃ s ∈ L, s.card = k + 1) (hpc : k = 1 → PathConnectedSpace (S9Top.R L)) :
    ∃ n : ℕ, Nonempty (S9Top.R L ≃ₕ P7C55S.SphereWedge (k : ℤ) n) := by
  obtain ⟨hdim, t, C, hS⟩ := shell_low hL k hk hd hex hpc
  obtain ⟨e⟩ := HXP7C55SAux.wedge_from_shelling L t C hS (by omega)
  rw [hdim] at e
  exact ⟨_, ⟨(S9Top.realHomeo hL).symm.toHomotopyEquiv.trans e⟩⟩

end Shell

section Final

theorem R_nonempty {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) (h : Nonempty (S9Top.R K)) : Nonempty (S9Top.R (skel K k)) := by
  obtain ⟨x⟩ := h
  obtain ⟨-, s, hs, -, h1⟩ := (S9Top.mem_R_iff hK _).1 x.2
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
  obtain ⟨v, hv⟩ := hne
  refine ⟨⟨Pi.single v 1, fun a => ?_, {v}, Finset.mem_filter.2 ⟨hK.2 s hs _ (Finset.singleton_subset_iff.2 hv), by simp⟩, fun a ha => ?_, by simp⟩⟩
  · by_cases h : a = v
    · subst h; simp
    · simp [h]
  · simp [Finset.notMem_singleton.1 ha]

omit [DecidableEq V] in

theorem no_top {K : Finset (Finset V)} (k : ℕ) (hd : ∀ s ∈ K, s.card ≤ k + 2) (hc : ContractibleSpace (S9Top.R K))
    (h : ¬∃ s ∈ K, s.card = k + 2) :
    Nonempty (S9Top.R (skel K k) ≃ₕ P7C55S.SphereWedge (k : ℤ) (K.filter fun s => s.card = k + 2).card) := by
  have h1 : skel K k = K := Finset.filter_eq_self.2 fun s hs => by
    have := hd s hs
    have : s.card ≠ k + 2 := fun h' => h ⟨s, hs, h'⟩
    omega
  have h2 : (K.filter fun s => s.card = k + 2).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs h' => h ⟨s, hs, h'⟩)
  rw [h1, h2]
  have := wedge_zero k
  exact ContractibleSpace.hequiv _ _

omit [DecidableEq V] in
theorem top_face {K : Finset (Finset V)} (hK : IsComplex K) (k : ℕ) (h : ∃ s ∈ K, s.card = k + 2) : ∃ s ∈ skel K k, s.card = k + 1 := by
  obtain ⟨s, hs, hc⟩ := h
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by omega)
  exact ⟨t, Finset.mem_filter.2 ⟨hK.2 s hs t ht, htc.le⟩, htc⟩

end Final

theorem unitProof_COUNT : UNIT_COUNT := by
  classical
  intro V K k hK hd hc
  obtain ⟨h1, h2⟩ := hom_skel hK k hd hc
  have hne : Nonempty (S9Top.R (skel K k)) := R_nonempty hK k inferInstance
  refine ⟨h1, h2, fun hk => simply_skel hK k hk hc (pathConn_of_hom (h1 0 (by omega))), fun hk => ?_⟩
  by_cases h : ∃ s ∈ K, s.card = k + 2
  · let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
    obtain ⟨n, ⟨e⟩⟩ := wedge_low (skel_cx hK k) k hk (fun s hs => (Finset.mem_filter.1 hs).2) (top_face hK k h)
      (fun hk1 => pathConn_of_hom (h1 0 (by omega)))
    obtain ⟨e2⟩ := h2
    obtain rfl := count_eq e e2
    exact ⟨e⟩
  · exact no_top k hd hc h

theorem unitProof_SKELETON : UNIT_SKELETON := by
  classical
  intro hC V _ K k hK hd hc
  obtain ⟨h1, h2, h3, h4⟩ := unitProof_COUNT V K k hK hd hc
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact h4 (by omega)
  · by_cases h : ∃ s ∈ K, s.card = k + 2
    · exact hC V _ k _ hk (skel_cx hK k) (fun s hs => (Finset.mem_filter.1 hs).2) (top_face hK k h) (h3 hk) h2 h1
    · exact no_top k hd hc h

theorem unitProof_THM91_DJV : UNIT_THM91_DJV := fun h => S9NC.unitProof_THM91 (unitProof_SKELETON h)

theorem unitProof_COR92_DJV : UNIT_COR92_DJV := fun h => S9NC.unitProof_COR92 (unitProof_SKELETON h)

end SkelH
