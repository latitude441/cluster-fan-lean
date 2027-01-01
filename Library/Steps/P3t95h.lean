/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The construction `cwSub` and the theorem `hep_lib` are adapted from the PaperLib library:
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The PaperLib contributors.
Source: github.com/google-deepmind/formal-papers, file PaperLib/AlgebraicTopology/SimplicialComplex/ShellableHomotopy.lean, commit 91adefe6461210c45db016e24d90cbff62062886.
Changed: a general subcomplex takes the place of the complex of the faces that are not spanning.
-/
module

import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
import all Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Mathlib
public import Library.Steps.Sphk
public import Library.Steps.P3flat
public import Library.Steps.P3ht
public import Library.Base006.RelChain
public import Library.Base031.CplxGlue
public import Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.Collapse
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.CWComplex
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3T95H

open F1 F16 F18
open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The abstract simplicial complex of the family `K`, on the vertices that occur in `K`: a nonempty finite set of
vertices is a face when it lies in a member of `K`. (For a complex `K` these are the nonempty members of `K`.) -/
def complexOf {V : Type} [DecidableEq V] (K : Finset (Finset V)) :
    AbstractSimplicialComplex {v // v ∈ K.biUnion id} :=
  ⟨{ faces := {s | s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, v.1 ∈ σ}
     isRelLowerSet_faces := fun _ ⟨hs, σ, hσ, h⟩ =>
       ⟨hs, fun _ hts ht => ⟨ht, σ, hσ, fun v hv => h v (hts hv)⟩⟩ },
   fun v => by
     obtain ⟨σ, hσ, hv⟩ := Finset.mem_biUnion.mp v.2
     exact ⟨Finset.singleton_nonempty v, σ, hσ, fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hv⟩⟩

/-- The geometric realization of `K` (the empty space when `K` has no vertex). -/
abbrev Realization {V : Type} [DecidableEq V] (K : Finset (Finset V)) : Type :=
  (complexOf K).Realization

/-- The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space
(the sphere of dimension `-1`). -/
noncomputable def sphereWedgeTop (d : ℤ) (k : ℕ) : TopCat.{0} :=
  if d < 0 then TopCat.of Empty else TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin k) => d.toNat)

/-- The wedge of `k` spheres of dimension `d` as a space. -/
abbrev SphereWedge (d : ℤ) (k : ℕ) : Type := ↥(sphereWedgeTop d k)

open Classical in
/-- The order complex of the open interval `(x, y)` of the poset `P` with a new least element and a new greatest element added:
the finite sets of elements strictly between `x` and `y` that are chains (the empty chain included). -/
noncomputable def ordInt (P : Type) [PartialOrder P] [Fintype P] (x y : WithBot (WithTop P)) :
    Finset (Finset (WithBot (WithTop P))) :=
  Finset.univ.filter fun s => IsChain (· ≤ ·) (s : Set (WithBot (WithTop P))) ∧ ∀ z ∈ s, x < z ∧ z < y

/-- An element of `P` in the enlarged poset. -/
def inner {P : Type} (s : P) : WithBot (WithTop P) := ((s : WithTop P) : WithBot (WithTop P))

/-- The new greatest element. -/
def newTop (P : Type) : WithBot (WithTop P) := ((⊤ : WithTop P) : WithBot (WithTop P))

open Classical in
/-- The order complex of the open interval `(x, y)` is homotopy equivalent to a wedge of spheres of its own dimension. (No sphere is
allowed: a wedge of no sphere of dimension at least 0 is a point. An empty interval has the dimension -1 and the empty space.) -/
def Spherical (P : Type) [PartialOrder P] [Fintype P] (x y : WithBot (WithTop P)) : Prop :=
  ∃ N : ℕ, Nonempty (Realization (ordInt P x y) ≃ₕ SphereWedge (dim (ordInt P x y)) N)

/-- with a least element and a greatest element added, the order complex of each open
interval is homotopy equivalent to a wedge of spheres of the dimension of this order complex. -/
def HCM (P : Type) [PartialOrder P] [Fintype P] : Prop :=
  ∀ x y : WithBot (WithTop P), x < y → Spherical P x y

/-- The face poset of a complex: its faces, the empty face included, ordered by inclusion. -/
abbrev Faces {V : Type} (K : Finset (Finset V)) : Type := {s : Finset V // s ∈ K}

/-- The chain space `C~_n(Δ; K)`: coefficients in the field `K` on the `n`-faces. -/
abbrev ChainsK (K : Type*) [Field K] {V : Type*} (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  (faces Δ n) → K

/-- The boundary map `C~_m(Δ; K) → C~_n(Δ; K)` (used with `m = n + 1`): -/
def bdK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (m n : ℤ) :
    ChainsK K Δ m →ₗ[K] ChainsK K Δ n :=
  ((bdMatrix Δ m n).map (Int.cast : ℤ → K)).mulVecLin

/-- Reduced simplicial homology `H~_n(Δ; K)`: -/
abbrev homologyK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (bdK K Δ n (n - 1)) ⧸
    (LinearMap.range (bdK K Δ (n + 1) n)).comap (LinearMap.ker (bdK K Δ n (n - 1))).subtype

/-- Cohen--Macaulay over `K` (Reisner's condition with coefficients in `K`). -/
def IsCMK (K : Type*) [Field K] {V : Type*} [LinearOrder V] (Δ : Finset (Finset V)) : Prop :=
  IsComplex Δ ∧ ∀ s ∈ Δ, ∀ i : ℤ, i < dim (link Δ s) → Subsingleton (homologyK K (link Δ s) i)

/-- **Theorem 9.5 of the earlier paper on the shellability of reflection-fixed complexes** (the complexes of the flats), whole. -/
def UNIT_P3T95H : Prop :=
  ∀ (Q : CoxFactor),
    -- (1) for every flat X, with Δ_X = CPF(W)_X
    (∀ X : Submodule ℝ (Q.B →₀ ℝ), CXA96.IsFlat Q.cs X →
      -- the face poset of Δ_X is homotopy Cohen-Macaulay
      HCM (Faces (P3FLAT.CPFX Q.cs Q.chi X)) ∧
      -- Δ_X is pure of dimension dim X - 1
      IsPure (P3FLAT.CPFX Q.cs Q.chi X) ∧ dim (P3FLAT.CPFX Q.cs Q.chi X) = (Module.finrank ℝ X : ℤ) - 1 ∧
      -- Δ_X is Cohen-Macaulay over the integers and over every field
      IsCM (P3FLAT.CPFX Q.cs Q.chi X) ∧ (∀ (K : Type) [Field K], IsCMK K (P3FLAT.CPFX Q.cs Q.chi X)) ∧
      -- the dimensions of the intervals: between two faces, and above a face
      (∀ s t : Faces (P3FLAT.CPFX Q.cs Q.chi X), s < t →
        dim (ordInt (Faces (P3FLAT.CPFX Q.cs Q.chi X)) (inner s) (inner t)) = (t.1.card : ℤ) - s.1.card - 2) ∧
      (∀ s : Faces (P3FLAT.CPFX Q.cs Q.chi X),
        dim (ordInt (Faces (P3FLAT.CPFX Q.cs Q.chi X)) (inner s) (newTop _)) = (Module.finrank ℝ X : ℤ) - 1 - s.1.card) ∧
      -- Δ_X and the link of each face are wedges of spheres of their dimensions
      ∀ s ∈ P3FLAT.CPFX Q.cs Q.chi X, ∃ N : ℕ, Nonempty (Realization (link (P3FLAT.CPFX Q.cs Q.chi X) s) ≃ₕ
        SphereWedge ((Module.finrank ℝ X : ℤ) - 1 - s.card) N)) ∧
    -- (2) the orbit complex of every u in W
    (∀ u : Q.G, IsCM (orbitC (cpf Q.cs Q.chi) (act Q.cs u)) ∧
      ∀ (K : Type) [Field K], IsCMK K (orbitC (cpf Q.cs Q.chi) (act Q.cs u))) ∧
    -- (3) for w_0 = -1, the orbit complex of the half-turn composed with w
    ∀ F : Refl, P3HT.NegOne Q → ∀ w : Q.G,
      IsCM (orbitC (cpf Q.cs Q.chi) (fun v => (P3HT.R0 Q F)^[(Q.chi.order + 2) / 2] (act Q.cs w v)))

end P3T95H

namespace HXP3T95HW

open Finset F1 F16 F18 P3T95H

attribute [local instance high] Finset.decidableDforallFinset

theorem empty_homotopyEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] [IsEmpty Y] : Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  let f : C(X, Y) := ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.mpr fun x => isEmptyElim x⟩
  let g : C(Y, X) := ⟨fun y => isEmptyElim y, continuous_iff_continuousAt.mpr fun y => isEmptyElim y⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · rw [show g.comp f = ContinuousMap.id X from DFunLike.ext _ _ fun x => isEmptyElim x]
  · rw [show f.comp g = ContinuousMap.id Y from DFunLike.ext _ _ fun y => isEmptyElim y]

/-- The realization of the complex with the empty face only is empty. -/
theorem realization_empty {V : Type} [DecidableEq V] : IsEmpty (Realization ({∅} : Finset (Finset V))) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨v, hv⟩, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
  rw [Finset.mem_singleton] at hσ
  subst hσ
  exact absurd (h v hv) (Finset.notMem_empty _)

theorem spanning_count {V : Type} [DecidableEq V] {t : ℕ} {C : Fin t → Finset V}
    (hsh : LCTRE.IsShelling C) :
    PaperLib.PreAbstractSimplicialComplex.spanningFacetCount C = LCTRE.Nsph C := by
  rw [PaperLib.PreAbstractSimplicialComplex.spanningFacetCount_def, LCTRE.Nsph]
  apply congrArg Finset.card
  ext i
  rw [PaperLib.PreAbstractSimplicialComplex.mem_spanningFacets_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrest : PreAbstractSimplicialComplex.restrictionSet C i = HXTREAux.restriction C i := by
    ext x
    simp only [PreAbstractSimplicialComplex.restrictionSet, HXTREAux.restriction, Finset.mem_filter,
      ← Finset.coe_erase, Finset.coe_subset]
  rw [PaperLib.PreAbstractSimplicialComplex.IsSpanningFacet, hrest]
  have hleast := HXTREAux.restriction_isLeast hsh i
  constructor
  · rintro h
    rwa [h] at hleast
  · exact fun h => hleast.unique h

/-- A shellable complex of dimension at least zero, through the library theorem
`AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereWedge`. -/
theorem wedge_from_shelling {V : Type} [LinearOrder V] (K : Finset (Finset V))
    (t : ℕ) (C : ℕ → Finset V) (hS : SHL.IsShelling K t C) (hd : 0 ≤ F1.dim K) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization K)
      (SphereWedge (F1.dim K) (LCTRE.Nsph (fun i : Fin t => C i)))) := by
  let _ : DecidableEq ↥(K.biUnion id) := fun a b => LinearOrder.toDecidableEq a b
  let D : Fin t → Finset {v // v ∈ K.biUnion id} := fun i => (C i).subtype (· ∈ K.biUnion id)
  obtain ⟨hSR, hCount⟩ := HXSPHKAux.restr_shelling K t C hS
  have hdim : F1.dim (HXSPHKAux.vrestr K) = F1.dim K := by
    rw [← HXSPHKAux.dim_map (HXSPHKAux.vemb K) (HXSPHKAux.vrestr K), HXSPHKAux.restr_image]
  obtain ⟨_, hcard, _, hsh⟩ := HXLTJAux.tre_hyps (HXSPHKAux.vrestr K) t _ hSR
  have horder : PreAbstractSimplicialComplex.IsShellingOrder (F1.dim K).toNat D := by
    apply PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
    constructor
    · intro i
      have hi := hcard i
      change ((D i).card : ℤ) = F1.dim (HXSPHKAux.vrestr K) + 1 at hi
      rw [hdim] at hi
      omega
    · intro i j hij
      obtain ⟨_, k, hk, hsub, x, hx, he⟩ := hSR.2.2.2 i j (Fin.lt_def.mp hij) j.isLt
      refine ⟨⟨k, hk.trans j.isLt⟩, x, hk, hx, ?_, he⟩
      exact fun v hv => Finset.mem_inter.mpr ⟨hsub hv, (Finset.mem_inter.mp hv).2⟩
  have hfaces : (complexOf K).toPreAbstractSimplicialComplex = PreAbstractSimplicialComplex.ofFacets D := by
    apply PreAbstractSimplicialComplex.ext
    ext s
    change (s.Nonempty ∧ ∃ σ ∈ K, ∀ v ∈ s, v.1 ∈ σ) ↔ s.Nonempty ∧ ∃ i, s ⊆ D i
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨σ, hσ, hs⟩
      obtain ⟨i, hi, hsub⟩ := (hS.2.1 σ).mp hσ
      exact ⟨⟨i, hi⟩, fun v hv => Finset.mem_subtype.mpr (hsub (hs v hv))⟩
    · rintro ⟨i, hi⟩
      exact ⟨C i, (hS.2.1 _).mpr ⟨i, i.isLt, subset_rfl⟩, fun v hv => Finset.mem_subtype.mp (hi hv)⟩
  have hvertices : Nonempty {v // v ∈ K.biUnion id} := by
    have hcard₀ := hS.2.2.1 0 hS.1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (C 0).card by omega)
    exact ⟨⟨v, Finset.mem_biUnion.mpr ⟨C 0, (hS.2.1 _).mpr ⟨0, hS.1, subset_rfl⟩, hv⟩⟩⟩
  have hcount : PaperLib.PreAbstractSimplicialComplex.spanningFacetCount D =
      LCTRE.Nsph (fun i : Fin t => C i) := (spanning_count (C := D) hsh).trans hCount
  have hshell : (complexOf K).IsShellable (F1.dim K).toNat :=
    AbstractSimplicialComplex.isShellable_iff.mpr ⟨t, D, horder, hfaces⟩
  obtain ⟨β, hβ, hwedge⟩ :=
    PaperLib.AbstractSimplicialComplex.IsShellable.exists_realizationHomotopyEquivSphereWedge hshell
  have hβN : β = LCTRE.Nsph (fun i : Fin t => C i) := by
    rw [hfaces, PaperLib.PreAbstractSimplicialComplex.IsShellingOrder.hNumber_top_eq_spanningFacetCount hS.1 horder,
      hcount] at hβ
    exact_mod_cast hβ.symm
  subst hβN
  unfold SphereWedge sphereWedgeTop
  rw [ite_eq_right (not_lt.mpr hd)]
  exact hwedge

/-- The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1. -/
def Coord {A : Type} (Δ : Finset (Finset A)) : Set (A → ℝ) :=
  {t | (∀ a, 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a, a ∉ s → t a = 0) ∧ ∑ a ∈ s, t a = 1}

end HXP3T95HW

/-! Homotopy tools for finite complexes, part A: the coordinate model of the realization, and the removal of a vertex with
contractible link. -/

namespace HXP3T95HT

open Finset F1 Topology
open scoped ContinuousMap

variable {V : Type} [DecidableEq V]

/-- The realization in coordinates. -/
abbrev R {V : Type} (K : Finset (Finset V)) : Type := ↥(HXP3T95HW.Coord K)

theorem mem_R_iff {K : Finset (Finset V)} (hK : IsComplex K) (t : V → ℝ) :
    t ∈ HXP3T95HW.Coord K ↔ (∀ a, 0 ≤ t a) ∧ ∃ s ∈ K, (∀ a, t a ≠ 0 ↔ a ∈ s) ∧ ∑ a ∈ s, t a = 1 := by
  constructor
  · rintro ⟨h0, s, hs, hz, h1⟩
    refine ⟨h0, s.filter (fun a => t a ≠ 0), hK.2 s hs _ (Finset.filter_subset _ _), fun a => ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨fun h => ⟨by by_contra h'; exact h (hz a h'), h⟩, fun h => h.2⟩
    · rw [Finset.sum_filter_ne_zero, h1]
  · rintro ⟨h0, s, hs, hz, h1⟩
    exact ⟨h0, s, hs, fun a ha => by by_contra h; exact ha ((hz a).1 h), h1⟩

/-- The coordinates of a point of the library realization, extended by zero. -/
noncomputable def crd (K : Finset (Finset V)) (x : P3T95H.Realization K) : V → ℝ :=
  fun v => if h : v ∈ K.biUnion id then x.val ⟨v, h⟩ else 0

theorem crd_cont (K : Finset (Finset V)) : Continuous (crd K) := by
  refine continuous_pi fun v => ?_
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp only [h, dite_true]
    exact (continuous_apply (⟨v, h⟩ : {v // v ∈ K.biUnion id})).comp
      (AbstractSimplicialComplex.continuous_realization_coe (P3T95H.complexOf K))
  · simp only [h, dite_false]
    exact continuous_const

theorem crd_inj (K : Finset (Finset V)) : Function.Injective (crd K) := by
  intro x y h
  refine Subtype.ext (Finsupp.ext fun v => ?_)
  have := congrFun h v.1
  simpa [crd, v.2] using this

theorem crd_supp (K : Finset (Finset V)) (x : P3T95H.Realization K) (v : V) :
    crd K x v ≠ 0 ↔ ∃ h : v ∈ K.biUnion id, (⟨v, h⟩ : {v // v ∈ K.biUnion id}) ∈ x.val.support := by
  unfold crd
  by_cases h : v ∈ K.biUnion id
  · simp [h]
  · simp [h]

theorem crd_range {K : Finset (Finset V)} (hK : IsComplex K) : Set.range (crd K) = HXP3T95HW.Coord K := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨-, σ, hσ, h⟩ := AbstractSimplicialComplex.support_mem _ x
    refine ⟨fun a => ?_, σ, hσ, fun a ha => ?_, ?_⟩
    · unfold crd
      split_ifs with ha
      · exact AbstractSimplicialComplex.Realization.nonneg _ x _
      · exact le_rfl
    · by_contra hne
      obtain ⟨h1, h2⟩ := (crd_supp K x a).1 hne
      exact ha (h _ h2)
    · have e1 : ∑ v ∈ σ.subtype (· ∈ K.biUnion id), x.val v = 1 := by
        rw [← AbstractSimplicialComplex.Realization.sum_eq_one _ x]
        exact (Finsupp.sum_of_support_subset x.val (s := σ.subtype (· ∈ K.biUnion id))
          (fun v hv => Finset.mem_subtype.2 (h v hv)) (fun _ r => r) (fun _ _ => rfl)).symm
      have e2 := Finset.sum_subtype_of_mem (s := σ) (p := (· ∈ K.biUnion id)) (crd K x)
        (fun a ha => Finset.mem_biUnion.2 ⟨σ, hσ, ha⟩)
      rw [← e2, ← e1]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [crd, v.2, dite_true]
  · intro ht
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK t).1 ht
    let f : {v // v ∈ K.biUnion id} →₀ ℝ := Finsupp.equivFunOnFinite.symm fun w => t w.1
    have hfs : f.support = s.subtype (· ∈ K.biUnion id) := by
      ext w
      simp [f, hz]
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at h1
    have hface : s.subtype (· ∈ K.biUnion id) ∈ P3T95H.complexOf K := by
      refine ⟨?_, s, hs, fun v hv => Finset.mem_subtype.1 hv⟩
      obtain ⟨a, ha⟩ := hne
      exact ⟨⟨a, Finset.mem_biUnion.2 ⟨s, hs, ha⟩⟩, Finset.mem_subtype.2 ha⟩
    have hf : f ∈ (AbstractSimplicialComplex.standardGeometricComplex (P3T95H.complexOf K)).space := by
      refine AbstractSimplicialComplex.mem_realization_iff.2 ⟨_, hface, ?_⟩
      have e2 := Finset.sum_subtype_of_mem (s := s) (p := (· ∈ K.biUnion id)) t
        (fun a ha => Finset.mem_biUnion.2 ⟨s, hs, ha⟩)
      have e3 : f.sum (fun _ r => r) = 1 := by
        rw [Finsupp.sum, hfs, ← h1, ← e2]
        rfl
      have := (AbstractSimplicialComplex.mem_standardSimplex_iff (σ := s.subtype (· ∈ K.biUnion id)) (x := f)).2
        ⟨fun w => h0 w.1, e3, hfs.le⟩
      convert this using 2
      ext w
      simp
    refine ⟨⟨f, hf⟩, funext fun v => ?_⟩
    unfold crd
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_biUnion.2 ⟨s, hs, (hz v).1 (Ne.symm hne)⟩)

/-- The library realization of a finite complex is the coordinate model. -/
noncomputable def realHomeo {K : Finset (Finset V)} (hK : IsComplex K) : P3T95H.Realization K ≃ₜ R K :=
  ((crd_cont K).isClosedEmbedding (crd_inj K)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (crd_range hK))

theorem realHomeo_val {K : Finset (Finset V)} (hK : IsComplex K) (x : P3T95H.Realization K) :
    (realHomeo hK x : V → ℝ) = crd K x := rfl

theorem R_compact {K : Finset (Finset V)} (hK : IsComplex K) : CompactSpace (R K) :=
  (realHomeo hK).compactSpace

section HEP

open TauCeti AbstractSimplicialComplex Topology

/-- The subcomplex `L` as a CW subcomplex of the realization. -/
noncomputable def cwSub {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
    CWComplex.Subcomplex (Set.univ : Set K.Realization) :=
  let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
  { carrier := {x : K.Realization | x.val.support ∈ L}
    I := fun n ↦ {c | (realizationCellEquiv K n c).val.val ∈ L}
    closed' := isClosed_setOf_support_mem hL
    union' := by
      ext x
      simp only [Set.empty_union, Set.mem_iUnion]
      constructor
      · rintro ⟨n, ⟨c, hcL⟩, hxc⟩
        have hxsupp : x.val.support = (realizationCellEquiv K n c).val.val := by
          have := openCell_realizationCellEquiv_symm K (realizationCellEquiv K n c)
          rw [Equiv.symm_apply_apply] at this
          simpa only [this, Set.mem_ofPred_eq] using hxc
        change x.val.support ∈ L
        rwa [hxsupp]
      · intro hxL
        have hface : x.val.support ∈ K := support_mem K x
        have hne : x.val.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem hface
        let n := x.val.support.card - 1
        have hcard : x.val.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm
        let cell_x : RealizationCell K n := ⟨⟨x.val.support, hface⟩, hcard⟩
        refine ⟨n, ⟨(realizationCellEquiv K n).symm cell_x, ?_⟩, ?_⟩
        · change (realizationCellEquiv K n ((realizationCellEquiv K n).symm cell_x)).val.val ∈ L
          rw [Equiv.apply_symm_apply]
          exact hxL
        · rw [openCell_realizationCellEquiv_symm]
          rfl }

theorem hep_lib {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    HasHomotopyExtensionProperty ({x : K.Realization | x.val.support ∈ L}) := by
  let _ : CWComplex (Set.univ : Set K.Realization) := realizationCWComplex K
  let E := cwSub K L hL
  let A : Set K.Realization := E
  have hHEP_univ : HasHomotopyExtensionProperty (Subtype.val ⁻¹' A : Set (Set.univ : Set K.Realization)) := by
    let _ : RelCWComplex (Set.univ : Set K.Realization) E := E.relCWComplex
    apply @hasHomotopyExtensionProperty_base
  have himg : (Homeomorph.Set.univ K.Realization) ''
      (Subtype.val ⁻¹' A : Set (Set.univ : Set K.Realization)) = A := by
    ext x
    simp [Homeomorph.Set.univ]
  change HasHomotopyExtensionProperty A
  rw [← himg]
  exact HasHomotopyExtensionProperty.image @hHEP_univ (Homeomorph.Set.univ K.Realization)

/-- The part of `R K` in a subcomplex `L` has the homotopy extension property. -/
theorem hep {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) (hLK : L ⊆ K) :
    HasHomotopyExtensionProperty ({x : R K | x.1 ∈ HXP3T95HW.Coord L}) := by
  classical
  let _ : LinearOrder {v // v ∈ K.biUnion id} := linearOrderOfSTO WellOrderingRel
  let L' : PreAbstractSimplicialComplex {v // v ∈ K.biUnion id} :=
    { faces := {s | s.Nonempty ∧ s.map (Function.Embedding.subtype _) ∈ L}
      isRelLowerSet_faces := fun s ⟨hs, h⟩ => ⟨hs, fun t hts ht => ⟨ht, hL.2 _ h _ (Finset.map_subset_map.2 hts)⟩⟩ }
  have hL' : L' ≤ (P3T95H.complexOf K).toPreAbstractSimplicialComplex := fun s ⟨hs, h⟩ =>
    ⟨hs, _, hLK h, fun v hv => Finset.mem_map.2 ⟨v, hv, rfl⟩⟩
  have h0 := @hep_lib _ _ (P3T95H.complexOf K) L' hL'
  have h := @HasHomotopyExtensionProperty.image _ _ _ _ _ @h0 (realHomeo hK)
  have hset : ({x : R K | x.1 ∈ HXP3T95HW.Coord L} : Set (R K)) =
      (realHomeo hK) '' {x : P3T95H.Realization K | x.val.support ∈ L'} := by
    ext x
    obtain ⟨y, rfl⟩ := (realHomeo hK).surjective x
    rw [(realHomeo hK).injective.mem_set_image]
    change crd K y ∈ HXP3T95HW.Coord L ↔ y.val.support ∈ L'
    rw [mem_R_iff hL]
    have hx := (mem_R_iff hK _).1 (realHomeo hK y).2
    rw [realHomeo_val] at hx
    obtain ⟨h0, s, hs, hz, h1⟩ := hx
    have hsupp : y.val.support.map (Function.Embedding.subtype _) = s := by
      ext a
      rw [← hz, crd_supp, Finset.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
      · rintro ⟨h2, h3⟩
        exact ⟨_, h3, rfl⟩
    constructor
    · rintro ⟨-, s', hs', hz', -⟩
      have : s' = s := by ext a; rw [← hz, ← hz']
      refine ⟨(P3T95H.complexOf K).isRelLowerSet_faces.prop_of_mem (AbstractSimplicialComplex.support_mem _ y), ?_⟩
      rw [hsupp, ← this]
      exact hs'
    · rintro ⟨-, h2⟩
      rw [hsupp] at h2
      exact ⟨h0, s, h2, hz, h1⟩
  rw [hset]
  exact @h

end HEP

theorem R_closed {K L : Finset (Finset V)} (hK : IsComplex K) (hL : IsComplex L) :
    IsClosed ({x : R K | x.1 ∈ HXP3T95HW.Coord L}) := by
  have := R_compact hL
  have h : IsClosed (HXP3T95HW.Coord L) := (isCompact_iff_compactSpace.2 this).isClosed
  exact h.preimage continuous_subtype_val

theorem R_mono {K L : Finset (Finset V)} (hLK : L ⊆ K) : HXP3T95HW.Coord L ⊆ HXP3T95HW.Coord K :=
  fun _ ⟨h0, s, hs, h⟩ => ⟨h0, s, hLK hs, h⟩

/-- The part of `R K` in `L` is `R L`. -/
noncomputable def subHomeo {K L : Finset (Finset V)} (hLK : L ⊆ K) :
    ({x : R K | x.1 ∈ HXP3T95HW.Coord L} : Set (R K)) ≃ₜ R L where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, R_mono hLK x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A complex with a cone vertex is contractible. -/
theorem cone_contr {K : Finset (Finset V)} (hK : IsComplex K) (v : V) (hv : ∀ s ∈ K, insert v s ∈ K) :
    ContractibleSpace (R K) := by
  have hmem : (Pi.single v 1 : V → ℝ) ∈ HXP3T95HW.Coord K := by
    refine ⟨fun a => ?_, {v}, by simpa using hv ∅ hK.1, fun a ha => ?_, by simp⟩
    · by_cases h : a = v
      · subst h; simp
      · simp [h]
    · simp [Finset.mem_singleton.not.1 ha]
  have hstar : StarConvex ℝ (Pi.single v 1 : V → ℝ) (HXP3T95HW.Coord K) := by
    intro y hy a b ha hb hab
    obtain ⟨h0, s, hs, hz, h1⟩ := hy
    refine ⟨fun c => ?_, insert v s, hv s hs, fun c hc => ?_, ?_⟩
    · have := hmem.1 c
      have := h0 c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · rw [Finset.mem_insert, not_or] at hc
      simp [hc.1, hz c hc.2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have e1 : ∑ i ∈ insert v s, (Pi.single v 1 : V → ℝ) i = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_insert_self v s) h
      have e2 : ∑ i ∈ insert v s, y i = 1 := by
        rw [← h1]
        refine (Finset.sum_subset (Finset.subset_insert v s) fun x _ hx => hz x hx).symm
      rw [e1, e2, mul_one, mul_one, hab]
  exact hstar.contractibleSpace ⟨_, hmem⟩

/-- **A vertex with contractible link can be removed.** -/
theorem removal {K : Finset (Finset V)} (hK : IsComplex K) (v : V)
    (hc : ContractibleSpace (R (K.filter fun s => v ∉ s ∧ insert v s ∈ K))) :
    Nonempty (R K ≃ₕ R (K.filter fun s => v ∉ s)) := by
  classical
  let D := K.filter fun s => v ∉ s
  let Lk := K.filter fun s => v ∉ s ∧ insert v s ∈ K
  let St := K.filter fun s => insert v s ∈ K
  obtain ⟨⟨p, hp⟩⟩ : Nonempty (R Lk) := (inferInstance : Nonempty _)
  have hvK : {v} ∈ K := by
    obtain ⟨-, s, hs, -⟩ := hp
    exact hK.2 _ (Finset.mem_filter.1 hs).2.2 _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s))
  have hD : IsComplex D := ⟨Finset.mem_filter.2 ⟨hK.1, Finset.notMem_empty v⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts, fun h => (Finset.mem_filter.1 hs).2 (hts h)⟩⟩
  have hLk : IsComplex Lk := ⟨Finset.mem_filter.2 ⟨hK.1, Finset.notMem_empty v, by simpa using hvK⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts, fun h => (Finset.mem_filter.1 hs).2.1 (hts h),
      hK.2 _ (Finset.mem_filter.1 hs).2.2 _ (Finset.insert_subset_insert v hts)⟩⟩
  have hSt : IsComplex St := ⟨Finset.mem_filter.2 ⟨hK.1, by simpa using hvK⟩, fun s hs t hts =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t hts,
      hK.2 _ (Finset.mem_filter.1 hs).2 _ (Finset.insert_subset_insert v hts)⟩⟩
  have hDK : D ⊆ K := Finset.filter_subset _ _
  have hSK : St ⊆ K := Finset.filter_subset _ _
  have hLD : Lk ⊆ D := fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.1⟩
  have hLS : Lk ⊆ St := fun s hs => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.2⟩
  let A : Set (R K) := {x | x.1 ∈ HXP3T95HW.Coord St}
  let A' : Set (R D) := {x | x.1 ∈ HXP3T95HW.Coord Lk}
  have cSt : ContractibleSpace (R St) := cone_contr hSt v fun s hs => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).2, by simpa using (Finset.mem_filter.1 hs).2⟩
  have cA : ContractibleSpace A := (subHomeo hSK).contractibleSpace
  have cA' : ContractibleSpace A' := (subHomeo hLD).contractibleSpace
  have hA : TauCeti.HasHomotopyExtensionProperty A := hep hK hSt hSK
  have hA' : TauCeti.HasHomotopyExtensionProperty A' := hep hD hLk hLD
  let S : Setoid (R K) :=
    { r := fun x y => x = y ∨ x ∈ A ∧ y ∈ A
      iseqv := ⟨fun x => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm, fun {x y z} h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr ⟨h1.1, h2.2⟩⟩ }
  let q : C(R K, Quotient S) := ⟨Quotient.mk S, continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A := fun x y => Quotient.eq (r := S)
  let j : C(R D, R K) := ⟨fun x => ⟨x.1, R_mono hDK x.2⟩, by fun_prop⟩
  have hjA : ∀ x, j x ∈ A ↔ x ∈ A' := by
    intro x
    change x.1 ∈ HXP3T95HW.Coord St ↔ x.1 ∈ HXP3T95HW.Coord Lk
    refine ⟨fun h => ?_, fun h => R_mono hLS h⟩
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hSt _).1 h
    obtain ⟨-, s', hs', hz', -⟩ := (mem_R_iff hD _).1 x.2
    have e : s = s' := by ext a; rw [← hz, ← hz']
    exact (mem_R_iff hLk _).2 ⟨h0, s, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs).1, e ▸ (Finset.mem_filter.1 hs').2,
      (Finset.mem_filter.1 hs).2⟩, hz, h1⟩
  have hjinj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun z : R K => z.1) h)
  have cD := R_compact hD
  let q' : C(R D, Quotient S) := q.comp j
  have hsurj : Function.Surjective q' := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    by_cases hx : x ∈ A
    · refine ⟨⟨p, R_mono hLD hp⟩, (hqA _ _).2 (Or.inr ⟨(hjA _).2 hp, hx⟩)⟩
    · obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK _).1 x.2
      have hvs : v ∉ s := fun h => hx ((mem_R_iff hSt _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, by rwa [Finset.insert_eq_of_mem h]⟩, hz, h1⟩)
      exact ⟨⟨x.1, (mem_R_iff hD _).2 ⟨h0, s, Finset.mem_filter.2 ⟨hs, hvs⟩, hz, h1⟩⟩, rfl⟩
  have hclosed : IsClosedMap q' := by
    intro C hC
    rw [← hq.isClosed_preimage]
    have hjC : IsClosed (j '' C) := (hC.isCompact.image j.continuous).isClosed
    have hAc : IsClosed A := R_closed hK hSt
    by_cases hne : (C ∩ A').Nonempty
    · have : q ⁻¹' (q' '' C) = j '' C ∪ A := by
        ext x
        constructor
        · rintro ⟨c, hc, h⟩
          rcases (hqA _ _).1 h with h | h
          · exact Or.inl ⟨c, hc, h⟩
          · exact Or.inr h.2
        · rintro (⟨c, hc, rfl⟩ | hx)
          · exact ⟨c, hc, rfl⟩
          · obtain ⟨c, hc, hc'⟩ := hne
            exact ⟨c, hc, (hqA _ _).2 (Or.inr ⟨(hjA c).2 hc', hx⟩)⟩
      rw [this]
      exact hjC.union hAc
    · have : q ⁻¹' (q' '' C) = j '' C := by
        ext x
        constructor
        · rintro ⟨c, hc, h⟩
          rcases (hqA _ _).1 h with h | h
          · exact ⟨c, hc, h⟩
          · exact absurd ⟨c, hc, (hjA c).1 h.1⟩ hne
        · rintro ⟨c, hc, rfl⟩
          exact ⟨c, hc, rfl⟩
      rw [this]
      exact hjC
  have hq' : IsQuotientMap q' := hclosed.isQuotientMap q'.continuous hsurj
  have hqA' : ∀ x y, q' x = q' y ↔ x = y ∨ x ∈ A' ∧ y ∈ A' := by
    intro x y
    change q (j x) = q (j y) ↔ _
    rw [hqA, hjinj.eq_iff, hjA, hjA]
  exact ⟨(TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv hA hq hqA).trans
    (TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv hA' hq' hqA').symm⟩

end HXP3T95HT

/-! Homotopy tools for finite complexes, part B: the fibre lemma of Quillen for a monotone map from the faces of a finite complex
to a finite poset. -/

namespace HXP3T95HT

open Finset F1 Topology
open scoped ContinuousMap

section Relabel

variable {V U : Type} [DecidableEq V] [DecidableEq U]

theorem relabel_mem {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : U → ℝ)
    (ht : t ∈ HXP3T95HW.Coord (K.image fun s => s.image f)) :
    (fun v => t (f v)) ∈ HXP3T95HW.Coord K ∧ ∀ u, u ∉ Set.range f → t u = 0 := by
  obtain ⟨h0, s', hs', hz, h1⟩ := ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  refine ⟨⟨fun v => h0 _, s, hs, fun v hv => hz _ fun h => ?_, ?_⟩, fun u hu => hz u fun h => ?_⟩
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    exact hv (hf e ▸ hw)
  · rw [← h1, Finset.sum_image fun a _ b _ h => hf h]
  · obtain ⟨w, -, e⟩ := Finset.mem_image.1 h
    exact hu ⟨w, e⟩

theorem relabel_ext {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) (t : V → ℝ) (ht : t ∈ HXP3T95HW.Coord K) :
    Function.extend f t 0 ∈ HXP3T95HW.Coord (K.image fun s => s.image f) := by
  obtain ⟨h0, s, hs, hz, h1⟩ := ht
  refine ⟨fun u => ?_, s.image f, Finset.mem_image_of_mem _ hs, fun u hu => ?_, ?_⟩
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]; exact h0 v
    · rw [Function.extend_apply' _ _ _ h]; exact le_rfl
  · by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hf.extend_apply]
      exact hz v fun h => hu (Finset.mem_image_of_mem _ h)
    · rw [Function.extend_apply' _ _ _ h]; rfl
  · rw [Finset.sum_image fun a _ b _ h => hf h, ← h1]
    exact Finset.sum_congr rfl fun v _ => hf.extend_apply _ _ _

/-- Renaming the vertices does not change the realization. -/
noncomputable def relabel {f : V → U} (hf : Function.Injective f) (K : Finset (Finset V)) :
    R (K.image fun s => s.image f) ≃ₜ R K where
  toFun t := ⟨fun v => t.1 (f v), (relabel_mem hf K t.1 t.2).1⟩
  invFun t := ⟨Function.extend f t.1 0, relabel_ext hf K t.1 t.2⟩
  left_inv t := by
    refine Subtype.ext (funext fun u => ?_)
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      exact hf.extend_apply _ _ _
    · refine (Function.extend_apply' _ _ _ h).trans ?_
      exact ((relabel_mem hf K t.1 t.2).2 u h).symm
  right_inv t := Subtype.ext (funext fun v => hf.extend_apply _ _ _)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply (f v)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : ∃ v, f v = u
    · obtain ⟨v, rfl⟩ := h
      simp only [hf.extend_apply]
      exact (continuous_apply v).comp continuous_subtype_val
    · simp only [Function.extend_apply' _ _ _ h]
      exact continuous_const

end Relabel

section Fibre

variable {V Q : Type} [DecidableEq V] [DecidableEq Q] [PartialOrder Q]

open Classical in
/-- The mixed complex: a set `σ ⊆ A` and a chain of `S`, with `σ ∪ T` a face whose value is below the chain. -/
noncomputable def N (K : Finset (Finset V)) (g : Finset V → Q) (A : Finset V) (S : Finset Q) (T : Finset V) : Finset (Finset (V ⊕ Q)) :=
  (A.disjSum S).powerset.filter fun s => s.toLeft ∪ T ∈ K ∧ IsChain (· ≤ ·) (s.toRight : Set Q) ∧
    ((s.toLeft ∪ T).Nonempty → ∀ q ∈ s.toRight, g (s.toLeft ∪ T) ≤ q)

theorem mem_N {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V} {s : Finset (V ⊕ Q)} :
    s ∈ N K g A S T ↔ (s.toLeft ⊆ A ∧ s.toRight ⊆ S) ∧ s.toLeft ∪ T ∈ K ∧ IsChain (· ≤ ·) (s.toRight : Set Q) ∧
      ((s.toLeft ∪ T).Nonempty → ∀ q ∈ s.toRight, g (s.toLeft ∪ T) ≤ q) := by
  classical
  unfold N
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun v hv => ?_, fun q hq => ?_⟩, fun h x hx => ?_⟩
  · simpa using h (Finset.mem_toLeft.1 hv)
  · simpa using h (Finset.mem_toRight.1 hq)
  · rcases x with v | q
    · simpa using h.1 (Finset.mem_toLeft.2 hx)
    · simpa using h.2 (Finset.mem_toRight.2 hx)

/-- `g` is monotone on the nonempty faces. -/
def Mono (K : Finset (Finset V)) (g : Finset V → Q) : Prop := ∀ σ τ, σ ⊆ τ → τ ∈ K → σ.Nonempty → g σ ≤ g τ

theorem N_cx {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) (S : Finset Q) {T : Finset V}
    (hT : T ∈ K) : IsComplex (N K g A S T) := by
  have e1 : (∅ : Finset (V ⊕ Q)).toLeft = ∅ := by ext; simp
  have e2 : (∅ : Finset (V ⊕ Q)).toRight = ∅ := by ext; simp
  refine ⟨mem_N.2 ⟨by rw [e1, e2]; simp, by rw [e1]; simpa using hT, by rw [e2]; simp, by rw [e2]; simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem_N.1 hs
  have hl : t.toLeft ⊆ s.toLeft := fun v hv => Finset.mem_toLeft.2 (hts (Finset.mem_toLeft.1 hv))
  have hr : t.toRight ⊆ s.toRight := fun v hv => Finset.mem_toRight.2 (hts (Finset.mem_toRight.1 hv))
  have hu : t.toLeft ∪ T ⊆ s.toLeft ∪ T := Finset.union_subset_union_left hl
  exact mem_N.2 ⟨⟨hl.trans h1, hr.trans h2⟩, hK.2 _ h3 _ hu, h4.mono (by exact_mod_cast hr), fun hne q hq =>
    (hg _ _ hu h3 hne).trans (h5 (hne.mono hu) q (hr hq))⟩

theorem toLeft_ins_inl (w : V) (s : Finset (V ⊕ Q)) : (insert (Sum.inl w) s).toLeft = insert w s.toLeft := by
  ext; simp
theorem toRight_ins_inl (w : V) (s : Finset (V ⊕ Q)) : (insert (Sum.inl w) s).toRight = s.toRight := by
  ext; simp
theorem toLeft_ins_inr (w : Q) (s : Finset (V ⊕ Q)) : (insert (Sum.inr w) s).toLeft = s.toLeft := by
  ext; simp
theorem toRight_ins_inr (w : Q) (s : Finset (V ⊕ Q)) : (insert (Sum.inr w) s).toRight = insert w s.toRight := by
  ext; simp

theorem N_del_left {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V} {w : V} (hw : w ∉ A) :
    ((N K g (insert w A) S T).filter fun s => Sum.inl w ∉ s) = N K g A S T := by
  ext s
  rw [Finset.mem_filter, mem_N, mem_N]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h3⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (Finset.mem_toLeft.1 hv) h4
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, h3⟩, fun h => hw (h1 (Finset.mem_toLeft.2 h))⟩

theorem N_link_left {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) {A : Finset V} {S : Finset Q} {T : Finset V}
    {w : V} (hw : w ∉ A) :
    ((N K g (insert w A) S T).filter fun s => Sum.inl w ∉ s ∧ insert (Sum.inl w) s ∈ N K g (insert w A) S T) = N K g A S (insert w T) := by
  ext s
  have e : insert w s.toLeft ∪ T = s.toLeft ∪ insert w T := by ext; simp <;> tauto
  rw [Finset.mem_filter, mem_N, mem_N, mem_N, toLeft_ins_inl, toRight_ins_inl, e]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, -⟩, h4, -, h5⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h5⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (Finset.mem_toLeft.1 hv) h4
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hu : s.toLeft ∪ T ⊆ s.toLeft ∪ insert w T := Finset.union_subset_union_right (Finset.subset_insert _ _)
    exact ⟨⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, hK.2 _ h3 _ hu, h4, fun hne q hq =>
      (hg _ _ hu h3 hne).trans (h5 (hne.mono hu) q hq)⟩, fun h => hw (h1 (Finset.mem_toLeft.2 h)),
      ⟨Finset.insert_subset_insert _ h1, h2⟩, h3, h4, h5⟩

theorem N_skip {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} {A : Finset V} {S : Finset Q} {T : Finset V}
    {w : V} (hw : insert w T ∉ K) : N K g (insert w A) S T = N K g A S T := by
  ext s
  rw [mem_N, mem_N]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun v hv => ?_, h2⟩, h3, h4⟩
    rcases Finset.mem_insert.1 (h1 hv) with rfl | h
    · exact absurd (hK.2 _ h3 _ (Finset.insert_subset (Finset.mem_union_left _ hv) Finset.subset_union_right)) hw
    · exact h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.trans (Finset.subset_insert _ _), h2⟩, h3⟩

theorem contr_left [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) :
    ∀ T ∈ K, T.Nonempty → ContractibleSpace (R (N K g A Finset.univ T)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro T hT hne
    refine cone_contr (N_cx hK hg _ _ hT) (Sum.inr (g T)) fun s hs => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := mem_N.1 hs
    have e : s.toLeft = ∅ := Finset.subset_empty.1 h1
    rw [e, Finset.empty_union] at h3 h5
    rw [mem_N, toLeft_ins_inr, toRight_ins_inr, e, Finset.empty_union]
    refine ⟨⟨by simp, Finset.subset_univ _⟩, h3, ?_, fun _ q hq => ?_⟩
    · rw [Finset.coe_insert]
      exact h4.insert fun b hb _ => Or.inl (h5 hne b hb)
    · rcases Finset.mem_insert.1 hq with rfl | h
      · exact le_rfl
      · exact h5 hne q h
  | insert w A hw ih =>
    intro T hT hne
    by_cases h : insert w T ∈ K
    · obtain ⟨e⟩ := removal (N_cx hK hg (insert w A) Finset.univ hT) (Sum.inl w)
        (by rw [N_link_left hK hg hw]; exact ih _ h (Finset.insert_nonempty _ _))
      rw [N_del_left hw] at e
      have := ih T hT hne
      exact e.contractibleSpace
    · rw [N_skip hK h]
      exact ih T hT hne

theorem left_equiv [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (A : Finset V) :
    Nonempty (R (N K g A Finset.univ ∅) ≃ₕ R (N K g ∅ Finset.univ ∅)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | insert w A hw ih =>
    obtain ⟨e'⟩ := ih
    by_cases h : insert w ∅ ∈ K
    · obtain ⟨e⟩ := removal (N_cx hK hg (insert w A) Finset.univ hK.1) (Sum.inl w)
        (by rw [N_link_left hK hg hw]; exact contr_left hK hg A _ h (Finset.insert_nonempty _ _))
      rw [N_del_left hw] at e
      exact ⟨e.trans e'⟩
    · rw [N_skip hK h]
      exact ⟨e'⟩

open Classical in
/-- The faces with value at most `q`. -/
noncomputable def below (K : Finset (Finset V)) (g : Finset V → Q) (q : Q) : Finset (Finset V) := K.filter fun σ => σ.Nonempty → g σ ≤ q

theorem mem_below {K : Finset (Finset V)} {g : Finset V → Q} {q : Q} {σ : Finset V} :
    σ ∈ below K g q ↔ σ ∈ K ∧ (σ.Nonempty → g σ ≤ q) := by
  classical
  unfold below; rw [Finset.mem_filter]

theorem below_cx {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g) (q : Q) : IsComplex (below K g q) :=
  ⟨mem_below.2 ⟨hK.1, by simp⟩, fun s hs t hts => mem_below.2 ⟨hK.2 s (mem_below.1 hs).1 t hts, fun hne =>
    (hg t s hts (mem_below.1 hs).1 hne).trans ((mem_below.1 hs).2 (hne.mono hts))⟩⟩

theorem N_bot {K : Finset (Finset V)} {g : Finset V → Q} {A : Finset V} (hA : ∀ σ ∈ K, σ ⊆ A) :
    N K g A ∅ ∅ = K.image fun s => s.image Sum.inl := by
  ext s
  rw [mem_N, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    rw [Finset.union_empty] at h3
    refine ⟨_, h3, ?_⟩
    ext x
    rcases x with v | q
    · simp
    · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
      intro h
      exact Finset.notMem_empty q (h2 (Finset.mem_toRight.2 h))
  · rintro ⟨σ, hσ, rfl⟩
    have e1 : (σ.image (Sum.inl : V → V ⊕ Q)).toLeft = σ := by ext; simp
    have e2 : (σ.image (Sum.inl : V → V ⊕ Q)).toRight = ∅ := by ext; simp
    rw [e1, e2]
    exact ⟨⟨hA σ hσ, subset_rfl⟩, by simpa using hσ, by simp, by simp⟩

theorem right_equiv (n : ℕ) : ∀ {K : Finset (Finset V)} (_ : IsComplex K) {g : Finset V → Q} (_ : Mono K g) {A : Finset V}
    (_ : ∀ σ ∈ K, σ ⊆ A) (S : Finset Q), S.card = n → (∀ q ∈ S, ContractibleSpace (R (below K g q))) →
      Nonempty (R (N K g A S ∅) ≃ₕ R (N K g A ∅ ∅)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hK g hg A hA S hn hc
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
    obtain ⟨q, hq, hmax⟩ := S.exists_maximal hS
    have hmax' : ∀ p ∈ S, q ≤ p → p = q := fun p hp h => le_antisymm (hmax hp h) h
    have hdel : ((N K g A S ∅).filter fun s => Sum.inr q ∉ s) = N K g A (S.erase q) ∅ := by
      ext s
      rw [Finset.mem_filter, mem_N, mem_N]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, fun p hp => Finset.mem_erase.2 ⟨fun h => h4 (h ▸ Finset.mem_toRight.1 hp), h2 hp⟩⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨h1, h2.trans (Finset.erase_subset _ _)⟩, h3⟩, fun h => (Finset.mem_erase.1 (h2 (Finset.mem_toRight.2 h))).1 rfl⟩
    have hlink : ((N K g A S ∅).filter fun s => Sum.inr q ∉ s ∧ insert (Sum.inr q) s ∈ N K g A S ∅) =
        N (below K g q) g A (S.filter fun p => p < q) ∅ := by
      ext s
      rw [Finset.mem_filter, mem_N, mem_N, mem_N, toLeft_ins_inr, toRight_ins_inr, mem_below]
      simp only [Finset.union_empty]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, h6, -, -, h7, h8⟩
        refine ⟨⟨h1, fun p hp => Finset.mem_filter.2 ⟨h2 hp, ?_⟩⟩, ⟨h3, fun hne => h8 hne q (Finset.mem_insert_self _ _)⟩, h4, h5⟩
        have hne : p ≠ q := fun h => h6 (h ▸ Finset.mem_toRight.1 hp)
        rcases h7 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hp)) (Finset.mem_coe.2 (Finset.mem_insert_self q _)) hne with h | h
        · exact lt_of_le_of_ne h hne
        · exact absurd (hmax' p (h2 hp) h) hne
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h3'⟩, h4, h5⟩
        refine ⟨⟨⟨h1, h2.trans (Finset.filter_subset _ _)⟩, h3, h4, h5⟩, fun h => ?_,
          ⟨h1, Finset.insert_subset hq (h2.trans (Finset.filter_subset _ _))⟩, h3, ?_, fun hne p hp => ?_⟩
        · exact lt_irrefl q (Finset.mem_filter.1 (h2 (Finset.mem_toRight.2 h))).2
        · rw [Finset.coe_insert]
          exact h4.insert fun b hb _ => Or.inr (Finset.mem_filter.1 (h2 hb)).2.le
        · rcases Finset.mem_insert.1 hp with rfl | h
          · exact h3' hne
          · exact h5 hne p h
    have hlt : (S.filter fun p => p < q).card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨q, hq, lt_irrefl q⟩)
    have hgq : Mono (below K g q) g := fun σ τ h hτ => hg σ τ h (mem_below.1 hτ).1
    have hAq : ∀ σ ∈ below K g q, σ ⊆ A := fun σ hσ => hA σ (mem_below.1 hσ).1
    obtain ⟨e⟩ := ih _ hlt (below_cx hK hg q) hgq hAq (S.filter fun p => p < q) rfl (by
      intro p hp
      have e : below (below K g q) g p = below K g p := by
        ext σ
        rw [mem_below, mem_below, mem_below]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hne => (h.2 hne).trans (Finset.mem_filter.1 hp).2.le⟩, h.2⟩⟩
      rw [e]
      exact hc p (Finset.mem_filter.1 hp).1)
    have hcl : ContractibleSpace (R (N (below K g q) g A (S.filter fun p => p < q) ∅)) := by
      have h1 := hc q hq
      have h2 : ContractibleSpace (R (N (below K g q) g A ∅ ∅)) := by
        rw [N_bot hAq]
        exact (relabel Sum.inl_injective _).contractibleSpace
      exact e.contractibleSpace
    obtain ⟨e1⟩ := removal (N_cx hK hg A S hK.1) (Sum.inr q) (by rw [hlink]; exact hcl)
    rw [hdel] at e1
    obtain ⟨e2⟩ := ih _ (by rw [← hn]; exact Finset.card_lt_card (Finset.erase_ssubset hq)) hK hg hA (S.erase q) rfl
      fun p hp => hc p (Finset.mem_of_mem_erase hp)
    exact ⟨e1.trans e2⟩

open Classical in
/-- The order complex: the finite chains. -/
noncomputable def chains (Q : Type) [PartialOrder Q] [Fintype Q] : Finset (Finset Q) :=
  Finset.univ.powerset.filter fun s => IsChain (· ≤ ·) (s : Set Q)

/-- a monotone map `g` from the nonempty faces of a finite complex to a finite poset, such that for every
`q` the subcomplex of the faces with value at most `q` is contractible, is a homotopy equivalence onto the order complex. -/
theorem fibre [Fintype Q] {K : Finset (Finset V)} (hK : IsComplex K) {g : Finset V → Q} (hg : Mono K g)
    (hc : ∀ q, ContractibleSpace (R (below K g q))) : Nonempty (R K ≃ₕ R (chains Q)) := by
  classical
  have hA : ∀ σ ∈ K, σ ⊆ K.biUnion id := fun σ hσ v hv => Finset.mem_biUnion.2 ⟨σ, hσ, hv⟩
  obtain ⟨e1⟩ := right_equiv _ hK hg hA Finset.univ rfl fun q _ => hc q
  obtain ⟨e2⟩ := left_equiv hK hg (K.biUnion id)
  have e3 : N K g ∅ Finset.univ ∅ = (chains Q).image fun s => s.image Sum.inr := by
    ext s
    rw [mem_N, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h4, -⟩
      refine ⟨s.toRight, Finset.mem_filter.2 ⟨by simp, h4⟩, ?_⟩
      ext x
      rcases x with v | q
      · simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        intro h
        exact Finset.notMem_empty v (h1 (Finset.mem_toLeft.2 h))
      · simp
    · rintro ⟨σ, hσ, rfl⟩
      have e1 : (σ.image (Sum.inr : Q → V ⊕ Q)).toRight = σ := by ext; simp
      have e2 : (σ.image (Sum.inr : Q → V ⊕ Q)).toLeft = ∅ := by ext; simp
      rw [e1, e2]
      exact ⟨by simp, by simpa using hK.1, (Finset.mem_filter.1 hσ).2, by simp⟩
  rw [N_bot hA] at e1
  rw [e3] at e2
  exact ⟨(relabel Sum.inl_injective K).symm.toHomotopyEquiv.trans (e1.symm.trans (e2.trans (relabel Sum.inr_injective _).toHomotopyEquiv))⟩

end Fibre

end HXP3T95HT

namespace HXP3T95HF

open F1 P3T95H
open scoped Matrix

/-- Acyclicity of the two middle terms gives an integral contracting homotopy
at the first of them.  The image of the last differential is free over ℤ. -/
private theorem integral_contraction {A B C D : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module.Free ℤ B] [Module.Free ℤ C] [Module.Finite ℤ D] [Module.IsTorsionFree ℤ D]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (k : C →ₗ[ℤ] D)
    (hB : LinearMap.ker g ≤ LinearMap.range f) (hC : LinearMap.ker k ≤ LinearMap.range g)
    (hkg : ∀ x, k (g x) = 0) :
    ∃ (s : B →ₗ[ℤ] A) (t : C →ₗ[ℤ] B), f.comp s + t.comp g = LinearMap.id := by
  obtain ⟨u, hu⟩ := k.rangeRestrict.exists_rightInverse_of_surjective k.range_rangeRestrict
  let p : C →ₗ[ℤ] C := LinearMap.id - u.comp k.rangeRestrict
  have hp (x : C) : p x ∈ LinearMap.range g := by
    apply hC
    change k (x - u (k.rangeRestrict x)) = 0
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hu (k.rangeRestrict x))).symm
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g.rangeRestrict
    (p.codRestrict _ hp) g.surjective_rangeRestrict
  have hgt (x : B) : g (t (g x)) = g x := by
    have hz : k.rangeRestrict (g x) = 0 := Subtype.ext (hkg x)
    calc
      g (t (g x)) = p (g x) := congrArg Subtype.val (LinearMap.congr_fun ht (g x))
      _ = g x := by change g x - u (k.rangeRestrict (g x)) = _; rw [hz, map_zero, sub_zero]
  let q : B →ₗ[ℤ] B := LinearMap.id - t.comp g
  have hq (x : B) : q x ∈ LinearMap.range f := by
    apply hB
    change g (x - t (g x)) = 0
    rw [map_sub, hgt, sub_self]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (q.codRestrict _ hq) f.surjective_rangeRestrict
  refine ⟨s, t, LinearMap.ext fun x => ?_⟩
  have he : f (s x) = x - t (g x) := congrArg Subtype.val (LinearMap.congr_fun hs x)
  exact (congrArg (· + t (g x)) he).trans (sub_add_cancel _ _)

private theorem cycles_le_boundaries {R M N P : Type} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Subsingleton (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ↔
      LinearMap.ker g ≤ LinearMap.range f := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h x hx => h (show (⟨x, hx⟩ : LinearMap.ker g) ∈ ⊤ from trivial),
    fun h x _ => h x.property⟩

/-- Read an integral degreewise homotopy identity in the coefficient field. -/
private theorem contract_over_field (K : Type) [Field K] {a b c : Type}
    [Fintype a] [Fintype b] [Fintype c]
    (F : Matrix b a ℤ) (G : Matrix c b ℤ)
    (s : (b → ℤ) →ₗ[ℤ] a → ℤ) (t : (c → ℤ) →ₗ[ℤ] b → ℤ)
    (h : F.mulVecLin.comp s + t.comp G.mulVecLin = LinearMap.id) :
    LinearMap.ker (G.map (Int.cast : ℤ → K)).mulVecLin ≤
      LinearMap.range (F.map (Int.cast : ℤ → K)).mulVecLin := by
  classical
  have hz : F * LinearMap.toMatrix' s + LinearMap.toMatrix' t * G = 1 := by
    change (Matrix.toLin' F).comp s + t.comp (Matrix.toLin' G) = LinearMap.id at h
    simpa only [map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' h
  let φ := Int.castRingHom K
  have hk := congrArg (fun T : Matrix b b ℤ => T.map φ) hz
  simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul,
    Matrix.map_one _ (map_zero φ) (map_one φ)] at hk
  intro x hx
  change (G.map φ) *ᵥ x = 0 at hx
  refine ⟨((LinearMap.toMatrix' s).map φ) *ᵥ x, ?_⟩
  change (F.map φ) *ᵥ (((LinearMap.toMatrix' s).map φ) *ᵥ x) = x
  have hv := congrArg (fun T : Matrix b b K => T *ᵥ x) hk
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
    add_zero, Matrix.one_mulVec] using hv

/-- Integral Reisner vanishing supplies both degrees needed for a change of coefficients. -/
theorem isCMK_of_isCM (K : Type) [Field K] {V : Type} [LinearOrder V]
    {X : Finset (Finset V)} (h : F1.IsCM X) : P3T95H.IsCMK K X := by
  classical
  refine ⟨h.1, ?_⟩
  intro s hs n hn
  let L := link X s
  have hc := F1.Sphere.isComplex_link X s h.1 hs
  let f := bd L (n + 1) n
  let g := bd L n (n - 1)
  let k := bd L (n - 1) (n - 1 - 1)
  have exactAt (a b : ℤ) (hab : a = b + 1) (hb : b < dim L) :
      LinearMap.ker (bd L b (b-1)) ≤ LinearMap.range (bd L a b) := by
    subst a
    exact (cycles_le_boundaries _ _).1 (h.2 s hs b hb)
  have hB := exactAt (n+1) n rfl hn
  have hC := exactAt n (n-1) (by omega) (lt_trans (by omega) hn)
  obtain ⟨u, v, huv⟩ := integral_contraction f g k hB hC
    (fun x => F6.RelChain.bdBd L hc.2 n (n-1) (n-1-1) x)
  exact (cycles_le_boundaries _ _).2
    (contract_over_field K (bdMatrix L (n+1) n) (bdMatrix L n (n-1)) u v huv)

end HXP3T95HF

namespace HXP3T95HC

open Finset F1 HXP3T95HT P3T95H
open scoped ContinuousMap

section Shell
variable {V : Type} [LinearOrder V]

/-- The link of a face of a shellable complex is shellable. -/
theorem link_shell {K : Finset (Finset V)} (hK : SHL.Shellable K) {σ : Finset V} (hσ : σ ∈ K) : SHL.Shellable (link K σ) := by
  classical
  obtain ⟨N, F, h0, hf, hc, hs⟩ := hK
  let I := (Finset.range N).filter fun i => σ ⊆ F i
  have hI : ∀ i, i ∈ I ↔ i < N ∧ σ ⊆ F i := fun i => by simp [I]
  let e := I.orderEmbOfFin rfl
  let G : ℕ → Finset V := fun k => if h : k < I.card then F (e ⟨k, h⟩) \ σ else ∅
  have hG : ∀ k (h : k < I.card), G k = F (e ⟨k, h⟩) \ σ := fun k h => dite_eq_left h
  have heI : ∀ k (h : k < I.card), e ⟨k, h⟩ < N ∧ σ ⊆ F (e ⟨k, h⟩) := fun k h =>
    (hI _).1 (Finset.orderEmbOfFin_mem I rfl _)
  have hsurj : ∀ i ∈ I, ∃ k, ∃ h : k < I.card, e ⟨k, h⟩ = i := fun i hi => by
    have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    exact ⟨k, hk, rfl⟩
  have hmem : ∀ S, S ∈ link K σ ↔ ∃ i < I.card, S ⊆ G i := by
    intro S
    rw [F1.Sphere.mem_link]
    constructor
    · rintro ⟨-, hd, hu⟩
      obtain ⟨i, hi, hsub⟩ := (hf _).1 hu
      obtain ⟨k, hk, rfl⟩ := hsurj i ((hI i).2 ⟨hi, Finset.subset_union_right.trans hsub⟩)
      refine ⟨k, hk, ?_⟩
      rw [hG k hk, Finset.subset_sdiff]
      exact ⟨Finset.subset_union_left.trans hsub, hd⟩
    · rintro ⟨k, hk, hsub⟩
      rw [hG k hk, Finset.subset_sdiff] at hsub
      obtain ⟨h1, h2⟩ := heI k hk
      exact ⟨(hf _).2 ⟨_, h1, hsub.1⟩, hsub.2, (hf _).2 ⟨_, h1, Finset.union_subset hsub.1 h2⟩⟩
  have hcard : ∀ k < I.card, ((G k).card : ℤ) = dim K + 1 - σ.card := fun k hk => by
    obtain ⟨h1, h2⟩ := heI k hk
    have h3 := Finset.card_sdiff_add_card_eq_card h2
    have h4 := hc _ h1
    rw [hG k hk]
    omega
  have hpos : 0 < I.card := by
    obtain ⟨i, hi, hsub⟩ := (hf σ).1 hσ
    exact Finset.card_pos.2 ⟨i, (hI i).2 ⟨hi, hsub⟩⟩
  have hdim : dim (link K σ) = dim K - σ.card := by
    refine F31.CplxGlue.dim_eq_of (s := G 0) ((hmem _).2 ⟨0, hpos, subset_rfl⟩) (by rw [hcard 0 hpos]; ring) fun t ht => ?_
    obtain ⟨i, hi, hsub⟩ := (hmem t).1 ht
    have := Finset.card_le_card hsub
    have := hcard i hi
    omega
  refine ⟨I.card, G, hpos, hmem, fun i hi => by rw [hcard i hi, hdim]; ring, fun i j hij hj => ?_⟩
  have hi := hij.trans hj
  obtain ⟨hi1, hi2⟩ := heI i hi
  obtain ⟨hj1, hj2⟩ := heI j hj
  have hlt : e ⟨i, hi⟩ < e ⟨j, hj⟩ := e.lt_iff_lt.2 (Fin.mk_lt_mk.2 hij)
  obtain ⟨hne, k, hk, hsub, x, hx, hxe⟩ := hs _ _ hlt hj1
  have hσk : σ ⊆ F k := (Finset.subset_inter hi2 hj2).trans hsub
  obtain ⟨l, hl, rfl⟩ := hsurj k ((hI k).2 ⟨hk.trans hj1, hσk⟩)
  have hxσ : x ∉ σ := fun h => by
    have : x ∈ (F (e ⟨j, hj⟩)).erase x := hxe ▸ Finset.mem_inter.2 ⟨hσk h, hj2 h⟩
    exact Finset.notMem_erase x _ this
  rw [hG i hi, hG j hj]
  refine ⟨fun h => hne ?_, l, Fin.mk_lt_mk.1 (e.lt_iff_lt.1 hk), ?_, x, Finset.mem_sdiff.2 ⟨hx, hxσ⟩, ?_⟩
  · rw [← Finset.sdiff_union_of_subset hi2, h, Finset.sdiff_union_of_subset hj2]
  · rw [hG l hl]
    intro v hv
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff] at hv
    exact Finset.mem_sdiff.2 ⟨hsub (Finset.mem_inter.2 ⟨hv.1.1, hv.2.1⟩), hv.1.2⟩
  · rw [hG l hl]
    ext v
    have := Finset.ext_iff.1 hxe v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at this ⊢
    tauto

/-- The boundary of the simplex on `τ`: the proper subsets. -/
def bdry (τ : Finset V) : Finset (Finset V) := τ.powerset.erase τ

theorem mem_bdry {τ s : Finset V} : s ∈ bdry τ ↔ s ≠ τ ∧ s ⊆ τ := by simp [bdry]

theorem bdry_shell {τ : Finset V} (h : τ.Nonempty) : SHL.Shellable (bdry τ) := by
  classical
  let e := τ.orderEmbOfFin rfl
  let G : ℕ → Finset V := fun k => if h : k < τ.card then τ.erase (e ⟨k, h⟩) else ∅
  have hG : ∀ k (h : k < τ.card), G k = τ.erase (e ⟨k, h⟩) := fun k h => dite_eq_left h
  have he : ∀ k, e k ∈ τ := fun k => Finset.orderEmbOfFin_mem τ rfl k
  have hsurj : ∀ v ∈ τ, ∃ k, ∃ h : k < τ.card, e ⟨k, h⟩ = v := fun v hv => by
    have : v ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨⟨k, hk⟩, rfl⟩ := this
    exact ⟨k, hk, rfl⟩
  have hpos := Finset.card_pos.2 h
  have hmem : ∀ S, S ∈ bdry τ ↔ ∃ i < τ.card, S ⊆ G i := by
    intro S
    rw [mem_bdry]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv, hvS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h2, h1⟩)
      obtain ⟨k, hk, rfl⟩ := hsurj v hv
      exact ⟨k, hk, by rw [hG k hk]; exact fun w hw => Finset.mem_erase.2 ⟨fun h => hvS (h ▸ hw), h2 hw⟩⟩
    · rintro ⟨k, hk, hsub⟩
      rw [hG k hk] at hsub
      exact ⟨fun h => Finset.notMem_erase _ _ (hsub (h ▸ he ⟨k, hk⟩)), hsub.trans (Finset.erase_subset _ _)⟩
  have hcard : ∀ k < τ.card, ((G k).card : ℤ) = τ.card - 1 := fun k hk => by
    rw [hG k hk, Finset.card_erase_of_mem (he _)]; omega
  have hdim : dim (bdry τ) = τ.card - 2 := by
    refine F31.CplxGlue.dim_eq_of (s := G 0) ((hmem _).2 ⟨0, hpos, subset_rfl⟩) (by rw [hcard 0 hpos]; ring) fun t ht => ?_
    obtain ⟨i, hi, hsub⟩ := (hmem t).1 ht
    have := Finset.card_le_card hsub
    have := hcard i hi
    omega
  refine ⟨τ.card, G, hpos, hmem, fun i hi => by rw [hcard i hi, hdim]; ring, fun i j hij hj => ?_⟩
  have hi := hij.trans hj
  have hne : e ⟨i, hi⟩ ≠ e ⟨j, hj⟩ := fun h => by
    have := Fin.mk.inj (e.injective h)
    omega
  rw [hG i hi, hG j hj]
  refine ⟨fun h => ?_, i, hij, ?_, e ⟨i, hi⟩, Finset.mem_erase.2 ⟨hne, he _⟩, ?_⟩
  · have : e ⟨i, hi⟩ ∈ τ.erase (e ⟨i, hi⟩) := by rw [h]; exact Finset.mem_erase.2 ⟨hne, he _⟩
    exact Finset.notMem_erase _ _ this
  · rw [hG i hi]; exact Finset.inter_subset_left
  · rw [hG i hi]
    ext v
    simp only [Finset.mem_inter, Finset.mem_erase]
    tauto

/-- A shellable complex is a wedge of spheres of its dimension. -/
theorem wedge {K : Finset (Finset V)} (hK : SHL.Shellable K) :
    ∃ N : ℕ, Nonempty (Realization K ≃ₕ SphereWedge (dim K) N) := by
  obtain ⟨t, C, hS⟩ := hK
  by_cases hd : 0 ≤ dim K
  · exact ⟨_, HXP3T95HW.wedge_from_shelling K t C hS hd⟩
  · have h1 : ∀ s ∈ K, s = ∅ := fun s hs => by
      have := F31.CplxGlue.card_le_dim hs
      exact Finset.card_eq_zero.1 (by omega)
    have h2 : K = {∅} := by
      ext s
      rw [Finset.mem_singleton]
      exact ⟨h1 s, fun h => h ▸ (hS.2.1 _).2 ⟨0, hS.1, Finset.empty_subset _⟩⟩
    refine ⟨0, ?_⟩
    have : IsEmpty (Realization K) := h2 ▸ HXP3T95HW.realization_empty
    have : IsEmpty (SphereWedge (dim K) 0) := by
      unfold SphereWedge sphereWedgeTop
      rw [ite_eq_left (by omega)]
      exact inferInstanceAs (IsEmpty Empty)
    exact HXP3T95HW.empty_homotopyEquiv _ _

end Shell

section Poset
variable {V : Type} [DecidableEq V]

/-- The poset of the nonempty faces. -/
abbrev FP (L : Finset (Finset V)) : Type := {s : Finset V // s ∈ L ∧ s.Nonempty}

noncomputable instance (L : Finset (Finset V)) : Fintype (FP L) :=
  Fintype.subtype (L.filter fun s => s.Nonempty) (by simp)

theorem chains_cx (Q : Type) [PartialOrder Q] [Fintype Q] : IsComplex (chains Q) :=
  ⟨by simp [chains], fun s hs t hts => by
    simp only [chains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs ⊢
    exact hs.mono hts⟩

theorem R_empty {U : Type} [DecidableEq U] {K : Finset (Finset U)} (h : ∀ s ∈ K, s = ∅) : IsEmpty (R K) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨-, s, hs, -, h1⟩ := x.2
  rw [h s hs] at h1
  simp at h1

/-- The barycentric subdivision, up to homotopy: a complex and the order complex of its nonempty faces. -/
theorem subdiv {L : Finset (Finset V)} (hL : IsComplex L) : Nonempty (R L ≃ₕ R (chains (FP L))) := by
  classical
  by_cases hne : Nonempty (FP L)
  · let g : Finset V → FP L := fun s => if h : s ∈ L ∧ s.Nonempty then ⟨s, h⟩ else hne.some
    have hg : ∀ s (h : s ∈ L ∧ s.Nonempty), g s = ⟨s, h⟩ := fun s h => dite_eq_left h
    refine fibre hL (g := g) (fun σ τ hst hτ hσ => ?_) fun q => ?_
    · rw [hg σ ⟨hL.2 τ hτ σ hst, hσ⟩, hg τ ⟨hτ, hσ.mono hst⟩]
      exact hst
    · obtain ⟨v, hv⟩ := q.2.2
      have e : below L g q = q.1.powerset := by
        ext s
        rw [mem_below, Finset.mem_powerset]
        constructor
        · rintro ⟨h1, h2⟩
          rcases s.eq_empty_or_nonempty with rfl | h
          · exact Finset.empty_subset _
          · have := h2 h
            rw [hg s ⟨h1, h⟩] at this
            exact this
        · intro h
          have h1 := hL.2 _ q.2.1 s h
          exact ⟨h1, fun h2 => by rw [hg s ⟨h1, h2⟩]; exact h⟩
      rw [e]
      refine cone_contr ⟨by simp, fun s hs t hts => ?_⟩ v fun s hs => ?_
      · rw [Finset.mem_powerset] at hs ⊢; exact hts.trans hs
      · rw [Finset.mem_powerset] at hs ⊢; exact Finset.insert_subset hv hs
  · have h1 : ∀ s ∈ L, s = ∅ := fun s hs => by
      by_contra h
      exact hne ⟨⟨s, hs, Finset.nonempty_iff_ne_empty.2 h⟩⟩
    have h2 : ∀ s ∈ chains (FP L), s = ∅ := fun s _ => by
      by_contra h
      obtain ⟨a, -⟩ := Finset.nonempty_iff_ne_empty.2 h
      exact hne ⟨a⟩
    have := R_empty h1
    have := R_empty h2
    exact HXP3T95HW.empty_homotopyEquiv _ _

/-- The dimensions agree. -/
theorem dim_chains {L : Finset (Finset V)} (hL : IsComplex L) : dim (chains (FP L)) = dim L := by
  classical
  obtain ⟨t, ht, htc⟩ := F31.CplxGlue.exists_card_dim ⟨∅, hL.1⟩
  let e := t.equivFin
  have hmemA : ∀ i : Fin t.card, (t.filter fun v => ∃ h : v ∈ t, e ⟨v, h⟩ ≤ i) ∈ L ∧
      (t.filter fun v => ∃ h : v ∈ t, e ⟨v, h⟩ ≤ i).Nonempty := fun i =>
    ⟨hL.2 t ht _ (Finset.filter_subset _ _), ⟨(e.symm i).1, Finset.mem_filter.2 ⟨(e.symm i).2, (e.symm i).2, by simp⟩⟩⟩
  let A : Fin t.card → FP L := fun i => ⟨_, hmemA i⟩
  have hle : ∀ i j, A i ≤ A j ↔ i ≤ j := by
    intro i j
    constructor
    · intro h
      have h1 : (e.symm i).1 ∈ (A i).1 := Finset.mem_filter.2 ⟨(e.symm i).2, (e.symm i).2, by simp⟩
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 (h h1)
      simpa using h3
    · intro h v hv
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨h1, h2, h3.trans h⟩
  have hinj : Function.Injective A := fun i j h => le_antisymm ((hle i j).1 h.le) ((hle j i).1 h.ge)
  refine F31.CplxGlue.dim_eq_of (s := Finset.univ.image A) ?_ ?_ ?_
  · simp only [chains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    intro a ha b hb _
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    rcases le_total i j with h | h
    · exact Or.inl ((hle i j).2 h)
    · exact Or.inr ((hle j i).2 h)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, htc]
  · intro s hs
    simp only [chains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs
    have h1 : s.card ≤ (Finset.Icc 1 t.card).card := by
      refine Finset.card_le_card_of_injOn (fun a => a.1.card) (fun a _ => ?_) fun a ha b hb hab => ?_
      · have h2 := F31.CplxGlue.card_le_dim a.2.1
        have h3 := Finset.card_pos.2 a.2.2
        simp only [Finset.coe_Icc, Set.mem_Icc]
        omega
      · by_contra hne
        rcases hs ha hb hne with h | h
        · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hab.ge))
        · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le h hab.le).symm)
    rw [Nat.card_Icc] at h1
    omega

end Poset

section Main
variable {V : Type} [LinearOrder V]

/-- An interval of the face poset that is the poset of the nonempty faces of a shellable complex `L`. -/
theorem interval {P : Type} [PartialOrder P] [Fintype P] {L : Finset (Finset V)} (hS : SHL.Shellable L)
    (hL : IsComplex L) (x y : WithBot (WithTop P)) (φ : FP L → WithBot (WithTop P)) (hφ : ∀ a b, φ a ≤ φ b ↔ a ≤ b)
    (hr : ∀ z, (x < z ∧ z < y) ↔ ∃ a, φ a = z) :
    dim (ordInt P x y) = dim L ∧
    Spherical P x y := by
  classical
  have hinj : Function.Injective φ := fun a b h => le_antisymm ((hφ a b).1 h.le) ((hφ b a).1 h.ge)
  have e : ordInt P x y = (chains (FP L)).image fun s => s.image φ := by
    ext s
    simp only [ordInt, chains, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset, Finset.subset_univ]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Finset.univ.filter fun a => φ a ∈ s, fun a ha b hb hab => ?_, ?_⟩
      · have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
        rcases h1 ha' hb' (fun h => hab (hinj h)) with h | h
        · exact Or.inl ((hφ a b).1 h)
        · exact Or.inr ((hφ b a).1 h)
      · ext z
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact (Finset.mem_filter.1 ha).2
        · intro hz
          obtain ⟨a, rfl⟩ := (hr z).1 (h2 z hz)
          exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun a ha b hb hab => ?_, fun z hz => ?_⟩
      · obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        rcases hc ha' hb' (fun h => hab (h ▸ rfl)) with h | h
        · exact Or.inl ((hφ a b).2 h)
        · exact Or.inr ((hφ b a).2 h)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        exact (hr _).2 ⟨a, rfl⟩
  have hd : dim (ordInt P x y) = dim L := by
    rw [← dim_chains hL, e]
    unfold dim
    rw [Finset.sup_image]
    congr 2
    exact Finset.sup_congr rfl fun s _ => Finset.card_image_of_injective s hinj
  refine ⟨hd, ?_⟩
  obtain ⟨N, ⟨w⟩⟩ := wedge hS
  obtain ⟨b⟩ := subdiv hL
  have hcx : IsComplex (ordInt P x y) := by
    refine ⟨by simp [ordInt], fun s hs t hts => ?_⟩
    simp only [ordInt, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.mono hts, fun z hz => hs.2 z (hts hz)⟩
  refine ⟨N, ?_⟩
  rw [hd]
  have h1 := realHomeo hcx
  have h2 : R (ordInt P x y) ≃ₜ R (chains (FP L)) := by
    rw [e]
    exact relabel hinj _
  exact ⟨h1.toHomotopyEquiv.trans (h2.toHomotopyEquiv.trans (b.symm.trans ((realHomeo hL).symm.toHomotopyEquiv.trans w)))⟩

theorem wedge_zero (d : ℤ) (hd : 0 ≤ d) : ContractibleSpace (SphereWedge d 0) := by
  unfold SphereWedge sphereWedgeTop
  rw [ite_eq_right (not_lt.2 hd)]
  have : Subsingleton (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => d.toNat)) := by
    rw [TopCat.sphereWedge_def]
    refine ⟨fun a b => ?_⟩
    have h : ∀ c : TauCeti.WedgeSum (fun i : ULift.{0} (Fin 0) => TopCat.sphereBasepoint.{0} d.toNat), c = TauCeti.WedgeSum.base _ := by
      intro c
      induction c using TauCeti.WedgeSum.ind with
      | base => rfl
      | incl i y => exact i.down.elim0
    exact (h a).trans (h b).symm
  have : Nonempty (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => d.toNat)) := inferInstance
  let u : Unique (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => d.toNat)) :=
    ⟨⟨Nonempty.some inferInstance⟩, fun _ => Subsingleton.elim _ _⟩
  exact (Homeomorph.homeomorphOfUnique (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin 0) => d.toNat)) Unit).contractibleSpace

/-- An interval with a least element. -/
theorem cone' {P : Type} [PartialOrder P] [Fintype P] {_ : DecidableEq (WithBot (WithTop P))} (x y a : WithBot (WithTop P)) (hx : x < a) (hy : a < y)
    (h : ∀ z, x < z → z < y → a ≤ z) :
    ∃ N : ℕ, Nonempty (Realization (ordInt P x y) ≃ₕ SphereWedge (dim (ordInt P x y)) N) := by
  have hcx : IsComplex (ordInt P x y) := by
    refine ⟨by simp [ordInt], fun s hs t hts => ?_⟩
    simp only [ordInt, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨hs.1.mono hts, fun z hz => hs.2 z (hts hz)⟩
  have hv : ∀ s ∈ ordInt P x y, insert a s ∈ ordInt P x y := by
    intro s hs
    simp only [ordInt, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨?_, fun z hz => ?_⟩
    · rw [Finset.coe_insert]
      exact hs.1.insert fun b hb _ => Or.inl (h b (hs.2 b hb).1 (hs.2 b hb).2)
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hx, hy⟩
      · exact hs.2 z hz
  have h1 : ContractibleSpace (R (ordInt P x y)) := cone_contr hcx a hv
  have h2 : ContractibleSpace (Realization (ordInt P x y)) := (realHomeo hcx).contractibleSpace
  have h3 : 0 ≤ dim (ordInt P x y) := by
    have := F31.CplxGlue.card_le_dim (hv ∅ hcx.1)
    simp at this
    exact this
  have h4 := wedge_zero _ h3
  exact ⟨0, ContractibleSpace.hequiv _ _⟩

theorem cone {P : Type} [PartialOrder P] [Fintype P] (x y a : WithBot (WithTop P)) (hx : x < a) (hy : a < y)
    (h : ∀ z, x < z → z < y → a ≤ z) : Spherical P x y := by
  unfold Spherical
  exact cone' x y a hx hy h

/-- An empty interval. -/
theorem emptyW {U : Type} {_ : DecidableEq U} {K : Finset (Finset U)} (h : K = {∅}) :
    ∃ N : ℕ, Nonempty (Realization K ≃ₕ SphereWedge (dim K) N) := by
  subst h
  refine ⟨0, ?_⟩
  have e1 : IsEmpty (Realization ({∅} : Finset (Finset U))) := HXP3T95HW.realization_empty
  have e2 : IsEmpty (SphereWedge (dim ({∅} : Finset (Finset U))) 0) := by
    unfold SphereWedge sphereWedgeTop
    rw [ite_eq_left (by simp [dim])]
    exact inferInstanceAs (IsEmpty Empty)
  exact HXP3T95HW.empty_homotopyEquiv _ _

theorem intFaces {K : Finset (Finset V)} (hK : IsComplex K) : ∀ s t : Faces K, s < t →
    dim (ordInt (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((t : WithTop (Faces K)) : WithBot _)) = (t.1.card : ℤ) - s.1.card - 2 ∧
    Spherical (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((t : WithTop (Faces K)) : WithBot _) := by
  classical
  intro s t hst
  have h1 : s.1 ⊆ t.1 := hst.le
  have h2 : s.1 ≠ t.1 := fun h => hst.ne (Subtype.ext h)
  have hne : (t.1 \ s.1).Nonempty := Finset.sdiff_nonempty.2 fun h => h2 (Finset.Subset.antisymm h1 h)
  have hS' := bdry_shell hne
  have hd : dim (bdry (t.1 \ s.1)) = (t.1.card : ℤ) - s.1.card - 2 := by
    have h3 := Finset.card_sdiff_add_card_eq_card h1
    obtain ⟨v, hv⟩ := hne
    refine F31.CplxGlue.dim_eq_of (s := (t.1 \ s.1).erase v) (mem_bdry.2 ⟨fun h => Finset.notMem_erase v _ (h ▸ hv), Finset.erase_subset _ _⟩) ?_ ?_
    · have := Finset.card_erase_add_one hv
      omega
    · intro r hr
      obtain ⟨h4, h5⟩ := mem_bdry.1 hr
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h5, h4⟩)
      omega
  have hmem : ∀ a : FP (bdry (t.1 \ s.1)), a.1 ∪ s.1 ∈ K := fun a =>
    hK.2 t.1 t.2 _ (Finset.union_subset ((mem_bdry.1 a.2.1).2.trans Finset.sdiff_subset) h1)
  have hdis : ∀ a : FP (bdry (t.1 \ s.1)), Disjoint a.1 s.1 := fun a =>
    Finset.disjoint_of_subset_left (mem_bdry.1 a.2.1).2 Finset.sdiff_disjoint
  have := interval (P := Faces K) hS' (HXSHCMAux.complex_of_shelling hS'.choose_spec.choose_spec)
    ((s : WithTop (Faces K)) : WithBot _) ((t : WithTop (Faces K)) : WithBot _)
    (fun a => (((⟨a.1 ∪ s.1, hmem a⟩ : Faces K) : WithTop (Faces K)) : WithBot _)) (fun a b => ?_) fun z => ?_
  · rwa [hd] at this
  · rw [WithBot.coe_le_coe, WithTop.coe_le_coe]
    constructor
    · intro h v hv
      have h3 : v ∈ b.1 ∪ s.1 := h (Finset.mem_union_left _ hv)
      exact (Finset.mem_union.1 h3).resolve_right fun h4 => Finset.disjoint_left.1 (hdis a) hv h4
    · intro h
      exact Finset.union_subset_union_left h
  · constructor
    · rintro ⟨h3, h4⟩
      induction z using WithBot.recBotCoe with
      | bot => exact absurd h3 (not_lt_bot)
      | coe z =>
        induction z using WithTop.recTopCoe with
        | top => rw [WithBot.coe_lt_coe] at h4; exact absurd h4 not_top_lt
        | coe z =>
          rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe] at h3 h4
          have h5 : s.1 ⊆ z.1 := h3.le
          have h6 : z.1 ⊆ t.1 := h4.le
          refine ⟨⟨z.1 \ s.1, mem_bdry.2 ⟨fun h => h4.ne (Subtype.ext ?_), Finset.sdiff_subset_sdiff h6 subset_rfl⟩,
            Finset.sdiff_nonempty.2 fun h => h3.ne (Subtype.ext (Finset.Subset.antisymm h5 h))⟩, ?_⟩
          · rw [← Finset.sdiff_union_of_subset h5, h, Finset.sdiff_union_of_subset h1]
          · congr 2
            exact Subtype.ext (Finset.sdiff_union_of_subset h5)
    · rintro ⟨a, rfl⟩
      rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
      constructor
      · refine lt_of_le_of_ne (Finset.subset_union_right : s.1 ⊆ a.1 ∪ s.1) fun h => ?_
        obtain ⟨v, hv⟩ := a.2.2
        exact Finset.disjoint_left.1 (hdis a) hv ((congrArg Subtype.val h).symm ▸ Finset.mem_union_left _ hv)
      · refine lt_of_le_of_ne (Finset.union_subset ((mem_bdry.1 a.2.1).2.trans Finset.sdiff_subset) h1 : a.1 ∪ s.1 ⊆ t.1) fun h => ?_
        refine (mem_bdry.1 a.2.1).1 ?_
        have h3 : a.1 ∪ s.1 = t.1 := congrArg Subtype.val h
        have h4 : (a.1 ∪ s.1) \ s.1 = a.1 := Finset.union_sdiff_cancel_right (hdis a)
        rw [h3] at h4
        exact h4.symm

theorem intTop {K : Finset (Finset V)} (hS : SHL.Shellable K) (hK : IsComplex K) : ∀ s : Faces K,
    dim (ordInt (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((⊤ : WithTop (Faces K)) : WithBot _)) = dim K - s.1.card ∧
    Spherical (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((⊤ : WithTop (Faces K)) : WithBot _) := by
  classical
  have hpure : ∀ s : Faces K, dim (link K s.1) = dim K - s.1.card := fun s => by
    have hp : IsPure K := F10.isPure_of_isCM K (SHCM.unitProof_SHCM.{0, 0}.2.1 V K hS)
    exact F31.CplxGlue.dim_link_of_isPure K hK hp s.1 s.2
  intro s
  have hS' := link_shell hS s.2
  have hl : ∀ a : FP (link K s.1), a.1 ∈ K ∧ Disjoint a.1 s.1 ∧ a.1 ∪ s.1 ∈ K := fun a => (F1.Sphere.mem_link K s.1 a.1).1 a.2.1
  have := interval (P := Faces K) hS' (F1.Sphere.isComplex_link K s.1 hK s.2)
    ((s : WithTop (Faces K)) : WithBot _) ((⊤ : WithTop (Faces K)) : WithBot _)
    (fun a => (((⟨a.1 ∪ s.1, (hl a).2.2⟩ : Faces K) : WithTop (Faces K)) : WithBot _)) (fun a b => ?_) fun z => ?_
  · rwa [hpure s] at this
  · rw [WithBot.coe_le_coe, WithTop.coe_le_coe]
    constructor
    · intro h v hv
      have h3 : v ∈ b.1 ∪ s.1 := h (Finset.mem_union_left _ hv)
      exact (Finset.mem_union.1 h3).resolve_right fun h4 => Finset.disjoint_left.1 (hl a).2.1 hv h4
    · intro h
      exact Finset.union_subset_union_left h
  · constructor
    · rintro ⟨h3, h4⟩
      induction z using WithBot.recBotCoe with
      | bot => exact absurd h3 (not_lt_bot)
      | coe z =>
        induction z using WithTop.recTopCoe with
        | top => exact absurd h4 (lt_irrefl _)
        | coe z =>
          rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe] at h3
          have h5 : s.1 ⊆ z.1 := h3.le
          refine ⟨⟨z.1 \ s.1, (F1.Sphere.mem_link K s.1 _).2 ⟨hK.2 _ z.2 _ Finset.sdiff_subset, Finset.sdiff_disjoint, ?_⟩,
            Finset.sdiff_nonempty.2 fun h => h3.ne (Subtype.ext (Finset.Subset.antisymm h5 h))⟩, ?_⟩
          · rw [Finset.sdiff_union_of_subset h5]; exact z.2
          · congr 2
            exact Subtype.ext (Finset.sdiff_union_of_subset h5)
    · rintro ⟨a, rfl⟩
      rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe, WithBot.coe_lt_coe]
      refine ⟨?_, WithTop.coe_lt_top _⟩
      refine lt_of_le_of_ne (Finset.subset_union_right : s.1 ⊆ a.1 ∪ s.1) fun h => ?_
      obtain ⟨v, hv⟩ := a.2.2
      exact Finset.disjoint_left.1 (hl a).2.1 hv ((congrArg Subtype.val h).symm ▸ Finset.mem_union_left _ hv)

/-- The face poset of a shellable complex is homotopy Cohen-Macaulay, with the dimensions of the intervals. -/
theorem hcm {K : Finset (Finset V)} (hS : SHL.Shellable K) : HCM (Faces K) ∧
    (∀ s t : Faces K, s < t → dim (ordInt (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((t : WithTop (Faces K)) : WithBot _)) =
      (t.1.card : ℤ) - s.1.card - 2) ∧
    ∀ s : Faces K, dim (ordInt (Faces K) ((s : WithTop (Faces K)) : WithBot _) ((⊤ : WithTop (Faces K)) : WithBot _)) = dim K - s.1.card := by
  classical
  have hK : IsComplex K := HXSHCMAux.complex_of_shelling hS.choose_spec.choose_spec
  have A := intFaces hK
  have C := intTop hS hK
  refine ⟨fun x y hxy => ?_, fun s t h => (A s t h).1, fun s => (C s).1⟩
  obtain ⟨o, ho⟩ : ∃ o : Faces K, ∀ s : Faces K, o ≤ s := ⟨⟨∅, hK.1⟩, fun s => Finset.empty_subset _⟩
  induction x using WithBot.recBotCoe with
  | bot =>
    by_cases hy : (((o : WithTop (Faces K)) : WithBot (WithTop (Faces K)))) < y
    · refine cone _ y (((o : WithTop (Faces K)) : WithBot (WithTop (Faces K)))) (WithBot.bot_lt_coe _) hy fun z hz _ => ?_
      induction z using WithBot.recBotCoe with
      | bot => exact absurd hz (lt_irrefl _)
      | coe z =>
        rw [WithBot.coe_le_coe]
        induction z using WithTop.recTopCoe with
        | top => exact le_top
        | coe z => exact WithTop.coe_le_coe.2 (ho z)
    · have h1 : ∀ z : WithBot (WithTop (Faces K)), ¬ ((⊥ : WithBot (WithTop (Faces K))) < z ∧ z < y) := by
        rintro z ⟨h1, h2⟩
        induction z using WithBot.recBotCoe with
        | bot => exact absurd h1 (lt_irrefl _)
        | coe z =>
          refine hy (lt_of_le_of_lt ?_ h2)
          rw [WithBot.coe_le_coe]
          induction z using WithTop.recTopCoe with
          | top => exact le_top
          | coe z => exact WithTop.coe_le_coe.2 (ho z)
      have h2 : ordInt (Faces K) ⊥ y = {∅} := by
        ext s
        simp only [ordInt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h3⟩
          exact Finset.eq_empty_of_forall_notMem fun z hz => h1 z (h3 z hz)
        · rintro rfl
          simp
      unfold Spherical
      exact emptyW h2
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy not_lt_bot
      | coe y => rw [WithBot.coe_lt_coe] at hxy; exact absurd hxy not_top_lt
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy not_lt_bot
      | coe y =>
        induction y using WithTop.recTopCoe with
        | top => exact (C x).2
        | coe y =>
          rw [WithBot.coe_lt_coe, WithTop.coe_lt_coe] at hxy
          exact (A x y hxy).2

end Main

end HXP3T95HC

namespace HXP3T95H

open F1 F16 F18 P3T95H

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem main : UNIT_P3T95H := by
  intro Q
  obtain ⟨h1, h2⟩ := P3FLAT.unitProof_P3T95 Q
  refine ⟨fun X hX => ?_, fun u => ⟨(h2 u).2.1, fun K _ => HXP3T95HF.isCMK_of_isCM K (h2 u).2.1⟩,
    fun F hn w => ((P3HT.unitProof_P3P86 Q F).2.2.1 hn).2.2 w |>.2.2.2.2.2⟩
  obtain ⟨hS, hd, hc⟩ := h1 X hX
  have hp := F10.isPure_of_isCM _ hc
  have hd' : F1.dim (P3FLAT.CPFX Q.cs Q.chi X) = (Module.finrank ℝ X : ℤ) - 1 := by omega
  obtain ⟨a, b, c⟩ := HXP3T95HC.hcm hS
  refine ⟨a, hp, hd', hc, fun K _ => HXP3T95HF.isCMK_of_isCM K hc, b, fun s => (c s).trans (by rw [hd']), fun s hs => ?_⟩
  have h3 := HXP3T95HC.wedge (HXP3T95HC.link_shell hS hs)
  rw [F31.CplxGlue.dim_link_of_isPure _ hc.1 hp s hs, hd'] at h3
  exact h3

end HXP3T95H

theorem P3T95H.unitProof_P3T95H : P3T95H.UNIT_P3T95H := HXP3T95H.main
