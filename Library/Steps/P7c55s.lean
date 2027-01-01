/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P7c55h
public import Library.Steps.Sg3n
public import Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
import all Library.ThirdParty.PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7C55S

open Finset F1 F16 F18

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

/-- **The earlier paper on parabolic geometry and homology, Corollary "Sphere number and oriented trace"**, all clauses. For every finite irreducible Coxeter
system with a bicolouring (`Q`), `F ∈ {S, SR}` and `w ∈ W`, with `K = K(F, w)`, `r = r_{J_F}(w)`, `N = N_F(w)`:
(wedge) `|K|` is homotopy equivalent to a wedge of `N` spheres of dimension `r - 1`;
(number) `N = |chi~(K)|`; (rank zero) if `r = 0` then `K = {emptyset}` and `N = 1`;
(trace) the vertex permutation `g = F ∘ w` and its induced maps `φ` on reduced rational homology exist, and
`Λ = trace (φ n)` is `(-1)^(n - r) N`, and `(-1)^(p(w) + b(w) + |J'_F|) Λ = N`. -/
def UNIT_P7C55S : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ k : ℕ, (k : ℚ) = SG2.NF Q F w ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (Kfw Q.cs Q.chi F w)) (SphereWedge (SG2.rJ Q F w - 1) k))) ∧
    SG2.NF Q F w = |((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)| ∧
    (SG2.rJ Q F w = 0 → Kfw Q.cs Q.chi F w = {∅} ∧ SG2.NF Q F w = 1) ∧
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
            LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F w) * SG2.NF Q F w ∧
        LTJ.sg (((RHOP.nonreal Q w / 2 : ℕ) : ℤ) + (RHOP.bw Q w : ℤ) + LTJ.nJ' Q F) *
            LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = SG2.NF Q F w

end P7C55S

namespace HXP7C55SAux

open Finset F1 F16 F18 P7C55S

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem abs_sign (d : ℤ) : |LTJ.sg d| = 1 := by
  by_cases h : d % 2 = 0
  · rw [HXLTJAux.sg_congr (b := 0) (by omega), HXLTJAux.sg_zero, abs_one]
  · have hsign : LTJ.sg 1 = -1 := by unfold LTJ.sg; simp
    rw [HXLTJAux.sg_congr (b := 1) (by omega), hsign, abs_neg, abs_one]

theorem number_eq_abs (Q : CoxFactor) (F : Refl) (w : Q.G) :
    SG2.NF Q F w = |((LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℤ) : ℚ)| := by
  have hN : 0 ≤ SG2.NF Q F w := SG3N.unitProof_SG3N.2 Q F w
  calc
    SG2.NF Q F w = |SG2.NF Q F w| := (abs_of_nonneg hN).symm
    _ = _ := by rw [SG2.NF, abs_mul, abs_sign, one_mul]

theorem rank_zero (Q : CoxFactor) (F : Refl) (w : Q.G) (hr : SG2.rJ Q F w = 0) :
    Kfw Q.cs Q.chi F w = {∅} ∧ SG2.NF Q F w = 1 := by
  have hd := HXP7C55HAux.top_degree Q F w
  rw [hr] at hd
  unfold F1.dim at hd
  have hK : Kfw Q.cs Q.chi F w = {∅} := by
    ext σ
    rw [Finset.mem_singleton]
    constructor
    · intro hσ
      have hcard := Finset.le_sup (f := Finset.card) hσ
      exact Finset.card_eq_zero.1 (by omega)
    · rintro rfl
      exact (F16.Kfw_isComplex Q.cs Q.chi F w).1
  refine ⟨hK, ?_⟩
  rw [number_eq_abs, hK]
  norm_num [LCTRE.rchi]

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

/-- The multiplicity is the number of facets of the shelling whose whole boundary is already present. -/
theorem shelling_count (Q : CoxFactor) (F : Refl) (w : Q.G) :
    ∃ (t : ℕ) (C : ℕ → Finset (AtomOf (CPFVtx Q.B))),
      SHL.IsShelling (Kfw Q.cs Q.chi F w) t C ∧
      (LCTRE.Nsph (fun i : Fin t => C i) : ℚ) = SG2.NF Q F w := by
  let K := Kfw Q.cs Q.chi F w
  obtain ⟨t, C, hs⟩ := SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi F w
  obtain ⟨hinj, hcard, hgen, hsh⟩ := HXLTJAux.tre_hyps K t C hs
  have hr : F1.dim K = SG2.rJ Q F w - 1 := HXP7C55HAux.top_degree Q F w
  refine ⟨t, C, hs, ?_⟩
  have hχ := LCTRE.unitProof_TRE (AtomOf (CPFVtx Q.B)) t (fun i : Fin t => C i)
    K (F1.dim K) hs.1 hinj hcard hgen hsh
  change _ = LTJ.sg (SG2.rJ Q F w - 1) * (LCTRE.rchi K : ℚ)
  rw [← hr, hχ, Int.cast_mul, Int.cast_natCast]
  change _ = LTJ.sg (F1.dim K) * (LTJ.sg (F1.dim K) * _)
  rw [← mul_assoc, HXLTJAux.sg_sq, one_mul]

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

theorem wedge (Q : CoxFactor) (F : Refl) (w : Q.G) :
    ∃ k : ℕ, (k : ℚ) = SG2.NF Q F w ∧
      Nonempty (ContinuousMap.HomotopyEquiv (Realization (Kfw Q.cs Q.chi F w))
        (SphereWedge (SG2.rJ Q F w - 1) k)) := by
  by_cases hr : SG2.rJ Q F w = 0
  · obtain ⟨hK, hN⟩ := rank_zero Q F w hr
    refine ⟨1, by rw [hN, Nat.cast_one], ?_⟩
    rw [hK, hr]
    unfold SphereWedge sphereWedgeTop
    rw [ite_eq_left (by omega : (0 : ℤ) - 1 < 0)]
    have : IsEmpty (Realization ({∅} : Finset (Finset (AtomOf (CPFVtx Q.B))))) := realization_empty
    have : IsEmpty ↥(TopCat.of Empty) := inferInstanceAs (IsEmpty Empty)
    exact empty_homotopyEquiv _ _
  · obtain ⟨t, C, hs, hN⟩ := shelling_count Q F w
    have hdegree : F1.dim (Kfw Q.cs Q.chi F w) = SG2.rJ Q F w - 1 := HXP7C55HAux.top_degree Q F w
    have hsize := hs.2.2.1 0 hs.1
    have hd : 0 ≤ F1.dim (Kfw Q.cs Q.chi F w) := by omega
    refine ⟨LCTRE.Nsph (fun i : Fin t => C i), hN, ?_⟩
    rw [← hdegree]
    exact wedge_from_shelling _ t C hs hd

end HXP7C55SAux

theorem P7C55S.unitProof_P7C55S : P7C55S.UNIT_P7C55S := by
  intro Q F w
  obtain ⟨existsPerm, forPerm⟩ := SG2.unitProof_SG2 Q F w
  refine ⟨HXP7C55SAux.wedge Q F w, HXP7C55SAux.number_eq_abs Q F w, HXP7C55SAux.rank_zero Q F w, existsPerm,
    fun g hg => ?_⟩
  obtain ⟨existsInduced, traceFormula⟩ := forPerm g hg
  refine ⟨existsInduced, fun φ hφ => ⟨(traceFormula φ hφ).1, ?_⟩⟩
  have signedTrace := (((SG3N.unitProof_SG3N.1 Q F w).2 g hg).2 φ hφ).1.1
  rw [SG3N.NF_bridge] at signedTrace
  rw [HXLTJAux.sg_add, mul_assoc, mul_comm (LTJ.sg (LTJ.nJ' Q F)), signedTrace,
    ← mul_assoc, HXLTJAux.sg_sq, one_mul]
