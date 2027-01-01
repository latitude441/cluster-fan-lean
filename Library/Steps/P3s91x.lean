/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.S9top
public import Library.ThirdParty.TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
public import Library.ThirdParty.TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.CWComplex
public import Library.ThirdParty.TauCeti.Topology.Homotopy.Extension.Collapse
public import Library.ThirdParty.PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Library.Steps.P3s91
public import Library.Steps.P1l34
public import Library.Steps.P1t23c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3S9X

open F16 S91
open scoped ContinuousMap

open Classical in
/-- Theorem 9.1 of the earlier paper on the shellability of reflection-fixed complexes for a face `f₀` of full size in `Φ_π⁺`; no premise. -/
def UNIT_S91X : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (∃ β ∈ positiveRoots cs, CoxeterMatrix.geometricForm M β g < 0) →
    ∀ f0 ∈ gammaC χ, (∀ b ∈ f0, b ∈ S9NC.pOf cs π) → f0.card = PRINTBR.reflLen cs π → ∀ [Fintype (Ig cs χ π g)],
      Nonempty (P7C55S.Realization (S9Top.chains (Ig cs χ π g)) ≃ₕ
        P7C55S.SphereWedge ((d : ℤ) - 2) ((Xi cs χ f0 g).filter fun f => f.card = d).card)

open Classical in
/-- **Theorem 9.1 of the earlier paper on the shellability of reflection-fixed complexes**, with no cited theorem as a premise. `N` is the number of the `f ⊆ Neg` with `|f| = d`, `f ∩ f₀ = ∅`, `f ∪ f₀ ∈ Δ⁺`. -/
def UNIT_THM91X : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs), ∀ π ∈ PRINTBR.NC cs χ, ∀ d : ℕ, d + PRINTBR.reflLen cs π = Fintype.card B → 2 ≤ d →
    ∀ g ∈ PRINTBR.fixSp cs π, (Neg cs g).Nonempty → ∀ f0, IsFacetOf cs χ π f0 → ∀ [Fintype (Ig cs χ π g)],
      Nonempty (P7C55S.Realization (S9Top.chains (Ig cs χ π g)) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2)
        ((gammaC χ).filter fun f => (∀ b ∈ f, b ∈ Neg cs g) ∧ f.card = d ∧ Disjoint f f0 ∧ f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs).card)

open Classical in
/-- **Corollary 9.2 of the earlier paper on the shellability of reflection-fixed complexes**, with no cited theorem as a premise. -/
def UNIT_COR92X : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (K : Set B), ∀ π ∈ PRINTBR.NC cs χ, ∀ (m : W) (d : ℕ), d = Module.finrank ℝ (PRINTBR.fixSp cs π) → 2 ≤ d →
      (∀ v, v ∈ PRINTBR.fixSp cs π ↔ ∀ k ∈ K, CoxeterMatrix.geometricForm M (simpleRoot k) (CoxeterSystem.geometricRepresentation cs m v) = 0) →
      (∀ x ∈ PRINTBR.coset m (PRINTBR.ncPar cs π), cs.length m ≤ cs.length x) → m ≠ 1 → ∀ [Fintype (IP cs χ π (Inv cs m))],
        Nonempty (IP cs χ π (Inv cs m)) ∧
        ∃ N : ℕ, Nonempty (P7C55S.Realization (S9Top.chains (IP cs χ π (Inv cs m))) ≃ₕ P7C55S.SphereWedge ((d : ℤ) - 2) N)

end P3S9X

/-! The lemmas on the pointed sphere, the reindexing of a wedge and the pattern of the collapse map in the next section are adapted from
PaperLib, AlgebraicTopology/SimplicialComplex/ShellableHomotopy.lean (Copyright (c) 2026 The PaperLib contributors; Apache 2.0). Changed: a
subcomplex takes the place of a shelling. -/

/-! Part A: a complex with a contractible subcomplex that misses only faces of dimension `d` is a wedge of `d`-spheres. The lemmas on the
pointed sphere and the pattern of the collapse map are those of PaperLib, ShellableHomotopy.lean (Apache 2.0; private there), restated for a
subcomplex in place of a shelling. -/

namespace Coll

section Lib

open Metric Set Topology
open _root_.AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

/-- Pointed homeomorphism
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₜ TopCat.sphere.{u} d`
sending `TauCeti.spherePole` to `TopCat.sphereBasepoint.{u} d` via Householder reflection in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
private noncomputable def pointedSphereHomeomorph (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₜ TopCat.sphere.{u} d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let hcard : Fintype.card (Fin (d + 1)) = d + 1 := Fintype.card_fin (d + 1)
  let p : E := TauCeti.spherePole hcard
  let b : E := (TopCat.sphereBasepoint.{u} d).down
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (p - b))ᗮ
  exact (R.toHomeomorph.subtype fun x ↦ by simp).trans Homeomorph.ulift.symm

private lemma pointedSphereHomeomorph_pole (d : ℕ) :
    pointedSphereHomeomorph.{u} d
      ⟨TauCeti.spherePole (Fintype.card_fin (d + 1)),
        TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))⟩ =
      TopCat.sphereBasepoint.{u} d := by
  apply ULift.ext
  apply Subtype.ext
  change Submodule.reflection
      (ℝ ∙ (TauCeti.spherePole (Fintype.card_fin (d + 1)) -
        ((TopCat.sphereBasepoint.{u} d).down : EuclideanSpace ℝ (Fin (d + 1)))))ᗮ
      (TauCeti.spherePole (Fintype.card_fin (d + 1))) =
    ((TopCat.sphereBasepoint.{u} d).down : EuclideanSpace ℝ (Fin (d + 1)))
  refine Submodule.reflection_sub ?_
  rw [mem_sphere_zero_iff_norm.mp (TauCeti.spherePole_mem_sphere (Fintype.card_fin (d + 1))),
    mem_sphere_zero_iff_norm.mp (TopCat.sphereBasepoint.{u} d).down.2]

private lemma pointedSphereHomeomorph_eq_basepoint_iff {d : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1} :
    pointedSphereHomeomorph.{u} d x = TopCat.sphereBasepoint.{u} d ↔
      (x : EuclideanSpace ℝ (Fin (d + 1))) = TauCeti.spherePole (Fintype.card_fin (d + 1)) := by
  rw [← pointedSphereHomeomorph_pole.{u} d, (pointedSphereHomeomorph.{u} d).injective.eq_iff,
    Subtype.ext_iff]

/-- Top-cell characteristic map `Fin d → ℝ` into `TopCat.sphere.{u} d` sending `ball 0 1`
bijectively onto `(TopCat.sphere.{u} d) \ {TopCat.sphereBasepoint.{u} d}` and collapsing
`sphere 0 1` to `TopCat.sphereBasepoint.{u} d`. -/
private noncomputable def pointedSphereCellMap (d : ℕ) (y : Fin d → ℝ) : TopCat.sphere.{u} d :=
  pointedSphereHomeomorph.{u} d
    ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) y,
      TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y⟩

private lemma continuousOn_pointedSphereCellMap (d : ℕ) :
    ContinuousOn (pointedSphereCellMap.{u} d) (closedBall (0 : Fin d → ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (pointedSphereHomeomorph.{u} d).continuous.comp
    ((TauCeti.continuousOn_sphereTopCellMap (Fintype.card_fin (d + 1))).domRestrict.subtype_mk
      fun y ↦ TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y.1)

private lemma pointedSphereCellMap_of_mem_sphere {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ sphere (0 : Fin d → ℝ) 1) :
    pointedSphereCellMap.{u} d y = TopCat.sphereBasepoint.{u} d := by
  rw [pointedSphereCellMap, pointedSphereHomeomorph_eq_basepoint_iff]
  exact TauCeti.sphereTopCellMap_apply_of_norm_eq_one (Fintype.card_fin (d + 1))
    (mem_sphere_zero_iff_norm.mp hy)

private lemma pointedSphereCellMap_ne_basepoint_of_mem_ball {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ ball (0 : Fin d → ℝ) 1) :
    pointedSphereCellMap.{u} d y ≠ TopCat.sphereBasepoint.{u} d := by
  rw [pointedSphereCellMap, ne_eq, pointedSphereHomeomorph_eq_basepoint_iff]
  have hsrc : y ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  have htgt := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_source hsrc
  rw [TauCeti.sphereTopCellMap_target] at htgt
  exact htgt.2

private lemma injOn_pointedSphereCellMap_ball (d : ℕ) :
    InjOn (pointedSphereCellMap.{u} d) (ball (0 : Fin d → ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have h1 := Subtype.ext_iff.mp ((pointedSphereHomeomorph.{u} d).injective heq)
  have hs₁ : y₁ ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  have hs₂ : y₂ ∈ (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).source := by
    rwa [TauCeti.sphereTopCellMap_source]
  exact (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).injOn hs₁ hs₂ h1

private lemma exists_mem_ball_pointedSphereCellMap_eq {d : ℕ} {z : TopCat.sphere.{u} d}
    (hz : z ≠ TopCat.sphereBasepoint.{u} d) :
    ∃ y ∈ ball (0 : Fin d → ℝ) 1, pointedSphereCellMap.{u} d y = z := by
  let s := (pointedSphereHomeomorph.{u} d).symm z
  have hs_ne : (s : EuclideanSpace ℝ (Fin (d + 1))) ≠
      TauCeti.spherePole (Fintype.card_fin (d + 1)) := by
    intro hp
    apply hz
    rw [← (pointedSphereHomeomorph.{u} d).apply_symm_apply z]
    exact pointedSphereHomeomorph_eq_basepoint_iff.mpr hp
  have hs_tgt : (s : EuclideanSpace ℝ (Fin (d + 1))) ∈
      (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
    rw [TauCeti.sphereTopCellMap_target]
    exact ⟨s.2, hs_ne⟩
  have hmem_src := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_target hs_tgt
  rw [TauCeti.sphereTopCellMap_source] at hmem_src
  refine ⟨(TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm s.1, hmem_src, ?_⟩
  rw [pointedSphereCellMap]
  have hright := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).right_inv hs_tgt
  have hsub : (⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))
        ((TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm s.1),
      TauCeti.sphereTopCellMap_mem_sphere _ _⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = s := Subtype.ext hright
  rw [hsub]
  exact (pointedSphereHomeomorph.{u} d).apply_symm_apply z

/-- Reindexing homeomorphism for `TopCat.sphereWedge` across universes along an equivalence
`J₁ ≃ J₂` of constant dimension `d`. -/
private noncomputable def sphereWedgeReindexHomeomorph {J₁ : Type u} {J₂ : Type v}
    (e : J₁ ≃ J₂) (d : ℕ) :
    TopCat.sphereWedge.{u} (fun _ : J₁ ↦ d) ≃ₜ TopCat.sphereWedge.{v} (fun _ : J₂ ↦ d) :=
  let b₁ : J₁ → TopCat.sphere.{u} d := fun _ ↦ TopCat.sphereBasepoint.{u} d
  let b₂ : J₂ → TopCat.sphere.{v} d := fun _ ↦ TopCat.sphereBasepoint.{v} d
  let sEquiv : TopCat.sphere.{u} d ≃ₜ TopCat.sphere.{v} d :=
    Homeomorph.ulift.trans Homeomorph.ulift.symm
  have hs_base : sEquiv (TopCat.sphereBasepoint.{u} d) = TopCat.sphereBasepoint.{v} d := by
    rw [TopCat.sphereBasepoint_def, TopCat.sphereBasepoint_def]
    rfl
  have hs_symm_base :
      sEquiv.symm (TopCat.sphereBasepoint.{v} d) = TopCat.sphereBasepoint.{u} d := by
    rw [← hs_base]
    exact sEquiv.symm_apply_apply _
  let fwd : C(TauCeti.WedgeSum b₁, TauCeti.WedgeSum b₂) :=
    TauCeti.WedgeSum.lift
      (fun i ↦ (TauCeti.WedgeSum.incl b₂ (e i)).comp
        (sEquiv : C(TopCat.sphere.{u} d, TopCat.sphere.{v} d)))
      (TauCeti.WedgeSum.base b₂)
      (fun i ↦ by dsimp; rw [hs_base, TauCeti.WedgeSum.incl_apply_self])
  let bwd : C(TauCeti.WedgeSum b₂, TauCeti.WedgeSum b₁) :=
    TauCeti.WedgeSum.lift
      (fun j ↦ (TauCeti.WedgeSum.incl b₁ (e.symm j)).comp
        (sEquiv.symm : C(TopCat.sphere.{v} d, TopCat.sphere.{u} d)))
      (TauCeti.WedgeSum.base b₁)
      (fun j ↦ by dsimp; rw [hs_symm_base, TauCeti.WedgeSum.incl_apply_self])
  { toFun := fwd
    invFun := bwd
    left_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl i z =>
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply,
          TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, Equiv.symm_apply_apply]
        exact congrArg _ (sEquiv.symm_apply_apply z)
    right_inv := fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.lift_base, TauCeti.WedgeSum.lift_base]
      | incl j z =>
        rw [TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply,
          TauCeti.WedgeSum.lift_incl, ContinuousMap.comp_apply, Equiv.apply_symm_apply]
        exact congrArg _ (sEquiv.apply_symm_apply z)
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

variable {ι : Type} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι) {d : ℕ}

/-- The faces outside `L`. -/
abbrev Out : Type := {s : Finset ι // s ∈ K ∧ s ∉ L}

variable {K L}

/-- The cell of a face outside `L`. -/
def outCell (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (j : Out K L) : RealizationCell K d := ⟨⟨j.1, j.2.1⟩, h1 j.1 j.2.1 j.2.2⟩

open Classical in
/-- The collapse of `L` to the base point of the wedge. -/
noncomputable def colFun (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (x : K.Realization) :
    TauCeti.WedgeSum (fun _ : Out K L ↦ TopCat.sphereBasepoint.{0} d) :=
  if hx : x.1.support ∈ L then TauCeti.WedgeSum.base _
  else TauCeti.WedgeSum.incl (fun _ : Out K L ↦ TopCat.sphereBasepoint.{0} d) ⟨x.1.support, support_mem K x, hx⟩
    (pointedSphereCellMap.{0} d ((outCell h1 ⟨x.1.support, support_mem K x, hx⟩).characteristicMap.symm x))

theorem colFun_mem (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) {x : K.Realization} (hx : x.1.support ∈ L) :
    colFun h1 x = TauCeti.WedgeSum.base _ := by
  unfold colFun; exact dite_eq_left hx

theorem supp_ball (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (j : Out K L) {y : Fin d → ℝ} (hy : y ∈ ball 0 1) :
    ((outCell h1 j).characteristicMap y).1.support = j.1 := by
  have hysrc : y ∈ (outCell h1 j).characteristicMap.source := by rwa [RealizationCell.characteristicMap_source]
  have hmem := (outCell h1 j).characteristicMap.map_source hysrc
  rwa [RealizationCell.characteristicMap_target, mem_ofPred_eq] at hmem

theorem colFun_ball (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (j : Out K L) {y : Fin d → ℝ} (hy : y ∈ ball 0 1) :
    colFun h1 ((outCell h1 j).characteristicMap y) =
      TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{0} d) j (pointedSphereCellMap.{0} d y) := by
  have hysrc : y ∈ (outCell h1 j).characteristicMap.source := by rwa [RealizationCell.characteristicMap_source]
  have hs := supp_ball h1 j hy
  have hn : ((outCell h1 j).characteristicMap y).1.support ∉ L := by rw [hs]; exact j.2.2
  have hj : (⟨_, support_mem K _, hn⟩ : Out K L) = j := Subtype.ext hs
  unfold colFun
  rw [dite_eq_right hn]
  rw [hj, (outCell h1 j).characteristicMap.left_inv hysrc]

theorem colFun_closed (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (h2 : ∀ s ∈ K, s ∉ L → ∀ t : Finset ι, t.Nonempty → t ⊂ s → t ∈ L)
    (j : Out K L) {y : Fin d → ℝ} (hy : y ∈ closedBall 0 1) :
    colFun h1 ((outCell h1 j).characteristicMap y) =
      TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{0} d) j (pointedSphereCellMap.{0} d y) := by
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with hlt | heq
  · exact colFun_ball h1 j (mem_ball_zero_iff.mpr hlt)
  · have hysph : y ∈ sphere (0 : Fin d → ℝ) 1 := mem_sphere_zero_iff_norm.mpr heq
    have hssub : ((outCell h1 j).characteristicMap y).1.support ⊂ j.1 := by
      change ((outCell h1 j).characteristicMap y).1.support ⊂ (outCell h1 j).1.1
      have himg : (outCell h1 j).characteristicMap y ∈ (outCell h1 j).characteristicMap '' sphere 0 1 := ⟨y, hysph, rfl⟩
      simpa only [RealizationCell.image_characteristicMap_sphere, mem_ofPred_eq] using himg
    have hne : ((outCell h1 j).characteristicMap y).1.support.Nonempty := K.isRelLowerSet_faces.prop_of_mem (support_mem K _)
    rw [colFun_mem h1 (h2 _ j.2.1 j.2.2 _ hne hssub), pointedSphereCellMap_of_mem_sphere hysph, TauCeti.WedgeSum.incl_apply_self]

theorem colFun_cont (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (h2 : ∀ s ∈ K, s ∉ L → ∀ t : Finset ι, t.Nonempty → t ⊂ s → t ∈ L) :
    Continuous (colFun h1) := by
  classical
  let _ : CWComplex (univ : Set K.Realization) := realizationCWComplex K
  rw [← (Homeomorph.Set.univ K.Realization).comp_continuous_iff']
  refine TauCeti.continuous_complex_iff
    (C := (univ : Set K.Realization)) (D := (∅ : Set K.Realization)).mpr ⟨fun n c ↦ ?_, continuous_of_discreteTopology⟩
  let rc : RealizationCell K n := realizationCellEquiv K n c
  rw [((realizationCellEquiv K n).symm_apply_apply c).symm]
  by_cases hrcL : rc.1.1 ∈ L
  · have hconst : (fun y : closedBall (0 : Fin n → ℝ) 1 ↦
        colFun h1 (RelCWComplex.map (C := (univ : Set K.Realization)) n ((realizationCellEquiv K n).symm rc) y)) =
        fun _ ↦ TauCeti.WedgeSum.base _ := by
      funext y
      rw [map_realizationCellEquiv_symm]
      refine colFun_mem h1 ?_
      have hsub : (rc.characteristicMap y).1.support ⊆ rc.1.1 := by
        have himg : rc.characteristicMap y ∈ rc.characteristicMap '' closedBall 0 1 := ⟨y, y.2, rfl⟩
        simpa only [RealizationCell.image_characteristicMap_closedBall, mem_ofPred_eq] using himg
      exact (L.isRelLowerSet_faces hrcL).2 hsub (K.isRelLowerSet_faces.prop_of_mem (support_mem K _))
    change Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦
      colFun h1 (RelCWComplex.map (C := (univ : Set K.Realization)) n ((realizationCellEquiv K n).symm rc) y)
    rw [hconst]
    exact continuous_const
  · have hnd : n = d := by
      have hc1 := rc.2
      have hc2 := h1 _ rc.1.2 hrcL
      omega
    subst hnd
    let j : Out K L := ⟨rc.1.1, rc.1.2, hrcL⟩
    have hrc : rc = outCell h1 j := rfl
    change Continuous fun y : closedBall (0 : Fin n → ℝ) 1 ↦
      colFun h1 (RelCWComplex.map (C := (univ : Set K.Realization)) n ((realizationCellEquiv K n).symm rc) y)
    have hfun_eq : (fun y : closedBall (0 : Fin n → ℝ) 1 ↦
        colFun h1 (RelCWComplex.map (C := (univ : Set K.Realization)) n ((realizationCellEquiv K n).symm rc) y)) =
        fun y : closedBall (0 : Fin n → ℝ) 1 ↦
          TauCeti.WedgeSum.incl (fun _ ↦ TopCat.sphereBasepoint.{0} n) j (pointedSphereCellMap.{0} n y.1) := by
      funext y
      rw [map_realizationCellEquiv_symm, hrc]
      exact colFun_closed h1 h2 j y.2
    rw [hfun_eq]
    exact (TauCeti.WedgeSum.incl _ j).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pointedSphereCellMap.{0} n))

theorem colFun_surj (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (hne : ∃ x : K.Realization, x.1.support ∈ L) : Function.Surjective (colFun h1) := fun w ↦ by
  obtain ⟨a, ha⟩ := hne
  induction w using TauCeti.WedgeSum.ind with
  | base => exact ⟨a, colFun_mem h1 ha⟩
  | incl j z =>
    by_cases hz : z = TopCat.sphereBasepoint.{0} d
    · subst hz
      rw [TauCeti.WedgeSum.incl_apply_self]
      exact ⟨a, colFun_mem h1 ha⟩
    · obtain ⟨y, hy, he⟩ := exists_mem_ball_pointedSphereCellMap_eq.{0} hz
      exact ⟨_, by rw [colFun_ball h1 j hy, he]⟩

theorem repr_out (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) {x : K.Realization} (hx : x.1.support ∉ L) :
    ∃ (j : Out K L) (y : Fin d → ℝ), y ∈ ball 0 1 ∧ (outCell h1 j).characteristicMap y = x := by
  let j : Out K L := ⟨x.1.support, support_mem K x, hx⟩
  have hxt : x ∈ (outCell h1 j).characteristicMap.target := by
    rw [RealizationCell.characteristicMap_target, mem_ofPred_eq]; rfl
  refine ⟨j, (outCell h1 j).characteristicMap.symm x, ?_, (outCell h1 j).characteristicMap.right_inv hxt⟩
  rw [← RealizationCell.characteristicMap_source (outCell h1 j)]
  exact (outCell h1 j).characteristicMap.map_target hxt

theorem colFun_fiber (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1) (x₁ x₂ : K.Realization) :
    colFun h1 x₁ = colFun h1 x₂ ↔ x₁ = x₂ ∨ x₁ ∈ ({x : K.Realization | x.1.support ∈ L}) ∧ x₂ ∈ ({x : K.Realization | x.1.support ∈ L}) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hx₁ : x₁.1.support ∈ L
    · by_cases hx₂ : x₂.1.support ∈ L
      · exact Or.inr ⟨hx₁, hx₂⟩
      · obtain ⟨j₂, y₂, hy₂, rfl⟩ := repr_out h1 hx₂
        rw [colFun_mem h1 hx₁, colFun_ball h1 j₂ hy₂, eq_comm, TauCeti.WedgeSum.incl_eq_base_iff] at heq
        exact absurd heq (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₂)
    · obtain ⟨j₁, y₁, hy₁, rfl⟩ := repr_out h1 hx₁
      by_cases hx₂ : x₂.1.support ∈ L
      · rw [colFun_ball h1 j₁ hy₁, colFun_mem h1 hx₂, TauCeti.WedgeSum.incl_eq_base_iff] at heq
        exact absurd heq (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₁)
      · obtain ⟨j₂, y₂, hy₂, rfl⟩ := repr_out h1 hx₂
        rw [colFun_ball h1 j₁ hy₁, colFun_ball h1 j₂ hy₂, TauCeti.WedgeSum.incl_eq_incl_iff] at heq
        rcases heq with ⟨hb₁, _⟩ | hsig
        · exact absurd hb₁ (pointedSphereCellMap_ne_basepoint_of_mem_ball hy₁)
        · obtain ⟨rfl, hz⟩ := Sigma.mk.inj hsig
          exact Or.inl (congrArg _ (injOn_pointedSphereCellMap_ball.{0} d hy₁ hy₂ (eq_of_heq hz)))
  · rintro (rfl | ⟨hx₁, hx₂⟩)
    · rfl
    · rw [colFun_mem h1 hx₁, colFun_mem h1 hx₂]

/-- **A complex is a wedge of the faces outside a contractible subcomplex**, if these faces have one dimension `d` and their proper faces are inside. -/
theorem wedge_lib [Finite ι] (hL : L ≤ K.toPreAbstractSimplicialComplex) (h1 : ∀ s ∈ K, s ∉ L → s.card = d + 1)
    (h2 : ∀ s ∈ K, s ∉ L → ∀ t : Finset ι, t.Nonempty → t ⊂ s → t ∈ L) (hc : ContractibleSpace ({x : K.Realization | x.1.support ∈ L} : Set K.Realization)) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{0} (fun _ : Out K L ↦ d)) := by
  obtain ⟨⟨a, ha⟩⟩ : Nonempty ({x : K.Realization | x.1.support ∈ L} : Set K.Realization) := inferInstance
  have hHEP : TauCeti.HasHomotopyExtensionProperty ({x : K.Realization | x.1.support ∈ L} : Set K.Realization) := S9Top.hep_lib K L hL
  have _ : ∀ _ : Out K L, T2Space (TopCat.sphere.{0} d) := fun _ ↦ TauCeti.t2Space_diskBoundary.{0} (d + 1)
  have hq := colFun_cont h1 h2
  let qMap : C(K.Realization, TopCat.sphereWedge.{0} (fun _ : Out K L ↦ d)) := ⟨colFun h1, hq⟩
  exact ⟨TauCeti.HasHomotopyExtensionProperty.collapseHomotopyEquiv hHEP (q := qMap)
    (hq.isClosedMap.isQuotientMap hq (colFun_surj h1 ⟨a, ha⟩)) (colFun_fiber h1)⟩

end Lib

section Fin

open Finset F1 Topology S9Top
open scoped ContinuousMap

variable {V : Type} [DecidableEq V]

/-- **Gluing.** `K = D ∪ S` with `S` and `D ∩ S` contractible: then `D` and `K` have the same homotopy type. -/
theorem glue {K D S : Finset (Finset V)} (hK : IsComplex K) (hD : IsComplex D) (hS : IsComplex S) (hDK : D ⊆ K) (hSK : S ⊆ K)
    (hcov : ∀ s ∈ K, s ∈ D ∨ s ∈ S) (cS : ContractibleSpace (R S)) (cL : ContractibleSpace (R (D ∩ S))) : Nonempty (R K ≃ₕ R D) := by
  classical
  have hLk : IsComplex (D ∩ S) := ⟨Finset.mem_inter.2 ⟨hD.1, hS.1⟩, fun s hs t hts =>
    Finset.mem_inter.2 ⟨hD.2 s (Finset.mem_inter.1 hs).1 t hts, hS.2 s (Finset.mem_inter.1 hs).2 t hts⟩⟩
  obtain ⟨⟨p, hp⟩⟩ : Nonempty (R (D ∩ S)) := (inferInstance : Nonempty _)
  have hLD : D ∩ S ⊆ D := Finset.inter_subset_left
  have hLS : D ∩ S ⊆ S := Finset.inter_subset_right
  let A : Set (R K) := {x | x.1 ∈ P5C511S.Realization S}
  let A' : Set (R D) := {x | x.1 ∈ P5C511S.Realization (D ∩ S)}
  have cA : ContractibleSpace A := (subHomeo hSK).contractibleSpace
  have cA' : ContractibleSpace A' := (subHomeo hLD).contractibleSpace
  have hA : TauCeti.HasHomotopyExtensionProperty A := hep hK hS hSK
  have hA' : TauCeti.HasHomotopyExtensionProperty A' := hep hD hLk hLD
  let T : Setoid (R K) :=
    { r := fun x y => x = y ∨ x ∈ A ∧ y ∈ A
      iseqv := ⟨fun x => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm, fun {x y z} h1 h2 => by
        rcases h1 with rfl | h1
        · exact h2
        · rcases h2 with rfl | h2
          · exact Or.inr h1
          · exact Or.inr ⟨h1.1, h2.2⟩⟩ }
  let q : C(R K, Quotient T) := ⟨Quotient.mk T, continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqA : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A := fun x y => Quotient.eq (r := T)
  let j : C(R D, R K) := ⟨fun x => ⟨x.1, R_mono hDK x.2⟩, by fun_prop⟩
  have hjA : ∀ x, j x ∈ A ↔ x ∈ A' := by
    intro x
    change x.1 ∈ P5C511S.Realization S ↔ x.1 ∈ P5C511S.Realization (D ∩ S)
    refine ⟨fun h => ?_, fun h => R_mono hLS h⟩
    obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hS _).1 h
    obtain ⟨-, s', hs', hz', -⟩ := (mem_R_iff hD _).1 x.2
    have e : s = s' := by ext a; rw [← hz, ← hz']
    exact (mem_R_iff hLk _).2 ⟨h0, s, Finset.mem_inter.2 ⟨e ▸ hs', hs⟩, hz, h1⟩
  have hjinj : Function.Injective j := fun x y h => Subtype.ext (congrArg (fun z : R K => z.1) h)
  have cD := R_compact hD
  let q' : C(R D, Quotient T) := q.comp j
  have hsurj : Function.Surjective q' := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    by_cases hx : x ∈ A
    · exact ⟨⟨p, R_mono hLD hp⟩, (hqA _ _).2 (Or.inr ⟨(hjA _).2 hp, hx⟩)⟩
    · obtain ⟨h0, s, hs, hz, h1⟩ := (mem_R_iff hK _).1 x.2
      have hsD : s ∈ D := (hcov s hs).resolve_right fun h => hx ((mem_R_iff hS _).2 ⟨h0, s, h, hz, h1⟩)
      exact ⟨⟨x.1, (mem_R_iff hD _).2 ⟨h0, s, hsD, hz, h1⟩⟩, rfl⟩
  have hclosed : IsClosedMap q' := by
    intro C hC
    rw [← hq.isClosed_preimage]
    have hjC : IsClosed (j '' C) := (hC.isCompact.image j.continuous).isClosed
    have hAc : IsClosed A := R_closed hK hS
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

/-- **Elementary collapse** of the face `σ` through its free face `σ \ {v}`. -/
theorem collapse {K : Finset (Finset V)} (hK : IsComplex K) {σ : Finset V} (hσ : σ ∈ K) {v : V} (hv : v ∈ σ) (hne : (σ.erase v).Nonempty)
    (hfree : ∀ s ∈ K, σ.erase v ⊆ s → s = σ.erase v ∨ s = σ) :
    IsComplex ((K.erase σ).erase (σ.erase v)) ∧ Nonempty (R K ≃ₕ R ((K.erase σ).erase (σ.erase v))) := by
  classical
  set τ := σ.erase v with hτ
  have hvτ : v ∉ τ := Finset.notMem_erase v σ
  have hτσ : τ ⊆ σ := Finset.erase_subset v σ
  have mD : ∀ s, s ∈ (K.erase σ).erase τ ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ K := fun s => by rw [Finset.mem_erase, Finset.mem_erase]
  have hD : IsComplex ((K.erase σ).erase τ) := by
    refine ⟨(mD _).2 ⟨fun h => ?_, fun h => ?_, hK.1⟩, fun s hs t hts => ?_⟩
    · rw [← h] at hne; exact Finset.not_nonempty_empty hne
    · rw [← h] at hv; exact Finset.notMem_empty v hv
    · obtain ⟨a1, a2, a3⟩ := (mD s).1 hs
      refine (mD t).2 ⟨?_, ?_, hK.2 s a3 t hts⟩
      · rintro rfl; exact (hfree s a3 hts).elim a1 a2
      · rintro rfl; exact (hfree s a3 (hτσ.trans hts)).elim a1 a2
  refine ⟨hD, ?_⟩
  have hS : IsComplex σ.powerset := ⟨Finset.empty_mem_powerset σ, fun s hs t hts => Finset.mem_powerset.2 (hts.trans (Finset.mem_powerset.1 hs))⟩
  have hLk : IsComplex ((K.erase σ).erase τ ∩ σ.powerset) := ⟨Finset.mem_inter.2 ⟨hD.1, hS.1⟩, fun s hs t hts =>
    Finset.mem_inter.2 ⟨hD.2 s (Finset.mem_inter.1 hs).1 t hts, hS.2 s (Finset.mem_inter.1 hs).2 t hts⟩⟩
  refine glue hK hD hS (fun s hs => ((mD s).1 hs).2.2) (fun s hs => hK.2 σ hσ s (Finset.mem_powerset.1 hs)) (fun s hs => ?_)
    (cone_contr hS v fun s hs => Finset.mem_powerset.2 (Finset.insert_subset hv (Finset.mem_powerset.1 hs)))
    (cone_contr hLk v fun s hs => ?_)
  · by_cases h1 : s = τ
    · exact Or.inr (Finset.mem_powerset.2 (h1 ▸ hτσ))
    · by_cases h2 : s = σ
      · exact Or.inr (Finset.mem_powerset.2 (h2 ▸ subset_rfl))
      · exact Or.inl ((mD s).2 ⟨h1, h2, hs⟩)
  · obtain ⟨a, b⟩ := Finset.mem_inter.1 hs
    obtain ⟨a1, a2, a3⟩ := (mD s).1 a
    have hsub : insert v s ⊆ σ := Finset.insert_subset hv (Finset.mem_powerset.1 b)
    refine Finset.mem_inter.2 ⟨(mD _).2 ⟨fun h => hvτ (h ▸ Finset.mem_insert_self v s), fun h => ?_, hK.2 σ hσ _ hsub⟩, Finset.mem_powerset.2 hsub⟩
    refine (hfree s a3 fun x hx => ?_).elim a1 a2
    have hx' : x ∈ insert v s := h ▸ hτσ hx
    exact (Finset.mem_insert.1 hx').resolve_left fun e => hvτ (e ▸ hx)

/-- Every nonempty set of faces with `k + 2` vertices has a member with a facet that lies in no other member. -/
def FreeTop (K : Finset (Finset V)) (k : ℕ) : Prop :=
  ∀ F ⊆ K, F.Nonempty → (∀ s ∈ F, s.card = k + 2) → ∃ σ ∈ F, ∃ v ∈ σ, ∀ σ' ∈ F, σ.erase v ⊆ σ' → σ' = σ

/-- A contractible complex of dimension at most `k + 1` with `FreeTop` contains a contractible complex of dimension at most `k` that misses as
many faces of dimension `k` as there are faces of dimension `k + 1`. -/
theorem tree (k N : ℕ) : ∀ K : Finset (Finset V), IsComplex K → (∀ s ∈ K, s.card ≤ k + 2) → ContractibleSpace (R K) → FreeTop K k →
    (K.filter fun s => s.card = k + 2).card = N →
      ∃ A ⊆ K, IsComplex A ∧ ContractibleSpace (R A) ∧ (∀ s ∈ A, s.card ≤ k + 1) ∧ (∀ s ∈ K, s.card ≤ k → s ∈ A) ∧
        ((K.filter fun s => s.card ≤ k + 1) \ A).card = N := by
  classical
  induction N with
  | zero =>
    intro K hK hd hc _ hN
    have h : ∀ s ∈ K, s.card ≤ k + 1 := fun s hs => by
      have h1 := hd s hs
      have h2 : s.card ≠ k + 2 := fun h => by
        rw [Finset.card_eq_zero] at hN
        exact Finset.notMem_empty s (hN ▸ Finset.mem_filter.2 ⟨hs, h⟩)
      omega
    refine ⟨K, subset_rfl, hK, hc, h, fun s hs _ => hs, ?_⟩
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.filter_subset _ _
  | succ N ih =>
    intro K hK hd hc hf hN
    obtain ⟨σ, hσ, v, hv, hfr⟩ := hf (K.filter fun s => s.card = k + 2) (Finset.filter_subset _ _) (Finset.card_pos.1 (by omega))
      fun s hs => (Finset.mem_filter.1 hs).2
    obtain ⟨hσK, hσc⟩ := Finset.mem_filter.1 hσ
    have hτc : (σ.erase v).card = k + 1 := by rw [Finset.card_erase_of_mem hv, hσc]; rfl
    have hτK : σ.erase v ∈ K := hK.2 σ hσK _ (Finset.erase_subset v σ)
    have hne : (σ.erase v).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hD, ⟨e⟩⟩ := collapse hK hσK hv hne fun s hs hsub => by
      have h1 := Finset.card_le_card hsub
      have h2 := hd s hs
      by_cases h3 : s.card = k + 2
      · exact Or.inr (hfr s (Finset.mem_filter.2 ⟨hs, h3⟩) hsub)
      · exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have mD : ∀ s, s ∈ (K.erase σ).erase (σ.erase v) ↔ s ≠ σ.erase v ∧ s ≠ σ ∧ s ∈ K := fun s => by rw [Finset.mem_erase, Finset.mem_erase]
    have hDK : (K.erase σ).erase (σ.erase v) ⊆ K := fun s hs => ((mD s).1 hs).2.2
    have hcD : ContractibleSpace (R ((K.erase σ).erase (σ.erase v))) := e.symm.contractibleSpace
    have hN' : (((K.erase σ).erase (σ.erase v)).filter fun s => s.card = k + 2).card = N := by
      have e1 : ((K.erase σ).erase (σ.erase v)).filter (fun s => s.card = k + 2) = (K.filter fun s => s.card = k + 2).erase σ := by
        ext s
        rw [Finset.mem_filter, mD, Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨⟨-, a, b⟩, c⟩; exact ⟨a, b, c⟩
        · rintro ⟨a, b, c⟩; exact ⟨⟨fun h => by rw [h, hτc] at c; omega, a, b⟩, c⟩
      rw [e1, Finset.card_erase_of_mem hσ, hN]; rfl
    obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := ih _ hD (fun s hs => hd s (hDK hs)) hcD (fun F hF => hf F (hF.trans hDK)) hN'
    refine ⟨A, a1.trans hDK, a2, a3, a4, fun s hs hc => a5 s ((mD s).2 ⟨fun h => by rw [h, hτc] at hc; omega, fun h => by rw [h, hσc] at hc; omega, hs⟩) hc, ?_⟩
    have e2 : (K.filter fun s => s.card ≤ k + 1) \ A = insert (σ.erase v) ((((K.erase σ).erase (σ.erase v)).filter fun s => s.card ≤ k + 1) \ A) := by
      ext s
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, mD]
      constructor
      · rintro ⟨⟨b1, b2⟩, b3⟩
        by_cases h : s = σ.erase v
        · exact Or.inl h
        · exact Or.inr ⟨⟨⟨h, fun h' => by rw [h', hσc] at b2; omega, b1⟩, b2⟩, b3⟩
      · rintro (rfl | ⟨⟨⟨-, -, b1⟩, b2⟩, b3⟩)
        · exact ⟨⟨hτK, hτc.le⟩, fun h => ((mD _).1 (a1 h)).1 rfl⟩
        · exact ⟨⟨b1, b2⟩, b3⟩
    rw [e2, Finset.card_insert_of_notMem, a6]
    intro h
    exact ((mD _).1 (Finset.mem_filter.1 (Finset.mem_sdiff.1 h).1).1).1 rfl

/-- A complex with a contractible subcomplex that misses only faces of dimension `k` is a wedge of `k`-spheres. -/
theorem wedge {K A : Finset (Finset V)} (hK : IsComplex K) (hA : IsComplex A) (hAK : A ⊆ K) (hc : ContractibleSpace (R A)) {k : ℕ}
    (hd : ∀ s ∈ K, s.card ≤ k + 1) (hs : ∀ s ∈ K, s.card ≤ k → s ∈ A) : Nonempty (R K ≃ₕ P7C55S.SphereWedge (k : ℤ) (K \ A).card) := by
  classical
  let U := {v // v ∈ K.biUnion id}
  let _ : LinearOrder U := linearOrderOfSTO WellOrderingRel
  let m : Finset U → Finset V := fun s => s.map (Function.Embedding.subtype _)
  let C := P7C55S.complexOf K
  let L' : PreAbstractSimplicialComplex U :=
    { faces := {s | s.Nonempty ∧ m s ∈ A}
      isRelLowerSet_faces := fun s ⟨hs, h⟩ => ⟨hs, fun t hts ht => ⟨ht, hA.2 _ h _ (Finset.map_subset_map.2 hts)⟩⟩ }
  have hmK : ∀ s ∈ C, m s ∈ K := by
    rintro s ⟨-, σ, hσ, h⟩
    refine hK.2 σ hσ _ fun a ha => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ha
    exact h w hw
  have hCm : ∀ s : Finset U, s.Nonempty → m s ∈ K → s ∈ C := fun s hs h => ⟨hs, _, h, fun v hv => Finset.mem_map.2 ⟨v, hv, rfl⟩⟩
  have hL' : L' ≤ C.toPreAbstractSimplicialComplex := fun s ⟨hs, h⟩ => hCm s hs (hAK h)
  have hne : ∀ s ∈ C, s.Nonempty := fun s h => C.isRelLowerSet_faces.prop_of_mem h
  have hsub : ∀ {s : Finset V}, s ∈ K → ∃ t : Finset U, m t = s := fun {s} h =>
    ⟨s.subtype (· ∈ K.biUnion id), by
      change (s.subtype _).map _ = s
      rw [Finset.subtype_map]
      exact Finset.filter_true_of_mem fun a ha => Finset.mem_biUnion.2 ⟨s, h, ha⟩⟩
  have hcard : ∀ s : Finset U, (m s).card = s.card := fun s => Finset.card_map _
  have h1 : ∀ s ∈ C, s ∉ L' → s.card = k + 1 := by
    intro s h hn
    have b1 := hd _ (hmK s h)
    have b2 : ¬ (m s).card ≤ k := fun h' => hn ⟨hne s h, hs _ (hmK s h) h'⟩
    rw [hcard] at b1 b2
    omega
  have h2 : ∀ s ∈ C, s ∉ L' → ∀ t : Finset U, t.Nonempty → t ⊂ s → t ∈ L' := by
    intro s h hn t ht hts
    refine ⟨ht, hs _ (hK.2 _ (hmK s h) _ (Finset.map_subset_map.2 hts.1)) ?_⟩
    have := Finset.card_lt_card hts
    rw [h1 s h hn] at this
    rw [hcard]; omega
  -- the part of the realization in `A`
  have hx : ∀ y : P7C55S.Realization K, S9Top.realHomeo hK y ∈ ({x : R K | x.1 ∈ P5C511S.Realization A} : Set (R K)) ↔ y.val.support ∈ L' := by
    intro y
    change crd K y ∈ P5C511S.Realization A ↔ y.val.support ∈ L'
    rw [mem_R_iff hA]
    have hx := (mem_R_iff hK _).1 (realHomeo hK y).2
    rw [realHomeo_val] at hx
    obtain ⟨h0, s, hs, hz, h1⟩ := hx
    have hsupp : m y.val.support = s := by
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
      refine ⟨hne _ (AbstractSimplicialComplex.support_mem _ y), ?_⟩
      rw [hsupp, ← this]
      exact hs'
    · rintro ⟨-, h2⟩
      rw [hsupp] at h2
      exact ⟨h0, s, h2, hz, h1⟩
  have hcontr : ContractibleSpace ({x : C.Realization | x.1.support ∈ L'} : Set C.Realization) :=
    (((realHomeo hK).subtype (p := fun y : P7C55S.Realization K => y.val.support ∈ L')
      (q := fun x : R K => x.1 ∈ P5C511S.Realization A) fun y => (hx y).symm).trans (subHomeo hAK)).contractibleSpace
  obtain ⟨e⟩ := wedge_lib hL' h1 h2 hcontr
  -- the faces outside `A`
  let g : Out C L' → {s // s ∈ K \ A} := fun s => ⟨m s.1, Finset.mem_sdiff.2 ⟨hmK _ s.2.1, fun h => s.2.2 ⟨hne _ s.2.1, h⟩⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro s t h
      exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
    · rintro ⟨s, h⟩
      obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 h
      obtain ⟨t, rfl⟩ := hsub b1
      have ht : t.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact b2 hA.1
      exact ⟨⟨t, hCm t ht b1, fun h => b2 h.2⟩, rfl⟩
  let e2 : Out C L' ≃ ULift.{0} (Fin (K \ A).card) := (Equiv.ofBijective g hg).trans ((K \ A).equivFin.trans Equiv.ulift.symm)
  have hz : ¬ (k : ℤ) < 0 := by omega
  unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
  rw [ite_eq_right hz]
  exact ⟨(realHomeo hK).symm.toHomotopyEquiv.trans (e.trans (sphereWedgeReindexHomeomorph.{0, 0} e2 k).toHomotopyEquiv)⟩

theorem skeleton {K : Finset (Finset V)} {k : ℕ} (hK : IsComplex K) (hd : ∀ s ∈ K, s.card ≤ k + 2) (hc : ContractibleSpace (R K)) (hf : FreeTop K k) :
    Nonempty (R (K.filter fun s => s.card ≤ k + 1) ≃ₕ P7C55S.SphereWedge (k : ℤ) (K.filter fun s => s.card = k + 2).card) := by
  classical
  obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := tree k _ K hK hd hc hf rfl
  have hsk : IsComplex (K.filter fun s => s.card ≤ k + 1) := ⟨Finset.mem_filter.2 ⟨hK.1, by simp⟩, fun s hs t ht =>
    Finset.mem_filter.2 ⟨hK.2 s (Finset.mem_filter.1 hs).1 t ht, (Finset.card_le_card ht).trans (Finset.mem_filter.1 hs).2⟩⟩
  rw [← a6]
  exact wedge hsk a2 (fun s hs => Finset.mem_filter.2 ⟨a1 hs, a4 s hs⟩) a3 (fun s hs => (Finset.mem_filter.1 hs).2)
    fun s hs => a5 s (Finset.mem_filter.1 hs).1

end Fin

end Coll

/-! The complex `Ξ_c` of Theorem 9.1 collapses in its top dimension. -/

namespace XiF

open F16 S91 P1OD3

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "yy" => yM χ false
local notation "LL" => HXF2AAux.lamL χ true

theorem yM_eq (x : B →₀ ℝ) : yy x = LL x := by
  rw [HXF2AAux.lamL_apply, HXE1Aux.lamP_true]; simp [yM]

theorem wall_spec {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) {a : B →₀ ℝ} (ha : a ∈ C) :
    wallR cs yy C a ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → Bf M (wallR cs yy C a) (yy b) = 0 :=
  Classical.epsilon_spec (p := fun r : B →₀ ℝ => r ∈ positiveRoots cs ∧ ∀ b ∈ C, b ≠ a → Bf M r (yy b) = 0)
    (HXP1L34Aux.cluster_wall_exists χ hC ha)

theorem expand {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B) (u : B →₀ ℝ) :
    ∃ t : (B →₀ ℝ) → ℝ, u = ∑ b ∈ C, t b • yy b := by
  classical
  have li := HXP1L34Aux.face_independent χ hC
  have hs : Submodule.span ℝ (Set.range fun a : C => yy a.1) = ⊤ := by
    apply li.span_eq_top_of_card_eq_finrank'
    rw [Fintype.card_coe, Module.finrank_finsupp_self, hc]
  have hu : u ∈ Submodule.span ℝ (Set.range fun a : C => yy a.1) := by rw [hs]; exact Submodule.mem_top
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
  refine ⟨fun b => if h : b ∈ C then c ⟨b, h⟩ else 0, ?_⟩
  rw [← h, ← Finset.sum_attach C]
  exact Finset.sum_congr rfl fun b _ => by simp

theorem wall_nz {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B) {a : B →₀ ℝ} (ha : a ∈ C) :
    Bf M (wallR cs yy C a) (yy a) ≠ 0 := by
  intro h0
  obtain ⟨h1, h2⟩ := wall_spec cs χ hC ha
  obtain ⟨t, ht⟩ := expand cs χ hC hc (wallR cs yy C a)
  have h3 := S9NC.form_root cs h1.1
  nth_rw 2 [ht] at h3
  rw [map_sum, Finset.sum_eq_zero] at h3
  · exact zero_ne_one h3
  · intro b hb
    rw [map_smul]
    by_cases e : b = a
    · rw [e, h0, smul_zero]
    · rw [h2 b hb e, smul_zero]

omit [Finite W] in
theorem sign_cases (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : wallSign cs yy C a = 1 ∨ wallSign cs yy C a = -1 := by
  unfold wallSign; split_ifs <;> simp

omit [Finite W] in
theorem sign_pos {C : Finset (B →₀ ℝ)} {a : B →₀ ℝ} (h : wallSign cs yy C a = 1) : 0 < Bf M (wallR cs yy C a) (yy a) := by
  unfold wallSign at h
  by_contra hn
  rw [ite_eq_right hn] at h
  norm_num at h

theorem sign_neg {C : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B) {a : B →₀ ℝ} (ha : a ∈ C)
    (h : wallSign cs yy C a = -1) : Bf M (wallR cs yy C a) (yy a) < 0 := by
  refine lt_of_le_of_ne (not_lt.1 fun hn => ?_) (wall_nz cs χ hC hc ha)
  unfold wallSign at h
  rw [ite_eq_left hn] at h
  norm_num at h

open Classical in
/-- The two clusters at a common ridge have opposite signs there. -/
theorem flip {C C' : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B) (hC' : C' ∈ gammaC χ) (hc' : C'.card = Fintype.card B)
    {a : B →₀ ℝ} (ha : a ∈ C) (hs : C.erase a ⊆ C') (hne : C' ≠ C) :
    ∃ a' ∈ C', C.erase a = C'.erase a' ∧ wallSign cs yy C a ≠ wallSign cs yy C' a' := by
  have h1 : (C' \ C.erase a).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs, Finset.card_erase_of_mem ha, hc, hc']
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  obtain ⟨a', ha'⟩ := Finset.card_eq_one.1 h1
  have m : ∀ x, x ∈ C' ∧ x ∉ C.erase a ↔ x = a' := fun x => by rw [← Finset.mem_sdiff, ha', Finset.mem_singleton]
  obtain ⟨m1, m2⟩ := (m a').2 rfl
  refine ⟨a', m1, ?_, fun he => hne ?_⟩
  · ext x
    rw [Finset.mem_erase (s := C')]
    constructor
    · exact fun h => ⟨fun e => m2 (e ▸ h), hs h⟩
    · rintro ⟨h2, h3⟩
      by_contra h4
      exact h2 ((m x).1 ⟨h3, h4⟩)
  · have hE : C.erase a ∈ gammaC χ := (gammaC_isComplex cs χ).2 C hC _ (Finset.erase_subset a C)
    obtain ⟨A, -, hu⟩ := (P1L34.unitProof_P1L34 B W M cs χ (C.erase a) hE _ (sign_cases cs χ C a)).1
    have e1 := hu C ⟨⟨hC, hc⟩, Finset.erase_subset a C, fun b hb hn => by
      have : b = a := by_contra fun h => hn (Finset.mem_erase.2 ⟨h, hb⟩)
      rw [this]⟩
    have e2 := hu C' ⟨⟨hC', hc'⟩, hs, fun b hb hn => by rw [(m b).1 ⟨hb, hn⟩]; exact he.symm⟩
    rw [e1, e2]

open Classical in
/-- **`Ξ_c` collapses in its top dimension**: each nonempty set of faces with `d = k + 2` roots has a member with a facet in no other member. -/
theorem free {f0 : Finset (B →₀ ℝ)} {g : B →₀ ℝ} {k : ℕ} (hf0 : f0 ∈ gammaC χ) (h0 : ∀ b ∈ f0, Bf M b g = 0)
    (hk : f0.card + (k + 2) = Fintype.card B) : Coll.FreeTop (Xi cs χ f0 g) k := by
  intro F hF hne hcard
  by_contra hcon
  push Not at hcon
  have hX : ∀ σ ∈ F, σ ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ σ, Bf M b g < 0 := fun σ hσ =>
    ⟨((S9NC.mem_Xi cs χ).1 (hF hσ)).2.1, fun b hb => (((S9NC.mem_Xi cs χ).1 (hF hσ)).2.2 b hb).2⟩
  have hdis : ∀ σ ∈ F, ∀ b ∈ σ, b ∉ f0 := fun σ hσ b hb hb0 => by
    have := (hX σ hσ).2 b hb
    rw [h0 b hb0] at this; exact lt_irrefl _ this
  have hc : ∀ σ ∈ F, (σ ∪ f0).card = Fintype.card B := fun σ hσ => by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 (hdis σ hσ)), hcard σ hσ, ← hk, add_comm]
  have step : ∀ σ ∈ F, ∀ v ∈ σ, ∃ τ ∈ F, (wallSign cs yy (σ ∪ f0) v = 1 → P1T23C.DB cs χ (σ ∪ f0) (τ ∪ f0)) ∧
      (wallSign cs yy (σ ∪ f0) v = -1 → P1T23C.DB cs χ (τ ∪ f0) (σ ∪ f0)) := by
    intro σ hσ v hv
    obtain ⟨τ, hτ, hs, hn⟩ := hcon σ hσ v hv
    have hv' : v ∈ σ ∪ f0 := Finset.mem_union_left _ hv
    have hsub : (σ ∪ f0).erase v ⊆ τ ∪ f0 := fun x hx => by
      obtain ⟨x1, x2⟩ := Finset.mem_erase.1 hx
      rcases Finset.mem_union.1 x2 with h | h
      · exact Finset.mem_union_left _ (hs (Finset.mem_erase.2 ⟨x1, h⟩))
      · exact Finset.mem_union_right _ h
    have hne' : τ ∪ f0 ≠ σ ∪ f0 := fun e => hn (by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_union.1 (e ▸ Finset.mem_union_left f0 hx)).resolve_right (hdis τ hτ x hx)
      · intro hx
        exact (Finset.mem_union.1 (e.symm ▸ Finset.mem_union_left f0 hx)).resolve_right (hdis σ hσ x hx))
    obtain ⟨a', ha', he, hsg⟩ := flip cs χ (hX σ hσ).1 (hc σ hσ) (hX τ hτ).1 (hc τ hτ) hv' hsub hne'
    refine ⟨τ, hτ, fun h => ?_, fun h => ?_⟩
    · exact ⟨⟨(hX σ hσ).1, hc σ hσ⟩, ⟨(hX τ hτ).1, hc τ hτ⟩, hne'.symm, v, hv', a', ha', he, h,
        (sign_cases cs χ _ a').resolve_left fun h' => hsg (h.trans h'.symm)⟩
    · exact ⟨⟨(hX τ hτ).1, hc τ hτ⟩, ⟨(hX σ hσ).1, hc σ hσ⟩, hne', a', ha', v, hv', he.symm,
        (sign_cases cs χ _ a').resolve_right fun h' => hsg (h.trans h'.symm), h⟩
  -- the first and the last cluster
  have hacyc := P1T23C.unitProof_P1T23C B W M cs χ
  let R : {σ // σ ∈ F} → {σ // σ ∈ F} → Prop := fun σ τ => Relation.TransGen (P1T23C.DB cs χ) (σ.1 ∪ f0) (τ.1 ∪ f0)
  have wf1 : WellFounded R := by
    have _ : IsTrans _ R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have _ : Std.Irrefl R := ⟨fun σ h => hacyc _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl R
  have wf2 : WellFounded (Function.swap R) := by
    have _ : IsTrans _ (Function.swap R) := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
    have _ : Std.Irrefl (Function.swap R) := ⟨fun σ h => hacyc _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨σ0, hσ0⟩ := hne
  obtain ⟨⟨σm, hm⟩, -, hmin⟩ := wf1.has_min Set.univ ⟨⟨σ0, hσ0⟩, trivial⟩
  obtain ⟨⟨σp, hp⟩, -, hmax⟩ := wf2.has_min Set.univ ⟨⟨σ0, hσ0⟩, trivial⟩
  have sm : ∀ v ∈ σm, wallSign cs yy (σm ∪ f0) v = 1 := fun v hv => by
    obtain ⟨τ, hτ, -, h2⟩ := step σm hm v hv
    exact (sign_cases cs χ _ v).resolve_right fun h => hmin ⟨τ, hτ⟩ trivial (Relation.TransGen.single (h2 h))
  have sp : ∀ v ∈ σp, wallSign cs yy (σp ∪ f0) v = -1 := fun v hv => by
    obtain ⟨τ, hτ, h1, -⟩ := step σp hp v hv
    exact (sign_cases cs χ _ v).resolve_left fun h => hmax ⟨τ, hτ⟩ trivial (Relation.TransGen.single (h1 h))
  have inσ : ∀ {σ : Finset (B →₀ ℝ)} {a : B →₀ ℝ}, a ∈ σ ∪ f0 → a ∉ f0 → a ∈ σ := fun h hn => (Finset.mem_union.1 h).resolve_right hn
  have Pm := (P1L34.unitProof_P1L34 B W M cs χ f0 hf0 1 (Or.inl rfl)).2 (σm ∪ f0) ⟨(hX σm hm).1, hc σm hm⟩ Finset.subset_union_right
    fun a ha hn => sm a (inσ ha hn)
  have Pp := (P1L34.unitProof_P1L34 B W M cs χ f0 hf0 (-1) (Or.inr rfl)).2 (σp ∪ f0) ⟨(hX σp hp).1, hc σp hp⟩ Finset.subset_union_right
    fun a ha hn => sp a (inσ ha hn)
  -- both clusters have the same wall roots
  have same : ∀ j ∈ σm, ∃ j' ∈ σp, wallR cs yy (σp ∪ f0) j' = wallR cs yy (σm ∪ f0) j := by
    intro j hj
    have h1 : wallR cs yy (σm ∪ f0) j ∈ PiY cs yy f0 := by
      rw [← Pm]
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hj, hdis σm hm j hj⟩, rfl⟩)
    rw [← Pp] at h1
    obtain ⟨j', h2, h3⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 h2
    exact ⟨j', inσ h4 h5, h3⟩
  obtain ⟨v, hv⟩ : σm.Nonempty := Finset.card_pos.1 (by rw [hcard σm hm]; omega)
  obtain ⟨v', hv', hr⟩ := same v hv
  have mv : ∀ {j}, j ∈ σm → j ∈ σm ∪ f0 := fun h => Finset.mem_union_left _ h
  have mv' : ∀ {j}, j ∈ σp → j ∈ σp ∪ f0 := fun h => Finset.mem_union_left _ h
  have hpos := sign_pos cs χ (sm v hv)
  have hneg := sign_neg cs χ (hX σp hp).1 (hc σp hp) (mv' hv') (sp v' hv')
  rw [hr] at hneg
  set p := Bf M (wallR cs yy (σm ∪ f0) v) (yy v) with hpdef
  set q := Bf M (wallR cs yy (σm ∪ f0) v) (yy v') with hqdef
  let c : ℝ := p / (-q)
  have hc0 : 0 < c := div_pos hpos (neg_pos.2 hneg)
  have hy : yy (v + c • v') = yy v + c • yy v' := by simp only [yM_eq, map_add, map_smul]
  have key : ∀ j ∈ σm, Bf M (wallR cs yy (σm ∪ f0) j) (yy (v + c • v')) = 0 := by
    intro j hj
    rw [hy, map_add, map_smul, smul_eq_mul]
    by_cases e : j = v
    · rw [e, ← hpdef, ← hqdef]
      change p + p / (-q) * q = 0
      rw [div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hneg.ne]; ring
    · obtain ⟨j', hj', hr'⟩ := same j hj
      have e' : j' ≠ v' := by
        rintro rfl
        have h1 : wallR cs yy (σm ∪ f0) j = wallR cs yy (σm ∪ f0) v := hr'.symm.trans hr
        have h2 := (wall_spec cs χ (hX σm hm).1 (mv hv)).2 j (mv hj) e
        rw [← h1] at h2
        exact wall_nz cs χ (hX σm hm).1 (hc σm hm) (mv hj) h2
      rw [(wall_spec cs χ (hX σm hm).1 (mv hj)).2 v (mv hv) (Ne.symm e), ← hr',
        (wall_spec cs χ (hX σp hp).1 (mv' hj')).2 v' (mv' hv') (Ne.symm e'), mul_zero, add_zero]
  obtain ⟨t, ht⟩ := expand cs χ (hX σm hm).1 (hc σm hm) (yy (v + c • v'))
  have hz : ∀ j ∈ σm, t j = 0 := by
    intro j hj
    have h1 := key j hj
    rw [ht, map_sum, Finset.sum_eq_single j] at h1
    · rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (wall_nz cs χ (hX σm hm).1 (hc σm hm) (mv hj))
    · intro b hb hbj
      rw [map_smul, (wall_spec cs χ (hX σm hm).1 (mv hj)).2 b hb hbj, smul_zero]
    · exact fun h => absurd (mv hj) h
  have hsum : yy (v + c • v') = ∑ b ∈ f0, t b • yy b := by
    rw [ht]
    refine (Finset.sum_subset Finset.subset_union_right fun b hb hn => ?_).symm
    rw [hz b (inσ hb hn), zero_smul]
  have hvec : v + c • v' = ∑ b ∈ f0, t b • b := by
    have h1 : LL (v + c • v' - ∑ b ∈ f0, t b • b) = 0 := by
      rw [map_sub, map_sum, sub_eq_zero, ← yM_eq, hsum]
      exact Finset.sum_congr rfl fun b _ => by rw [yM_eq, map_smul]
    exact sub_eq_zero.1 (HXF2AAux.lamL_inj χ true _ h1)
  have h1 : Bf M (v + c • v') g = 0 := by
    rw [hvec, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun b hb => by rw [map_smul, LinearMap.smul_apply, h0 b hb, smul_zero]
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 := (hX σm hm).2 v hv
  have h3 := mul_neg_of_pos_of_neg hc0 ((hX σp hp).2 v' hv')
  linarith

end XiF

namespace P3S9X

open F16 S91 S9NC
open scoped ContinuousMap

local notation "Bf" => CoxeterMatrix.geometricForm
local notation "ρ" => CoxeterSystem.geometricRepresentation

theorem unitProof_S91X : UNIT_S91X := by
  classical
  intro B W _ M _ _ cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 hf0π hcard inst
  obtain ⟨h1, h2, h3, ⟨e⟩⟩ := unitProof_S91A B W M cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 hf0π hcard
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨e2⟩ := Coll.skeleton h1 (fun s hs => (h2 s hs).1) h3 (XiF.free cs χ hf0 (fun b hb => (hf0π b hb).2 g hg) (by omega))
  have e3 := S9Top.realHomeo (chains_cx (Ig cs χ π g))
  have hz : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
  rw [hz]
  exact ⟨e3.toHomotopyEquiv.trans (e.trans e2)⟩

theorem unitProof_THM91X : UNIT_THM91X := by
  classical
  intro B W _ M _ _ cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0 inst
  have h := unitProof_S91X B W M cs hirr χ π hπ d hd hd2 g hg hneg f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)
  have e : (Xi cs χ f0 g).filter (fun f => f.card = d) =
      (gammaC χ).filter fun f => (∀ b ∈ f, b ∈ Neg cs g) ∧ f.card = d ∧ Disjoint f f0 ∧ f ∪ f0 ∈ gammaC χ ∧ ∀ b ∈ f ∪ f0, b ∈ positiveRoots cs := by
    ext f
    rw [Finset.mem_filter, mem_Xi, Finset.mem_filter]
    constructor
    · rintro ⟨⟨b1, b2, b3⟩, b4⟩
      refine ⟨b1, b3, b4, Finset.disjoint_left.2 fun v hv hv' => ?_, b2, fun b hb => (Finset.mem_union.1 hb).elim (fun h => (b3 b h).1) fun h => (hf0.1.2 b h).1⟩
      have := (b3 v hv).2
      rw [(hf0.1.2 v hv').2 g hg] at this
      exact lt_irrefl _ this
    · rintro ⟨b1, b2, b3, -, b5, -⟩
      exact ⟨⟨b1, b5, b2⟩, b3⟩
  rw [← e]
  exact h

theorem unitProof_COR92X : UNIT_COR92X := by
  classical
  intro B W _ M _ _ cs hirr χ K π hπ m d hd hd2 hX hm hm1 inst
  -- a point of `X_K` that is positive at the other simple roots
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have hω' : ∀ i j, Bf M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω
  let y : B →₀ ℝ := ∑ i, if i ∈ K then 0 else ω i
  have hy : ∀ j, Bf M (simpleRoot j) y = if j ∈ K then 0 else 1 := by
    intro j
    change Bf M (simpleRoot j) (∑ i, if i ∈ K then 0 else ω i) = _
    rw [map_sum, Finset.sum_eq_single j]
    · split_ifs with h
      · simp
      · rw [hω' j j, ite_eq_left rfl]
    · intro i _ hi
      split_ifs with h
      · simp
      · rw [hω' i j, ite_eq_right fun e => hi e.symm]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hexp : ∀ u v : B →₀ ℝ, Bf M u v = ∑ i, u i * Bf M (simpleRoot i) v := by
    intro u v
    have e : u = ∑ i, u i • simpleRoot i := by
      ext j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · simp [simpleRoot]
      · intro i _ hi; simp [simpleRoot, Finsupp.single_eq_of_ne hi.symm]
      · simp
    conv_lhs => rw [e]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  set g := ρ cs m⁻¹ y with hgdef
  have hgF : g ∈ PRINTBR.fixSp cs π := (hX g).2 fun k hk => by rw [hgdef, rho_inv', hy, ite_eq_left hk]
  have hval : ∀ β, Bf M β g = Bf M (ρ cs m β) y := fun β => by
    rw [← form_rho cs m β g, hgdef, rho_inv']
  have hset : Neg cs g = Inv cs m := by
    ext β
    refine and_congr_right fun hβ => ?_
    rw [hval]
    have hr := rho_roots cs m hβ.1
    constructor
    · intro hlt
      refine ⟨(F16.Glue.neg_mem_roots_iff cs _).2 hr, ?_⟩
      rcases (F9.Glue.root_nonneg_or_nonpos cs _ hr).1 with a | a
      · exfalso
        rw [hexp] at hlt
        refine absurd hlt (not_lt.2 (Finset.sum_nonneg fun i _ => mul_nonneg (a i) ?_))
        rw [hy]; split_ifs <;> norm_num
      · exact fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (a j)
    · intro hn
      have hterm : ∀ i ∈ (Finset.univ : Finset B), ρ cs m β i * Bf M (simpleRoot i) y ≤ 0 := fun i _ => by
        have h1 := hn.2 i
        rw [Finsupp.neg_apply] at h1
        refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
        rw [hy]; split_ifs <;> norm_num
      refine lt_of_le_of_ne (by rw [hexp]; exact Finset.sum_nonpos hterm) fun h0 => ?_
      rw [hexp] at h0
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).1 h0
      -- then `β ∈ Φ_π`, against the minimal length of `m`
      have hβπ : ∀ v ∈ PRINTBR.fixSp cs π, Bf M β v = 0 := by
        intro v hv
        rw [← form_rho cs m, hexp]
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hk : i ∈ K
        · rw [(hX v).1 hv i hk, mul_zero]
        · have := hz i hi
          rw [hy, ite_eq_right hk, mul_one] at this
          rw [this, zero_mul]
      obtain ⟨t, ht⟩ := exists_refl cs hβ.1
      have hpos := pos_of_len cs hβ ht m (hm _ ⟨t, fun v hv => by rw [mf, refl_apply cs ht, hβπ v hv]; simp, rfl⟩)
      have h1 := form_root cs hr
      have : ρ cs m β = 0 := by
        ext i
        have c1 := hpos i
        have c2 := hn.2 i
        rw [Finsupp.neg_apply] at c2
        exact le_antisymm (neg_nonneg.1 c2) c1
      rw [this] at h1
      simp at h1
  have hnegne : (Neg cs g).Nonempty := by
    rw [hset]
    -- a right descent of `m`
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hm1
    have h1 := F9.Glue.nonpos_of_length_gt cs m i hi
    have hs0 : IsNonneg (simpleRoot i : B →₀ ℝ) := fun j => by unfold simpleRoot; rw [Finsupp.single_apply]; split_ifs <;> norm_num
    exact ⟨simpleRoot i, ⟨simple_roots cs i, hs0⟩, (F16.Glue.neg_mem_roots_iff cs _).2 (rho_roots cs m (simple_roots cs i)),
      fun j => by rw [Finsupp.neg_apply]; exact neg_nonneg.2 (h1 j)⟩
  obtain ⟨f0, hf0⟩ := exists_facet cs χ π
  have hdc : d + PRINTBR.reflLen cs π = Fintype.card B := by rw [hd, add_comm]; exact carter cs π
  revert inst
  rw [← hset]
  intro inst
  have hw := unitProof_THM91X B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0
  refine ⟨?_, _, hw⟩
  obtain ⟨-, -, h3, ⟨e⟩⟩ := unitProof_S91A B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  obtain ⟨t⟩ := (inferInstance : Nonempty (S9Top.R (Xi cs χ f0 g)))
  obtain ⟨-, σ, hσ, hz, h1⟩ := t.2
  obtain ⟨v, hv⟩ : σ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
  have hcx := (unitProof_S91A B W M cs hirr χ π hπ d hdc hd2 g hgF hnegne f0 hf0.1.1 hf0.1.2 (facet_card cs χ hirr hπ hf0)).1
  have hvX := hcx.2 σ hσ {v} (Finset.singleton_subset_iff.2 hv)
  let t0 : S9Top.R ((Xi cs χ f0 g).filter fun f => f.card ≤ d - 1) := ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, {v},
    Finset.mem_filter.2 ⟨hvX, by rw [Finset.card_singleton]; omega⟩, fun w hw => ite_eq_right fun h => hw (by simp [h]), by simp⟩
  obtain ⟨-, τ, -, -, h2⟩ := (e.invFun t0).2
  rw [Finset.eq_empty_of_isEmpty τ, Finset.sum_empty] at h2
  exact zero_ne_one h2

end P3S9X
