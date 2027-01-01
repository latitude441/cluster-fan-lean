/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Library.StepsL3s.L3split
public import Library.Steps.P1t23o1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T23O5

/-- the cones cover V. -/
def UNIT_P1T23O5 : Prop := P1T23S.OBL5

end P1T23O5

namespace HXP1T23O5Aux

open HXRF.U22tAux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Expand each component and take the union of the embedded faces. -/
theorem rootExpansion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (x : B →₀ ℝ) :
    ∃ f ∈ F16.gammaC χ, RootRelint3 f x := by
  classical
  obtain ⟨P, hP, _⟩ := component_presentation cs χ
  let part (j : Fin P.r) := Finsupp.equivFunOnFinite.symm (fun i => x (P.e j i))
  choose face hface hexp using fun j => gammaC_positive_expansion3 (P.Q j) (part j)
  let faces (j : Fin P.r) := (face j).image (Finsupp.mapDomain (P.e j))
  let vec (j : Fin P.r) := Finsupp.mapDomain (P.e j) (part j)
  have hsum (s : Finset (Fin P.r)) : RootRelint3 (s.biUnion faces) (∑ j ∈ s, vec j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      exact boundary3_add (boundary3_map (P.e j) (hP.e_inj j) (hexp j)) ih
  refine ⟨_, boundary3_joins cs χ P hP face hface, ?_⟩
  have htotal : ∑ j, vec j = x := by
    ext b
    obtain ⟨j, k, rfl⟩ := hP.cov b
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · change Finsupp.mapDomain (P.e j) (part j) (P.e j k) = _
      rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j)]
      rfl
    · intro l _ hlj
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      have he : (⟨l, i⟩ : Σ s, (P.Q s).B) = ⟨j, k⟩ := hP.inj hi
      exact hlj (congrArg Sigma.fst he)
    · simp
  exact htotal ▸ hsum Finset.univ

end HXP1T23O5Aux

theorem P1T23O5.unitProof_P1T23O5 : P1T23O5.UNIT_P1T23O5 := by
  intro B W _ _ M _ _ cs χ v
  classical
  let x : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i =>
    (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) v) * TWU.epsCol χ i
  obtain ⟨f, hf, c, hc, hx⟩ := HXP1T23O5Aux.rootExpansion cs χ x
  refine ⟨f, hf, c, fun a ha => (hc a ha).le, ?_⟩
  apply LD1Aux.gram_ext cs
  intro j
  let g := F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j)
  have hcoord : ∑ a ∈ f, c a * a j = x j := by
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun z : B →₀ ℝ => z j) hx
  have hpair : 2 * g (∑ a ∈ f, c a • TWU.lamV χ a) = 2 * g v := calc
    _ = ∑ a ∈ f, c a * (2 * g (TWU.lamV χ a)) := by
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ a ∈ f, c a * a j) * TWU.epsCol χ j := by
      simp only [g, LD1Aux.lam_pair cs χ, Finset.sum_mul, mul_assoc]
    _ = 2 * g v := by
      rw [hcoord]
      change (2 * g v * TWU.epsCol χ j) * TWU.epsCol χ j = 2 * g v
      cases h : χ.colour j <;> simp [TWU.epsCol, h]
  change g v = _
  linarith only [hpair]
