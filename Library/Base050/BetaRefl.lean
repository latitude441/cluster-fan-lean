/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base050.Basic
public import Library.Base018.Main
public import Library.Base018.OptApi
public import Library.Base016.Main
public import Library.Base016.Opt
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F50

namespace BetaRefl

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Exports

theorem rep_iota_simple {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (j : Fin pres.r) (i : (pres.Q j).B) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota j ((pres.Q j).cs.simple i)) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i))) v) •
        F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)) := by
  rw [hP.1 j i]
  exact F16.Glue.geometricRepresentation_conj_apply cs pres.y (pres.e j i) v

theorem form_beta {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (j : Fin pres.r) (i i' : (pres.Q j).B) :
    F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i'))) =
      -Real.cos (Real.pi / ((pres.Q j).M i i' : ℝ)) := by
  rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_simpleRoot_simpleRoot,
    hP.2.1 j i i']

/-- spanning roots of different factors are orthogonal ((cross) of `hP`: `M = 2`). -/
theorem form_beta_cross {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (j k : Fin pres.r) (hjk : j ≠ k) (i : (pres.Q j).B) (i' : (pres.Q k).B) :
    F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e j i)))
        (F16.CoxeterSystem.geometricRepresentation cs pres.y (F16.simpleRoot (pres.e k i'))) = 0 := by
  rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_simpleRoot_simpleRoot,
    hP.2.2.2.2.1 j k i i' hjk]
  simp

end Exports

end BetaRefl

end F50
