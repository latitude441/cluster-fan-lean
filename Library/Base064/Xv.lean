/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Basic
public import Library.Base016.MainOpt
public import Library.Base044.Main
public import Library.Base044.Bridge
public import Library.Base047.Main
public import Library.Base041.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.Xv

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for every finite Coxeter system and every
bicolouring, `v ↦ x_v` is linear ("linear since 1 - c is bijective"), and with `E(v, w) := B(x_v, w)`: -/
theorem xv_algebra [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ v w : B →₀ ℝ, F16.xv χ (v + w) = F16.xv χ v + F16.xv χ w) ∧
      (∀ (s : ℝ) (v : B →₀ ℝ), F16.xv χ (s • v) = s • F16.xv χ v) ∧
      (∀ v w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) w +
          F16.CoxeterMatrix.geometricForm M (F16.xv χ w) v = F16.CoxeterMatrix.geometricForm M v w) ∧
      ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) v = F16.CoxeterMatrix.geometricForm M v v / 2 := by
  have hc := (F16.one_sub_cox_bijective cs χ).2
  have key : ∀ x y : B →₀ ℝ,
      F16.CoxeterMatrix.geometricForm M x
          (y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y) +
        F16.CoxeterMatrix.geometricForm M y
          (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x) =
      F16.CoxeterMatrix.geometricForm M
        (x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)
        (y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y) := by
    intro x y
    simp only [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_geometricRepresentation]
    rw [F16.Glue.geometricForm_comm y x,
      F16.Glue.geometricForm_comm y (F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x)]
    ring
  have hE1 : ∀ v w : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (F16.xv χ v) w +
      F16.CoxeterMatrix.geometricForm M (F16.xv χ w) v = F16.CoxeterMatrix.geometricForm M v w := by
    intro v w
    have h := key (F16.xv χ v) (F16.xv χ w)
    rw [hc v, hc w] at h
    exact h
  refine ⟨F44.Orth.xv_add cs χ, F44.Orth.xv_smul cs χ, hE1, fun v => ?_⟩
  have h := hE1 v v
  linarith

theorem xv_theta (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) :
    (∀ v : Q.B →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain θ v) = Finsupp.mapDomain θ (F16.xv Q.chi v)) ∧
      ∀ v : Q.B →₀ ℝ,
        F16.xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (Finsupp.mapDomain θ v)) =
          -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
            (Finsupp.mapDomain θ (F16.xv Q.chi v)) := by
  have h1 : ∀ v : Q.B →₀ ℝ, F16.xv Q.chi (Finsupp.mapDomain θ v) = Finsupp.mapDomain θ (F16.xv Q.chi v) :=
    fun v => ((F47.diag_cpf Q.cs Q.chi θ hθ.1 hθ.2).1 v).symm
  refine ⟨h1, fun v => ?_⟩
  rw [(F44.Bridge.x_comm Q.cs Q.chi (Finsupp.mapDomain θ v)).1, h1]

end Exports

end F64.Xv
