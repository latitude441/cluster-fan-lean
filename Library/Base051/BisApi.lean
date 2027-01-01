/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.Basic
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main
public import Library.Base051.BisApiAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace BisApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- every positive eigenvector `z` of `N` (zero diagonal). -/
theorem bis [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hrank : 2 ≤ Fintype.card B)
    (χ : Bicolouring cs) (heven : Even χ.order) (z : B → ℝ) (hz : ∀ i, 0 < z i) (μ : ℝ)
    (hN : ∀ i, ∑ j ∈ Finset.univ.erase i, Real.cos (Real.pi / (M i j : ℝ)) * z j = μ * z i) :
    ∀ x y, x ≠ y → Odd (M x y) → z x ≠ z y := by
  classical
  intro x y hxy hodd hzxy
  have hNz : (F9.cosMatrix M).mulVec z = μ • z := BisApiAux.mulVec_of_sum hN
  have hadj : (F9.coxeterGraph M).Adj x y := by
    rw [F9.coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨hxy, Or.inl ?_⟩
    intro h2
    rw [h2] at hodd
    exact absurd hodd (by decide)
  have hcol : χ.colour x ≠ χ.colour y := F9.Glue.colour_ne_of_adj (F16.Glue.toF9 χ) hadj
  cases hcx : χ.colour x with
  | true =>
    have hcy : χ.colour y = false := by
      cases hcy : χ.colour y with
      | true => rw [hcx, hcy] at hcol; exact absurd rfl hcol
      | false => rfl
    exact BisApiAux.bis9 cs hirr (F16.Glue.toF9 χ) heven hz hNz hcx hcy hodd hzxy
  | false =>
    have hcy : χ.colour y = true := by
      cases hcy : χ.colour y with
      | true => rfl
      | false => rw [hcx, hcy] at hcol; exact absurd rfl hcol
    exact BisApiAux.bis9 cs hirr (F16.Glue.toF9 χ) heven hz hNz hcy hcx (by rwa [M.symmetric]) hzxy.symm

end Exports

end BisApi

end F51
