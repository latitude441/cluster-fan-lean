/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base070.Main
public import Library.Base070.ParaSet
public import Library.Base070.ConjFix
public import Library.Base070.Flat

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F70

open F1 F16

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` and every set `U` of vectors, the pointwise stabiliser of `U` acts simply
transitively on the positive systems of `Φ_U = {β ∈ Φ : B(β, x) = 0 for all x ∈ U}`. -/
theorem stab_posSys_simply_transitive_set [Fintype B] [Finite W] (cs : CoxeterSystem M W) (U : Set (B →₀ ℝ))
    (y y' : B →₀ ℝ)
    (hy : ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β y ≠ 0)
    (hy' : ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
      F16.CoxeterMatrix.geometricForm M β y' ≠ 0) :
    ∃! g : W, (∀ x ∈ U, F16.CoxeterSystem.geometricRepresentation cs g x = x) ∧
      ∀ β ∈ F16.roots cs, (∀ x ∈ U, F16.CoxeterMatrix.geometricForm M β x = 0) →
        (0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g β) y' ↔
          0 < F16.CoxeterMatrix.geometricForm M β y) := by
  exact F70.ParaSet.stab_posSys_simply_transitive_set cs U y y' hy hy'

theorem cap_conj_fix [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j))
    (ψ : B →₀ ℝ)
    (hψT : F16.CoxeterSystem.geometricRepresentation cs
        ((Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0).noncommProd cs.simple
          (fun i hi j hj _ => χ.comm i j
            ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
              (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm))) ψ = ψ)
    (hψ1 : F16.CoxeterSystem.geometricRepresentation cs
        (F16.rootRefl cs u *
          (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) *
          F16.rootRefl cs u) ψ = ψ) :
    ∃ h : W, F16.CoxeterSystem.geometricRepresentation cs h ψ = ψ ∧
      F16.CoxeterSystem.geometricRepresentation cs h
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) =
        (Finset.univ.filter fun j => χ.colour j = !b).sum (fun j => u j • F16.simpleRoot j) ∧
      F16.rootRefl cs u *
          (Finset.univ.filter fun j => χ.colour j = b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) *
          F16.rootRefl cs u =
        h * (Finset.univ.filter fun j => χ.colour j = !b ∧ u j ≠ 0).noncommProd cs.simple
            (fun i hi j hj _ => χ.comm i j
              ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
                (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)) * h⁻¹ := by
  exact F70.ConjFix.cap_conj_fix cs χ b u hu hcap ψ hψT hψ1

/-- for a root `u` with the cap
condition that is non-orthogonal to exactly one simple root `α_n` of its colour `b`, the roots orthogonal to `ω_n` and to `u_Y` span
a subspace of dimension `|B| - 2`. -/
theorem top_pivot_flat [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool)
    (ω : B → B →₀ ℝ) (hω : F59.IsFundWt M ω) (u : B →₀ ℝ) (hu : u ∈ F16.roots cs)
    (hcap : F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = b).sum fun j => u j • F16.simpleRoot j) =
      F16.CoxeterMatrix.geometricForm M u
        ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j))
    (n : B) (hn : χ.colour n = b) (hn0 : F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot n) ≠ 0)
    (hsingle : ∀ m : B, χ.colour m = b → m ≠ n → F16.CoxeterMatrix.geometricForm M u (F16.simpleRoot m) = 0) :
    Module.finrank ℝ (Submodule.span ℝ {β | β ∈ F16.roots cs ∧ F16.CoxeterMatrix.geometricForm M β (ω n) = 0 ∧
        F16.CoxeterMatrix.geometricForm M β
          ((Finset.univ.filter fun j => χ.colour j = !b).sum fun j => u j • F16.simpleRoot j) = 0}) =
      Fintype.card B - 2 := by
  exact F70.Flat.top_pivot_flat cs χ b ω hω u hu hcap n hn hn0 hsingle

end OPT

end F70
