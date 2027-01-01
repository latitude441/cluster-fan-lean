/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.E3a
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R0

open F26

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- `(α_j, q) = 0` for every `j ∈ J` (`J` = the colour class `e`). -/
def IsBlockVec {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) : Prop :=
  ∀ j : B, χ.colour j = e → E1.formP M (simpleRoot j) q = 0

/-- `Φ_q = {γ ∈ Φ : (γ, q) = 0}`. -/
def PhiQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ roots cs ∧ E1.formP M γ q = 0}

/-- `Φ_q^+ = Φ_q ∩ Φ^+`. -/
def PhiQpos (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ E1.formP M γ q = 0}

/-- `V_q = span Φ_q`. -/
noncomputable def VQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (PhiQ cs q)

/-- `N(q) = {γ > 0 : (γ, q) < 0}`. -/
def NQ (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ E1.formP M γ q < 0}

/-- the cone `C_0 = {Σ_J t_j α_j : all t_j ≥ 0}`. -/
def C0 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) : Set (B →₀ ℝ) :=
  {v | ∃ t : B → ℝ, (∀ j, 0 ≤ t j) ∧
    v = ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = e), t j • simpleRoot j}

/-- a free face is a cluster face `S` with `F S = S` that contains no `-α_j`, `j ∈ J`. -/
def IsFree [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Prop :=
  S ∈ F16.gammaC (Glue.toF16 χ) ∧
    E3A.Flab (Glue.toF16 χ) e '' (S : Set (B →₀ ℝ)) = (S : Set (B →₀ ℝ)) ∧
    ∀ j : B, χ.colour j = e → -simpleRoot j ∉ S

end Defs

end R0
