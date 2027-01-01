/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.Basic
public import Library.Base048.Ncc
public import Library.Base048.Levels
public import Library.Base048.Ec
public import Library.Base048.Edge
public import Library.Base048.Fc
public import Library.Base048.Gamma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `M(γ) = V`, so `l(c) = n` and
every reflection is `≤ c`: for finite `W` and every bicolouring, `c = c_b c_w` has reflection length `|B|`, and
every reflection lies in `[1, c]`. -/
theorem ncc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    reflLength cs (χ.prod true * χ.prod false) = Fintype.card B ∧
      ∀ t : W, cs.IsReflection t → absLe cs t (χ.prod true * χ.prod false) := by
  exact Ncc.ncc cs χ

theorem levc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (i : ℕ) (hi : i ≤ χ.order + 1) (a b : B →₀ ℝ) (ha : a ∈ lev χ i) (hb : b ∈ lev χ i) :
    (a ≠ b → F16.CoxeterMatrix.geometricForm M a b = 0) ∧ Commute (rootRefl cs a) (rootRefl cs b) := by
  exact Levels.levc cs χ hL i hi a b ha hb

/-- `μ(τ) = 2 x_τ`: for finite `W`, every bicolouring and roots `σ ≠ ±τ`: `t_τ t_σ ≤_T c` iff `B(x_τ, σ) = 0`. -/
theorem ec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ τ : B →₀ ℝ)
    (hσ : σ ∈ roots cs) (hτ : τ ∈ roots cs) (hne : σ ≠ τ) (hneg : σ ≠ -τ) :
    absLe cs (rootRefl cs τ * rootRefl cs σ) (χ.prod true * χ.prod false) ↔
      F16.CoxeterMatrix.geometricForm M (xv χ τ) σ = 0 := by
  exact Ec.ec cs χ σ τ hσ hτ hne hneg

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lemma_edge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) (a b : B →₀ ℝ) (ha : a ∈ aPos cs)
    (hb : b ∈ aPos cs) (hab : a ≠ b) :
    Compat χ a b ↔ exEdge χ a b := by
  exact Edge.lemma_edge cs hirr χ hL hC1 a b ha hb hab

/-- a subset `f`
of `Φ_{≥-1}` satisfies JV's criterion (`f(h+1) ⋯ f(0) ∈ [1, c]` of length `|f|`) iff it is a clique of the edges of
BW's `EX(γ)`. -/
theorem lemma_fc [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ)
    (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card) ↔
      ∀ a ∈ f, ∀ b ∈ f, a ≠ b → exEdge χ a b := by
  exact Fc.lemma_fc cs χ hL f hf

theorem gammaJV_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hL : LevelsL1 χ) (hC1 : CompatC1 χ) :
    gammaJV χ = gammaC χ := by
  exact Gamma.gamma_of_fc_edge cs χ (fun f hf => Fc.lemma_fc cs χ hL f hf)
    (fun a ha b hb hab => Edge.lemma_edge cs hirr χ hL hC1 a b ha hb hab)

end CORE2

end F48
