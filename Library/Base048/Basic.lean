/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

/-! ## 0. The copied definitions (verbatim) -/

section NewDefs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The reflection length of `w`: the least `k` such that `w` is a product of `k` reflections of `cs`
(Mathlib's `IsReflection`: the conjugates `u s_i u⁻¹` of the simple reflections). The empty product
gives `reflLength cs 1 = 0`. -/
noncomputable def reflLength (cs : CoxeterSystem M W) (w : W) : ℕ :=
  sInf {k : ℕ | ∃ ts : List W, ts.length = k ∧ (∀ t ∈ ts, cs.IsReflection t) ∧ ts.prod = w}

end NewDefs

section L1Def

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a level may be empty, and `R` maps `Π^(i)` onto `Π^((i + 2) mod (h + 2))`. -/
def LevelsL1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ i, i ≤ χ.order + 1 → lev χ i ⊆ (↑(aPos cs) : Set (B →₀ ℝ))) ∧
    (∀ a ∈ aPos cs, ∃! i, i ≤ χ.order + 1 ∧ a ∈ lev χ i) ∧
    ∀ i, i ≤ χ.order + 1 → Rphi χ '' lev χ i = lev χ ((i + 2) % (χ.order + 2))

end L1Def

/-! ## 1. The new definitions -/

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `u ≤ w` iff `l(u) + l(u⁻¹ w) = l(w)`, `l = l_T`; -/
def absLe (cs : CoxeterSystem M W) (u w : W) : Prop :=
  reflLength cs u + reflLength cs (u⁻¹ * w) = reflLength cs w

open Classical in
/-- for `f ⊆ Φ_{≥-1}`, the product of the reflections `t_α = rootRefl cs α`
over `α ∈ f ∩ Π^(i)`, in the order of `Finset.toList` (JV: "the factors are pairwise commuting, so that the product is
well-defined"). -/
noncomputable def levProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ))
    (i : ℕ) : W :=
  (((f.filter (fun a => a ∈ lev χ i)).toList).map (rootRefl cs)).prod

/-- **D-JVP, JV's product** `f(h+1) ⋯ f(1) f(0)` (JV Prop. `h = χ.order`). -/
noncomputable def jvProd [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)) : W :=
  (((List.range (χ.order + 2)).reverse).map (levProd χ f)).prod

open Classical in
/-- 2.1 "which can be taken as a definition": the subsets
`f` of `Φ_{≥-1}` with `f(h+1) ⋯ f(1) f(0) ∈ NC_k`, `k = |f|`, where `NC = [1, c]` for the absolute order and `NC_k` is
its rank-`k` part (rank = reflection length). -/
noncomputable def gammaJV [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Finset (Finset (B →₀ ℝ)) :=
  (aPos cs).powerset.filter (fun f =>
    absLe cs (jvProd χ f) (χ.prod true * χ.prod false) ∧ reflLength cs (jvProd χ f) = f.card)

/-- **D-EXL, BW Def. BW's order of `Φ_{≥-1}` is the level order, blocks `Π^(0), …, Π^(h+1)`, commuting reflections inside a
block: `a` lies in a level `p`, `b` in a level `q ≥ p` (`q ≤ h + 1`), `a ≠ -b`, and `t_a t_b ≤_T c⁻¹`. -/
def exLt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : Prop :=
  a ≠ -b ∧ ∃ p q : ℕ, p ≤ q ∧ q ≤ χ.order + 1 ∧ a ∈ lev χ p ∧ b ∈ lev χ q ∧
    absLe cs (rootRefl cs a * rootRefl cs b) (χ.prod true * χ.prod false)⁻¹

/-- **D-EX, the edges of BW's `EX(γ)`** (BW Def. 8.1; the flag complex of these edges is `EX(γ)`): `exLt` in one of
the two orders. -/
def exEdge [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b : B →₀ ℝ) : Prop :=
  exLt χ a b ∨ exLt χ b a

/-- it is symmetric on `Φ_{≥-1}`, and it does not depend on the `R`-power used -- whenever
`R^k a = -α_i`, `a ∥ b` iff the `α_i`-coefficient of `R^k b` is `0` ((3.2) R-invariance with (3.1) at `-α_i`). -/
def CompatC1 [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
      (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0)

end Defs

end F48
