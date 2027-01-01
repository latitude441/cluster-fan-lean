/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base020.Main
public import Library.Base020.OptApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F20

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- every
finite `W`; white `i`: `x_{-α_i} = c_w ω_i = c⁻¹ ω_i = ω_i - α_i`; black `k`:
`x_{-α_k} = -ω_k = w₀ ω_{ι k}`. -/
theorem baseVec [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = false →
      xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) ∧
        xv χ (-simpleRoot i) =
          (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (ω i) ∧
        xv χ (-simpleRoot i) = (1 / 2 : ℝ) • ω i - simpleRoot i) ∧
      ∀ k, χ.colour k = true →
        xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) ∧
          xv χ (-simpleRoot k) = (1 / 2 : ℝ) •
            CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (ω (opp cs Set.univ k)) := by
  exact OptApi.baseVec cs χ ω hω

/-- every finite `W`), with
`x = (1 - c)⁻¹ = xv χ`: (i) `x c_b = -c_w x`; (ii) `c_b b = b ⇒ x b ∈ span {α_t : t white}`; (iii) for white `k`
and `c_b b = b`: both sides
are linear in `ω_k`, so the normalisation of `ω` does not enter; (iv) if moreover `b` is nonnegative, then
`B(ω_k, x b) ≥ 0`, with equality iff `b k = 0`. -/
theorem fPos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ v, xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
        -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v)) ∧
      (∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        xv χ b ∈ Submodule.span ℝ (simpleRoot '' {t | χ.colour t = false})) ∧
      (∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        CoxeterMatrix.geometricForm M (ω k) (xv χ b) =
          (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (ω k) b) ∧
      ∀ k, χ.colour k = false → ∀ b, CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b →
        IsNonneg b → 0 ≤ CoxeterMatrix.geometricForm M (ω k) (xv χ b) ∧
          (CoxeterMatrix.geometricForm M (ω k) (xv χ b) = 0 ↔ b k = 0) := by
  exact OptApi.fPos cs χ ω hω

/-- `h` even): the statement is invariant
under rescaling `ω`. -/
theorem labOrth [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (hRED : ∀ e, cs.IsReduced (awList χ e χ.order))
    (hSC : ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k)
    (heven : Even χ.order) (F : Refl) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    ∀ i, χ.colour i = !F.colour → ∀ s, χ.colour s = kapF χ F →
      ((mF χ F s) i ≠ 0 ↔ CoxeterMatrix.geometricForm M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation cs ((AF χ F)⁻¹ * ZF χ F) (ω s)) ≠ 0) := by
  exact OptApi.labOrth cs hirr χ hRED hSC heven F ω hω

end OPT

end F20
