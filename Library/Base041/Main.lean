/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base041.Bridge
public import Library.Base041.W13Api
public import Library.Base041.WsApi
public import Library.Base041.W2Api

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F41

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section KitVec

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `(1 - c)((1/2) ω_i) = c_b α_i`
for `i` white and `= α_i` for `i` black, `c = c_b c_w`. -/
theorem oneSubCox_halfWeight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = false →
      (1 / 2 : ℝ) • ω i - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((1 / 2 : ℝ) • ω i) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) ∧
      ∀ i, χ.colour i = true →
        (1 / 2 : ℝ) • ω i - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) ((1 / 2 : ℝ) • ω i) =
          simpleRoot i := by
  exact W13Api.oneSubCox_halfWeight cs χ ω hω

/-- "c_w (1 - c)^-1 c_b = -(1 - c)^-1", as maps on `V`:
`c_w x_{c_b v} = -x_v` for every `v`. -/
theorem cw_xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v)) = -xv χ v := by
  exact W13Api.cw_xv_cb cs χ v

/-- "So for every label a with S(a) = c_b a: x_{S a} = -c_w x_a ... The same
holds at a = +-alpha_i, i black": (a) for every label `a ∈ Φ_{≥-1}` with `S a = c_b a`, `x_{S a} = -c_w x_a`; `S a = c_b a` there, `c_b α_i = -α_i`. -/
theorem xv_Sphi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) ∧
      ∀ i, χ.colour i = true → ∀ a, (a = simpleRoot i ∨ a = -simpleRoot i) →
        xv χ (Sphi χ a) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a) := by
  exact WsApi.xv_Sphi cs χ

/-- "At a = -alpha_i, i white, S fixes the label and the sign is +1:
s_i c_w x_a = ... = x_a": for `i` white, `S(-α_i) = -α_i` and `s_i c_w x_{-α_i} = x_{-α_i}`. -/
theorem sphi_white_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ i, χ.colour i = false →
      Sphi χ (-simpleRoot i) = -simpleRoot i ∧
        CoxeterSystem.geometricRepresentation cs (cs.simple i * χ.prod false) (xv χ (-simpleRoot i)) =
          xv χ (-simpleRoot i) := by
  exact WsApi.sphi_white_sign cs χ

/-- "x_{alpha_i} = omega_i and x_{-alpha_i} = -omega_i for i black;
x_{c_b alpha_i} = omega_i for i white; ... (i white): `xv χ a = x_a = (1 - c)⁻¹ a`. -/
theorem xv_simpleRoot [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) :
    (∀ i, χ.colour i = true →
      xv χ (simpleRoot i) = (1 / 2 : ℝ) • ω i ∧ xv χ (-simpleRoot i) = -((1 / 2 : ℝ) • ω i)) ∧
      ∀ i, χ.colour i = false →
        xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot i)) = (1 / 2 : ℝ) • ω i ∧
          xv χ (simpleRoot i) = -CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) ∧
          xv χ (-simpleRoot i) = CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := by
  exact W2Api.xv_simpleRoot cs χ ω hω

end KitVec

end F41
