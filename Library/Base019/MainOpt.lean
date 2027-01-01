/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Main
public import Library.Base019.Refl
public import Library.Base019.B2Opt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

section OPT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, every `J ⊆ B` and every `t ∈ W_J` such that `σ(t)` is the orthogonal reflection
`v ↦ v - (2 B(γ, v) / B(γ, γ)) γ` along some `γ ≠ 0`: `γ` is a nonzero multiple of some `σ(u) α_j` with
`u ∈ W_J`, `j ∈ J`. -/
theorem refl_lines [Finite W] (cs : CoxeterSystem M W) (J : Set B) (t : W) (ht : t ∈ parabolic cs J)
    (γ : B →₀ ℝ) (hγ : γ ≠ 0)
    (hrefl : ∀ v, CoxeterSystem.geometricRepresentation cs t v =
      v - (2 * CoxeterMatrix.geometricForm M γ v / CoxeterMatrix.geometricForm M γ γ) • γ) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ u ∈ parabolic cs J, ∃ j ∈ J,
      γ = r • CoxeterSystem.geometricRepresentation cs u (simpleRoot j) := by
  exact F19.Refl.refl_lines cs J t ht γ hγ hrefl (F19.Supp.supp_a cs)

open Classical in
/-- For finite `W`, every `q`, every induced label-3 path `p` and every 2-colouring with
independent classes: `c* = σ(w_P) α_{p_1}`; `Fc* = c* - α_{p_1} + ∑ 2 cos (π / M (p s) k) α_k` over the
edges `{p s, k}` between `I` and `N'`; `Fc* ≠ c*`, `Fc* ≠ -c*`; and `Fc*` has the `X`-coordinates of `c*`. -/
theorem b2_form [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    CoxeterSystem.geometricRepresentation cs (b2wP cs p) (simpleRoot (p 0)) = b2cStar p ∧
      b2Fc cs c p = b2cStar p - simpleRoot (p 0) +
        (∑ s : Fin (2 * q + 2), ∑ k : B,
          if Odd (s : ℕ) ∧ k ∈ b2N M p ∧ (coxeterGraph M).Adj (p s) k then
            (2 * Real.cos (Real.pi / M (p s) k)) • simpleRoot k
          else 0) ∧
      b2Fc cs c p ≠ b2cStar p ∧ b2Fc cs c p ≠ -b2cStar p ∧
      ∀ i, c i ≠ c (p 0) → b2Fc cs c p i = b2cStar p i := by
  exact F19.B2Opt.b2_form cs q p hp c hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (F19.NCLocal.ncLocalA cs p hp c hc) (F19.Path.wP_apply cs p hp)

end OPT

end F19
