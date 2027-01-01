/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base047.Main
public import Library.Base047.OrdApi
public import Library.Base047.OptApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F47

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `R^{h+2} = id` on
`Φ_{≥-1}`, and `R^d a = a` for an almost positive root `a` forces `(h + 2) ∣ 2 d`. -/
theorem rot_order_gamma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    (∀ a ∈ aPos cs, (Rphi χ)^[χ.order + 2] a = a) ∧
      ∀ d : ℕ, ∀ a ∈ aPos cs, (Rphi χ)^[d] a = a → (χ.order + 2) ∣ 2 * d := by
  exact OrdApi.rot_order_gamma cs χ hL

theorem half_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (hL : LevelsL1 χ) (heven : Even χ.order) :
    ∀ v ∈ verts (cpf cs χ), (Rx χ)^[(χ.order + 2) / 2] v =
      ⟨-(F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) v.root), -v.pt⟩ := by
  exact OptApi.half_cpf cs hirr χ hL heven

/-- 6.1
delta R = R delta; likewise for S": -/
theorem diag_rx_sx [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (δ : Equiv.Perm B)
    (hδM : ∀ i i', M (δ i) (δ i') = M i i') (hδc : ∀ i, χ.colour (δ i) = χ.colour i) :
    (∀ v ∈ verts (cpf cs χ), dact δ (Sx χ v) = Sx χ (dact δ v)) ∧
      (LevelsL1 χ → ∀ v ∈ verts (cpf cs χ), dact δ (Rx χ v) = Rx χ (dact δ v)) := by
  exact OptApi.diag_rx_sx cs χ δ hδM hδc

end OPT

end F47
