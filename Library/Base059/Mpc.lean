/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Orb
public import Library.Base059.Opp
public import Library.Base059.MpcAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Mpc

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (W, colouring, F, theta); t a node with theta t = t and t in
kappa_A(F); j in S - t with nu j != j. the flat (t; {j, nu j}) carries a cap frame"; NO named hypothesis: for every finite irreducible `W`, either colouring, `F` and colour-preserving diagram
involution `θ`. -/
theorem m_pair_cap (Q : CoxFactor) (F : Refl) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B) (htθ : θ t = t)
    (htA : Q.chi.colour t = !F39.reflColour F) (j : Q.B) (hjt : j ≠ t)
    (hν : F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j) :
    CapFrameIn Q.cs Q.chi F θ ω t {j, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j)} := by
  exact F59.MpcAux.mpc_general Q.cs Q.chi F θ hθ.1 hθ.2 hθ2 ω hω t htθ htA j hjt hν

end Exports

end F59.Mpc
