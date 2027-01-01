/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base044.Basic
public import Library.Base044.Orth
public import Library.Base044.Vert
public import Library.Base044.Top
public import Library.Base044.SLift
public import Library.Base044.RLift
public import Library.Base044.CpfAut
public import Library.Base044.JvS
public import Library.Base044.JvSR

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F44

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `(1 - c⁻¹) ω_i = 2 α_i` for `i` white, `= 2 c_w α_i` for `i` black; count 0): -/
theorem form_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    (∀ i, χ.colour i = false →
        F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ a) = a i / 2) ∧
      ∀ i, χ.colour i = true →
        F16.CoxeterMatrix.geometricForm M
            (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot i)) (xv χ a) = a i / 2 := by
  exact Orth.orth cs χ a

open Classical in
/-- count 0; for every finite `W` and every bicolouring, on every vertex `(a, y)` of `CPF`,
`S(a, y) = (a, y)` if `a ∈ -Π_w` and `S(a, y) = (S a, -y)` otherwise. -/
theorem sx_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ v ∈ verts (cpf cs χ),
      Sx χ v = ⟨Sphi χ v.root, if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  exact SLift.slift cs χ

theorem top_levels [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    lev χ χ.order = {a | ∃ i, χ.colour i = false ∧ a = simpleRoot i} ∧
      lev χ (χ.order + 1) = {a | ∃ i, χ.colour i = true ∧ a = -simpleRoot i} := by
  exact Top.top cs χ hL

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- on every vertex `(a, y)` of `CPF`, `R(a, y) = (R a, -y)` if
`a ∈ Π_w ∪ -Π_b` (levels `h`, `h + 1`) and `(R a, y)` otherwise; hence `SR(a, y) = (S R a, y)` if `a ∈ -Π_b` and
`(S R a, -y)` otherwise. -/
theorem rx_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hL : LevelsL1 χ) :
    ∀ v ∈ verts (cpf cs χ),
      Rx χ v = ⟨Rphi χ v.root,
          if (∃ i, χ.colour i = false ∧ v.root = simpleRoot i) ∨
              ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then -v.pt else v.pt⟩ ∧
        SRx χ v = ⟨Sphi χ (Rphi χ v.root),
          if ∃ i, χ.colour i = true ∧ v.root = -simpleRoot i then v.pt else -v.pt⟩ := by
  exact RLift.rlift cs χ hL

/--  No named
hypothesis. -/
theorem jvtgt_S (Wc : CoxFactor) :
    IsSimpAut (cpf Wc.cs Wc.chi) (Fx Wc.chi F16.Refl.S) ∧
      (∀ u : Wc.G, ∀ v ∈ verts (cpf Wc.cs Wc.chi),
        Fx Wc.chi F16.Refl.S (act Wc.cs u v) = act Wc.cs u (Fx Wc.chi F16.Refl.S v)) ∧
      ∀ v ∈ verts (cpf Wc.cs Wc.chi), Fx Wc.chi F16.Refl.S (Fx Wc.chi F16.Refl.S v) = v := by
  exact JvS.jvS_amb Wc.cs Wc.irr Wc.chi

theorem jvtgt_of (hL1 : L1) : JVTGT := by
  intro Wc F
  cases F
  · exact JvS.jvS_amb Wc.cs Wc.irr Wc.chi
  · exact JvSR.jvSR_amb Wc.cs Wc.irr Wc.chi (hL1 Wc)

end CORE2

end F44
