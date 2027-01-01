/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## 1. (N-1) the kinds; (N-2) the selections `K[X]`, `P(K)`, `N(K)`; (N-3) `Φ`, `p`; (N-4) depth -/

/-- `A` (a fixed vertex with `y ∈ Fix(h)`), `B` (a fixed vertex
with `y ∈ Fix(-h)`), `C` (a 2-orbit `{v, g v}`, a cap or cross atom). -/
inductive Kind
  | A
  | B
  | C
  deriving DecidableEq

section Orbit

variable {V : Type*} [LinearOrder V]

/-- "the point of the vertex `v`
lies in `Fix(ε h)`", `ε = ±1`; instances `eigW`, `eigH`, `eigP`: "On a twisted member read
h for w". On an atom, `v` is then fixed by `T` (`hasKind_atom`). -/
def HasKind (T : V → V) (E : V → ℝ → Prop) (α : Finset V) : Kind → Prop
  | Kind.A => ∃ v, α = {v} ∧ E v 1
  | Kind.B => ∃ v, α = {v} ∧ E v (-1)
  | Kind.C => ∃ v, T v ≠ v ∧ T (T v) = v ∧ α = {v, T v}

open Classical in
/-- the induced subcomplex on the atoms of kinds in X": -/
noncomputable def kindSel (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind) :
    Finset (Finset (AtomOf V)) :=
  induced K ((verts K).filter fun a => ∃ k ∈ X, HasKind T E a.val k)

noncomputable def posPart (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    Finset (Finset (AtomOf V)) :=
  kindSel K T E {Kind.B, Kind.C}

noncomputable def negPart (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) :
    Finset (Finset (AtomOf V)) :=
  kindSel K T E {Kind.A}

/-- `Φ(∅) = P(K)` is the theorem `phi_empty`. -/
noncomputable def Phi (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (α : Finset (AtomOf V)) :
    Finset (Finset (AtomOf V)) :=
  kindSel (link K α) T E {Kind.B, Kind.C}

/-- `-1` when `Φ(α)` has no vertex. -/
noncomputable def pPhi (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) (α : Finset (AtomOf V)) :
    ℤ :=
  dim (Phi K T E α)

noncomputable def depth (K : Finset (Finset (AtomOf V))) (T : V → V) (E : V → ℝ → Prop) : ℤ :=
  dim K - dim (posPart K T E)

end Orbit

/-! ## 2. The eigen data: `K(F, w)` (`h = w`), a twisted piece (`h = u ∘ δ`), a member `K(P, T)` (per factor) -/

section Inst

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/--
`eigW cs w v ε` iff `σ(w) y = ε y` for the point `y` of `v`. -/
noncomputable def eigW (cs : CoxeterSystem M W) (w : W) : CPFVtx B → ℝ → Prop :=
  fun v ε => F16.CoxeterSystem.geometricRepresentation cs w v.pt = ε • v.pt

end Inst

/-- `eigH Q u δ v ε` iff `σ(u) (δ y) = ε y`. -/
noncomputable def eigH (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) : CPFVtx Q.B → ℝ → Prop :=
  fun v ε => F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ v.pt) = ε • v.pt

/-- `eigP pres u δ x ε` iff `σ(u_j) (δ_j y) = ε y` for the
vertex `x = (j, (a, y))`. -/
noncomputable def eigP {B W : Type} [Group W] (pres : ParaPres B W) (u : ∀ j, (pres.Q j).G)
    (δ : ∀ j, Equiv.Perm (pres.Q j).B) : PVtx pres → ℝ → Prop :=
  fun x ε => F16.CoxeterSystem.geometricRepresentation (pres.Q (ofLex x).1).cs (u (ofLex x).1)
      (Finsupp.mapDomain (δ (ofLex x).1) (ofLex x).2.pt) = ε • (ofLex x).2.pt

/-! ## 3. The label form (the library's sign of the label; untwisted `K(F, w)`, `F ∈ {S, SR}`) -/

/-- `S = τ_b ↦ true`, `SR = τ_w ↦ false`; -/
def reflColour : Refl → Bool
  | Refl.S => true
  | Refl.SR => false

section Lab

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def flab [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Refl → (B →₀ ℝ) → B →₀ ℝ
  | Refl.S => fun a => Sphi χ a
  | Refl.SR => fun a => Sphi χ (Rphi χ a)

def LabA {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (v : CPFVtx B) : Prop :=
  ∃ i, χ.colour i = !reflColour F ∧ v.root = -simpleRoot i

/-- an `F`-fixed label outside `A_F`. -/
def LabB [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (F : Refl) (v : CPFVtx B) : Prop :=
  flab χ F v.root = v.root ∧ ¬ LabA χ F v

end Lab

end F39
