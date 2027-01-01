/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.Basic
public import Library.Base056.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F63

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def FrameCompat [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a b' : B →₀ ℝ) : Prop :=
  F16.CoxeterMatrix.geometricForm M (F16.xv χ a) (F16.xv χ b') = 0

/-- `yb` is the second vector
of a joint `W`-translate of `(x_a, x_{b'})` whose first vector lies on the ray of `ω_t`. -/
def RefFrame [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a b' : B →₀ ℝ) (t : B)
    (yb : B →₀ ℝ) : Prop :=
  ∃ u₀ : W,
    (∃ c : ℝ, 0 < c ∧ F16.CoxeterSystem.geometricRepresentation cs u₀ (F16.xv χ a) = c • ω t) ∧
      F16.CoxeterSystem.geometricRepresentation cs u₀ (F16.xv χ b') = yb

def NonReference [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (a b' : B →₀ ℝ) (t : B)
    (z' : B →₀ ℝ) : Prop :=
  ¬ RefFrame cs χ ω a b' t z'

/-- z', J)` of
`W x_{b'} ∩ ω_t^⊥`, the forced flat `Π_J` carries a cap frame. -/
def FrameCover [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundWt M ω →
    ∀ (a : B →₀ ℝ), IsALabel χ F θ a → ∀ (t : B), HasType cs χ ω a t →
      ∀ (b' : B →₀ ℝ), IsBLabel cs χ F θ b' → FrameCompat χ a b' →
        ∀ (J : Finset B) (e : B → ℝ) (z' : B →₀ ℝ), IsOrbitPoint cs χ ω b' t J e z' →
          NuSym cs θ t z' → NonReference cs χ ω a b' t z' → CapFrameIn cs χ F θ ω t J

/-- the two vertices lie on ONE sheet,
`(y, z) = σ(u₀)(x_{y.root}, x_{z.root})`. -/
def OneSheet [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (y z : CPFVtx B) : Prop :=
  ∃ u₀ : W, F16.CoxeterSystem.geometricRepresentation cs u₀ (F16.xv χ y.root) = y.pt ∧
    F16.CoxeterSystem.geometricRepresentation cs u₀ (F16.xv χ z.root) = z.pt

end Defs

def HasCap (Q : CoxFactor) (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) : Prop :=
  ∃ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ), HasKind (pieceT Q (some F) u δ) (eigH Q u δ) α Kind.C

end F63
