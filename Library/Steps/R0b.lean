/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.R0

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace R0B

open F26

section Defs

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]

/-- `G = Stab(q)`, the elements `w ∈ W` with `w q = q` in the geometric representation. -/
def Stab (cs : CoxeterSystem M W) (q : B →₀ ℝ) : Set W :=
  {w | CoxeterSystem.geometricRepresentation cs w q = q}

/-- `u ∈ G` is elliptic: `u ∈ Stab(q)` and `Fix(u)` is the orthogonal space of `V_q = span Φ_q`, i.e. `u y = y`
iff `(γ, y) = 0` for every `γ ∈ Φ_q`. -/
def IsElliptic (cs : CoxeterSystem M W) (q : B →₀ ℝ) (u : W) : Prop :=
  u ∈ Stab cs q ∧
    ∀ y : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs u y = y ↔ ∀ γ ∈ R0.PhiQ cs q, E1.formP M γ y = 0

/-- `L = Fix(-u) = {y ∈ V : u y = -y}`. -/
def Lfix (cs : CoxeterSystem M W) (u : W) : Set (B →₀ ℝ) :=
  {y | CoxeterSystem.geometricRepresentation cs u y = -y}

/-- `u^g = g⁻¹ u g`. -/
def conj (u g : W) : W := g⁻¹ * u * g

/-- the face `S` is realised at `g`: -/
def IsRealised {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (u g : W) (S : Finset (B →₀ ℝ)) : Prop :=
  ∀ b ∈ S, CoxeterSystem.geometricRepresentation cs (conj u g) (E1.lamP (Glue.toF16 χ) e b) =
    -E1.lamP (Glue.toF16 χ) e (E3A.Flab (Glue.toF16 χ) e b)

end Defs

end R0B
