/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F57

open F16

section Copied

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `F = {k : χ.colour k = b}`. -/
def colourClass {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) : Set B :=
  {k | χ.colour k = b}

/-- `V_X := span(α_k : -/
noncomputable def VX (X : Set B) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (simpleRoot '' X)

noncomputable def uVX (cs : CoxeterSystem M W) (u : W) (X : Set B) : Submodule ℝ (B →₀ ℝ) :=
  (VX X).map (CoxeterSystem.geometricRepresentation cs u)

/-- `Fix(-v) := ker(σ(v) + 1)`, the `(-1)`-eigenspace of `σ(v)`. -/
noncomputable def negFix (cs : CoxeterSystem M W) (v : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs v + LinearMap.id)

/-- `dim(u V_X ∩ E)`. -/
noncomputable def meetDim (cs : CoxeterSystem M W) (u : W) (X : Set B) (E : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ ↥(uVX cs u X ⊓ E)

/-- `mu_G(X, E) := max_{u ∈ G} dim(u V_X ∩ E)` (a supremum of a nonempty set of naturals bounded by `|B|`). -/
noncomputable def muMax (cs : CoxeterSystem M W) (G : Subgroup W) (X : Set B) (E : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  sSup {d | ∃ u ∈ G, meetDim cs u X E = d}

/-- The roots of the frame `u V_F` (`F` = colour class `b`) that lie in `V_J`, `J = S - i`: `R_J(u V_F)`. -/
noncomputable def jRoots (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (i : B) (u : W) : Set (B →₀ ℝ) :=
  {β | ∃ j ∈ colourClass χ b, CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β ∧
        β ∈ VX ({i}ᶜ : Set B)}

end Copied

section Tokens

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- a token on `a ∈ I` moves to an empty node `s`, both in `J`, along an edge of the
Coxeter graph with `m(a, s)` odd, when no other token of `I` is a neighbour of `s`. -/
def slideIn [DecidableEq B] (M : CoxeterMatrix B) (J : Set B) (I I' : Finset B) : Prop :=
  ∃ a ∈ I, ∃ s : B, a ∈ J ∧ s ∈ J ∧ s ∉ I ∧ (coxeterGraph M).Adj a s ∧ Odd (M a s) ∧
    (∀ t ∈ I, t ≠ a → ¬ (coxeterGraph M).Adj s t) ∧ I' = insert s (I.erase a)

/-- the configurations reachable from `Z` by slides inside `J`. -/
def TS [DecidableEq B] (M : CoxeterMatrix B) (J : Set B) (Z I : Finset B) : Prop :=
  Relation.ReflTransGen (slideIn M J) Z I

end Tokens

section Named

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Deodhar 1982 (Root systems and
parabolic subgroups, Comm. Algebra 10); Brink-Howlett 1999 (Normalizers of parabolic subgroups in Coxeter groups, Invent.
Math. 136), specialized to independent sets: for an independent `X ⊆ S` (pairwise `m = 2`) and any `I ⊆ S`, if some `w ∈ W`
maps the root lines `{±α_x : x ∈ X}` onto `{±α_k : k ∈ I}`, then `I` is reached from `X` by token slides in the Coxeter graph
(for independent sets the elementary equivalences are exactly the slides along odd edges). never an axiom. -/
def DeodharTS [DecidableEq B] (cs : CoxeterSystem M W) : Prop :=
  ∀ X I : Finset B, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → M x y = 2) →
    (∃ w : W, (∀ x ∈ X, ∃ k ∈ I, CoxeterSystem.geometricRepresentation cs w (simpleRoot x) = simpleRoot k ∨
        CoxeterSystem.geometricRepresentation cs w (simpleRoot x) = -simpleRoot k) ∧
      (∀ k ∈ I, ∃ x ∈ X, CoxeterSystem.geometricRepresentation cs w (simpleRoot x) = simpleRoot k ∨
        CoxeterSystem.geometricRepresentation cs w (simpleRoot x) = -simpleRoot k)) →
    TS M Set.univ X I

end Named

end F57
