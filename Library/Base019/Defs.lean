/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19.Defs

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- a root whose support is pairwise non-adjacent is `α_k` or `-α_k`. -/
def SuppCFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
    ∃ k, β = simpleRoot k ∨ β = -simpleRoot k

/-- the roots supported in `J` are the `σ(u) α_j`, `u ∈ W_J`, `j ∈ J`. -/
def SuppAFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ J : Set B, {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} =
    {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J, CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β}

/-- The formula (C) for `σ(t_e)` and `t_e² = 1`, for a 2-colouring `c` (with independent classes, as assumed where
it is discharged). -/
def TProdFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  (∀ (e : Bool) (v : B →₀ ℝ) (j : B),
      CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
        if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j) ∧
    ∀ e : Bool, tElt cs c e * tElt cs c e = 1

def FZAFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ e : Bool, Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
    (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
    ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
      tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α

def FZBFacts [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) : Prop :=
  ∀ (e : Bool) (u v : B →₀ ℝ),
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v

/-- every `k ∈ N'` has the colour of `p 0` and exactly one
neighbour `p s` on the path, `s` odd. -/
def NCLocalA (M : CoxeterMatrix B) (c : B → Bool) {q : ℕ} (p : Fin (2 * q + 2) → B) : Prop :=
  ∀ k ∈ b2N M p, c k = c (p 0) ∧
    ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
      ∀ t : Fin (2 * q + 2), (coxeterGraph M).Adj (p t) k → t = s

def WPFacts (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B) : Prop :=
  CoxeterSystem.geometricRepresentation cs (b2wP cs p) (simpleRoot (p 0)) = b2cStar p

end F19.Defs
