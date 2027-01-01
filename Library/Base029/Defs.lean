/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base029.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F29.Defs

section Facts

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- for finite `W` (the producer's
hypothesis), a vector `x` supported in `K` whose labels `B(α_j, x)`, `j ∈ K`, are all `≥ 0` has every coefficient
`≥ 0`. Producer: -/
def NonnegFacts (M : CoxeterMatrix B) : Prop :=
  ∀ (K : Set B) (x : B →₀ ℝ), (∀ k, x k ≠ 0 → k ∈ K) →
    (∀ j ∈ K, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) x) → ∀ k, 0 ≤ x k

/-- Producer: -/
def WeightPosFacts [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (D : Set B), ((coxeterGraph M).induce D).Connected → ∀ u ∈ D, ∀ y : B →₀ ℝ,
    (∀ k, y k ≠ 0 → k ∈ D) →
    (∀ j ∈ D, CoxeterMatrix.geometricForm M (simpleRoot j) y = if j = u then 1 else 0) →
    ∀ k ∈ D, 0 < y k

/-- every `J ⊆ B` has a `B`-dual family of
`V_J`. Producer: -/
def DualOnFacts [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ J : Set B, ∃ y : B → B →₀ ℝ, IsDualOn M J y

/-- Producer: -/
def NoFixFacts (cs : CoxeterSystem M W) : Prop :=
  ∀ (l : List B), l.Nodup → ∀ v : B →₀ ℝ,
    CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v = v →
    ∀ j ∈ l, CoxeterMatrix.geometricForm M (simpleRoot j) v = 0

/-- Producer: -/
def WalkDropFacts [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ t : B,
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (ω t) =
        ω t - (2 : ℝ) • (if χ.colour t = true then simpleRoot t
          else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) ∧
      ∀ m : ℤ, CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) (ω t)) -
          CoxeterMatrix.geometricForm M (ω t)
            (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ (m + 1)) (ω t)) =
        2 * CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)
          (if χ.colour t = true then simpleRoot t
            else CoxeterSystem.geometricRepresentation cs (χ.prod true) (simpleRoot t)) t

end Facts

end F29.Defs
