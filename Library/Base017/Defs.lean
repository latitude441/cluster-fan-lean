/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17

section Interfaces

variable {B : Type*}

/-- the canonical form `B(-, -) =
CoxeterMatrix.geometricForm M` is positive definite. -/
def PosDef (M : CoxeterMatrix B) : Prop :=
  ∀ v : B →₀ ℝ, v ≠ 0 → 0 < CoxeterMatrix.geometricForm M v v

/-- a node adjacent to three pairwise distinct nodes `u₁`, `u₂`, `k` has
label `3` towards `k`. -/
def BranchFacts (M : CoxeterMatrix B) : Prop :=
  ∀ z u₁ u₂ k : B, (coxeterGraph M).Adj z u₁ → (coxeterGraph M).Adj z u₂ →
    (coxeterGraph M).Adj z k → u₁ ≠ u₂ → u₁ ≠ k → u₂ ≠ k → M z k = 3

/-- for `n ≥ 4`, an injective `p : Fin n → B` with label `3` between
consecutive nodes and a node `k` outside it, the label between the last node and `k` is in `{2, 3, 4}`. -/
def EndFacts (M : CoxeterMatrix B) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : Fin n → B, Function.Injective p →
    (∀ s t : Fin n, (s : ℕ) + 1 = t → M (p s) (p t) = 3) → ∀ k : B, k ∉ Set.range p →
    ∀ e : Fin n, (e : ℕ) + 1 = n → M (p e) k ≠ 0 ∧ M (p e) k ≤ 4

/-- a node of `N' = ncN M p` is adjacent to `p s` only for odd
`s`, and two nodes of `N'` are never adjacent. -/
def NclFacts (M : CoxeterMatrix B) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ p : Fin (2 * q + 2) → B, IsLabel3Path M p →
    (∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ ncN M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨
        (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
          ∀ k' ∈ ncN M p, (coxeterGraph M).Adj (p s) k' → k' = k)) ∧
    ((coxeterGraph M).induce (Set.range p ∪ ncN M p)).IsTree ∧
    (∀ i ∈ Set.range p ∪ ncN M p, ∀ j ∈ Set.range p ∪ ncN M p, (coxeterGraph M).Adj i j →
      M i j = 3 ∨ M i j = 4) ∧
    (∀ k ∈ ncN M p, ∀ s : Fin (2 * q + 2), (coxeterGraph M).Adj (p s) k → Odd (s : ℕ)) ∧
    (∀ k ∈ ncN M p, ∀ k' ∈ ncN M p, ¬ (coxeterGraph M).Adj k k')

end Interfaces

end F17
