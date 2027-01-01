/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Basic
public import Library.Base027.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace Defs

section Ball

variable {B : Type*}

/-- finite irreducible `W`); -/
def BallGFFacts [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (s t : B) (l : ℕ), F27.Defs.PathGFFacts (restrictMatrix M (ballSet M s t l : Set B))

/-- word for word the conclusion of the theorem of record `locBall`, quantified. finite irreducible `W`); -/
def LocBallFacts [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (s t : B) (l : ℕ) (s' t' : (ballSet M s t l : Set B)), (s' : B) = s → (t' : B) = t →
    ∀ l' : ℕ, l' ≤ l →
      holeRho M s t (l' : ℤ) = holeRho (restrictMatrix M (ballSet M s t l : Set B)) s' t' (l' : ℤ)

end Ball

section Chain

variable {B : Type*}

open Classical in
/-- - e (i + d + j)`, `d = d(s, t)`: `e` is injective on `[0, i + d + j]`, its values there are exactly
the ball nodes, two of them are adjacent iff their indices are consecutive, their Coxeter-graph distance is the
difference of the indices, `e i = s`, `e (i + d) = t`, and the path `[s, t] = pathSet M s t` is `{e a : i ≤ a ≤ i + d}`. finite irreducible `W`: the Coxeter graph is a tree); -/
def BallChainFacts [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) : Prop :=
  ∀ (s t : B) (l : ℕ), s ≠ t → 1 ≤ l →
    (∀ x ∈ ballSet M s t l, ((ballSet M s t l).filter fun y => (coxeterGraph M).Adj x y).card ≤ 2) →
    ∀ i j : ℕ,
      ((ballSet M s t l).filter fun x =>
        x ≠ s ∧ (coxeterGraph M).dist x t = (coxeterGraph M).dist x s + (coxeterGraph M).dist s t).card = i →
      ((ballSet M s t l).filter fun x =>
        x ≠ t ∧ (coxeterGraph M).dist x s = (coxeterGraph M).dist x t + (coxeterGraph M).dist s t).card = j →
      ∃ e : ℕ → B,
        (∀ a b, a ≤ i + (coxeterGraph M).dist s t + j → b ≤ i + (coxeterGraph M).dist s t + j → e a = e b → a = b) ∧
        (∀ x, x ∈ ballSet M s t l ↔ ∃ a, a ≤ i + (coxeterGraph M).dist s t + j ∧ e a = x) ∧
        (∀ a b, a ≤ i + (coxeterGraph M).dist s t + j → b ≤ i + (coxeterGraph M).dist s t + j →
          ((coxeterGraph M).Adj (e a) (e b) ↔ a + 1 = b ∨ b + 1 = a)) ∧
        (∀ a b, a ≤ i + (coxeterGraph M).dist s t + j → b ≤ i + (coxeterGraph M).dist s t + j →
          (coxeterGraph M).dist (e a) (e b) + min a b = max a b) ∧
        e i = s ∧ e (i + (coxeterGraph M).dist s t) = t ∧
        (∀ x, x ∈ pathSet M s t ↔ ∃ a, i ≤ a ∧ a ≤ i + (coxeterGraph M).dist s t ∧ e a = x)

end Chain

end Defs

end F36
