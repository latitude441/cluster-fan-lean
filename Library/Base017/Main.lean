/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base017.Glue
public import Library.Base017.Branch
public import Library.Base017.End
public import Library.Base017.Ncl
public import Library.Base017.Tree

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F17

section CORE

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For
finite `W`: if a node `z` is adjacent in the Coxeter graph to three pairwise distinct nodes `u₁`, `u₂`, `k`,
then `M z k = 3`. (The library also assumes `u₁`, `u₂`, `k` pairwise non-adjacent, which its test vector
`2 α_z + α_u₁ + α_u₂ + 2 cos (π / m) α_k` does not use; the library's form is a corollary.) -/
theorem ncLocal_branch [Finite W] (cs : CoxeterSystem M W) {z u₁ u₂ k : B}
    (hzu₁ : (coxeterGraph M).Adj z u₁) (hzu₂ : (coxeterGraph M).Adj z u₂)
    (hzk : (coxeterGraph M).Adj z k) (hu₁₂ : u₁ ≠ u₂) (hu₁k : u₁ ≠ k) (hu₂k : u₂ ≠ k) :
    M z k = 3 := by
  exact Branch.ncLocal_branch' (Glue.posDef cs) hzu₁ hzu₂ hzk hu₁₂ hu₁k hu₂k

/-- For finite
`W`, `n ≥ 4`, an injective `p : Fin n → B` with label `3` between consecutive nodes (non-consecutive pairs
unconstrained) and a node `k` outside the path: the label between the last node `p e` (`e + 1 = n`) and `k`
is finite and at most `4`, i.e. `M (p e) k ∈ {2, 3, 4}`. (The library's path is induced, `k` is adjacent to
`p e` and to no other `p s`, and its test vector `∑ (s + 1) α_{p s} + n cos (π / m) α_k` uses none of
this; the library's form is a corollary.) -/
theorem ncLocal_end [Finite W] (cs : CoxeterSystem M W) {n : ℕ} (hn : 4 ≤ n) (p : Fin n → B)
    (hinj : Function.Injective p) (h3 : ∀ s t : Fin n, (s : ℕ) + 1 = t → M (p s) (p t) = 3) {k : B}
    (hk : k ∉ Set.range p) (e : Fin n) (he : (e : ℕ) + 1 = n) :
    M (p e) k ≠ 0 ∧ M (p e) k ≤ 4 := by
  exact End.ncLocal_end' (Glue.posDef cs) hn p hinj h3 hk e he

/-- For finite `W`,
`q ≥ 1` and a simple-bond path `p 0 - p 1 - ⋯ - p (2q+1)` (the library's `P = {a} ∪ O`, `a = p 0`,
`o_l = p l`), with `I = ncI p` and `N' = ncN M p`:
(a) every edge `{p s, k}` with `s` odd and `k ∈ N'` has label `3`, except that the label may be `4` when
`s = 2q + 1` and `k` is the only node of `N'` adjacent to `p (2q+1)`;
(b) the subgraph of the Coxeter graph induced on `P ∪ N'` is a tree;
(c) every edge of that subgraph has label `3` or `4`. -/
theorem ncLocal [Finite W] (cs : CoxeterSystem M W) {q : ℕ} (hq : 1 ≤ q) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) :
    (∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ ncN M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨
        (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
          ∀ k' ∈ ncN M p, (coxeterGraph M).Adj (p s) k' → k' = k)) ∧
    ((coxeterGraph M).induce (Set.range p ∪ ncN M p)).IsTree ∧
    ∀ i ∈ Set.range p ∪ ncN M p, ∀ j ∈ Set.range p ∪ ncN M p, (coxeterGraph M).Adj i j →
      M i j = 3 ∨ M i j = 4 := by
  have hbr : BranchFacts M := fun z u₁ u₂ k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ncLocal_branch cs h₁ h₂ h₃ h₄ h₅ h₆
  have hend : EndFacts M := fun n hn' p' hinj h3 k hk e he => ncLocal_end cs hn' p' hinj h3 hk e he
  exact ⟨Ncl.ncl_a hbr hend hq p hp, Tree.ncl_tree (Glue.coxeterGraph_isAcyclic cs) (by omega) p hp,
    Ncl.ncl_c hbr hend (Glue.exists_bipartition cs) hq p hp⟩

end CORE

end F17
