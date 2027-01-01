/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs
public import Library.Base019.Supp
public import Library.Base019.TProd
public import Library.Base019.NCLocal
public import Library.Base019.FZ
public import Library.Base019.Path
public import Library.Base019.B2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

section SUPPD

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/--
For every Coxeter system (no finiteness: `σ(s_j)` maps every positive root other than `α_j` to a positive root. -/
theorem supp_sp (cs : CoxeterSystem M W) (j : B) :
    ∀ β ∈ positiveRoots cs, β ≠ simpleRoot j →
      CoxeterSystem.geometricRepresentation cs (cs.simple j) β ∈ positiveRoots cs := by
  intro β hβ hne
  exact (F19.Glue.simple_apply_mem_positiveRoots cs j hβ hne).1

/-- For finite `W`: every positive root `β` is
`σ(s_{j_1} ⋯ s_{j_m}) α_k` with every letter `j_l` and `k` in `supp β`. -/
theorem supp_desc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ positiveRoots cs, ∃ (l : List B) (k : B), (∀ j ∈ l, β j ≠ 0) ∧ β k ≠ 0 ∧
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (simpleRoot k) = β := by
  exact F19.Supp.supp_desc cs

/-- {beta in roots cs : supp beta in J} = {sigma(u) alpha_j : For finite `W` and every `J ⊆ B`: the roots
supported in `J` are exactly the `σ(u) α_j`, `u ∈ W_J`, `j ∈ J` (`Φ ∩ V_J = Φ_J`). -/
theorem supp_a [Finite W] (cs : CoxeterSystem M W) (J : Set B) :
    {β | β ∈ roots cs ∧ ∀ i, β i ≠ 0 → i ∈ J} =
      {β | ∃ u ∈ parabolic cs J, ∃ j ∈ J,
        CoxeterSystem.geometricRepresentation cs u (simpleRoot j) = β} := by
  exact F19.Supp.supp_a cs J

/-- For finite `W`: the support of every root induces a connected subgraph of the Coxeter graph
(Mathlib's `Connected` includes `Nonempty`). -/
theorem supp_b [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, ((coxeterGraph M).induce (β.support : Set B)).Connected := by
  exact F19.Supp.supp_b cs

/-- For finite `W`: a root whose support is pairwise non-adjacent is `α_k` or `-α_k`. -/
theorem supp_c [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.Supp.supp_c cs

end SUPPD

section FZREX

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter
system (no finiteness) and every 2-colouring `c` with independent classes: every repetition-free
enumeration `l` of the colour class `I_e` has `wordProd l = t_e` (the order does not matter), and
`σ(t_e)` changes exactly the coordinates in `I_e`: `(σ(t_e) v)_j = v_j - 2 B(α_j, v)` for `c j = e`, and
`v_j` otherwise. -/
theorem tprod [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    (∀ (e : Bool) (l : List B), l.Nodup → (∀ i, i ∈ l ↔ c i = e) → cs.wordProd l = tElt cs c e) ∧
      ∀ (e : Bool) (v : B →₀ ℝ) (j : B),
        CoxeterSystem.geometricRepresentation cs (tElt cs c e) v j =
          if c j = e then v j - 2 * CoxeterMatrix.geometricForm M (simpleRoot j) v else v j := by
  exact ⟨F19.TProd.wordProd_eq_tElt cs c hc, F19.TProd.tElt_apply cs c hc⟩

/-- For finite `W`, every 2-colouring with
independent classes and every `e`. -/
theorem fz_a [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) :
    Set.BijOn (tau cs c e) (aprRoots cs) (aprRoots cs) ∧
      (∀ α ∈ aprRoots cs, tau cs c e (tau cs c e α) = α) ∧
      ∀ α ∈ positiveRoots cs ∪ {x | ∃ i, c i = e ∧ x = -simpleRoot i},
        tau cs c e α = CoxeterSystem.geometricRepresentation cs (tElt cs c e) α := by
  exact F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)

/-- For every Coxeter system (no finiteness: linear algebra and `hc`), every 2-colouring with
independent classes, every `e` and all `u`, `v`. -/
theorem fz_b [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (e : Bool) (u v : B →₀ ℝ) :
    epsForm c u (CoxeterSystem.geometricRepresentation cs (tElt cs c e) v) =
      -epsForm c (CoxeterSystem.geometricRepresentation cs (tElt cs c (!e)) u) v := by
  exact F19.TProd.fz_b cs c hc e u v

/-- For finite `W` and every 2-colouring with
independent classes. -/
theorem fz_c [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β =
        max (max (-epsForm c (tau cs c false α) β) (-epsForm c α (tau cs c false β))) 0 := by
  exact F19.FZ.fz_c cs c hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

/-- For finite `W` and every 2-colouring with independent classes. -/
theorem fz_d [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (i : B) :
    ∀ β ∈ aprRoots cs, fzD cs c (-simpleRoot i) β = max (β i) 0 := by
  exact F19.FZ.fz_d cs c hc i ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

/-- For finite `W` and every 2-colouring with independent
classes. -/
theorem fz_e [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
      fzD cs c α β = fzD cs c β α ∧ ∀ e, fzD cs c (tau cs c e α) (tau cs c e β) = fzD cs c α β := by
  exact F19.FZ.fz_e cs c hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

/-- -alpha_i ~ beta <=> [beta : For finite `W` and every 2-colouring with independent classes, with
`α ~ β :⇔ D(α, β) = 0`. -/
theorem fz_cor [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    (∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs, fzD cs c α β = 0 → fzD cs c β α = 0) ∧
      (∀ e, ∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
        (fzD cs c (tau cs c e α) (tau cs c e β) = 0 ↔ fzD cs c α β = 0)) ∧
      (∀ α ∈ aprRoots cs, ∀ β ∈ aprRoots cs,
        (fzD cs c (tau cs c false (tau cs c true α)) (tau cs c false (tau cs c true β)) = 0 ↔
          fzD cs c α β = 0)) ∧
      (∀ i, ∀ β ∈ positiveRoots cs, (fzD cs c (-simpleRoot i) β = 0 ↔ β i = 0)) ∧
      ∀ i j, fzD cs c (-simpleRoot i) (-simpleRoot j) = 0 := by
  exact F19.FZ.fz_cor cs c hc ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (fun e => F19.TProd.fz_a cs c hc e (F19.Supp.supp_c cs)) (F19.TProd.fz_b cs c hc)

end FZREX

section B2ROOT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For finite `W`, every `q` (`N = 2 q + 2 ≥ 2`; the library has `N ≥ 4`, a corollary), every induced
label-3 path `p` and every 2-colouring `c` with independent classes, with `Y` the colour class of `p 0`:
`B(c*, Fc*) = (1 - S)/2`; `S < 3`; -/
theorem b2_root [Finite W] [Fintype B] (cs : CoxeterSystem M W) (q : ℕ) (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2)
    (hL : ∀ s : Fin (2 * q + 2), Odd (s : ℕ) → ∀ k ∈ b2N M p, (coxeterGraph M).Adj (p s) k →
      M (p s) k = 3 ∨ (M (p s) k = 4 ∧ (s : ℕ) = 2 * q + 1 ∧
        ∀ k' ∈ b2N M p, (coxeterGraph M).Adj (p s) k' → k' = k)) :
    (∀ k ∈ b2N M p, c k = c (p 0) ∧
        ∃ s : Fin (2 * q + 2), Odd (s : ℕ) ∧ (coxeterGraph M).Adj (p s) k ∧
          ∀ t : Fin (2 * q + 2), (coxeterGraph M).Adj (p t) k → t = s) ∧
      b2cStar p ∈ positiveRoots cs ∧ b2Fc cs c p ∈ positiveRoots cs ∧
      CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) = (1 - b2S M p) / 2 ∧
      b2S M p < 3 ∧
      (CoxeterMatrix.geometricForm M (b2cStar p) (b2Fc cs c p) < 0 →
        b2S M p = 2 ∧
          b2cStar p + b2Fc cs c p =
            CoxeterSystem.geometricRepresentation cs (b2t cs c p * b2wP cs p) (simpleRoot (p 0)) ∧
          b2cStar p + b2Fc cs c p ∈ positiveRoots cs ∧
          CoxeterSystem.geometricRepresentation cs (tElt cs c (c (p 0))) (b2cStar p + b2Fc cs c p) =
            b2cStar p + b2Fc cs c p ∧
          ∀ i, c i ≠ c (p 0) → (b2cStar p + b2Fc cs c p) i = 2 * b2cStar p i) := by
  exact F19.B2.b2_root cs q p hp c hc hL ⟨F19.TProd.tElt_apply cs c hc, F19.TProd.tElt_mul_self cs c hc⟩
    (F19.NCLocal.ncLocalA cs p hp c hc) (F19.Path.wP_apply cs p hp)

end B2ROOT

end F19
