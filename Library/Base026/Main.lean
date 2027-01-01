/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base026.Glue
public import Library.Base026.Defs
public import Library.Base026.HFZ
public import Library.Base026.Crit
public import Library.Base026.Word
public import Library.Base026.PlanePos
public import Library.Base026.Seq

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F26

attribute [local instance high] Finset.decidableDforallFinset

section CORE

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, a root whose support is pairwise non-adjacent in the
Coxeter graph is `α_k` or `-α_k`. Record: a strict generalisation. -/
theorem hsc [Finite W] (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (∀ i j, β i ≠ 0 → β j ≠ 0 → ¬ (coxeterGraph M).Adj i j) →
      ∃ k, β = simpleRoot k ∨ β = -simpleRoot k := by
  exact F19.supp_c cs

/-- Record: For every
finite `W` and every bicolouring: a strict
generalisation. -/
theorem hfz_fzDC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ i, ∀ β ∈ aPos cs, fzDC χ (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ a b = fzDC χ b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, fzDC χ (tauC χ e a) (tauC χ e b) = fzDC χ a b) := by
  exact HFZ.hfz_fzDC cs χ

/-- some
`D : Record and hypotheses as `hfz_fzDC`. -/
theorem hfz [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ D : (B →₀ ℝ) → (B →₀ ℝ) → ℝ,
      (∀ i, ∀ β ∈ aPos cs, D (-simpleRoot i) β = max (β i) 0) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D a b = D b a) ∧
      (∀ e, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, D (tauC χ e a) (tauC χ e b) = D a b) := by
  exact ⟨fzDC χ, hfz_fzDC cs χ⟩

/-- for a reduced word the roots
`s_{i1} ⋯ s_{i(k-1)} α_{ik}` are positive roots, each once; -/
theorem reduced_iff (cs : CoxeterSystem M W) (l : List B) :
    cs.IsReduced l ↔ ∀ j (hj : j < l.length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.take j)) (simpleRoot l[j]) ∈
        positiveRoots cs := by
  exact Crit.reduced_iff cs l

/-- `IsIrreducible M` is needed: -/
theorem awList_inv_pos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ e, ∀ j (hj : j < (awList χ e χ.order).length),
      CoxeterSystem.geometricRepresentation cs (cs.wordProd ((awList χ e χ.order).take j))
        (simpleRoot (awList χ e χ.order)[j]) ∈ positiveRoots cs := by
  exact Word.awList_inv_pos cs χ (PlanePos.planePos cs hirr χ Seq.seqPos (Seq.pairPos cs))

/-- for
finite irreducible `W` and every bicolouring, both alternating colour-class words of `h` factors are reduced.
Record: Binders: -/
theorem hred [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    ∀ e, cs.IsReduced (awList χ e χ.order) := by
  intro e
  exact (reduced_iff cs _).2 (awList_inv_pos cs hirr χ e)

end CORE

end F26
