/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

namespace Swap

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system
(no finiteness) and every `c : B → Bool` (no independence needed: renaming is bookkeeping), the renamed colouring
`fun i => !c i` has the product `t_e` and the map `τ_e` of `c` at `!e` (on all of `V`), and the opposite sign
form `⟨⟨u, v⟩⟩`. -/
theorem swap_col_tau [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool) :
    (∀ e : Bool, tElt cs (fun i => !c i) e = tElt cs c (!e)) ∧
      (∀ (e : Bool) (a : B →₀ ℝ), tau cs (fun i => !c i) e a = tau cs c (!e) a) ∧
      ∀ u v : B →₀ ℝ, epsForm (fun i => !c i) u v = -epsForm c u v := by
  -- `t_e` of the renamed colouring: its colour class `{i | !c i = e}` is the class `{i | c i = !e}` of `c`
  -- (`Glue.filter_not_eq`), and `tElt` is the word product of that `Finset`'s list.
  have hT : ∀ e : Bool, tElt cs (fun i => !c i) e = tElt cs c (!e) := by
    intro e
    unfold tElt
    rw [Glue.filter_not_eq c e]
  refine ⟨hT, fun e a => ?_, fun u v => ?_⟩
  · -- `τ_e`: the fixed-point conditions agree (`!c i ≠ e ↔ c i ≠ !e`) and so do the products `t_e`.
    have hcond : (∃ i, (!c i) ≠ e ∧ a = -simpleRoot i) ↔ (∃ i, c i ≠ !e ∧ a = -simpleRoot i) := by
      simp only [ne_eq, Bool.not_eq_eq_eq_not]
    unfold tau
    rw [hT e]
    by_cases h : ∃ i, c i ≠ !e ∧ a = -simpleRoot i
    · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hcond.mp h')), ite_eq_right h]
  · -- `⟨⟨u, v⟩⟩`: every sign `ε(i)` changes.
    unfold epsForm
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : c i <;> simp [h]

/-- the zero set does not depend on which class is "+""; -/
theorem swap_col [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    ∀ a ∈ aprRoots cs, ∀ b ∈ aprRoots cs, fzD cs (fun i => !c i) a b = fzD cs c a b := by

  -- (with `τ₊` and its own sign form) is the same expression by (a): `τ₊` of `!c` is `τ₋` of `c`, and the
  -- sign form of `!c` is `-⟨⟨ , ⟩⟩` of `c`.  Only the two inner arguments of `max` change places.
  intro a ha b hb
  obtain ⟨-, hτ, hε⟩ := swap_col_tau cs c
  rw [Glue.fz_c cs c hc a ha b hb]
  unfold fzD
  rw [hτ true a, hτ true b, hε, hε, Bool.not_true, max_comm (-epsForm c a _)]

end Exports

end Swap

end F28
