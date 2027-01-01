/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base028.Main
public import Library.Base028.GlueOpt
public import Library.Base028.SGlueOpt
public import Library.Base028.SwapXOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F28

section OPT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- alpha_i], 0) = 1 by
(3.1), and the zero set is symmetric"; For finite
`W`, every 2-colouring with independent classes and every `k`: -/
theorem lemma_pair [Finite W] [Fintype B] (cs : CoxeterSystem M W) (c : B → Bool)
    (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) (k : B) :
    fzD cs c (-simpleRoot k) (simpleRoot k) = 1 ∧ fzD cs c (simpleRoot k) (-simpleRoot k) = 1 := by

  have h1 : fzD cs c (-simpleRoot k) (simpleRoot k) = 1 := by
    rw [Glue.fz_d cs c hc k (simpleRoot k)
        (Glue.mem_aprRoots_of_mem_positiveRoots cs (Glue.simpleRoot_mem_positiveRoots cs k)),
      Glue.simpleRoot_apply_self]
    exact max_eq_left zero_le_one
  exact ⟨h1, (Glue.fzD_comm cs c _ _).trans h1⟩

end OPT

section OPTF16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness), every bicolouring and every
`a ∈ V` (not only on `Φ_{≥-1}`). -/
theorem sphi_eq_tau [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    Sphi χ a = tau cs χ.colour true a := by
  exact SGlueOpt.sphi_eq_tau cs χ a

/-- replaces c
by c^{-1}; ... (1 - c^{-1})^{-1} = -c (1 - c)^{-1}, so x' = -c x"; For finite `W`,
every bicolouring `χ` and every `a ∈ V`: the vector `x'_a` of the other colouring `χ.swap` (whose Coxeter
element is `c_w c_b = c⁻¹`) is `-σ(c) x_a`, `c = c_b c_w`. -/
theorem swap_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ.swap a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
  exact SwapXOpt.swap_xv cs χ a

end OPTF16

end F28
