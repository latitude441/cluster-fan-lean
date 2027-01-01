/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base073.Main
public import Library.Base073.Nest
public import Library.Base073.Tripod

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F73

open F1 F16

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- It is
parabolic inside W_H as well"; for finite `W` and subspaces `H ≤ E`, `W_E ≤ W_H`, and both
are conjugate by ONE `x` to standard parabolic subgroups `W_L ≤ W_K` with `L ⊆ K`. -/
theorem nested_fixer_conj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) :
    fixer cs E ≤ fixer cs H ∧ ∃ (x : W) (L K : Set B), L ⊆ K ∧
      fixer cs E = (parabolic cs L).map (MulAut.conj x).toMonoidHom ∧
      fixer cs H = (parabolic cs K).map (MulAut.conj x).toMonoidHom := by
  exact Nest.nested_fixer_conj cs H E hHE

/-- for finite `W`, `H ≤ E` and a root component `C` of
`W_H` orthogonal to `E`, `C` is a root component of `W_E`. -/
theorem component_of_nested_fixer [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) (C : Set (B →₀ ℝ)) (hC : IsRootComponent cs (fixer cs H) C)
    (hCE : ∀ b ∈ C, ∀ y ∈ E, F16.CoxeterMatrix.geometricForm M b y = 0) :
    IsRootComponent cs (fixer cs E) C := by
  exact Nest.component_of_nested_fixer cs H E hHE C hC hCE

/-- for finite irreducible `W` and
every subspace `U`, at most one canonical simple root of `W_U` is non-orthogonal to three or more other canonical simple roots
(at most one branch node in the canonical diagram). -/
theorem para_one_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (U : Submodule ℝ (B →₀ ℝ)) (b b' : B →₀ ℝ)
    (hb : b ∈ canonSimple cs (fixer cs U)) (hb' : b' ∈ canonSimple cs (fixer cs U))
    (h3 : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard)
    (h3' : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b' ∧ F16.CoxeterMatrix.geometricForm M b' c ≠ 0}.ncard) :
    b = b' := by
  exact Tripod.para_one_branch cs hirr U b b' hb hb' h3 h3'

end OPT

end F73
