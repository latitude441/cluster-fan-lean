/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Main
public import Library.Base013.Para
public import Library.Base013.EpsConv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every Coxeter system (no finiteness) and
every `K ⊆ B`: `(W_K, {s_i : i ∈ K})` is a Coxeter system with the restricted matrix `M|_K` and with length
the restriction of `ℓ`. -/
theorem parabolicCoxeter_fact (cs : CoxeterSystem M W) (K : Set B) : ParabolicCoxeter cs K := by
  exact Para.parabolicCoxeter_fact cs K

theorem lemmaCC_parabolic' [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) :
    (Odd (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ∧
      ((∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ↔ IsColourSwap χ K0) ∧
      (Even (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) = χ.colour i) := by
  exact lemmaCC_parabolic cs χ K0 hconn (parabolicCoxeter_fact cs _)

theorem oddHU_h' [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hodd : Odd (χ.orderOn K0)) :
    ∃ (r : ℕ) (f : Fin (2 * r) → B), IsOddHUPath M (opp cs (K0 : Set B)) K0 r f := by
  exact oddHU_h cs χ K0 hconn (parabolicCoxeter_fact cs _) hodd

/-- For every Coxeter system: if `i` and `j` are
joined by a walk of odd-labelled edges, then `s_i` and `s_j` are conjugate. -/
theorem lemmaEpsRes_converse (cs : CoxeterSystem M W) {i j : B} (h : OddJoined M i j) :
    IsConj (cs.simple i) (cs.simple j) := by
  exact EpsConv.lemmaEpsRes_converse cs h

end OPT

end F13
