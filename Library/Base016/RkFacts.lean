/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section RkFacts

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

structure RkBase [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) : Prop where
  uniq : ∀ j : B, j = i
  elems : ∀ u : W, u = 1 ∨ u = cs.simple i
  simple_ne_one : cs.simple i ≠ 1
  rep_simple : ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs (cs.simple i) v = -v
  root_ne : simpleRoot i ≠ -simpleRoot i
  half_ne : (1 / 2 : ℝ) • simpleRoot i ≠ -((1 / 2 : ℝ) • simpleRoot i)
  prod_colour : χ.prod (χ.colour i) = cs.simple i
  prod_other : χ.prod (!χ.colour i) = 1
  order_eq : χ.order = 2
  xv_eq : ∀ a : B →₀ ℝ, xv χ a = (1 / 2 : ℝ) • a
  rphi_pos : Rphi χ (simpleRoot i) = -simpleRoot i
  rphi_neg : Rphi χ (-simpleRoot i) = simpleRoot i

/-- `∅` and the four singletons `{(±α, ±h₀)}`. -/
structure RkCpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) : Prop where
  mem_cpf : ∀ s : Finset (CPFVtx B), s ∈ cpf cs χ ↔
    s = ∅ ∨ s = {CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)} ∨
      s = {CPFVtx.mk (simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))} ∨
      s = {CPFVtx.mk (-simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)} ∨
      s = {CPFVtx.mk (-simpleRoot i) (-((1 / 2 : ℝ) • simpleRoot i))}

/-- Black: `κ_α = s`, `κ_{-α} = 1`, `λ = 1`, `S` swaps `±α`; white: `κ_α = 1`, `κ_{-α} = s`, `λ_α = s`,
`λ_{-α} = 1`, `S` fixes `±α`. -/
structure RkMaps [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) : Prop where
  black : χ.colour i = true → ∀ y : B →₀ ℝ,
    (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) →
      Rx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y ∧
      Rx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y)
  white : χ.colour i = false → ∀ y : B →₀ ℝ,
    (y = (1 / 2 : ℝ) • simpleRoot i ∨ y = -((1 / 2 : ℝ) • simpleRoot i)) →
      Rx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) (-y) ∧
      Rx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (simpleRoot i) y ∧
      Sx χ (CPFVtx.mk (simpleRoot i) y) = CPFVtx.mk (simpleRoot i) (-y) ∧
      Sx χ (CPFVtx.mk (-simpleRoot i) y) = CPFVtx.mk (-simpleRoot i) y

end RkFacts

end F16
