/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F16

namespace Opt

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Two simple reflections with `m_ij = 2` commute: `(s_i s_j)^2 = 1` gives `s_i s_j = (s_i s_j)⁻¹ = s_j s_i`. -/
theorem commute_simple_of_eq_two (cs : CoxeterSystem M W) {i j : B} (h : M i j = 2) :
    Commute (cs.simple i) (cs.simple j) := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    have hp := cs.simple_mul_simple_pow i j
    rwa [h] at hp
  rw [pow_two] at h2
  have hinv : (cs.simple i * cs.simple j)⁻¹ = cs.simple i * cs.simple j :=
    inv_eq_of_mul_eq_one_right h2
  rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at hinv
  exact hinv.symm

/-- A colour function under which distinct nodes of one colour have `m_ij = 2` is a `Bicolouring`. -/
theorem comm_of_colour (cs : CoxeterSystem M W) (col : B → Bool)
    (h : ∀ i j : B, i ≠ j → col i = col j → M i j = 2) :
    ∀ i j, col i = col j → Commute (cs.simple i) (cs.simple j) := by
  intro i j hij
  by_cases hne : i = j
  · subst hne
    exact Commute.refl _
  · exact commute_simple_of_eq_two cs (h i j hne hij)

/-- On `Bool`: if `a ≠ b` and `a' ≠ b'`, then `b' = b ↔ a' = a` (both colourings flip along an edge). -/
theorem bool_flip {a b a' b' : Bool} (h : a ≠ b) (h' : a' ≠ b') : b' = b ↔ a' = a := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem one_sub_cox_bijective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    Function.Bijective
        ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) ∧
      ∀ a : B →₀ ℝ,
        xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  have hinj : Function.Injective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact Glue.lemma0_fix cs χ v hv.symm
  have hsurj : Function.Surjective
      ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) -
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)) :=
    LinearMap.injective_iff_surjective.1 hinj
  refine ⟨⟨hinj, hsurj⟩, fun a => ?_⟩
  obtain ⟨x, hx⟩ := hsurj a
  rw [LinearMap.sub_apply, LinearMap.id_apply] at hx
  exact Classical.epsilon_spec (p := fun x : B →₀ ℝ =>
    x - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) ⟨x, hx⟩

/-- A map `col : B → Bool`
is the colour function of a `Bicolouring` iff it is a proper 2-colouring of the Coxeter graph (adjacent nodes,
`m_ij ≠ 2`, get different colours). -/
theorem bicolouring_iff (cs : CoxeterSystem M W) (col : B → Bool) :
    (∃ χ : Bicolouring cs, χ.colour = col) ↔ ∀ i j, (coxeterGraph M).Adj i j → col i ≠ col j := by
  constructor
  · rintro ⟨χ, rfl⟩ i j hadj
    exact Glue.colour_ne_of_adj χ hadj
  · intro h
    refine ⟨⟨col, comm_of_colour cs col fun i j hne hij => ?_⟩, rfl⟩
    by_contra h2
    have hadj : (coxeterGraph M).Adj i j := by
      unfold coxeterGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl h2⟩
    exact h i j hadj hij

/-- there is a bicolouring `χ`, and every bicolouring has
the colour function of `χ` or of its complement -- the two colourings of the Coxeter tree (in rank one: the
node black or white). -/
theorem bicolouring_two [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) :
    ∃ χ : Bicolouring cs, ∀ χ' : Bicolouring cs, χ'.colour = χ.colour ∨ χ'.colour = fun i => !χ.colour i := by
  obtain ⟨c, hc⟩ := Glue.exists_bipartition cs
  refine ⟨⟨c, comm_of_colour cs c hc⟩, fun χ' => ?_⟩
  obtain ⟨⟨i0⟩, hconn⟩ := hirr
  -- along a walk, `χ'` agrees with `c` at the end iff it agrees at the start
  have hwalk : ∀ u v : B, (coxeterGraph M).Walk u v → (χ'.colour v = c v ↔ χ'.colour u = c u) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih =>
      exact ih.trans (bool_flip (Glue.colour_ne_of_adj ⟨c, comm_of_colour cs c hc⟩ hadj)
        (Glue.colour_ne_of_adj χ' hadj))
  have hkey : ∀ j, (χ'.colour j = c j ↔ χ'.colour i0 = c i0) := fun j =>
    (hconn.preconnected i0 j).elim fun p => hwalk i0 j p
  by_cases h0 : χ'.colour i0 = c i0
  · left
    funext j
    exact (hkey j).2 h0
  · right
    funext j
    have hj : χ'.colour j ≠ c j := fun hj => h0 ((hkey j).1 hj)
    show χ'.colour j = !c j
    revert hj
    cases χ'.colour j <;> cases c j <;> simp

end Exports

end Opt

end F16
