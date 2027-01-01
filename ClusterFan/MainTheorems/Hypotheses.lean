/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Challenge
public import Library.Steps.L73foldx
public import Library.Steps.Fussfanab
public import Library.Steps.Fussroot
public import Library.Steps.Clspace
public import Library.Steps.Viii10c

@[expose] public section

/-!
# The hypotheses of the main theorems can hold

=== HAND PROOF
All eight theorems speak of a finite irreducible Coxeter system with a two-colouring. `system`: the group of type `A_n` is finite, its diagram is connected, and its nodes have the colouring by parity. `small_case` and `large_case`: type `A_3` with `m = 1` is a case of
part (1) of Theorem A of the geometry paper; type `A_4` with `m = 2` is a case of part (2), because its rank is 4 and `m` is not 1. `atlas`: the exchange graph of the first matrix exists for each two-coloured system (`CLCHART.unitProof_CLSPACE`).
`orientation`: number the nodes and let there be one arrow from `i` to `j` if `m_ij = 3` and `i` has the smaller number. As `m_ij = m_ji` and `m_ii = 1`, two nodes with `m_ij = 3` are different and have one arrow in one
direction, and all other pairs have none. `oriented_system`: in type `A_n` two different nodes have `m_ij = 3` if they are neighbours and `m_ij = 2` if not.

=== FIDELITY
These are not statements of the papers. They show that no main theorem is true only because its hypotheses contradict each other.
-/

namespace ClusterFan.Hypotheses

open ClusterFan.Challenge

/-- For each `n ≥ 1` there is a finite irreducible Coxeter system of type `A_n`, and it has a two-colouring. -/
theorem system (n : ℕ) (hn : 0 < n) : ∃ (W : Type) (_ : Group W) (_ : Finite W) (cs : CoxeterSystem (CoxeterMatrix.A n) W),
    Nonempty (F16.Bicolouring cs) ∧ F16.IsIrreducible (CoxeterMatrix.A n) := by
  let cs := (CoxeterMatrix.A n).toCoxeterSystem
  haveI : Finite (CoxeterMatrix.A n).Group := FOLDB.finite_A cs
  have h : F16.IsIrreducible (CoxeterMatrix.A n) := FUSSFIX.irr_typeA hn
  exact ⟨_, inferInstance, inferInstance, cs, FUSSROOT.col_A cs, h⟩

/-- The hypotheses of the Main Theorem, of Theorems A to D of the fan paper and of Theorems A to C of the geometry paper hold: type `A_3`. -/
theorem hypotheses : ∃ (B : Type) (W : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Group W),
    Finite W ∧ ∃ (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (_ : F16.Bicolouring cs), F16.IsIrreducible M := by
  obtain ⟨W, i1, i2, cs, ⟨χ⟩, h2⟩ := system 3 (by norm_num)
  exact ⟨Fin 3, W, inferInstance, inferInstance, i1, i2, _, cs, χ, h2⟩

/-- Theorem A (1) of the geometry paper has cases: type `A_3`, `m = 1`. -/
theorem small_case : Small (CoxeterMatrix.A 3) 1 := Or.inr (Or.inl ⟨Equiv.refl _, fun _ _ => rfl⟩)

/-- Theorem A (2) of the geometry paper has cases: type `A_4`, `m = 2`. -/
theorem large_case : ¬ Small (CoxeterMatrix.A 4) 2 := by
  rintro (h | ⟨e, -⟩ | ⟨h, -⟩)
  · simp at h
  · have := Fintype.card_congr e; simp at this
  · norm_num at h

/-- The exchange graphs of Theorem B of the geometry paper exist for each two-coloured Coxeter system. -/
theorem atlas {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) :
    ∃ (A : CLCHART.TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), ∀ i j, A.v s₀ (e₀ i) (e₀ j) = CLCHART.v0 χ i j :=
  CLCHART.unitProof_CLSPACE.1 B (CLCHART.v0 χ)

/-- The number of the proofs of `p`, as a type with at most one element, is 1 if `p` holds, and 0 if not. -/
theorem card_arrow (p : Prop) [Decidable p] (i : Fintype (PLift p)) : @Fintype.card (PLift p) i = if p then 1 else 0 := by
  by_cases h : p
  · rw [if_pos h]
    exact Fintype.card_eq_one_iff.2 ⟨PLift.up h, fun y => by cases y; rfl⟩
  · rw [if_neg h]
    exact Fintype.card_eq_zero_iff.2 ⟨fun y => h y.down⟩

/-- **Each diagram has an orientation.** For each Coxeter matrix on a finite set there is a quiver with one arrow, in one of the two directions, between `i` and `j` if `m_ij = 3`, and no arrow between
them in all other cases. Number the nodes; the arrow goes from the smaller number to the larger one. -/
theorem orientation {B : Type} [Fintype B] (M : CoxeterMatrix B) : ∃ (_ : Quiver.{0} B) (_ : ∀ i j : B, Fintype (i ⟶ j)), VIII10C.IsOrient M := by
  obtain ⟨f, hf⟩ : ∃ f : B → ℕ, Function.Injective f :=
    ⟨fun i => (Fintype.equivFin B i : ℕ), fun i j h => (Fintype.equivFin B).injective (Fin.ext h)⟩
  refine ⟨⟨fun i j => PLift (M i j = 3 ∧ f i < f j)⟩, fun i j => (inferInstance : Fintype (PLift (M i j = 3 ∧ f i < f j))), ?_⟩
  intro i j
  have h1 := card_arrow (M i j = 3 ∧ f i < f j) inferInstance
  have h2 := card_arrow (M j i = 3 ∧ f j < f i) inferInstance
  have hs : M j i = M i j := M.symmetric j i
  have key : ∀ x y : ℕ, x = (if M i j = 3 ∧ f i < f j then 1 else 0) → y = (if M j i = 3 ∧ f j < f i then 1 else 0) → x + y = if M i j = 3 then 1 else 0 := by
    intro x y hx hy
    by_cases h : M i j = 3
    · have h' : M j i = 3 := hs.trans h
      have hne : f i ≠ f j := by
        intro he
        have hij : i = j := hf he
        rw [hij, M.diagonal] at h
        omega
      rw [if_pos h]
      rcases lt_or_gt_of_ne hne with hl | hl
      · have p1 : M i j = 3 ∧ f i < f j := ⟨h, hl⟩
        have p2 : ¬ (M j i = 3 ∧ f j < f i) := fun k => lt_asymm hl k.2
        rw [if_pos p1] at hx
        rw [if_neg p2] at hy
        omega
      · have p1 : ¬ (M i j = 3 ∧ f i < f j) := fun k => lt_asymm hl k.2
        have p2 : M j i = 3 ∧ f j < f i := ⟨h', hl⟩
        rw [if_neg p1] at hx
        rw [if_pos p2] at hy
        omega
    · have p1 : ¬ (M i j = 3 ∧ f i < f j) := fun k => h k.1
      have p2 : ¬ (M j i = 3 ∧ f j < f i) := fun k => h (hs.symm.trans k.1)
      rw [if_neg h]
      rw [if_neg p1] at hx
      rw [if_neg p2] at hy
      omega
  exact key _ _ h1 h2

/-- The hypotheses of Corollary 8.8 of the geometry paper hold: for each `n ≥ 1` the diagram of type `A_n` is connected and simply laced, its group is finite, and it has an orientation. -/
theorem oriented_system (n : ℕ) (hn : 0 < n) : ∃ (W : Type) (_ : Group W) (_ : Finite W) (_ : CoxeterSystem (CoxeterMatrix.A n) W)
    (_ : Quiver.{0} (Fin n)) (_ : ∀ i j : Fin n, Fintype (i ⟶ j)),
    F16.IsIrreducible (CoxeterMatrix.A n) ∧ (∀ i j, i ≠ j → CoxeterMatrix.A n i j = 2 ∨ CoxeterMatrix.A n i j = 3) ∧ VIII10C.IsOrient (CoxeterMatrix.A n) := by
  obtain ⟨W, i1, i2, cs, -, h⟩ := system n hn
  obtain ⟨q, r, hq⟩ := orientation (CoxeterMatrix.A n)
  refine ⟨W, i1, i2, cs, q, r, h, fun i j hij => ?_, hq⟩
  have e : CoxeterMatrix.A n i j = if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := rfl
  rw [e, if_neg hij]
  by_cases k : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
  · exact Or.inr (if_pos k)
  · exact Or.inl (if_neg k)

end ClusterFan.Hypotheses
