/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.D8
public import Library.StepsL1l.M094
public import Library.Steps.D1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P4L7

open UCore F16

/-- The types listed in Theorem 6.1: `A_n`, `B_n`, `F_4`, `H_3`, `H_4`, `I_2(m)` (`G_2 = I_2(6)`). -/
def Listed : TypeName → Prop
  | .A _ => True
  | .B _ => True
  | .I2 _ => True
  | .F4 => True
  | .H3 => True
  | .H4 => True
  | .D _ => False
  | .E6 => False
  | .E7 => False
  | .E8 => False

/-- Under the classification: a finite irreducible Coxeter system has no branch node iff it has a listed type. -/
def UNIT_P4L7 : Prop :=
  UCore.CLASS →
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (_cs : CoxeterSystem M W), IsIrreducible M →
        ((∀ b : B, ¬ D1.IsBranch M b) ↔
          ∃ (T : TypeName) (e : B ≃ Fin T.rank), T.Valid ∧ HasEntries T (CoxeterMatrix.reindex e M) ∧ Listed T)

end P4L7

namespace HXP4L7Aux

open UCore F16

/-- Relabelling carries the neighbour set. -/
theorem nbr_reindex {B B' : Type} (M : CoxeterMatrix B) (e : B ≃ B') (b : B) :
    (F26.coxeterGraph (CoxeterMatrix.reindex e M)).neighborSet (e b) =
      e '' (F26.coxeterGraph M).neighborSet b := by
  ext j
  simp only [SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj, Set.mem_image,
    CoxeterMatrix.reindex_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm j, ⟨fun h => h1 (by rw [h, Equiv.apply_symm_apply]), h2⟩, Equiv.apply_symm_apply e j⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨fun h => h1 (e.injective h), h2⟩

theorem isBranch_reindex_iff {B B' : Type} (M : CoxeterMatrix B) (e : B ≃ B') (b : B) :
    D1.IsBranch (CoxeterMatrix.reindex e M) (e b) ↔ D1.IsBranch M b := by
  unfold D1.IsBranch
  rw [nbr_reindex, Set.ncard_image_of_injective _ e.injective]

/-- Three distinct neighbours make a branch node: -/
theorem branch_of_entries {B : Type} [Fintype B] (N : CoxeterMatrix B) (b x y z : B)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : N b x ≠ 2) (hy : N b y ≠ 2) (hz : N b z ≠ 2) : D1.IsBranch N b := by
  have ax : (F26.coxeterGraph N).Adj b x := by
    simp only [F26.coxeterGraph, SimpleGraph.fromRel_adj]
    exact ⟨hbx, Or.inl hx⟩
  have ay : (F26.coxeterGraph N).Adj b y := by
    simp only [F26.coxeterGraph, SimpleGraph.fromRel_adj]
    exact ⟨hby, Or.inl hy⟩
  have az : (F26.coxeterGraph N).Adj b z := by
    simp only [F26.coxeterGraph, SimpleGraph.fromRel_adj]
    exact ⟨hbz, Or.inl hz⟩
  exact D8Aux.branch_of_three N ax ay az hxy hyz hxz

/-- A node all of whose neighbours are consecutive to it is not a branch node. -/
theorem not_branch_of_path {r : ℕ} (N : CoxeterMatrix (Fin r)) (b : Fin r)
    (h : ∀ j : Fin r, b ≠ j → (N b j ≠ 2 ∨ N j b ≠ 2) → ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)) :
    ¬ D1.IsBranch N b := by
  unfold D1.IsBranch
  intro h3
  let S1 : Set (Fin r) := {j | (j : ℕ) + 1 = b}
  let S2 : Set (Fin r) := {j | (b : ℕ) + 1 = j}
  have hsub : (F26.coxeterGraph N).neighborSet b ⊆ S1 ∪ S2 := by
    intro j hj
    simp only [SimpleGraph.mem_neighborSet, F26.coxeterGraph, SimpleGraph.fromRel_adj] at hj
    rcases h j hj.1 hj.2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  have hS1 : ∀ x ∈ S1, ∀ y ∈ S1, x = y := fun x hx y hy => by
    simp only [S1, Set.mem_setOf_eq] at hx hy
    exact Fin.ext (by omega)
  have hS2 : ∀ x ∈ S2, ∀ y ∈ S2, x = y := fun x hx y hy => by
    simp only [S2, Set.mem_setOf_eq] at hx hy
    exact Fin.ext (by omega)
  have h1 : S1.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr hS1
  have h2 : S2.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr hS2
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le S1 S2)
  omega

theorem adjA (n : ℕ) (i j : Fin n) (hij : i ≠ j) (h : CoxeterMatrix.A n i j ≠ 2) :
    (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
  simp only [CoxeterMatrix.A, Matrix.of_apply] at h
  split_ifs at h with h1 h2
  · exact absurd h1 hij
  · exact h2
  · exact absurd rfl h

theorem adjB (n : ℕ) (i j : Fin n) (hij : i ≠ j) (h : CoxeterMatrix.B n i j ≠ 2) :
    (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [CoxeterMatrix.B, Matrix.of_apply] at h
  split_ifs at h with h1 h2 h3
  · exact absurd h1 hij
  · omega
  · exact h3
  · exact absurd rfl h

/-- No listed type has a branch node. -/
theorem listed_nobranch (T : TypeName) (hL : P4L7.Listed T) (N : CoxeterMatrix (Fin T.rank))
    (hE : HasEntries T N) : ∀ b, ¬ D1.IsBranch N b := by
  cases T with
  | A n =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.A n b j := hE b j
    have e2 : N j b = CoxeterMatrix.A n j b := hE j b
    rw [e1, e2] at hj
    rcases hj with hj | hj
    · exact adjA n b j hbj hj
    · exact (adjA n j b (Ne.symm hbj) hj).symm
  | B n =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.B n b j := hE b j
    have e2 : N j b = CoxeterMatrix.B n j b := hE j b
    rw [e1, e2] at hj
    rcases hj with hj | hj
    · exact adjB n b j hbj hj
    · exact (adjB n j b (Ne.symm hbj) hj).symm
  | I2 k =>
    intro b
    apply not_branch_of_path
    intro j hbj _
    have hb := b.isLt
    have hj := j.isLt
    have hne : (b : ℕ) ≠ j := fun h => hbj (Fin.ext h)
    change (b : ℕ) < 2 at hb
    change (j : ℕ) < 2 at hj
    omega
  | F4 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.F₄ b j := hE b j
    have e2 : N j b = CoxeterMatrix.F₄ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 4), b ≠ j → (CoxeterMatrix.F₄.M b j ≠ 2 ∨ CoxeterMatrix.F₄.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | H3 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.H₃ b j := hE b j
    have e2 : N j b = CoxeterMatrix.H₃ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 3), b ≠ j → (CoxeterMatrix.H₃.M b j ≠ 2 ∨ CoxeterMatrix.H₃.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | H4 =>
    intro b
    apply not_branch_of_path
    intro j hbj hj
    have e1 : N b j = CoxeterMatrix.H₄ b j := hE b j
    have e2 : N j b = CoxeterMatrix.H₄ j b := hE j b
    rw [e1, e2] at hj
    clear e1 e2 hE
    revert b j
    first
      | decide
      | (change ∀ (b j : Fin 4), b ≠ j → (CoxeterMatrix.H₄.M b j ≠ 2 ∨ CoxeterMatrix.H₄.M j b ≠ 2) →
            ((j : ℕ) + 1 = b ∨ (b : ℕ) + 1 = j)
         decide)
      | (intro b j hbj hj
         fin_cases b <;> fin_cases j <;> revert hbj hj <;> first | decide | decide +kernel)
  | D n => exact hL.elim
  | E6 => exact hL.elim
  | E7 => exact hL.elim
  | E8 => exact hL.elim

/-- `D_n` (`n ≥ 4`) has a branch node: `n - 3`, with neighbours `n - 4`, `n - 2`, `n - 1`. -/
theorem branch_D (n : ℕ) (hn : 4 ≤ n) (N : CoxeterMatrix (Fin n)) (hE : ∀ i j, N i j = dEntry n i j) :
    D1.IsBranch N ⟨n - 3, by omega⟩ := by
  apply branch_of_entries N ⟨n - 3, by omega⟩ ⟨n - 4, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  all_goals first
    | (intro h; have := congrArg Fin.val h; simp only at this; omega)
    | (rw [hE]; unfold dEntry
       rw [if_neg (fun h => by have := congrArg Fin.val h; simp only at this; omega), if_pos (by simp only; omega)]
       decide)

theorem branch_E (T : TypeName) (hT : T = .E6 ∨ T = .E7 ∨ T = .E8) (N : CoxeterMatrix (Fin T.rank))
    (hE : HasEntries T N) : ∃ b, D1.IsBranch N b := by
  rcases hT with rfl | rfl | rfl
  · refine ⟨⟨3, by decide⟩, branch_of_entries N ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_⟩ <;> rw [hE] <;> decide
  · refine ⟨⟨3, by decide⟩, branch_of_entries N ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_⟩ <;> rw [hE] <;> decide
  · refine ⟨⟨3, by decide⟩, branch_of_entries N ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_⟩ <;> rw [hE] <;> decide

end HXP4L7Aux

theorem P4L7.unitProof_P4L7 : P4L7.UNIT_P4L7 := by
  intro hC B W _ _ M _ _ cs hirr
  constructor
  · intro hnb
    obtain ⟨T, e, hv, hE⟩ := hC B W M cs hirr
    refine ⟨T, e, hv, hE, ?_⟩
    have key : ∀ b, ¬ D1.IsBranch (CoxeterMatrix.reindex e M) b := by
      intro b hb
      apply hnb (e.symm b)
      rw [← HXP4L7Aux.isBranch_reindex_iff M e, Equiv.apply_symm_apply]
      exact hb
    cases T with
    | A n => trivial
    | B n => trivial
    | I2 k => trivial
    | F4 => trivial
    | H3 => trivial
    | H4 => trivial
    | D n => exact key _ (HXP4L7Aux.branch_D n hv _ hE)
    | E6 => obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E6 (Or.inl rfl) _ hE; exact (key b hb).elim
    | E7 => obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E7 (Or.inr (Or.inl rfl)) _ hE; exact (key b hb).elim
    | E8 => obtain ⟨b, hb⟩ := HXP4L7Aux.branch_E .E8 (Or.inr (Or.inr rfl)) _ hE; exact (key b hb).elim
  · rintro ⟨T, e, _, hE, hL⟩ b hb
    exact HXP4L7Aux.listed_nobranch T hL _ hE (e b) ((HXP4L7Aux.isBranch_reindex_iff M e b).mpr hb)
