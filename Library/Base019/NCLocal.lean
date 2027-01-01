/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base019.Glue
public import Library.Base019.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F19

namespace NCLocal

section Cycle

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Along a label-3 path, `p x` is adjacent to its predecessor `p (x - 1)` (`x > 0`). -/
theorem adj_pred {n : ℕ} {p : Fin n → B} (hp : IsLabel3Path M p) (x : Fin n) (hx : 0 < (x : ℕ)) :
    (coxeterGraph M).Adj (p x) (p ⟨(x : ℕ) - 1, by have := x.isLt; omega⟩) := by
  rw [Glue.adj_iff_of_isLabel3Path hp]
  right
  show (x : ℕ) - 1 + 1 = x
  omega

/-- Along a label-3 path, `p x` is adjacent to its successor `p (x + 1)` (`x + 1 < n`). -/
theorem adj_succ {n : ℕ} {p : Fin n → B} (hp : IsLabel3Path M p) (x : Fin n) (hx : (x : ℕ) + 1 < n) :
    (coxeterGraph M).Adj (p x) (p ⟨(x : ℕ) + 1, hx⟩) := by
  rw [Glue.adj_iff_of_isLabel3Path hp]
  left
  rfl

/-- for finite `W`, a node `k` off a label-3 path is not adjacent to
two path nodes `p a`, `p b` (`a < b`): otherwise every node of `S = {k} ∪ {p x : -/
theorem no_two_path_nbrs [Finite W] (cs : CoxeterSystem M W) {n : ℕ} {p : Fin n → B}
    (hp : IsLabel3Path M p) {k : B} (hk : k ∉ Set.range p) {a b : Fin n} (hab : (a : ℕ) < b)
    (ha : (coxeterGraph M).Adj (p a) k) (hb : (coxeterGraph M).Adj (p b) k) : False := by
  classical
  let S : Finset B :=
    insert k ((Finset.univ.filter (fun x : Fin n => (a : ℕ) ≤ x ∧ (x : ℕ) ≤ b)).image p)
  have hkS : k ∈ S := Finset.mem_insert_self _ _
  have hpS : ∀ x : Fin n, (a : ℕ) ≤ x → (x : ℕ) ≤ b → p x ∈ S := fun x h1 h2 =>
    Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
  have hne : ∀ x : Fin n, p x ≠ k := fun x h => hk ⟨x, h⟩
  have hpne : ∀ x y : Fin n, (x : ℕ) ≠ y → p x ≠ p y := fun x y hxy h =>
    hxy (congrArg Fin.val (hp.1 h))
  have hcyc : ∀ y ∈ S, ∃ x z : B, x ≠ z ∧ x ∈ S ∧ z ∈ S ∧
      (coxeterGraph M).Adj y x ∧ (coxeterGraph M).Adj y z := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨p a, p b, hpne a b (Nat.ne_of_lt hab), hpS a le_rfl hab.le, hpS b hab.le le_rfl,
        ha.symm, hb.symm⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨-, hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hxn := x.isLt
      have hbn := b.isLt
      rcases Nat.lt_or_ge (a : ℕ) x with h1 | h1
      · have hx0 : 0 < (x : ℕ) := by omega
        rcases Nat.lt_or_ge (x : ℕ) b with h2 | h2
        · -- an interior node: its two path neighbours
          have hs : (x : ℕ) + 1 < n := by omega
          refine ⟨p ⟨(x : ℕ) - 1, by omega⟩, p ⟨(x : ℕ) + 1, hs⟩,
            hpne _ _ (by simp only [ne_eq]; omega),
            hpS _ (by simp only; omega) (by simp only; omega),
            hpS _ (by simp only; omega) (by simp only; omega),
            adj_pred hp x hx0, adj_succ hp x hs⟩
        · -- the end `p b`: neighbours `k` and its predecessor
          have hxb : x = b := Fin.ext (by omega)
          have hbx : (coxeterGraph M).Adj (p x) k := hxb ▸ hb
          exact ⟨k, p ⟨(x : ℕ) - 1, by omega⟩, (hne _).symm, hkS,
            hpS _ (by simp only; omega) (by simp only; omega), hbx,
            adj_pred hp x hx0⟩
      · -- the end `p a`: neighbours `k` and its successor
        have hxa : x = a := Fin.ext (by omega)
        have hax : (coxeterGraph M).Adj (p x) k := hxa ▸ ha
        have hs : (x : ℕ) + 1 < n := by omega
        exact ⟨k, p ⟨(x : ℕ) + 1, hs⟩, (hne _).symm, hkS,
          hpS _ (by simp only; omega) (by simp only; omega), hax,
          adj_succ hp x hs⟩
  have hsum := Glue.geometricForm_sum_nonpos S hcyc
  have hpos := Glue.geometricForm_pos cs _ (Glue.sum_simpleRoot_ne_zero hkS)
  linarith

end Cycle

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- every
`k ∈ N'` has the colour of `p 0` and exactly one neighbour `p s` on the path, `s` odd. -/
theorem ncLocalA [Finite W] (cs : CoxeterSystem M W) {q : ℕ} (p : Fin (2 * q + 2) → B)
    (hp : IsLabel3Path M p) (c : B → Bool) (hc : ∀ i j, i ≠ j → c i = c j → M i j = 2) :
    Defs.NCLocalA M c p := by
  intro k hk
  simp only [b2N, b2I, Set.mem_ofPred_eq] at hk
  obtain ⟨hkr, i, ⟨s, hs, rfl⟩, hadj⟩ := hk
  refine ⟨?_, s, hs, hadj, ?_⟩
  · -- the colour: `p s` (s odd) has the other colour than `p 0`, and `k ~ p s`
    have halt : c (p s) = c (p 0) ↔ Even (s : ℕ) :=
      Glue.alternation p hp c hc (s : ℕ) s.isLt (by omega)
    have h1 : c (p s) ≠ c (p 0) := fun h => (Nat.not_even_iff_odd.mpr hs) (halt.mp h)
    have h2 : c (p s) ≠ c k := Glue.colour_ne_of_adj hc hadj
    revert h1 h2
    cases c (p s) <;> cases c k <;> cases c (p 0) <;> decide
  · -- uniqueness of the path neighbour
    intro t ht
    by_contra hts
    rcases Nat.lt_or_gt_of_ne (fun h : (t : ℕ) = s => hts (Fin.ext h)) with h | h
    · exact no_two_path_nbrs cs hp hkr h ht hadj
    · exact no_two_path_nbrs cs hp hkr h hadj ht

end Exports

end NCLocal

end F19
