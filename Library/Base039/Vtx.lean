/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base039.Basic
public import Library.Base039.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F39

namespace Vtx

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {V : Type*} [LinearOrder V]

/-- '2-orbit', 'fixed with w y = y', 'fixed with
w y = -y' are properties of the orbit": on an atom `α` of a complex `Y` under `T`, `α` has kind `C` iff it has
two vertices, kind `A` iff `α = {v}` with `v` fixed by `T` and its point in `Fix(h)`, kind `B` iff `α = {v}`
with `v` fixed by `T` and its point in `Fix(-h)` (every `T`, every eigen datum `E`). -/
theorem hasKind_atom (Y : Finset (Finset V)) (hY : IsComplex Y) (T : V → V) (E : V → ℝ → Prop)
    (α : Finset V) (hα : α ∈ atoms Y T) :
    (HasKind T E α Kind.C ↔ α.card = 2) ∧
      (HasKind T E α Kind.A ↔ ∃ v, α = {v} ∧ T v = v ∧ E v 1) ∧
      (HasKind T E α Kind.B ↔ ∃ v, α = {v} ∧ T v = v ∧ E v (-1)) := by
  obtain ⟨hαY, -, hαT, hαmin⟩ := F39.Shared.mem_atoms.1 hα
  -- the vertex of a singleton atom is fixed
  have hfix1 : ∀ v, α = {v} → T v = v := by
    intro v hv
    rw [hv, Finset.image_singleton] at hαT
    exact Finset.singleton_inj.1 hαT
  -- an atom with more than one vertex has no fixed vertex (a fixed `a` gives the invariant face `{a}`)
  have hnofix : 1 < α.card → ∀ a ∈ α, T a ≠ a := by
    intro hcard a ha hTa
    have hsub : ({a} : Finset V) ⊆ α := Finset.singleton_subset_iff.2 ha
    have h1 : ({a} : Finset V) = α :=
      hαmin {a} (hY.2 α hαY {a} hsub) hsub (Finset.singleton_nonempty a)
        (by rw [Finset.image_singleton, hTa])
    rw [← h1, Finset.card_singleton] at hcard
    exact lt_irrefl 1 hcard
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨v, hv, -, rfl⟩
      exact Finset.card_pair (Ne.symm hv)
    · intro hcard
      obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hcard
      have hc : 1 < ({a, b} : Finset V).card := by
        rw [hcard]
        exact Nat.one_lt_two
      have hmaps : ∀ x ∈ ({a, b} : Finset V), T x ∈ ({a, b} : Finset V) := by
        intro x hx
        rw [← hαT]
        exact Finset.mem_image_of_mem T hx
      have hna : T a ≠ a := hnofix hc a (by simp)
      have hnb : T b ≠ b := hnofix hc b (by simp)
      have hTa : T a = b := by
        rcases Finset.mem_insert.1 (hmaps a (by simp)) with h | h
        · exact absurd h hna
        · exact Finset.mem_singleton.1 h
      have hTb : T b = a := by
        rcases Finset.mem_insert.1 (hmaps b (by simp)) with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h) hnb
      exact ⟨a, hna, by rw [hTa, hTb], by rw [hTa]⟩
  · constructor
    · rintro ⟨v, hv, hE⟩
      exact ⟨v, hv, hfix1 v hv, hE⟩
    · rintro ⟨v, hv, -, hE⟩
      exact ⟨v, hv, hE⟩
  · constructor
    · rintro ⟨v, hv, hE⟩
      exact ⟨v, hv, hfix1 v hv, hE⟩
    · rintro ⟨v, hv, -, hE⟩
      exact ⟨v, hv, hE⟩

end Exports

end Vtx

end F39
