/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Colour

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Three Booleans: if `b₀ ≠ b₁`, then `b₁ ≠ c` iff not `b₀ ≠ c`. -/
theorem bool_ne_flip (b₀ b₁ c : Bool) (h : b₀ ≠ b₁) : (b₁ ≠ c ↔ ¬ b₀ ≠ c) := by
  cases b₀ <;> cases b₁ <;> cases c <;> simp_all

/-- Along a label-3 path `x` whose first node is joined to `a` by a label-3 edge, the colour of `x k`
differs from the colour of `a` iff `k` is even. -/
theorem colour_ne_iff_even {cs : CoxeterSystem M W} (χ : Bicolouring cs) {n : ℕ} (x : Fin n → B)
    (hx : IsLabel3Path M x) {a : B}
    (hadj : ∀ k : Fin n, M a (x k) = if (k : ℕ) = 0 then 3 else 2) :
    ∀ (m : ℕ) (hm : m < n), (χ.colour (x ⟨m, hm⟩) ≠ χ.colour a ↔ Even m) := by
  obtain ⟨hinj, h3, -⟩ := hx
  intro m
  induction m with
  | zero =>
    intro hm
    have h0 : M a (x ⟨0, hm⟩) = 3 := by simpa using hadj ⟨0, hm⟩
    have hne : x ⟨0, hm⟩ ≠ a := by
      intro he
      rw [he, M.diagonal] at h0
      omega
    refine ⟨fun _ => ⟨0, rfl⟩, fun _ hc => ?_⟩
    have h2 := Glue.coxeterMatrix_eq_two_of_colour_eq χ hne hc
    rw [M.symmetric] at h2
    omega
  | succ m ih =>
    intro hm
    have hm' : m < n := by omega
    have ih' := ih hm'
    have h3' : M (x ⟨m, hm'⟩) (x ⟨m + 1, hm⟩) = 3 := h3 ⟨m, hm'⟩ ⟨m + 1, hm⟩ rfl
    have hne : x ⟨m, hm'⟩ ≠ x ⟨m + 1, hm⟩ := fun he => by
      have := Fin.mk.inj_iff.mp (hinj he)
      omega
    have hcol : χ.colour (x ⟨m, hm'⟩) ≠ χ.colour (x ⟨m + 1, hm⟩) := fun hc => by
      have h2 := Glue.coxeterMatrix_eq_two_of_colour_eq χ hne hc
      omega
    rw [Nat.even_add_one, ← ih']
    exact bool_ne_flip _ _ _ hcol

/-- **The colour form of `c_X`** (export). -/
theorem cX_eq_sum_filter {cs : CoxeterSystem M W} (χ : Bicolouring cs) {n : ℕ} (x : Fin n → B)
    (hx : IsLabel3Path M x) {a : B} (hadj : ∀ k : Fin n, M a (x k) = if (k : ℕ) = 0 then 3 else 2)
    (C1 : Finset B) (hrange : Set.range x = (C1 : Set B)) :
    cX x = ∑ i ∈ C1.filter (fun i => χ.colour i ≠ χ.colour a), simpleRoot i := by
  have hcol : ∀ k : Fin n, (χ.colour (x k) ≠ χ.colour a ↔ Even (k : ℕ)) := fun k =>
    colour_ne_iff_even χ x hx hadj k k.isLt
  have hmemC : ∀ k : Fin n, x k ∈ C1 := fun k => by
    have hk : x k ∈ Set.range x := Set.mem_range_self k
    rw [hrange] at hk
    exact Finset.mem_coe.mp hk
  unfold cX
  refine Finset.sum_bij (fun k _ => x k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hmemC k, (hcol k).mpr hk.2⟩
  · intro k₁ _ k₂ _ h
    exact hx.1 h
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hir : i ∈ Set.range x := by
      rw [hrange]
      exact Finset.mem_coe.mpr hi.1
    obtain ⟨k, rfl⟩ := hir
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol k).mp hi.2⟩, rfl⟩
  · intro k _
    rfl

end F13.Colour
