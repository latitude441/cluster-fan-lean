/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lyr
public import Library.Steps.W4e
public import Library.Base026.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace SLU

open F26

/-- The slices: every positive root is in exactly one of `A_1, ..., A_h` (exactly one slice, and that
slice has `1 ≤ s ≤ h`); and every label `b` (a positive root or a negative simple root `-α_i`) is in exactly one slice. -/
def UNIT_SLU : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool),
      -- every positive root is in exactly one slice, and that slice is one of `A_1, ..., A_h`
      (∀ γ ∈ positiveRoots cs, (∃! s : ℕ, W4B.InSlice χ e γ s) ∧
        ∀ s : ℕ, W4B.InSlice χ e γ s → 1 ≤ s ∧ s ≤ χ.order) ∧
      -- every label is in exactly one slice
      (∀ b : B →₀ ℝ, (b ∈ positiveRoots cs ∨ ∃ i : B, b = -simpleRoot i) → ∃! s : ℕ, W4B.InSlice χ e b s)

end SLU

namespace HXSLUAux

open F26

theorem slice_of_layer {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (s : ℕ) (hs : W4B.IsLayer χ (!e) γ s) :
    W4B.InSlice χ e γ s := by
  obtain ⟨i, hi, hγi⟩ := HXW4EAux.layer_form cs χ (!e) γ s hs
  obtain ⟨h1, h2, -⟩ := hs
  right; left
  refine ⟨h1, h2, i, ?_, ?_⟩
  · simpa only [Bool.not_not] using hi
  · simpa only [Bool.not_not] using hγi

theorem mid_pos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (b : B →₀ ℝ) (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ χ.order)
    (i : B) (hi : χ.colour i = (if Odd s then e else !e))
    (hb : b = CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s - 1)) (simpleRoot i)) :
    b ∈ positiveRoots cs := by
  have hc : χ.colour i = (if Even (s - 1) then !(!e) else !e) := by
    rw [hi, Bool.not_not]
    rcases Nat.even_or_odd (s - 1) with h | h
    · have : Odd s := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, by omega⟩
      simp [this, h]
    · have : ¬ Odd s := by
        rintro ⟨k, hk⟩
        obtain ⟨k', hk'⟩ := h
        omega
      have h' : ¬ Even (s - 1) := Nat.not_even_iff_odd.mpr h
      simp [this, h']
  have := HXLYRAux.xx_pos cs hirr χ (!e) (s - 1) (by omega) i hc
  rw [hb]
  simpa only [Bool.not_not] using this

/-- A slice with a positive root is a middle slice. -/
theorem pos_mid {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) (hγ : γ ∈ positiveRoots cs) (s : ℕ) (hs : W4B.InSlice χ e γ s) :
    1 ≤ s ∧ s ≤ χ.order := by
  rcases hs with ⟨-, i, -, rfl⟩ | ⟨h1, h2, -⟩ | ⟨-, j, -, rfl⟩
  · exact absurd hγ.2 (HXW4BAux.not_nonneg_neg_simple i)
  · exact ⟨h1, h2⟩
  · exact absurd hγ.2 (HXW4BAux.not_nonneg_neg_simple j)

end HXSLUAux

open HXSLUAux F26 in

theorem SLU.unitProof_SLU : SLU.UNIT_SLU := by
  intro B W _ M _ _ cs hirr χ e
  have posU : ∀ γ ∈ positiveRoots cs, (∃! s : ℕ, W4B.InSlice χ e γ s) := by
    intro γ hγ
    obtain ⟨s', hs', -⟩ := (LYR.unitProof_LYR B W M cs hirr χ (!e)).2.2.1 γ hγ
    refine ⟨s', slice_of_layer cs χ e γ s' hs', fun t ht => ?_⟩
    have hb := pos_mid cs χ e γ hγ t ht
    have hb' := pos_mid cs χ e γ hγ s' (slice_of_layer cs χ e γ s' hs')
    have l1 := (W4B.unitProof_W4B B W M cs hirr χ e).1 γ hγ t ht
    have l2 := (W4B.unitProof_W4B B W M cs hirr χ e).1 γ hγ s' (slice_of_layer cs χ e γ s' hs')
    have := ((LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 γ hγ).unique l1 l2
    omega
  refine ⟨fun γ hγ => ⟨posU γ hγ, pos_mid cs χ e γ hγ⟩, ?_⟩
  rintro b (hb | ⟨i, rfl⟩)
  · exact posU b hb
  · -- a negative simple root: in `A_0` if `i ∈ J'`, in `A_(h+1)` if `i ∈ J`, and in no middle slice
    have notmid : ∀ t, W4B.InSlice χ e (-simpleRoot i) t → t = 0 ∨ t = χ.order + 1 := by
      intro t ht
      rcases ht with ⟨h0, -⟩ | ⟨h1, h2, k, hk, hb⟩ | ⟨h3, -⟩
      · exact Or.inl h0
      · exact absurd (mid_pos cs hirr χ e _ t h1 h2 k hk hb).2 (HXW4BAux.not_nonneg_neg_simple i)
      · exact Or.inr h3
    have hinj : ∀ k : B, -simpleRoot i = -simpleRoot k → i = k := by
      intro k hk
      have hk' : simpleRoot i = simpleRoot k := neg_injective hk
      unfold simpleRoot at hk'
      exact (Finsupp.single_left_injective one_ne_zero) hk'
    cases hc : χ.colour i == e with
    | true =>
      have hce : χ.colour i = e := by simpa using hc
      refine ⟨χ.order + 1, Or.inr (Or.inr ⟨rfl, i, hce, rfl⟩), fun t ht => ?_⟩
      rcases notmid t ht with h0 | h0
      · rcases ht with ⟨-, k, hk, hik⟩ | ⟨h1, -⟩ | ⟨h3, -⟩
        · have := hinj k hik
          subst this
          rw [hce] at hk
          cases e <;> simp at hk
        · omega
        · omega
      · exact h0
    | false =>
      have hce : χ.colour i = !e := by
        have : χ.colour i ≠ e := by simpa using hc
        cases h : χ.colour i <;> cases e <;> simp_all
      refine ⟨0, Or.inl ⟨rfl, i, hce, rfl⟩, fun t ht => ?_⟩
      rcases notmid t ht with h0 | h0
      · exact h0
      · rcases ht with ⟨h0', -⟩ | ⟨h1, h2, -⟩ | ⟨-, k, hk, hik⟩
        · exact h0'
        · omega
        · have := hinj k hik
          subst this
          rw [hce] at hk
          cases e <;> simp at hk
