/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Shared
public import Library.Base040.Fibre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.Filt

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

section Filt

variable {V : Type} [LinearOrder V]

/-- `τ = ∅` included. -/
theorem filt_vanish (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (n : ℤ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → Subsingleton (homology (capLink Δ C τ) (n - τ.card))) :
    Subsingleton (homology Δ n) := by
  -- `key k`: `H~_n` of the stage `K_{≤k}` (faces with at most `k` vertices in `C`) vanishes, by induction on `k`.
  have key : ∀ k : ℕ, Subsingleton (homology (stage Δ C k) n) := by
    intro k
    induction k with
    | zero =>
      -- the bottom stage is the fibre over the empty face (`τ = ∅`, `|τ| = 0`, degree `n - 0 = n`)
      rw [Fibre.stage_zero_eq_capLink]
      have := h ∅ hΔ.1 (Finset.empty_subset C)
      rw [Finset.card_empty, Nat.cast_zero, sub_zero] at this
      exact this
    | succ k ih =>

      -- `|τ| = k + 1` of `H~_{n-|τ|}(L_τ)`, each zero by `h`; the base `H~_n(K_{≤k})` is zero by `ih`
      exact Shared.vanish_of_base_rel (stage Δ C k) (stage Δ C (k + 1))
        (Bridge.stage_isComplex Δ C k hΔ) (Bridge.stage_isComplex Δ C (k + 1) hΔ)
        (Bridge.stage_subset_succ Δ C k) n ih
        (Shared.rel_stage_subsingleton Δ C hΔ k n (fun τ hτ hτC _ => h τ hτ hτC))
  -- the top stage `K_{≤|C|}` is `Δ` (rewritten in the hypothesis, not in the goal)
  have := key C.card
  rwa [Bridge.stage_of_card_le Δ C C.card le_rfl] at this

theorem filt_vanish_below (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (d : ℤ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → ∀ q : ℤ, q + τ.card < d → Subsingleton (homology (capLink Δ C τ) q)) :
    ∀ i : ℤ, i < d → Subsingleton (homology Δ i) := by
  intro i hi
  exact filt_vanish Δ C hΔ i (fun τ hτ hτC => h τ hτ hτC (i - τ.card) (by omega))

theorem filt_lowerVanishing (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → ∀ q : ℤ, q + τ.card < dim Δ → Subsingleton (homology (capLink Δ C τ) q)) :
    LowerVanishing Δ := by
  exact filt_vanish_below Δ C hΔ (dim Δ) h

end Filt

end F40.Filt
