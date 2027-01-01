/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Fibre
public import Library.Base040.PairTop
public import Library.Base040.Pair
public import Library.Base040.Filt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section Bridge

variable {V : Type} [LinearOrder V]

/-- the fibre over a
face `β` is `lk_{X'}(β)[V - V'']`; -/
theorem capLink_eq_induced [Fintype V] (Δ : Finset (Finset V)) (C τ : Finset V) :
    capLink Δ C τ = induced (link Δ τ) Cᶜ := by
  exact Fibre.capLink_eq_induced Δ C τ

/-- `β` runs over the faces
of `X'[V'']` with `k` vertices; -/
theorem capFaces_eq_induced (Δ : Finset (Finset V)) (C : Finset V) (k : ℕ) :
    capFaces Δ C k = (induced Δ C).filter (fun τ => τ.card = k) := by
  exact Fibre.capFaces_eq_induced Δ C k

/-- the faces
with no `V''`-vertex form the bottom of the filtration, and `β = ∅` gives `H~_q(X'[V - V''])`; -/
theorem stage_zero_eq_capLink (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = capLink Δ C ∅ := by
  exact Fibre.stage_zero_eq_capLink Δ C

end Bridge

section Pair

variable {V : Type} [LinearOrder V]

/-- "If p = d: -/
theorem pair_lemma_top (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (hAv : LowerVanishing A) (hd : dim A = dim B) :
    LowerVanishing B ↔ ∀ i : ℤ, i < dim B → Subsingleton (relHomology B A i) := by
  exact PairTop.pair_lemma_top A B hA hB hAB hAv hd

end Pair

section Pair

variable {V : Type} [LinearOrder V]

/-- "Let X be a subcomplex of X', X
LV of dimension p, dim X' = d. -/
theorem pair_lemma (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (hAv : LowerVanishing A) (hd : dim A < dim B) :
    LowerVanishing B ↔
      ((∀ i : ℤ, i < dim B → i ≠ dim A → i ≠ dim A + 1 → Subsingleton (relHomology B A i)) ∧
        Subsingleton (relHomology B A (dim A)) ∧
        (dim A + 1 < dim B → Function.Bijective (connHom B A (dim A + 1) (dim A))) ∧
        (dim A + 1 = dim B → Function.Surjective (connHom B A (dim A + 1) (dim A)))) := by
  exact Pair.pair_lemma A B hA hB hAB hAv hd

end Pair

section Filt

variable {V : Type} [LinearOrder V]

/-- the attachment form): if every E^1 term of total degree `n` vanishes -- `H~_{n - |τ|}(L_τ) = 0`
for every face `τ ⊆ C` of `Δ`, `τ = ∅` included (`L_∅ = Δ[V \ C]`) -- then `H~_n(Δ) = 0` ("converging to H~_{k+q}(X')"). -/
theorem filt_vanish (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (n : ℤ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → Subsingleton (homology (capLink Δ C τ) (n - τ.card))) :
    Subsingleton (homology Δ n) := by
  exact Filt.filt_vanish Δ C hΔ n h

end Filt

section Filt

variable {V : Type} [LinearOrder V]

/-- if `H~_q(L_τ) = 0` whenever `q + |τ| < d` (every face `τ ⊆ C` of `Δ`, `τ = ∅` included), then `H~_i(Δ) = 0` for every
`i < d`. -/
theorem filt_vanish_below (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (d : ℤ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → ∀ q : ℤ, q + τ.card < d → Subsingleton (homology (capLink Δ C τ) q)) :
    ∀ i : ℤ, i < d → Subsingleton (homology Δ i) := by
  exact Filt.filt_vanish_below Δ C hΔ d h

end Filt

section Filt

variable {V : Type} [LinearOrder V]

/-- if `H~_q(L_τ) = 0` whenever `q + |τ| < dim Δ`, then `Δ` has lower vanishing. -/
theorem filt_lowerVanishing (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → ∀ q : ℤ, q + τ.card < dim Δ → Subsingleton (homology (capLink Δ C τ) q)) :
    LowerVanishing Δ := by
  exact Filt.filt_lowerVanishing Δ C hΔ h

end Filt

end F40
