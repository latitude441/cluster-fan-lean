/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Library.ThirdParty.PaperLib.Algebra.ClusterScattering.TropicalSeed

import Library.ThirdParty.PaperLib.Algebra.ClusterScattering.ScatteringMutation

/-! Changed copy of a file of github.com/google-deepmind/formal-papers (PaperLib/Algebra/ClusterScattering/ScatteringSignCoherence.lean). Changed here: the module names, and what the Lean version of this repository needs. -/

/-! TRIMMED COPY (for this repository) of PaperLib.Algebra.ClusterScattering.ScatteringSignCoherence at the pin
7f25530861ff70bbdf0eaaf1e2710275dd63c378: the declarations below are byte copies; the declarations that need the Kac-Moody
real-root modules (PaperLib.Algebra.ClusterScattering.SignCoherence and its Cartan-matrix imports) are left out. -/

@[expose] public section

open Matrix

namespace TauCeti

/-- **Gross–Hacking–Keel–Kontsevich $c$-vector sign-coherence theorem**
(Gross–Hacking–Keel–Kontsevich 2018, *J. Amer. Math. Soc.* 31, 497–608): every skew-symmetrizable
square integer exchange matrix `B₀ : Matrix I I ℤ` on a finite index set `I` has a sign-coherent
tropical `Y`-seed pattern. -/
theorem grossHackingKeelKontsevich_signCoherence.{u}
    {I : Type u} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) : HasSignCoherentYSeedPattern B₀ :=
  grossHackingKeelKontsevich_signCoherence_proof hB₀

section Corollaries

universe u

private theorem pos_or_neg_of_isSignCoherentVec_of_ne_zero {I : Type*} {c : I → ℤ}
    (hc0 : c ≠ 0) (hc : IsSignCoherentVec c) : 0 < c ∨ c < 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  rcases isSignCoherentVec_iff.mp hc with hpos | hneg
  · exact Or.inl (Pi.lt_def.mpr ⟨hpos, j₀, lt_of_le_of_ne (hpos j₀) (Ne.symm hj₀)⟩)
  · exact Or.inr (Pi.lt_def.mpr ⟨hneg, j₀, lt_of_le_of_ne (hneg j₀) hj₀⟩)

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ` and every mutation word `w : List I`, the
tropical `Y`-seed `ySeedAtWord B₀ w` is sign-coherent. -/
theorem isSignCoherent_ySeedAtWord_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) : (ySeedAtWord B₀ w).IsSignCoherent :=
  (hasSignCoherentYSeedPattern_iff_forall_word B₀).mp
    (grossHackingKeelKontsevich_signCoherence hB₀) w

/-- For every skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and index `i`,
the `i`-th tropical `c`-vector `(ySeedAtWord B₀ w).cMatrix i` is sign-coherent. -/
theorem isSignCoherentVec_cMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    IsSignCoherentVec ((ySeedAtWord B₀ w).cMatrix i) :=
  TropicalYSeed.isSignCoherent_iff.mp (isSignCoherent_ySeedAtWord_of_isSkewSymmetrizer hB₀ w) i

/-- Every tropical `c`-vector `(ySeedAtWord B₀ w).cMatrix i` of a skew-symmetrizable exchange matrix
`B₀` is strictly positive or strictly negative in the pointwise order on `I → ℤ`. -/
theorem pos_or_neg_cMatrix_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i : I) :
    0 < (ySeedAtWord B₀ w).cMatrix i ∨ (ySeedAtWord B₀ w).cMatrix i < 0 :=
  pos_or_neg_of_isSignCoherentVec_of_ne_zero (ySeedAtWord_cMatrix_ne_zero B₀ w i)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w i)

/-- Mutating `ySeedAtWord B₀ w` twice in direction `k` recovers `ySeedAtWord B₀ w` for every
skew-symmetrizable `B₀ : Matrix I I ℤ`, mutation word `w : List I`, and direction `k : I`. -/
theorem mutate_mutate_ySeedAtWord_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (k : I) :
    ((ySeedAtWord B₀ w).mutate k).mutate k = ySeedAtWord B₀ w :=
  mutate_mutate_of_isSignCoherentVec (ySeedAtWord B₀ w) (ySeedAtWord_cMatrix_ne_zero B₀ w k)
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ w k)

/-- Adjacent equal mutation directions `k :: k` cancel in `ySeedAtWord B₀` for every
skew-symmetrizable `B₀ : Matrix I I ℤ`. -/
theorem ySeedAtWord_append_cons_cons_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (u : List I) (k : I) (v : List I) :
    ySeedAtWord B₀ (u ++ k :: k :: v) = ySeedAtWord B₀ (u ++ v) :=
  ySeedAtWord_append_cons_cons_of_isSignCoherentVec
    (isSignCoherentVec_cMatrix_of_isSkewSymmetrizer hB₀ u k) v

/-- Evaluating `ySeedAtWord B₀` along `w ++ w.reverse` recovers `initialYSeed B₀` for every
skew-symmetrizable `B₀ : Matrix I I ℤ` and mutation word `w : List I`. -/
theorem ySeedAtWord_append_reverse_of_isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    ySeedAtWord B₀ (w ++ w.reverse) = initialYSeed B₀ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    have hsplit : (u ++ [k]) ++ (u ++ [k]).reverse = u ++ k :: k :: u.reverse := by
      simp [List.append_assoc]
    rw [hsplit, ySeedAtWord_append_cons_cons_of_isSkewSymmetrizer hB₀ u k u.reverse, ih]

end Corollaries

end TauCeti
