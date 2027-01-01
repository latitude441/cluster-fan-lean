/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.Pair

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

section Pair

variable {V : Type} [LinearOrder V]

/-- the connecting map is
`connHom B A (dim A + 1) (dim A)`. -/
theorem pair_lemma (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (hAv : LowerVanishing A) (hd : dim A < dim B) :
    LowerVanishing B ↔
      ((∀ i : ℤ, i < dim B → i ≠ dim A → i ≠ dim A + 1 → Subsingleton (relHomology B A i)) ∧
        Subsingleton (relHomology B A (dim A)) ∧
        (dim A + 1 < dim B → Function.Bijective (connHom B A (dim A + 1) (dim A))) ∧
        (dim A + 1 = dim B → Function.Surjective (connHom B A (dim A + 1) (dim A)))) := by
  -- H~_j(A) = 0 for every j other than p = dim A: below p by `hAv`, above p since A has no faces there.
  have hAj : ∀ j : ℤ, j ≠ dim A → Subsingleton (homology A j) := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact hAv j hlt
    · exact Shared.homology_subsingleton_of_gt A j hgt
  -- i = p: H~_p(B) = 0 ↔ (∂_{p+1} onto ∧ H_p(B, A) = 0), as H~_{p-1}(A) = 0.
  have hp := Shared.vanish_iff_surj_rel A B hA hB hAB (dim A) (hAj (dim A - 1) (by omega))
  -- i = p + 1: H~_{p+1}(B) = 0 ↔ ∂_{p+1} injective, as H~_{p+1}(A) = 0 (k = p given as an equation).
  have hq := Shared.vanish_iff_inj A B hA hB hAB (dim A + 1) (dim A) (by omega)
    (hAj (dim A + 1) (by omega))
  constructor
  · intro hBv
    refine ⟨?_, (hp.1 (hBv (dim A) hd)).2, ?_, ?_⟩
    · -- i < d, i ∉ {p, p + 1}: H~_i(A) = H~_{i-1}(A) = 0, so H~_i(B) = 0 ↔ H_i(B, A) = 0.
      intro i hi hi1 hi2
      exact (Shared.vanish_iff_rel A B hA hB hAB i (hAj i hi1) (hAj (i - 1) (by omega))).1 (hBv i hi)
    · -- p + 1 < d: injective (from i = p + 1) and onto (from i = p).
      intro h1
      exact ⟨hq.1 (hBv (dim A + 1) h1), (hp.1 (hBv (dim A) hd)).1⟩
    · -- p + 1 = d: onto only (from i = p); H~_{p+1}(B) is not below d.
      intro _
      exact (hp.1 (hBv (dim A) hd)).1
  · rintro ⟨h1, h2, h3, h4⟩ i hi
    by_cases hip : i = dim A
    · subst hip
      have hs : Function.Surjective (connHom B A (dim A + 1) (dim A)) := by
        rcases lt_or_eq_of_le (show dim A + 1 ≤ dim B by omega) with hlt | heq
        · exact (h3 hlt).2
        · exact h4 heq
      exact hp.2 ⟨hs, h2⟩
    · by_cases hip1 : i = dim A + 1
      · subst hip1
        exact hq.2 (h3 hi).1
      · exact (Shared.vanish_iff_rel A B hA hB hAB i (hAj i hip) (hAj (i - 1) (by omega))).2
          (h1 i hi hip hip1)

end Pair

end F40.Pair
