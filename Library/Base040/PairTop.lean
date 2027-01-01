/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.PairTop

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

section Pair

variable {V : Type} [LinearOrder V]

theorem pair_lemma_top (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (hAv : LowerVanishing A) (hd : dim A = dim B) :
    LowerVanishing B ↔ ∀ i : ℤ, i < dim B → Subsingleton (relHomology B A i) := by
  constructor
  · intro hBv i hi
    exact (Shared.vanish_iff_rel A B hA hB hAB i (hAv i (by omega)) (hAv (i - 1) (by omega))).1 (hBv i hi)
  · intro hrel i hi
    exact (Shared.vanish_iff_rel A B hA hB hAB i (hAv i (by omega)) (hAv (i - 1) (by omega))).2 (hrel i hi)

end Pair

end F40.PairTop
