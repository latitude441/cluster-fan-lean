/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base031.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F31

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-- (LV) For every complex `Δ` on `V` that is CM over `ℤ` and pure with `dim Δ = d - 1` (`d : ℤ`), and every vertex
set `VD` such that every facet of `Δ` has exactly `e` vertices in `VD`: `H~_i(Δ[univ \ VD]) = 0` for every
`i < d - 1 - e`. -/
def SplitLV (V : Type) [LinearOrder V] [Fintype V] : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ), IsCM Δ → IsPure Δ → dim Δ = d - 1 →
    ∀ (VD : Finset V) (e : ℕ), (∀ s ∈ facets Δ, (s ∩ VD).card = e) →
      ∀ i : ℤ, i < d - 1 - (e : ℤ) → Subsingleton (homology (induced Δ (Finset.univ \ VD)) i)

end F31
