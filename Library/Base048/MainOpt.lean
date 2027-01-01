/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base048.Main
public import Library.Base048.Ao2
public import Library.Base048.Subw
public import Library.Base048.Facet
public import Library.Base048.Edge
public import Library.Base048.Fc
public import Library.Base048.Gamma

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F48

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

section OPT

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- for finite `W`, a root `r` and `w ∈ W`: the reflection `t_r` is
`≤_T w` iff `r` lies in the moved space `M(w) = range (σ(w) - 1)`. -/
theorem ao2 [Finite W] (cs : CoxeterSystem M W) (r : B →₀ ℝ) (hr : r ∈ roots cs) (w : W) :
    absLe cs (rootRefl cs r) w ↔
      r ∈ LinearMap.range (F16.CoxeterSystem.geometricRepresentation cs w - LinearMap.id) := by
  exact Ao2.ao2 cs r hr w

/-- for finite
`W`, if a list `ts` of `k` reflections multiplies to `w` with `l(w) = k`, then every sublist `us` of `ts` multiplies
to an element of reflection length `|us|` that is `≤_T w`. -/
theorem subword [Finite W] (cs : CoxeterSystem M W) (ts us : List W) (hts : ∀ t ∈ ts, cs.IsReflection t)
    (hred : reflLength cs ts.prod = ts.length) (hsub : us.Sublist ts) :
    reflLength cs us.prod = us.length ∧ absLe cs us.prod ts.prod := by
  exact Subw.subword cs ts us hts hred hsub

/-- "facets of Γ are the n-tuples f in Φ≥−1 such that f(h+1) ⋯ f(1) f(0) = c":
for finite `W` and every bicolouring, `f ∈ gammaJV χ` has `|f| = |B|` iff `f(h+1) ⋯ f(0) = c`, and no face has more
than `|B|` elements. -/
theorem facet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (hf : f ∈ gammaJV χ) :
    f.card ≤ Fintype.card B ∧ (f.card = Fintype.card B ↔ jvProd χ f = χ.prod true * χ.prod false) := by
  exact Facet.facet cs χ f hf

end OPT

end F48
