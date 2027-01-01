/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base045.Fibre
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace LinkJoin

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/--  No hypothesis. -/
theorem link_joinF (X : ∀ j, Finset (Finset (V j))) (σ : ∀ j, Finset (V j)) :
    link (joinF X) ((Finset.univ.sigma σ).map toLex.toEmbedding) = joinF fun j => link (X j) (σ j) := by
  ext t
  simp only [F1.link, Finset.mem_filter, Fibre.mem_joinF_iff_fib, Fibre.disjoint_iff_fib, Fibre.fib_union,
    Fibre.fib_enc, forall_and]

end Exports

end LinkJoin

end F45
