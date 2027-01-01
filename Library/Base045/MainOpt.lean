/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Main
public import Library.Base045.Reindex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section JoinOpt

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- "CPF(P) = *_j CPF(P_j)" with the factors in any
order: for complexes `X j` and an equivalence `e : Fin r' ≃ Fin r`, `*_{j : Fin r} X_j ≅ *_{k : Fin r'} X_{e k}`. -/
theorem simpIso_joinF_reindex {r' : ℕ} (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (e : Fin r' ≃ Fin r) : SimpIso (joinF X) (joinF fun k => X (e k)) := by
  exact Reindex.simpIso_joinF_reindex X hX e

end JoinOpt

end F45
