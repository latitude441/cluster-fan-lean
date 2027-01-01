/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base071.Basic
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F71

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

namespace Duality

theorem ad_node {V : Type*} [LinearOrder V] [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (A : Finset V) (i : ℤ) :
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i)) := by
  exact F1.alexander_duality Δ d hΔ A i

end Duality

end F71
