/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base001.Chain
public import Library.Base001.Bridge
public import Library.Base001.Sphere
public import Library.Base001.Cols
public import Library.Base001.Orient
public import Library.Base001.Rows
public import Library.Base001.Dual
public import Library.Base001.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- Then for every `i ∈ ℤ`, `H~_i(Δ[A]; ℤ) ≅ H~^{d-1-i}(Δ[B]; ℤ)` as `ℤ`-modules. -/
theorem alexander_duality [Fintype V] (Δ : Finset (Finset V)) (d : ℤ)
    (hΔ : IsHomologySphere Δ d) (A : Finset V) (i : ℤ) :
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i)) := by
  exact Glue.adProp_of (V := V) Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts
    (Cols.colFacts Chain.chainFacts)
    (Orient.orientExists Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts)
    (Rows.rowFacts Chain.chainFacts Bridge.bridgeFacts Sphere.sphereFacts)
    (Dual.dualFacts Chain.chainFacts Sphere.sphereFacts) Δ d hΔ A i

/-- V → Fin (d + 1)`. Then for every set of colours `S`, the rank selection `Δ_S` is
Cohen–Macaulay over `ℤ`. -/
theorem rankSelection_isCM [Fintype V] (Δ : Finset (Finset V)) (d : ℕ) (κ : V → Fin (d + 1))
    (hΔ : IsHomologySphere Δ d) (hκ : IsBalanced Δ κ) (S : Finset (Fin (d + 1))) :
    IsCM (rankSelection Δ κ S) := by
  exact Glue.rsProp_of (V := V) Sphere.sphereFacts
    (Glue.rsjProp_of Sphere.sphereFacts (fun Δ' d' hΔ' A' i' => alexander_duality Δ' d' hΔ' A' i'))
    Δ d κ hΔ hκ S

end F1
