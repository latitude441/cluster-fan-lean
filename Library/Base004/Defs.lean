/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Basic
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Bridge

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem joinFace_eq_F2 (s : Finset V) (t : Finset V') : joinFace s t = F2.joinFace s t := rfl

theorem join_eq_F2 (K : Finset (Finset V)) (L : Finset (Finset V')) : join K L = F2.join K L := rfl

end Bridge

/-! ## 2. Interface propositions -/

section InterfacesFin

variable (V : Type*) [LinearOrder V] [Fintype V]

def CompletionFacetsProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V), IsHomologySphere Δ N →
    dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1 →
    IsPure Δ ∧ dim Δ = N ∧ dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 ∧
      ∀ s ∈ facets Δ, ((s ∩ W).card : ℤ) = dim (induced Δ W) + 1 ∧
        ((s \ W).card : ℤ) = dim (induced Δ Wᶜ) + 1

/-- links
of faces with the induced colouring meet the hypotheses again. -/
def CompletionLinkProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V), IsHomologySphere Δ N →
    dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1 → ∀ τ ∈ Δ,
      IsHomologySphere (link Δ τ) (N - τ.card) ∧
        dim (induced (link Δ τ) W) + dim (induced (link Δ τ) Wᶜ) ≤ (N - τ.card) - 1

/-- the universal-coefficient step in the top degree. A complex `L` with no face of more
than `q + 1` vertices and `H~_{q-1}(L; ℤ) = 0` has `H~_q(L; ℤ)` finitely generated and free, and
`H~^q(L; ℤ) ≅ Hom_ℤ(H~_q(L; ℤ), ℤ)`. -/
def TopUCTProp : Prop :=
  ∀ (L : Finset (Finset V)) (q : ℤ), IsComplex L → (∀ s ∈ L, (s.card : ℤ) ≤ q + 1) →
    Subsingleton (homology L (q - 1)) →
    Module.Finite ℤ (homology L q) ∧ Module.Free ℤ (homology L q) ∧
      Nonempty (cohomology L q ≃ₗ[ℤ] Module.Dual ℤ (homology L q))

/-- Let `Δ` be a homology sphere of dimension `N` with `dim Δ[W] + dim Δ[Wᶜ] = N - 1`. Then
`H~_i(Δ[W \ {v}]; ℤ) = 0` for every `i < dim Δ[W]` (Alexander duality for `W \ {v}` and the vanishing of
`H~^j(Δ[Wᶜ ∪ {v}]; ℤ)` for `j > dim Δ[Wᶜ]`). No hypothesis on `v`. -/
def DelVanishProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V) (v : V), IsHomologySphere Δ N →
    dim (induced Δ W) + dim (induced Δ Wᶜ) = N - 1 →
    ∀ i : ℤ, i < dim (induced Δ W) → Subsingleton (homology (induced Δ (W.erase v)) i)

def CompletionDoublyCMProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (N : ℤ) (W : Finset V), IsHomologySphere Δ N →
    dim (induced Δ W) + dim (induced Δ Wᶜ) ≤ N - 1 →
    IsDoublyCM (induced Δ W) ∧ IsDoublyCM (induced Δ Wᶜ)

end InterfacesFin

section Interfaces

variable (V : Type*) [LinearOrder V]

/-- lower vanishing at every face forces purity and Cohen–Macaulayness. If `X` is a complex
with no face of more than `p + 1` vertices and `H~_i(lk_X τ; ℤ) = 0` for every face `τ` and every
`i < p - |τ|`, then `X` is pure of dimension `p` and Cohen–Macaulay over `ℤ`. -/
def LowerVanishProp : Prop :=
  ∀ (X : Finset (Finset V)) (p : ℤ), IsComplex X → (∀ s ∈ X, (s.card : ℤ) ≤ p + 1) →
    (∀ τ ∈ X, ∀ i : ℤ, i < p - τ.card → Subsingleton (homology (link X τ) i)) →
    IsPure X ∧ IsCM X ∧ dim X = p

end Interfaces

section InterfacesRel

variable (V V' : Type*) [LinearOrder V] [LinearOrder V']

/-- reduced homology is invariant under relabelling by any bijection `e : V ≃ V'` (the
record's `relabel_homology` as a proposition). -/
def RelHomologyProp : Prop :=
  ∀ (e : V ≃ V') (Δ : Finset (Finset V)) (i : ℤ),
    Nonempty (homology Δ i ≃ₗ[ℤ] homology (relabel e Δ) i)

end InterfacesRel

end F4
