/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Interfaces

variable (V : Type) [LinearOrder V]

/-- `∂ ∘ ∂ = 0` on the chains of every down-closed `Finset` of faces (no `∅ ∈ K` needed, no
`Fintype V`), in every pair of degrees (when `m ≠ n + 1` or `n ≠ k + 1` one of the two maps is already zero). -/
def BdBdProp : Prop :=
  ∀ (K : Finset (Finset V)), (∀ s ∈ K, ∀ t, t ⊆ s → t ∈ K) → ∀ (m n k : ℤ) (c : Chains K m),
    bd K n k (bd K m n c) = 0

/-- the chain-level short exact sequence `0 → C~(A) →ε C~(B) →ρ C(B, A) → 0` in every degree, with
`ε = extZero A B`, `ρ = relProj B A`, the section `ε' = extZero (B \ A) B` of `ρ` and the restriction
`extZero B A` (a retraction of `ε`); `relBd = ρ ∘ bd B ∘ ε'`; and the lift of a relative cycle has its boundary in
`A`, where it is `connChain` (`bd_lift` takes the cycle condition in a degree `k` with a proof of `n = k`, so that
e.g. a cycle of `relBd B A (n + 1) (n + 1 - 1)` can be used in degree `n`). Every field holds for ALL `A`, `B`
except where `A ⊆ B` is assumed. -/
structure SesFacts : Prop where
  res_ext : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ (n : ℤ) (a : Chains A n),
    extZero B A n (extZero A B n a) = a
  ext_injective : ∀ (A B : Finset (Finset V)), A ⊆ B → ∀ n : ℤ, Function.Injective (extZero A B n)
  proj_ext : ∀ (A B : Finset (Finset V)) (n : ℤ) (a : Chains A n), relProj B A n (extZero A B n a) = 0
  proj_lift : ∀ (A B : Finset (Finset V)) (n : ℤ) (x : relChains B A n),
    relProj B A n (extZero (B \ A) B n x) = x
  decomp : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n),
    c = extZero A B n (extZero B A n c) + extZero (B \ A) B n (relProj B A n c)
  ker_proj : ∀ (A B : Finset (Finset V)) (n : ℤ) (c : Chains B n), relProj B A n c = 0 →
    c = extZero A B n (extZero B A n c)
  relBd_eq : ∀ (A B : Finset (Finset V)) (m n : ℤ) (x : relChains B A m),
    relBd B A m n x = relProj B A n (bd B m n (extZero (B \ A) B m x))
  bd_lift : ∀ (A B : Finset (Finset V)) (m n k : ℤ), n = k → ∀ (x : relChains B A m), relBd B A m k x = 0 →
    bd B m n (extZero (B \ A) B m x) = extZero A B n (connChain B A m n x)

/-- the maps of the long exact sequence on classes, for complexes `A ⊆ B`: `inclHom` and
`relProjHom` take their first branch (`incl_mk`, `proj_mk`), and `conn_spec` is the library's `connHom_spec`
(same binders, same conclusion). -/
structure LesMapFacts : Prop where
  incl_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd A n (n - 1))) (hz : extZero A B n z ∈ LinearMap.ker (bd B n (n - 1))),
    inclHom A B n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨extZero A B n z, hz⟩
  proj_mk : ∀ (A B : Finset (Finset V)), IsComplex A → A ⊆ B → ∀ (n : ℤ)
    (z : LinearMap.ker (bd B n (n - 1))) (hz : relProj B A n z ∈ LinearMap.ker (relBd B A n (n - 1))),
    relProjHom B A n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨relProj B A n z, hz⟩
  conn_spec : ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ (m n : ℤ), m = n + 1 →
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩

/-- the library's `exact_at_base` (exactness at `H~_n(A)`). -/
def ExactBaseProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n)

/-- the library's `exact_at_total` (exactness at `H~_n(B)`). -/
def ExactTotalProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n)

/-- the library's `exact_at_rel` (exactness at `H_n(B, A)`). -/
def ExactRelProp : Prop :=
  ∀ (A B : Finset (Finset V)), IsComplex A → IsComplex B → A ⊆ B → ∀ n : ℤ,
    LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1))

/-- For a complex `Δ`, caps `C` and `p ≥ 1` there are `ℤ`-linear
isomorphisms `Φ n q _ : Π_{τ ∈ capFaces Δ C p} C~_q(L_τ) ≃ C_n(K_{≤p}, K_{≤p-1})` for every `n = q + p` (the
recommended one: w < x}`), commuting with the boundaries in every pair of degrees `m = n + 1`. The degree
of the cap links is a separate index `q` (with a proof of `n = q + p`) so that a consumer can match any index
expression, e.g. `homology (capLink Δ C τ) (n - p)` uses `q = n - p + 1, n - p, n - p - 1`. -/
def CapSplitProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (C : Finset V), IsComplex Δ → ∀ (p : ℕ), 1 ≤ p →
    ∃ Φ : ∀ (n q : ℤ), n = q + p →
        (((τ : capFaces Δ C p) → Chains (capLink Δ C (τ : Finset V)) q) ≃ₗ[ℤ]
          relChains (stage Δ C p) (stage Δ C (p - 1)) n),
      ∀ (m n q r : ℤ) (hm : m = q + p) (hn : n = r + p), m = n + 1 →
        ∀ y : (τ : capFaces Δ C p) → Chains (capLink Δ C (τ : Finset V)) q,
          relBd (stage Δ C p) (stage Δ C (p - 1)) m n (Φ m q hm y) =
            Φ n r hn (fun τ => bd (capLink Δ C (τ : Finset V)) q r (y τ))

end Interfaces

end F6
