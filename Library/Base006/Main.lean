/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Stage
public import Library.Base006.RelChain
public import Library.Base006.Split
public import Library.Base006.CF
public import Library.Base006.LesMaps
public import Library.Base006.LesExact
public import Library.Base006.LesCor
public import Library.Base006.Cert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section ST

variable {V : Type} [LinearOrder V]

theorem stage_isComplex (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hΔ : IsComplex Δ) :
    IsComplex (stage Δ C p) := by
  exact Stage.stage_isComplex' Δ C p hΔ

theorem stage_subset_succ (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    stage Δ C p ⊆ stage Δ C (p + 1) := by
  exact Stage.stage_subset_succ' Δ C p

theorem stage_zero [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = induced Δ Cᶜ := by
  exact Stage.stage_zero' Δ C

theorem stage_of_card_le (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (h : C.card ≤ p) :
    stage Δ C p = Δ := by
  exact Stage.stage_of_card_le' Δ C p h

theorem capLink_isComplex (Δ : Finset (Finset V)) (C τ : Finset V) (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) :
    IsComplex (capLink Δ C τ) := by
  exact Stage.capLink_isComplex' Δ C τ hΔ hτ

theorem capLink_empty [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    capLink Δ C ∅ = induced Δ Cᶜ := by
  exact Stage.capLink_empty' Δ C

end ST

section CF

variable {V : Type} [LinearOrder V]

/-- `H_n(K_{≤p}, K_{≤p-1}; ℤ) ≅ Π_{τ ∈ Δ, τ ⊆ C, |τ| = p} H~_{n-p}(L_τ; ℤ)`. No
hypothesis on adjacency, purity or dimension. -/
theorem cap_filtration (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ)
    (hp : 1 ≤ p) (n : ℤ) :
    Nonempty (relHomology (stage Δ C p) (stage Δ C (p - 1)) n ≃ₗ[ℤ]
      ((τ : capFaces Δ C p) → homology (capLink Δ C (τ : Finset V)) (n - p))) := by
  exact CF.cap_filtration' Split.capSplit Δ C hΔ p hp n

end CF

section LES

variable {V : Type} [LinearOrder V]

/--
`connChain` maps relative `m`-cycles to `n`-cycles of `A`, and `∂` sends the class of a relative cycle
`x` to the class of `connChain x` (the boundary of `x` extended by zero to `B`, restricted to `A`). -/
theorem connHom_spec (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (m n : ℤ) (hmn : m = n + 1) :
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩ := by
  exact (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts).conn_spec A B hA hB hAB m n hmn

/-- the image of
`∂_{n+1} : H_{n+1}(B, A) → H~_n(A)` is the kernel of `H~_n(A) → H~_n(B)`. -/
theorem exact_at_base (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n) := by
  exact LesExact.exactBase_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

/-- the image of `H~_n(A) → H~_n(B)` is
the kernel of `j_n : H~_n(B) → H_n(B, A)`. -/
theorem exact_at_total (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) := by
  exact LesExact.exactTotal_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

/-- the image of
`j_n : H~_n(B) → H_n(B, A)` is the kernel of `∂_n : H_n(B, A) → H~_{n-1}(A)`. -/
theorem exact_at_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) := by
  exact LesExact.exactRel_of RelChain.bdBd RelChain.sesFacts
    (LesMaps.lesMapFacts_of RelChain.bdBd RelChain.sesFacts) A B hA hB hAB n

/-- `H~_n(B; ℤ) = 0` if and only if
`∂_{n+1}` is surjective and `∂_n` is injective (as `ℤ`-linear maps). -/
theorem vanish_iff_conn (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) := by
  exact LesCor.vanish_iff_conn' (exact_at_base (V := V)) (exact_at_total (V := V))
    (exact_at_rel (V := V)) A B hA hB hAB n

/-- if
`H_n(B, A; ℤ) = 0` and `H_{n+1}(B, A; ℤ) = 0`, then `H~_n(A) → H~_n(B)` is bijective. -/
theorem incl_bijective_of_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) (h0 : Subsingleton (relHomology B A n))
    (h1 : Subsingleton (relHomology B A (n + 1))) : Function.Bijective (inclHom A B n) := by
  exact LesCor.incl_bijective_of_rel' (exact_at_base (V := V)) (exact_at_total (V := V))
    A B hA hB hAB n h0 h1

end LES

section CERT

variable {V : Type} [LinearOrder V]

/-- For caps `u < v` in `C`, a `q`-chain
`z` of `L_{uv}` and `(q+1)`-chains `a_u` of `L_u`, `a_v` of `L_v` with `∂a_u = z = ∂a_v` (all as chains
of `Δ`): `∂([u,v] * z + [v] * a_v - [u] * a_u) = a_v - a_u` in `C~_{q+1}(Δ; ℤ)`. -/
theorem two_cap_filling (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hord : ∀ c ∈ C, ∀ x : V, x ∉ C → c < x) (u v : V) (hu : u ∈ C) (hv : v ∈ C) (huv : u < v)
    (q : ℤ) (z : Chains (capLink Δ C {u, v}) q) (au : Chains (capLink Δ C {u}) (q + 1))
    (av : Chains (capLink Δ C {v}) (q + 1))
    (hau : bd Δ (q + 1) q (extZero (capLink Δ C {u}) Δ (q + 1) au) =
      extZero (capLink Δ C {u, v}) Δ q z)
    (hav : bd Δ (q + 1) q (extZero (capLink Δ C {v}) Δ (q + 1) av) =
      extZero (capLink Δ C {u, v}) Δ q z) :
    bd Δ (q + 2) (q + 1)
        (coneChain (capLink Δ C {u, v}) Δ {u, v} q (q + 2) z +
          coneChain (capLink Δ C {v}) Δ {v} (q + 1) (q + 2) av -
          coneChain (capLink Δ C {u}) Δ {u} (q + 1) (q + 2) au) =
      extZero (capLink Δ C {v}) Δ (q + 1) av - extZero (capLink Δ C {u}) Δ (q + 1) au := by
  exact Cert.two_cap_filling' RelChain.bdBd Δ C hΔ hord u v hu hv huv q z au av hau hav

end CERT

end F6
