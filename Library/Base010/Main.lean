/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Stellar
public import Library.Base010.Glueing
public import Library.Base010.Links
public import Library.Base010.SubHS
public import Library.Base010.SubdivAD
public import Library.Base010.LocalDim
public import Library.Base010.PureConn
public import Library.Base010.Ex0
public import Library.Base002.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10

open F1

attribute [local instance high] Finset.decidableDforallFinset

/-! ## The theorems -/

section ST

variable {V : Type} [LinearOrder V]

theorem mem_stellar (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (ρ : Finset V) :
    ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β) := by
  exact Stellar.mem_stellar' Δ τ n ρ

theorem stellar_isComplex (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (hΔ : IsComplex Δ)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) : IsComplex (stellar Δ τ n) := by
  exact Stellar.stellar_isComplex' Δ τ n hΔ hτ hne hn

theorem stellar_filter_not_mem (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (hΔ : IsComplex Δ)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) :
    (stellar Δ τ n).filter (fun ρ => n ∉ ρ) = Δ.filter (fun ρ => ¬ τ ⊆ ρ) := by
  exact Stellar.stellar_filter_not_mem' Δ τ n hΔ hτ hne hn

/-- `(stellar Δ τ n)[U]` is the set of faces of `Δ[U]` not containing `τ`. -/
theorem stellar_induced (Δ : Finset (Finset V)) (τ : Finset V) (n : V) (hΔ : IsComplex Δ)
    (hτ : τ ∈ Δ) (hne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) (U : Finset V) (hnU : n ∉ U) :
    induced (stellar Δ τ n) U = (induced Δ U).filter (fun ρ => ¬ τ ⊆ ρ) := by
  exact Stellar.stellar_induced' Δ τ n hΔ hτ hne hn U hnU

end ST

section SUB

variable {V : Type} [LinearOrder V]

/-- Every `d : ℤ`. -/
theorem stellar_isHomologySphere (Δ : Finset (Finset V)) (d : ℤ) (hΔ : IsHomologySphere Δ d)
    (τ : Finset V) (hτ : τ ∈ Δ) (hne : τ.Nonempty) (n : V) (hn : ∀ s ∈ Δ, n ∉ s) :
    IsHomologySphere (stellar Δ τ n) d := by
  exact SubHS.subHS_of Stellar.pushFacts
    (Links.linkNew_of Stellar.pushFacts Glueing.bdSimplex_isHomologySphere (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ))
    (Links.linkOld_of (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ))
    (Glueing.stellarHomology_of (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ))
    (fun W _ Δ τ n hΔ hτ hne hn => stellar_isComplex Δ τ n hΔ hτ hne hn)
    V Δ d hΔ τ hτ hne n hn

end SUB

section AD

variable {V : Type} [LinearOrder V]

/-- Then `Σ_X = stellarSeq J L` is a `ℤ`-homology `N`-sphere. -/
theorem subdivAD_sphere (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N) (U : Finset V)
    (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X)
    (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) :
    IsHomologySphere (stellarSeq J L) N := by
  exact SubdivAD.subdivAD_sphere'
    (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ)
    (fun W _ Δ d h τ hτ hne n hn => stellar_isHomologySphere Δ d h τ hτ hne n hn)
    (fun W _ Δ τ n hΔ hτ hne hn U hU => stellar_induced Δ τ n hΔ hτ hne hn U hU)
    J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4

/-- `Σ_X[U] = X`. -/
theorem subdivAD_induced (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N) (U : Finset V)
    (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X)
    (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) :
    induced (stellarSeq J L) U = X := by
  exact SubdivAD.subdivAD_induced'
    (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ)
    (fun W _ Δ d h τ hτ hne n hn => stellar_isHomologySphere Δ d h τ hτ hne n hn)
    (fun W _ Δ τ n hΔ hτ hne hn U hU => stellar_induced Δ τ n hΔ hτ hne hn U hU)
    J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4

/-- for every `i ∈ ℤ`,
`H~_i(X; ℤ) ≅ H~^{N-1-i}(C_X; ℤ)`. -/
theorem subdivAD_duality [Fintype V] (J : Finset (Finset V)) (N : ℤ) (hJ : IsHomologySphere J N)
    (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X) (hXJ : X ⊆ induced J U)
    (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V)) (hL1 : (L.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X) (hL3 : (L.map Prod.snd).Nodup)
    (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s) (i : ℤ) :
    Nonempty (homology X i ≃ₗ[ℤ] cohomology (induced (stellarSeq J L) Uᶜ) (N - 1 - i)) := by
  exact SubdivAD.subdivAD_duality'
    (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ)
    (fun W _ Δ d h τ hτ hne n hn => stellar_isHomologySphere Δ d h τ hτ hne n hn)
    (fun W _ Δ τ n hΔ hτ hne hn U hU => stellar_induced Δ τ n hΔ hτ hne hn U hU)
    J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4 i

/-- if `dim X + dim C_X ≤ N - 1`, then `H~_i(X; ℤ) = 0`
for every `i < dim X` (torsion included). -/
theorem subdivAD_lowerVanishing [Fintype V] (J : Finset (Finset V)) (N : ℤ)
    (hJ : IsHomologySphere J N) (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V))
    (hL1 : (L.map Prod.fst).Nodup) (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X)
    (hL3 : (L.map Prod.snd).Nodup) (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s)
    (hbal : dim X + dim (induced (stellarSeq J L) Uᶜ) ≤ N - 1) :
    ∀ i : ℤ, i < dim X → Subsingleton (homology X i) := by
  exact SubdivAD.subdivAD_lowerVanishing'
    (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ)
    (fun W _ Δ d h τ hτ hne n hn => stellar_isHomologySphere Δ d h τ hτ hne n hn)
    (fun W _ Δ τ n hΔ hτ hne hn U hU => stellar_induced Δ τ n hΔ hτ hne hn U hU)
    J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4 hbal

/-- equality holds, every
facet of `Σ_X` has `dim X + 1` vertices in `U`, and `X` and `C_X` are pure, Cohen–Macaulay and doubly
Cohen–Macaulay over `ℤ`. -/
theorem subdivAD_completion [Fintype V] (J : Finset (Finset V)) (N : ℤ)
    (hJ : IsHomologySphere J N) (U : Finset V) (X : Finset (Finset V)) (hX : IsComplex X)
    (hXJ : X ⊆ induced J U) (hXU : ∀ u ∈ U, {u} ∈ X) (L : List (Finset V × V))
    (hL1 : (L.map Prod.fst).Nodup) (hL2 : ∀ τ, τ ∈ L.map Prod.fst ↔ τ ∈ minNonFaces J U X)
    (hL3 : (L.map Prod.snd).Nodup) (hL4 : ∀ p ∈ L, ∀ s ∈ J, p.2 ∉ s)
    (hbal : dim X + dim (induced (stellarSeq J L) Uᶜ) ≤ N - 1) :
    dim X + dim (induced (stellarSeq J L) Uᶜ) = N - 1 ∧
      (∀ σ ∈ facets (stellarSeq J L), ((σ ∩ U).card : ℤ) = dim X + 1) ∧
      (IsPure X ∧ IsCM X ∧ IsDoublyCM X) ∧
      (IsPure (induced (stellarSeq J L) Uᶜ) ∧ IsCM (induced (stellarSeq J L) Uᶜ) ∧
        IsDoublyCM (induced (stellarSeq J L) Uᶜ)) := by
  exact SubdivAD.subdivAD_completion'
    (fun W _ Δ τ n ρ => mem_stellar Δ τ n ρ)
    (fun W _ Δ d h τ hτ hne n hn => stellar_isHomologySphere Δ d h τ hτ hne n hn)
    (fun W _ Δ τ n hΔ hτ hne hn U hU => stellar_induced Δ τ n hΔ hτ hne hn U hU)
    J N hJ U X hX hXJ hXU L hL1 hL2 hL3 hL4 hbal

end AD

section JOIN

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

theorem subdivAD_join [Fintype V] [Fintype V'] (K : Finset (Finset V)) (L : Finset (Finset V'))
    (a b : ℤ) (hK : IsHomologySphere K a) (hL : IsHomologySphere L b) (U : Finset (V ⊕ₗ V'))
    (X : Finset (Finset (V ⊕ₗ V'))) (hX : IsComplex X) (hXJ : X ⊆ induced (join K L) U)
    (hXU : ∀ u ∈ U, {u} ∈ X) (Ls : List (Finset (V ⊕ₗ V') × (V ⊕ₗ V')))
    (hL1 : (Ls.map Prod.fst).Nodup)
    (hL2 : ∀ τ, τ ∈ Ls.map Prod.fst ↔ τ ∈ minNonFaces (join K L) U X)
    (hL3 : (Ls.map Prod.snd).Nodup) (hL4 : ∀ p ∈ Ls, ∀ s ∈ join K L, p.2 ∉ s) :
    IsHomologySphere (stellarSeq (join K L) Ls) (a + b + 1) ∧
      induced (stellarSeq (join K L) Ls) U = X ∧
      (∀ i : ℤ, Nonempty (homology X i ≃ₗ[ℤ]
        cohomology (induced (stellarSeq (join K L) Ls) Uᶜ) (a + b + 1 - 1 - i))) ∧
      (dim X + dim (induced (stellarSeq (join K L) Ls) Uᶜ) ≤ a + b + 1 - 1 →
        (∀ i : ℤ, i < dim X → Subsingleton (homology X i)) ∧
        dim X + dim (induced (stellarSeq (join K L) Ls) Uᶜ) = a + b + 1 - 1 ∧
        (∀ σ ∈ facets (stellarSeq (join K L) Ls), ((σ ∩ U).card : ℤ) = dim X + 1) ∧
        (IsPure X ∧ IsCM X ∧ IsDoublyCM X) ∧
        (IsPure (induced (stellarSeq (join K L) Ls) Uᶜ) ∧
          IsCM (induced (stellarSeq (join K L) Ls) Uᶜ) ∧
          IsDoublyCM (induced (stellarSeq (join K L) Ls) Uᶜ))) := by
  have hJ : IsHomologySphere (join K L) (a + b + 1) := F2.join_isHomologySphere K L a b hK hL
  exact ⟨subdivAD_sphere (join K L) (a + b + 1) hJ U X hX hXJ hXU Ls hL1 hL2 hL3 hL4,
    subdivAD_induced (join K L) (a + b + 1) hJ U X hX hXJ hXU Ls hL1 hL2 hL3 hL4,
    fun i => subdivAD_duality (join K L) (a + b + 1) hJ U X hX hXJ hXU Ls hL1 hL2 hL3 hL4 i,
    fun hbal => ⟨subdivAD_lowerVanishing (join K L) (a + b + 1) hJ U X hX hXJ hXU Ls hL1 hL2 hL3 hL4 hbal,
      subdivAD_completion (join K L) (a + b + 1) hJ U X hX hXJ hXU Ls hL1 hL2 hL3 hL4 hbal⟩⟩

end JOIN

section LOCAL

variable {V : Type} [LinearOrder V]

/-- `dim Δ[U] + dim Δ[V \ U] = N - 1 + (kmax - kmin)`, where `kmax`, `kmin` are the largest and the
smallest number of vertices in `U` of a facet. -/
theorem local_dim [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (hΔ : IsComplex Δ) (hp : IsPure Δ)
    (hN : dim Δ = N) (U : Finset V) :
    dim (induced Δ U) + dim (induced Δ Uᶜ) = N - 1 + ((kmax Δ U : ℤ) - (kmin Δ U : ℤ)) := by
  exact LocalDim.local_dim' Δ N hΔ hp hN U

/--
`dim Δ[U] + dim Δ[V \ U] ≤ N - 1` iff every facet has the same number of vertices in `U`, and
`dim Δ[U] + dim Δ[V \ U] ≤ N - 1` iff `dim Δ[U] + dim Δ[V \ U] = N - 1`. -/
theorem local_iff [Fintype V] (Δ : Finset (Finset V)) (N : ℤ) (hΔ : IsComplex Δ) (hp : IsPure Δ)
    (hN : dim Δ = N) (U : Finset V) :
    (dim (induced Δ U) + dim (induced Δ Uᶜ) ≤ N - 1 ↔
        ∀ σ ∈ facets Δ, ∀ σ' ∈ facets Δ, (σ ∩ U).card = (σ' ∩ U).card) ∧
      (dim (induced Δ U) + dim (induced Δ Uᶜ) ≤ N - 1 ↔
        dim (induced Δ U) + dim (induced Δ Uᶜ) = N - 1) := by
  exact LocalDim.local_iff' Δ N hΔ hp hN U

end LOCAL

section PURE

variable {V : Type} [LinearOrder V]

theorem component_isPure (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsPure (link Δ {v})) (c : V) (hc : {c} ∈ Δ) :
    IsPure (component Δ c) := by
  exact PureConn.component_isPure' Δ hΔ hlk c hc

theorem isPure_of_isCM (Δ : Finset (Finset V)) (h : IsCM Δ) : IsPure Δ := by
  exact PureConn.isPure_of_isCM' Stellar.pushFacts Δ h

/--
`dim lk_Δ({c}) = dim Δ - 1` iff the connected component of `c` has dimension `dim Δ`. -/
theorem link_dim_iff_component_dim (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsCM (link Δ {v})) (c : V) (hc : {c} ∈ Δ) :
    dim (link Δ {c}) = dim Δ - 1 ↔ dim (component Δ c) = dim Δ := by
  exact PureConn.link_dim_iff_component_dim' Stellar.pushFacts Δ hΔ hlk c hc

end PURE

section EX0

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Let `H~_k(lk c; ℤ) = 0` for every cap `c` and every
`k ≤ d - 2`. Then `H_i(Δ, A; ℤ) = 0` for every `i < d`. -/
theorem ex0_relHomology (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    ∀ i : ℤ, i < dim Δ → Subsingleton (relHomology Δ (induced Δ Cᶜ) i) := by
  exact Ex0.ex0_relHomology' Δ C hΔ hC hLV

/-- `H~_i(A) → H~_i(Δ)` is
bijective for every `i ≤ d - 2` and surjective for `i = d - 1`. -/
theorem ex0_inclHom (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    (∀ i : ℤ, i ≤ dim Δ - 2 → Function.Bijective (inclHom (induced Δ Cᶜ) Δ i)) ∧
      Function.Surjective (inclHom (induced Δ Cᶜ) Δ (dim Δ - 1)) := by
  exact Ex0.ex0_inclHom' Δ C hΔ hC hLV

/-- For every `n < dim Δ`: -/
theorem ex0h_surjective_iff (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, LowerVanishing (link Δ {c})) (n : ℤ) (hn : n < dim Δ) :
    Function.Surjective (inclHom (induced Δ Cᶜ) Δ n) ↔
      Set.InjOn (capSum Δ C (n - 1))
        {x | ∀ c : C, dim (link Δ {(c : V)}) ≠ n - 1 → x c = 0} := by
  exact Ex0.ex0h_surjective_iff' Δ C hΔ hC hLV n hn

/--
`H_n(Δ, A; ℤ) ≅ Π_{c ∈ C, dim lk_Δ {c} = n - 1} H~_{n-1}(lk_Δ {c}; ℤ)`. -/
theorem ex0h_relHomology (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, LowerVanishing (link Δ {c})) (n : ℤ) (hn : n < dim Δ) :
    Nonempty (relHomology Δ (induced Δ Cᶜ) n ≃ₗ[ℤ]
      ((c : C.filter (fun c => dim (link Δ {c}) = n - 1)) →
        homology (link Δ {(c : V)}) (n - 1))) := by
  exact Ex0.ex0h_relHomology' Δ C hΔ hC hLV n hn

end EX0

end F10
