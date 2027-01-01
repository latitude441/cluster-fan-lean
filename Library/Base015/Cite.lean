/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Glue
public import Library.Base006.Main
public import Library.Base006.LesMaps
public import Library.Base006.LesExact
public import Library.Base006.RelChain
public import Library.Base005.Main
public import Library.Base007.Sph
public import Library.Base010.Main
public import Library.Base012.Var
public import Library.Base002.JoinLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Cite

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Stage

variable {V : Type} [LinearOrder V]

/-- every stage of the cap filtration of a complex is a complex. -/
theorem stage_isComplex (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hΔ : IsComplex Δ) :
    IsComplex (stage Δ C p) :=
  F6.stage_isComplex Δ C p hΔ

/-- the stages increase. -/
theorem stage_subset_succ (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    stage Δ C p ⊆ stage Δ C (p + 1) :=
  F6.stage_subset_succ Δ C p

/-- stage `0` is the full subcomplex on the non-caps. -/
theorem stage_zero [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = induced Δ Cᶜ :=
  F6.stage_zero Δ C

/-- from `p = |C|` on, the stage is everything. -/
theorem stage_of_card_le (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (h : C.card ≤ p) :
    stage Δ C p = Δ :=
  F6.stage_of_card_le Δ C p h

/-- the cap link of a face is a complex. -/
theorem capLink_isComplex (Δ : Finset (Finset V)) (C τ : Finset V) (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) :
    IsComplex (capLink Δ C τ) :=
  F6.capLink_isComplex Δ C τ hΔ hτ

/-- the cap link of `∅` is the full subcomplex on the non-caps. -/
theorem capLink_empty [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    capLink Δ C ∅ = induced Δ Cᶜ :=
  F6.capLink_empty Δ C

/-- `H_n(Δ_p, Δ_{p-1}) ≅ Π_{τ ∈ capFaces Δ C p} H~_{n-p}(capLink Δ C τ)`. -/
theorem cap_filtration (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ)
    (hp : 1 ≤ p) (n : ℤ) :
    Nonempty (relHomology (stage Δ C p) (stage Δ C (p - 1)) n ≃ₗ[ℤ]
      ((τ : capFaces Δ C p) → homology (capLink Δ C (τ : Finset V)) (n - p))) :=
  F6.cap_filtration Δ C hΔ p hp n

end Stage

section Les

variable {V : Type} [LinearOrder V]

theorem inclHom_mk (A B : Finset (Finset V)) (hA : IsComplex A) (hAB : A ⊆ B) (n : ℤ)
    (z : LinearMap.ker (bd A n (n - 1))) (hz : extZero A B n z ∈ LinearMap.ker (bd B n (n - 1))) :
    inclHom A B n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨extZero A B n z, hz⟩ :=
  (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts).incl_mk A B hA hAB n z hz

/-- for a complex `A ⊆ B`, `relProjHom` sends the class of a cycle `z` of `B` to the class of
`relProj B A n z`. -/
theorem relProjHom_mk (A B : Finset (Finset V)) (hA : IsComplex A) (hAB : A ⊆ B) (n : ℤ)
    (z : LinearMap.ker (bd B n (n - 1)))
    (hz : relProj B A n z ∈ LinearMap.ker (relBd B A n (n - 1))) :
    relProjHom B A n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨relProj B A n z, hz⟩ :=
  (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts).proj_mk A B hA hAB n z hz

/-- for complexes `A ⊆ B` and `m = n + 1`, a relative cycle goes to a cycle of `A`, and
`connHom` sends its class to that class. -/
theorem connHom_spec (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (m n : ℤ) (hmn : m = n + 1) :
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩ :=
  F6.connHom_spec A B hA hB hAB m n hmn

/-- a class is zero iff its cycle is a boundary. -/
theorem mk_eq_zero_iff (K : Finset (Finset V)) (n : ℤ) (z : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = 0 ↔
      (z : Chains K n) ∈ LinearMap.range (bd K (n + 1) n) :=
  F6.LesExact.mk_eq_zero_iff K n z

/-- two classes agree iff the cycles differ by a boundary. -/
theorem mk_eq_mk_iff (K : Finset (Finset V)) (n : ℤ) (z w : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = Submodule.Quotient.mk w ↔
      (z : Chains K n) - w ∈ LinearMap.range (bd K (n + 1) n) :=
  F6.LesExact.mk_eq_mk_iff K n z w

/-- a relative class is zero iff its relative cycle is a relative boundary. -/
theorem rel_mk_eq_zero_iff (B A : Finset (Finset V)) (n : ℤ) (x : LinearMap.ker (relBd B A n (n - 1))) :
    (Submodule.Quotient.mk x : relHomology B A n) = 0 ↔
      (x : relChains B A n) ∈ LinearMap.range (relBd B A (n + 1) n) :=
  F6.LesExact.rel_mk_eq_zero_iff B A n x

/-- `im δ_{n+1} = ker b_n` (`b_n = inclHom A B n`). -/
theorem exact_at_base (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n) :=
  F6.exact_at_base A B hA hB hAB n

/-- `im b_n = ker j_n` (`j_n = relProjHom B A n`). -/
theorem exact_at_total (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) :=
  F6.exact_at_total A B hA hB hAB n

/-- `im j_n = ker δ_n`. -/
theorem exact_at_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) :=
  F6.exact_at_rel A B hA hB hAB n

/-- `H~_n(B) = 0` iff `δ_{n+1}` onto and `δ_n` injective. -/
theorem vanish_iff_conn (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) :=
  F6.vanish_iff_conn A B hA hB hAB n

/-- `H_n(B, A) = H_{n+1}(B, A) = 0` makes `b_n` bijective. -/
theorem incl_bijective_of_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) (h0 : Subsingleton (relHomology B A n))
    (h1 : Subsingleton (relHomology B A (n + 1))) : Function.Bijective (inclHom A B n) :=
  F6.incl_bijective_of_rel A B hA hB hAB n h0 h1

end Les

section Misc

variable {V : Type} [LinearOrder V]

/-- a CM complex is a complex with lower vanishing. -/
theorem lowerVanishing_of_isCM (Δ : Finset (Finset V)) (h : IsCM Δ) : IsComplex Δ ∧ LowerVanishing Δ :=
  F5.lowerVanishing_of_isCM Δ h

theorem skeletonConnected_of_homology_zero [Fintype V] (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (h0 : Subsingleton (homology Δ 0)) : SkeletonConnected Δ :=
  F7.Sph.skeletonConnected_of_homology_zero Δ hΔ h0

/-- pairwise non-adjacent caps whose links vanish below `dim Δ - 1` give
`H_i(Δ, Δ[V \ C]) = 0` for `i < dim Δ`. -/
theorem ex0_relHomology [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    ∀ i : ℤ, i < dim Δ → Subsingleton (relHomology Δ (induced Δ Cᶜ) i) :=
  F10.ex0_relHomology Δ C hΔ hC hLV

/-- the same hypotheses give `b_i` bijective for `i ≤ dim Δ - 2` and onto at
`dim Δ - 1`. -/
theorem ex0_inclHom [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    (∀ i : ℤ, i ≤ dim Δ - 2 → Function.Bijective (inclHom (induced Δ Cᶜ) Δ i)) ∧
      Function.Surjective (inclHom (induced Δ Cᶜ) Δ (dim Δ - 1)) :=
  F10.ex0_inclHom Δ C hΔ hC hLV

theorem link_dim_iff_component_dim (Δ : Finset (Finset V)) (hΔ : IsComplex Δ)
    (hlk : ∀ v : V, {v} ∈ Δ → IsCM (link Δ {v})) (c : V) (hc : {c} ∈ Δ) :
    dim (link Δ {c}) = dim Δ - 1 ↔ dim (F10.component Δ c) = dim Δ :=
  F10.link_dim_iff_component_dim Δ hΔ hlk c hc

/-- the inclusion of a complex into itself induces the identity. -/
theorem inclHom_self (K : Finset (Finset V)) (hK : IsComplex K) (n : ℤ) :
    inclHom K K n = LinearMap.id :=
  F12.Var.inclHom_self K hK n

/-- `H~_i = 0` for `i < -1` (any set of faces). -/
theorem homology_subsingleton_of_lt (K : Finset (Finset V)) (i : ℤ) (hi : i < -1) :
    Subsingleton (homology K i) :=
  F12.Var.homology_subsingleton_of_lt K i hi

/-- no face with `i + 1` vertices gives `H~_i = 0`. -/
theorem homology_subsingleton_of_isEmpty (K : Finset (Finset V)) (i : ℤ)
    (hE : ∀ s ∈ K, (s.card : ℤ) ≠ i + 1) : Subsingleton (homology K i) :=
  F12.Var.homology_subsingleton_of_isEmpty K i hE

/-- a complex with a vertex has `H~_{-1} = 0`. -/
theorem homology_neg_one_subsingleton (K : Finset (Finset V)) (hK : IsComplex K)
    (hv : ∃ v : V, ({v} : Finset V) ∈ K) : Subsingleton (homology K (-1)) :=
  F12.Var.homology_neg_one_subsingleton K hK hv

/-- faces of at most `e + 1` vertices give `H~_n = 0` for
`n > e`. -/
theorem homology_subsingleton_of_card_le (K : Finset (Finset V)) (e : ℤ)
    (hcard : ∀ s ∈ K, (s.card : ℤ) ≤ e + 1) (n : ℤ) (hn : e < n) : Subsingleton (homology K n) :=
  F2.JoinLinks.homology_subsingleton_of_card_le K e hcard n hn

/-- Equal face sets in equal degrees have isomorphic homology (transport; no `Fintype`). -/
theorem hom_congr (K K' : Finset (Finset V)) (h : K = K') (a b : ℤ) (hab : a = b) :
    Nonempty (homology K a ≃ₗ[ℤ] homology K' b) := by
  subst h
  subst hab
  exact ⟨LinearEquiv.refl ℤ _⟩

/-- The void complex has zero homology in every degree. -/
theorem homology_empty_subsingleton (a : ℤ) : Subsingleton (homology (∅ : Finset (Finset V)) a) :=
  F12.Var.homology_subsingleton_of_isEmpty _ a (fun s hs => absurd hs (Finset.notMem_empty s))

end Misc

end F15.Cite
