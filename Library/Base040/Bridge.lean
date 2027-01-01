/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Basic
public import Library.Base006.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.Bridge

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

section Bridges

variable {V : Type*} [LinearOrder V]

theorem stage_eq_F6' : @F40.stage V _ = @F6.stage V _ := rfl

theorem capFaces_eq_F6' : @F40.capFaces V _ = @F6.capFaces V _ := rfl

theorem capLink_eq_F6' : @F40.capLink V _ = @F6.capLink V _ := rfl

theorem inclHom_eq_F6' : @F40.inclHom V _ = @F6.inclHom V _ := rfl

theorem relHomology_eq_F6' : @F40.relHomology V _ = @F6.relHomology V _ := rfl

theorem relProjHom_eq_F6' : @F40.relProjHom V _ = @F6.relProjHom V _ := rfl

theorem connHom_eq_F6' : @F40.connHom V _ = @F6.connHom V _ := rfl

theorem stage_eq_F6 (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    F40.stage Δ C p = F6.stage Δ C p := rfl

theorem capFaces_eq_F6 (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    F40.capFaces Δ C p = F6.capFaces Δ C p := rfl

theorem capLink_eq_F6 (Δ : Finset (Finset V)) (C τ : Finset V) :
    F40.capLink Δ C τ = F6.capLink Δ C τ := rfl

theorem extZero_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F40.extZero A B n = F6.extZero A B n := rfl

theorem inclHom_eq_F6 (A B : Finset (Finset V)) (n : ℤ) : F40.inclHom A B n = F6.inclHom A B n := rfl

theorem relChains_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F40.relChains B A n = F6.relChains B A n := rfl

theorem relBd_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) : F40.relBd B A m n = F6.relBd B A m n := rfl

theorem relHomology_eq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    F40.relHomology B A n = F6.relHomology B A n := rfl

theorem relProj_eq_F6 (B A : Finset (Finset V)) (n : ℤ) : F40.relProj B A n = F6.relProj B A n := rfl

/-- the codomains are the two `relHomology` constants. -/
theorem relProjHom_heq_F6 (B A : Finset (Finset V)) (n : ℤ) :
    HEq (F40.relProjHom B A n) (F6.relProjHom B A n) := HEq.rfl

theorem connChain_eq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    F40.connChain B A m n = F6.connChain B A m n := rfl

/-- the domains are the two `relHomology` constants. -/
theorem connHom_heq_F6 (B A : Finset (Finset V)) (m n : ℤ) :
    HEq (F40.connHom B A m n) (F6.connHom B A m n) := HEq.rfl

/-- `relHomology B A n` is, by definition, `H~_n` of the face set `B \ A` (`relBd B A = bd (B \ A)`). -/
theorem relHomology_eq_homology (B A : Finset (Finset V)) (n : ℤ) :
    F40.relHomology B A n = homology (B \ A) n := rfl

/-- `relBd B A m n` is, by definition, the boundary of the face set `B \ A`. -/
theorem relBd_eq_bd (B A : Finset (Finset V)) (m n : ℤ) : F40.relBd B A m n = bd (B \ A) m n := rfl

end Bridges

section ST

variable {V : Type} [LinearOrder V]

/-- every stage of the cap filtration of a complex is a complex. -/
theorem stage_isComplex (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hΔ : IsComplex Δ) :
    IsComplex (stage Δ C p) :=
  F6.stage_isComplex Δ C p hΔ

/-- `K_{≤p} ⊆ K_{≤p+1}`. -/
theorem stage_subset_succ (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) :
    stage Δ C p ⊆ stage Δ C (p + 1) :=
  F6.stage_subset_succ Δ C p

/-- `K_{≤0} = Δ[V \ C]` (needs `[Fintype V]`). -/
theorem stage_zero [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    stage Δ C 0 = induced Δ Cᶜ :=
  F6.stage_zero Δ C

/-- `K_{≤p} = Δ` once `p ≥ |C|`. -/
theorem stage_of_card_le (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (h : C.card ≤ p) :
    stage Δ C p = Δ :=
  F6.stage_of_card_le Δ C p h

/-- for a face `τ` of a complex `Δ`, `L_τ` is a complex. -/
theorem capLink_isComplex (Δ : Finset (Finset V)) (C τ : Finset V) (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) :
    IsComplex (capLink Δ C τ) :=
  F6.capLink_isComplex Δ C τ hΔ hτ

/-- `L_∅ = Δ[V \ C]` (needs `[Fintype V]`). -/
theorem capLink_empty [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) :
    capLink Δ C ∅ = induced Δ Cᶜ :=
  F6.capLink_empty Δ C

end ST

section CF

variable {V : Type} [LinearOrder V]

/-- for `p ≥ 1`, `H_n(K_{≤p}, K_{≤p-1}) ≅ Π_{τ ∈ capFaces Δ C p} H~_{n-p}(L_τ)`.
Note the lower stage is written `stage Δ C (p - 1)` (ℕ subtraction) and the degree `n - p` (`p` cast to ℤ). -/
theorem cap_filtration (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (p : ℕ)
    (hp : 1 ≤ p) (n : ℤ) :
    Nonempty (relHomology (stage Δ C p) (stage Δ C (p - 1)) n ≃ₗ[ℤ]
      ((τ : capFaces Δ C p) → homology (capLink Δ C (τ : Finset V)) (n - p))) :=
  F6.cap_filtration Δ C hΔ p hp n

end CF

section LES

variable {V : Type} [LinearOrder V]

/-- for complexes `A ⊆ B` and `m = n + 1`, `connHom` is the textbook connecting map. -/
theorem connHom_spec (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (m n : ℤ) (hmn : m = n + 1) :
    (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      ∀ (x : LinearMap.ker (relBd B A m (m - 1)))
        (hx : connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))),
        connHom B A m n (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨connChain B A m n x, hx⟩ :=
  F6.connHom_spec A B hA hB hAB m n hmn

/-- `im ∂_{n+1} = ker (H~_n(A) → H~_n(B))`. -/
theorem exact_at_base (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n) :=
  F6.exact_at_base A B hA hB hAB n

/-- `im (H~_n(A) → H~_n(B)) = ker j_n`. -/
theorem exact_at_total (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) :=
  F6.exact_at_total A B hA hB hAB n

/-- `im j_n = ker ∂_n`. -/
theorem exact_at_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) :=
  F6.exact_at_rel A B hA hB hAB n

/-- `H~_n(B) = 0` iff `∂_{n+1}` is onto and `∂_n` is injective. -/
theorem vanish_iff_conn (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) :
    Subsingleton (homology B n) ↔
      (Function.Surjective (connHom B A (n + 1) n) ∧ Function.Injective (connHom B A n (n - 1))) :=
  F6.vanish_iff_conn A B hA hB hAB n

/-- `H_n(B, A) = H_{n+1}(B, A) = 0` makes `H~_n(A) → H~_n(B)` bijective. -/
theorem incl_bijective_of_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (n : ℤ) (h0 : Subsingleton (relHomology B A n))
    (h1 : Subsingleton (relHomology B A (n + 1))) : Function.Bijective (inclHom A B n) :=
  F6.incl_bijective_of_rel A B hA hB hAB n h0 h1

end LES

section Classes

variable {V : Type} [LinearOrder V]

/-- for a complex `A ⊆ B`, `inclHom` sends the class of a cycle `z` to the class of
`extZero A B n z`. -/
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

end Classes

end F40.Bridge
