/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5.Cor

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

/-- `H = 0` iff `σ` is onto and `σ'` is one-to-one, for an exact sequence
`P →σ M →i H →δ Q →σ' N` of modules over a ring `R` (`range σ = ker i`, `ker δ = range i`, `range δ = ker σ'`). -/
theorem subsingleton_iff_of_exact {R P M H Q N : Type*} [Ring R] [AddCommGroup P] [AddCommGroup M]
    [AddCommGroup H] [AddCommGroup Q] [AddCommGroup N] [Module R P] [Module R M] [Module R H] [Module R Q]
    [Module R N] (σ : P →ₗ[R] M) (i : M →ₗ[R] H) (δ : H →ₗ[R] Q) (σ' : Q →ₗ[R] N)
    (h1 : LinearMap.range σ = LinearMap.ker i) (h2 : LinearMap.ker δ = LinearMap.range i)
    (h3 : LinearMap.range δ = LinearMap.ker σ') :
    Subsingleton H ↔ Function.Surjective σ ∧ Function.Injective σ' := by
  constructor
  · intro hH
    refine ⟨fun m => ?_, fun q₁ q₂ hq => ?_⟩
    · have hm : m ∈ LinearMap.ker i := LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      rw [← h1] at hm
      exact LinearMap.mem_range.mp hm
    · have hk : q₁ - q₂ ∈ LinearMap.ker σ' := by
        rw [LinearMap.mem_ker, map_sub, hq, sub_self]
      rw [← h3] at hk
      obtain ⟨h, hh⟩ := LinearMap.mem_range.mp hk
      have hδ : δ h = 0 := by rw [Subsingleton.elim h 0, map_zero]
      rw [hδ] at hh
      exact sub_eq_zero.mp hh.symm
  · rintro ⟨hs, hi⟩
    have key : ∀ h : H, h = 0 := by
      intro h
      have h4 : δ h ∈ LinearMap.ker σ' := by
        rw [← h3]
        exact LinearMap.mem_range.mpr ⟨h, rfl⟩
      have h5 : δ h = 0 := hi (by rw [LinearMap.mem_ker.mp h4, map_zero])
      have h6 : h ∈ LinearMap.range i := by
        rw [← h2]
        exact LinearMap.mem_ker.mpr h5
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp h6
      obtain ⟨p, rfl⟩ := hs m
      have h7 : σ p ∈ LinearMap.ker i := by
        rw [← h1]
        exact LinearMap.mem_range.mpr ⟨p, rfl⟩
      exact LinearMap.mem_ker.mp h7
    exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem cap_iso_of_vanish' (hB : CapExactBaseProp V) (hK : CapConnectingProp V)
    (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ)
    (hL : ∀ c ∈ C, Subsingleton (homology (link Δ {c}) n) ∧
      Subsingleton (homology (link Δ {c}) (n - 1))) :
    Function.Bijective (inclHom (induced Δ Cᶜ) Δ n) := by
  obtain ⟨δ, h2, _⟩ := hK Δ C hΔ hC n
  have h1 := hB Δ C hΔ hC n
  have : ∀ c : C, Subsingleton (homology (link Δ {(c : V)}) n) := fun c => (hL c c.2).1
  have : ∀ c : C, Subsingleton (homology (link Δ {(c : V)}) (n - 1)) := fun c => (hL c c.2).2
  constructor
  · rw [← LinearMap.ker_eq_bot, ← h1, LinearMap.range_eq_bot]
    exact LinearMap.ext fun p => by rw [Subsingleton.elim p 0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, ← h2, LinearMap.ker_eq_top]
    exact LinearMap.ext fun h => Subsingleton.elim _ _

theorem cap_vanish_iff' (hB : CapExactBaseProp V) (hK : CapConnectingProp V)
    (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ) :
    Subsingleton (homology Δ n) ↔
      (Function.Surjective (capSum Δ C n) ∧ Function.Injective (capSum Δ C (n - 1))) := by
  obtain ⟨δ, h2, h3⟩ := hK Δ C hΔ hC n
  exact subsingleton_iff_of_exact (R := ℤ) (P := (c : C) → homology (link Δ {(c : V)}) n)
    (M := homology (induced Δ Cᶜ) n) (H := homology Δ n)
    (Q := (c : C) → homology (link Δ {(c : V)}) (n - 1)) (N := homology (induced Δ Cᶜ) (n - 1))
    (capSum Δ C n) (inclHom (induced Δ Cᶜ) Δ n) δ (capSum Δ C (n - 1)) (hB Δ C hΔ hC n) h2 h3

theorem cap_top_criterion' (hB : CapExactBaseProp V) (hK : CapConnectingProp V)
    (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (n : ℤ)
    (hL : ∀ c ∈ C, Subsingleton (homology (link Δ {c}) (n - 1))) :
    Subsingleton (homology Δ n) ↔ Function.Surjective (capSum Δ C n) := by
  rw [cap_vanish_iff' hB hK Δ C hΔ hC n]
  have : ∀ c : C, Subsingleton (homology (link Δ {(c : V)}) (n - 1)) := fun c => hL c c.2
  have hinj : Function.Injective (capSum Δ C (n - 1)) := fun a b _ => Subsingleton.elim a b
  exact and_iff_left hinj

end F5.Cor
