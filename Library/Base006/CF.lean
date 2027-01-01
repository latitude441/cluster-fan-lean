/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base006.Defs
public import Library.Base004.RelChain
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F6.CF

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- (suggested): -/
theorem homologyLike_pi {ι : Type} [Fintype ι] [DecidableEq ι] {A B C : ι → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    (f : ∀ i, A i →ₗ[ℤ] B i) (g : ∀ i, B i →ₗ[ℤ] C i) :
    Nonempty ((LinearMap.ker (LinearMap.pi fun i => (g i).comp (LinearMap.proj i)) ⧸
        (LinearMap.range (LinearMap.pi fun i => (f i).comp (LinearMap.proj i))).comap
          (LinearMap.ker (LinearMap.pi fun i => (g i).comp (LinearMap.proj i))).subtype) ≃ₗ[ℤ]
      ((i : ι) → (LinearMap.ker (g i) ⧸ (LinearMap.range (f i)).comap (LinearMap.ker (g i)).subtype))) := by
  -- the coordinatewise class map `Φ₀ : ker G → Π i, Q i`
  let Φ₀ : LinearMap.ker (LinearMap.pi fun i => (g i).comp (LinearMap.proj i)) →ₗ[ℤ]
      ((i : ι) → (LinearMap.ker (g i) ⧸ (LinearMap.range (f i)).comap (LinearMap.ker (g i)).subtype)) :=
    LinearMap.pi fun i => (Submodule.mkQ _).comp
      (LinearMap.codRestrict (LinearMap.ker (g i))
        ((LinearMap.proj i).comp (LinearMap.ker (LinearMap.pi fun i => (g i).comp (LinearMap.proj i))).subtype)
        (fun x => by
          have hx := congrFun (LinearMap.mem_ker.1 x.2) i
          rw [LinearMap.mem_ker]
          exact hx))
  -- surjective: choose a representative in every coordinate
  have hsurj : Function.Surjective Φ₀ := by
    intro q
    choose z hz using fun i => Submodule.Quotient.mk_surjective _ (q i)
    refine ⟨⟨fun i => (z i : B i), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      funext i
      exact (z i).2
    · funext i
      rw [← hz i]
      rfl
  -- kernel: the cycles that are boundaries in every coordinate
  have hker : LinearMap.ker Φ₀ = (LinearMap.range (LinearMap.pi fun i => (f i).comp (LinearMap.proj i))).comap
      (LinearMap.ker (LinearMap.pi fun i => (g i).comp (LinearMap.proj i))).subtype := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range]
    constructor
    · intro hx
      have hi : ∀ i, (x : (i : ι) → B i) i ∈ LinearMap.range (f i) := by
        intro i
        have h := congrFun hx i
        change Submodule.Quotient.mk _ = 0 at h
        rw [Submodule.Quotient.mk_eq_zero] at h
        exact h
      choose a ha using fun i => LinearMap.mem_range.1 (hi i)
      exact ⟨a, funext fun i => ha i⟩
    · rintro ⟨a, ha⟩
      funext i
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have hai := congrFun ha i
      exact ⟨a i, hai⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ₀.quotKerEquivOfSurjective hsurj)⟩

theorem cap_filtration' (hSp : CapSplitProp V) (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (p : ℕ) (hp : 1 ≤ p) (n : ℤ) :
    Nonempty (relHomology (stage Δ C p) (stage Δ C (p - 1)) n ≃ₗ[ℤ]
      ((τ : capFaces Δ C p) → homology (capLink Δ C (τ : Finset V)) (n - p))) := by
  obtain ⟨Φ, hΦ⟩ := hSp Δ C hΔ p hp
  have h1 : n + 1 = (n - p + 1) + p := by ring
  have h0 : n = (n - p) + p := by ring
  have h2 : n - 1 = (n - p - 1) + p := by ring
  obtain ⟨e1⟩ := F4.RelChain.homologyLike_equiv (relBd (stage Δ C p) (stage Δ C (p - 1)) (n + 1) n)
    (relBd (stage Δ C p) (stage Δ C (p - 1)) n (n - 1))
    (LinearMap.pi fun τ : capFaces Δ C p =>
      (bd (capLink Δ C (τ : Finset V)) (n - p + 1) (n - p)).comp (LinearMap.proj τ))
    (LinearMap.pi fun τ : capFaces Δ C p =>
      (bd (capLink Δ C (τ : Finset V)) (n - p) (n - p - 1)).comp (LinearMap.proj τ))
    (Φ (n + 1) (n - p + 1) h1).symm (Φ n (n - p) h0).symm (Φ (n - 1) (n - p - 1) h2).symm
    (fun x => by
      obtain ⟨y, rfl⟩ := (Φ (n + 1) (n - p + 1) h1).surjective x
      rw [LinearEquiv.symm_apply_apply, hΦ (n + 1) n (n - p + 1) (n - p) h1 h0 (by ring) y,
        LinearEquiv.symm_apply_apply]
      rfl)
    (fun x => by
      obtain ⟨y, rfl⟩ := (Φ n (n - p) h0).surjective x
      rw [LinearEquiv.symm_apply_apply, hΦ n (n - 1) (n - p) (n - p - 1) h0 h2 (by ring) y,
        LinearEquiv.symm_apply_apply]
      rfl)
  obtain ⟨e2⟩ := homologyLike_pi
    (fun τ : capFaces Δ C p => bd (capLink Δ C (τ : Finset V)) (n - p + 1) (n - p))
    (fun τ : capFaces Δ C p => bd (capLink Δ C (τ : Finset V)) (n - p) (n - p - 1))
  exact ⟨e1.trans e2⟩

end F6.CF
