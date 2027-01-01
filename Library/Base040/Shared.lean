/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base040.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F40.Shared

open F1 F40

attribute [local instance high] Finset.decidableDforallFinset

/-! ## 1. Vanishing outside the dimension range -/

section Vanish

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- its `rw [mem_faces]` is
`simp only [faces, Finset.mem_filter]` here. -/
theorem isEmpty_faces_of_gt (Δ : Finset (Finset V)) (n : ℤ) (hn : dim Δ < n) : IsEmpty (faces Δ n) :=
  ⟨fun ⟨s, hs⟩ => by
    simp only [faces, Finset.mem_filter] at hs
    have := Finset.le_sup (f := Finset.card) hs.1
    unfold dim at hn
    omega⟩

theorem homology_subsingleton_of_isEmpty (Δ : Finset (Finset V)) (n : ℤ) [IsEmpty (faces Δ n)] :
    Subsingleton (homology Δ n) := by
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  apply Subtype.ext
  funext x
  exact isEmptyElim x

theorem homology_subsingleton_of_gt (Δ : Finset (Finset V)) (n : ℤ) (hn : dim Δ < n) :
    Subsingleton (homology Δ n) := by
  have := isEmpty_faces_of_gt Δ n hn
  exact homology_subsingleton_of_isEmpty Δ n

/-- `H_n(A, A) = 0`: the pair has no relative faces. -/
theorem relHomology_self_subsingleton (A : Finset (Finset V)) (n : ℤ) :
    Subsingleton (relHomology A A n) := by
  have : IsEmpty (faces (A \ A) n) := ⟨fun ⟨s, hs⟩ => by simp [faces] at hs⟩
  exact homology_subsingleton_of_isEmpty (A \ A) n

end Vanish

/-! ## 2. ℤ-linear maps and subsingletons -/

section Lin

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]

/-- A linear map into a subsingleton is onto. -/
theorem surjective_of_subsingleton_codomain (f : M →ₗ[ℤ] N) [Subsingleton N] : Function.Surjective f :=
  fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- A linear map out of a subsingleton is injective. -/
theorem injective_of_subsingleton_domain (f : M →ₗ[ℤ] N) [Subsingleton M] : Function.Injective f :=
  fun a b _ => Subsingleton.elim a b

/-- An injective map into a subsingleton has a subsingleton domain. -/
theorem subsingleton_of_injective (f : M →ₗ[ℤ] N) [Subsingleton N] (hf : Function.Injective f) :
    Subsingleton M :=
  ⟨fun _ _ => hf (Subsingleton.elim _ _)⟩

/-- Into a subsingleton: injective iff the domain is a subsingleton. -/
theorem injective_iff_subsingleton (f : M →ₗ[ℤ] N) [Subsingleton N] :
    Function.Injective f ↔ Subsingleton M :=
  ⟨subsingleton_of_injective f, fun h a b _ => @Subsingleton.elim M h a b⟩

/-- An onto map out of a subsingleton has a subsingleton codomain. -/
theorem subsingleton_of_surjective (f : M →ₗ[ℤ] N) [Subsingleton M] (hf : Function.Surjective f) :
    Subsingleton N :=
  ⟨fun a b => by
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    rw [Subsingleton.elim x y]⟩

end Lin

/-! ## 3. The long exact sequence of a pair read at vanishing terms -/

section Les

variable {V : Type} [LinearOrder V]

/-- If `H~_i(A) = 0` and `H~_{i-1}(A) = 0`, then `H~_i(B) = 0 ↔ H_i(B, A) = 0` (complexes `A ⊆ B`). -/
theorem vanish_iff_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (i : ℤ) (h0 : Subsingleton (homology A i)) (h1 : Subsingleton (homology A (i - 1))) :
    Subsingleton (homology B i) ↔ Subsingleton (relHomology B A i) := by
  rw [Bridge.vanish_iff_conn A B hA hB hAB i]
  constructor
  · rintro ⟨_, hinj⟩
    exact subsingleton_of_injective _ hinj
  · intro hrel
    exact ⟨surjective_of_subsingleton_codomain _, injective_of_subsingleton_domain _⟩

/-- If `H~_{i-1}(A) = 0`, then `H~_i(B) = 0 ↔ (∂_{i+1} : H_{i+1}(B, A) → H~_i(A) onto) ∧ H_i(B, A) = 0`. -/
theorem vanish_iff_surj_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (i : ℤ) (h1 : Subsingleton (homology A (i - 1))) :
    Subsingleton (homology B i) ↔
      Function.Surjective (connHom B A (i + 1) i) ∧ Subsingleton (relHomology B A i) := by
  rw [Bridge.vanish_iff_conn A B hA hB hAB i]
  constructor
  · rintro ⟨hs, hinj⟩
    exact ⟨hs, subsingleton_of_injective _ hinj⟩
  · rintro ⟨hs, hrel⟩
    exact ⟨hs, injective_of_subsingleton_domain _⟩

/-- If `H~_i(A) = 0`, then `H~_i(B) = 0 ↔ ∂_i : H_i(B, A) → H~_k(A)` is injective, for `k = i - 1` (given as an
equation, so that the caller may write `k` as it likes, e.g. `i = dim A + 1`, `k = dim A`). -/
theorem vanish_iff_inj (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (i k : ℤ) (hk : k = i - 1) (h0 : Subsingleton (homology A i)) :
    Subsingleton (homology B i) ↔ Function.Injective (connHom B A i k) := by
  subst hk
  rw [Bridge.vanish_iff_conn A B hA hB hAB i]
  exact ⟨fun h => h.2, fun h => ⟨surjective_of_subsingleton_codomain _, h⟩⟩

/-- Half-exactness at `H~_n(B)`: `H~_n(A) = 0` and `H_n(B, A) = 0` give `H~_n(B) = 0` (complexes `A ⊆ B`). -/
theorem vanish_of_base_rel (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B)
    (n : ℤ) (h0 : Subsingleton (homology A n)) (h1 : Subsingleton (relHomology B A n)) :
    Subsingleton (homology B n) :=
  (Bridge.vanish_iff_conn A B hA hB hAB n).2
    ⟨surjective_of_subsingleton_codomain _, injective_of_subsingleton_domain _⟩

end Les

/-! ## 4. Stages of the filtration by a vertex set -/

section Stage

variable {V : Type} [LinearOrder V]

/-- Membership in a stage. -/
theorem mem_stage (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (s : Finset V) :
    s ∈ stage Δ C p ↔ s ∈ Δ ∧ (s ∩ C).card ≤ p := by
  simp only [stage, Finset.mem_filter]

/-- Membership in `capFaces`. -/
theorem mem_capFaces (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (τ : Finset V) :
    τ ∈ capFaces Δ C p ↔ τ ∈ Δ ∧ τ ⊆ C ∧ τ.card = p := by
  simp only [capFaces, Finset.mem_filter]

/-- The stages increase: `K_{≤p} ⊆ K_{≤q}` for `p ≤ q`. -/
theorem stage_mono (Δ : Finset (Finset V)) (C : Finset V) {p q : ℕ} (hpq : p ≤ q) :
    stage Δ C p ⊆ stage Δ C q := by
  intro s hs
  rw [mem_stage] at hs ⊢
  exact ⟨hs.1, hs.2.trans hpq⟩

/-- The empty face lies in every stage of a complex. -/
theorem empty_mem_stage (Δ : Finset (Finset V)) (C : Finset V) (p : ℕ) (hΔ : IsComplex Δ) :
    (∅ : Finset V) ∈ stage Δ C p := by
  rw [mem_stage]
  exact ⟨hΔ.1, by simp⟩

/-- if `H~_{n-|τ|}(L_τ) = 0` for every face `τ ⊆ C` of `Δ` with `|τ| = k + 1`, then
`H_n(K_{≤k+1}, K_{≤k}) = 0`. -/
theorem rel_stage_subsingleton (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ) (k : ℕ) (n : ℤ)
    (h : ∀ τ ∈ Δ, τ ⊆ C → τ.card = k + 1 → Subsingleton (homology (capLink Δ C τ) (n - τ.card))) :
    Subsingleton (relHomology (stage Δ C (k + 1)) (stage Δ C k) n) := by
  have hcf := Bridge.cap_filtration Δ C hΔ (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) n
  rw [Nat.add_sub_cancel] at hcf
  obtain ⟨e⟩ := hcf
  have : ∀ τ : capFaces Δ C (k + 1),
      Subsingleton (homology (capLink Δ C (τ : Finset V)) (n - ((k + 1 : ℕ) : ℤ))) := by
    intro τ
    have hτ := (mem_capFaces Δ C (k + 1) τ).1 τ.2
    have := h τ hτ.1 hτ.2.1 hτ.2.2
    rw [hτ.2.2] at this
    exact this
  exact e.toEquiv.subsingleton

end Stage

end F40.Shared
