/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base015.Basic
public import Library.Base015.Glue
public import Library.Base015.Cite
public import Library.Base015.Func
public import Library.Base015.Pair
public import Library.Base015.Deg0
public import Library.Base010.PureConn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Chain

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Aux

variable {V : Type} [LinearOrder V]

/-- The onto half on a pair of complexes `A ⊆ K`, from `Cite.exact_at_base` (`im δ_{i+1} = ker b_i`): (Internal). -/
theorem ontoAt_iff_zero (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) : OntoAt K A i ↔ inclHom A K i = 0 := by
  unfold OntoAt
  rw [← LinearMap.range_eq_top, Cite.exact_at_base A K hA hK hAK i, LinearMap.ker_eq_top]

omit [LinearOrder V] in
/-- A complex of dimension at least `0` has a vertex. -/
theorem exists_vertex (X : Finset (Finset V)) (hX : IsComplex X) (h : 0 ≤ dim X) :
    ∃ v : V, ({v} : Finset V) ∈ X := by
  obtain ⟨t, ht, hc⟩ := F10.PureConn.exists_card_dim (K := X) ⟨∅, hX.1⟩
  have hne : t.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨v, hv⟩ := hne
  exact ⟨v, hX.2 t ht {v} (Finset.singleton_subset_iff.2 hv)⟩

end Aux

section CHAIN

variable {V V' : Type} [LinearOrder V] [LinearOrder V']

/-- `K_A ⊆ X` complexes,
`Y` any finite set of faces on another vertex type (the library's `Ã = S̃[U_A ∪ {b_τ}]`). `hY`
renders `H~_i(Ã; ℤ) = 0` (step (C): `ChainFactor` and `H~_0(Y) = 0` hold, `H_1(X, K_A) = 0`, `H~_0(K_A) = ℤ`). -/
theorem ontoChain_a (X KA : Finset (Finset V)) (Y : Finset (Finset V')) (hX : IsComplex X)
    (hKA : IsComplex KA) (hKAX : KA ⊆ X) (i : ℤ) (ψ : Chains KA i →ₗ[ℤ] Chains Y i)
    (φ₁ : Chains Y (i + 1) →ₗ[ℤ] Chains X (i + 1)) (φ₀ : Chains Y i →ₗ[ℤ] Chains X i)
    (hF : ChainFactor X KA Y i ψ φ₁ φ₀) (hY : Subsingleton (homology Y i)) : OntoAt X KA i := by
  rw [ontoAt_iff_zero KA X hKA hX hKAX i]
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz : extZero KA X i (z : Chains KA i) ∈ LinearMap.ker (bd X i (i - 1)) := by
    rw [LinearMap.mem_ker, F15.bd_extZero hKA.2 hKAX, LinearMap.mem_ker.1 z.2, map_zero]
  rw [Cite.inclHom_mk KA X hKA hKAX i z hz, LinearMap.zero_apply, Cite.mk_eq_zero_iff]
  show extZero KA X i (z : Chains KA i) ∈ LinearMap.range (bd X (i + 1) i)
  -- `ψ z` is a cycle of `Y`, hence a boundary `∂ w` (`H~_i(Y) = 0`)
  have hψ : ψ z ∈ LinearMap.ker (bd Y i (i - 1)) := hF.1 z z.2
  have hcls : (Submodule.Quotient.mk ⟨ψ z, hψ⟩ : homology Y i) = 0 := Subsingleton.elim _ _
  rw [Cite.mk_eq_zero_iff] at hcls
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hcls
  -- `φ₀ (ψ z) = φ₀ (∂ w) = ∂ (φ₁ w)` is a boundary of `X`
  have h1 : φ₀ (ψ z) ∈ LinearMap.range (bd X (i + 1) i) := by
    refine LinearMap.mem_range.2 ⟨φ₁ w, ?_⟩
    have hc := LinearMap.congr_fun hF.2.1 w
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
    rw [hc, hw]
  -- and `φ₀ (ψ z) - z` is a boundary of `X`: so is `z`
  have h2 := hF.2.2 z z.2
  have h4 := Submodule.sub_mem _ h1 h2
  rwa [sub_sub_cancel] at h4

/--
`K_A ⊆ X` complexes, one `Y`, families `ψ`, `φ₁`, `φ₀` indexed by the
degree, `b0 : `hF` renders steps (C), (D) in
degrees `0 ≤ i < min b0 (dim X)`; -/
theorem ontoChain_b (X KA : Finset (Finset V)) (Y : Finset (Finset V')) (hX : IsComplex X)
    (hKA : IsComplex KA) (hKAX : KA ⊆ X) (b0 : ℤ) (ψ : ∀ i : ℤ, Chains KA i →ₗ[ℤ] Chains Y i)
    (φ₁ : ∀ i : ℤ, Chains Y (i + 1) →ₗ[ℤ] Chains X (i + 1)) (φ₀ : ∀ i : ℤ, Chains Y i →ₗ[ℤ] Chains X i)
    (hF : ∀ i : ℤ, 0 ≤ i → i < min b0 (dim X) →
      ChainFactor X KA Y i (ψ i) (φ₁ i) (φ₀ i) ∧ Subsingleton (homology Y i))
    (hhigh : ∀ i : ℤ, b0 ≤ i → i < dim X → Subsingleton (homology KA i)) :
    ∀ i : ℤ, i < dim X → OntoAt X KA i := by
  intro i hi
  rcases lt_trichotomy i (-1) with h | h | h
  · -- `i ≤ -2`: the target `H~_i(K_A)` is zero
    have := Cite.homology_subsingleton_of_lt KA i h
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩
  · -- `i = -1`: `X` has a vertex, so `H~_{-1}(X) = 0` and `b_{-1} = 0`
    subst h
    obtain ⟨v, hv⟩ := exists_vertex X hX (by omega)
    have := Cite.homology_neg_one_subsingleton X hX ⟨v, hv⟩
    rw [ontoAt_iff_zero KA X hKA hX hKAX]
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  · by_cases hb : i < min b0 (dim X)
    ·
      obtain ⟨hF', hY'⟩ := hF i (by omega) hb
      exact ontoChain_a X KA Y hX hKA hKAX i (ψ i) (φ₁ i) (φ₀ i) hF' hY'
    ·
      have hb0 : b0 ≤ i := by
        rcases min_le_iff.1 (not_lt.1 hb) with h' | h'
        · exact h'
        · omega
      have := hhigh i hb0 hi
      exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end CHAIN

end F15.Chain
