/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.Defs
public import Library.Base001.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F4.DelCochain

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

omit [LinearOrder V] in
/-- Auxiliary statement. -/
theorem card_le_dim_add_one' (Δ : Finset (Finset V)) : ∀ s ∈ Δ, (s.card : ℤ) ≤ dim Δ + 1 := by
  intro s hs
  have h := Finset.le_sup (f := Finset.card) hs
  have h' : (s.card : ℤ) ≤ ((Δ.sup Finset.card : ℕ) : ℤ) := by exact_mod_cast h
  unfold dim
  omega

/-- if every face of the complex `X` avoiding `v` has at most `n + 1` vertices, the coboundary
`C~^n(X) → C~^m(X)` (`m = n + 1`) is onto. -/
theorem cobd_surjective (X : Finset (Finset V)) (v : V) (n m : ℤ) (hmn : m = n + 1) (hX : IsComplex X)
    (hcard : ∀ s ∈ X, v ∉ s → (s.card : ℤ) ≤ n + 1) :
    Function.Surjective (cobd X n m) := by
  intro ψ
  -- every `m`-face contains `v`
  have hv : ∀ s : faces X m, v ∈ s.1 := by
    intro s
    by_contra h
    have h1 := (Bridge.mem_faces' X m s.1).1 s.2
    have h2 := hcard s.1 h1.1 h
    omega
  -- removing `v` from an `m`-face gives an `n`-face
  have hfe : ∀ s : faces X m, s.1.erase v ∈ faces X n := by
    intro s
    have h1 := (Bridge.mem_faces' X m s.1).1 s.2
    rw [Bridge.mem_faces']
    refine ⟨hX.2 _ h1.1 _ (Finset.erase_subset v s.1), ?_⟩
    have hc := Finset.card_erase_add_one (hv s)
    have hc' : ((s.1.erase v).card : ℤ) + 1 = (s.1.card : ℤ) := by exact_mod_cast hc
    omega
  -- the preimage, by its coordinates
  let a : Chains X n := fun t =>
    if v ∉ t.1 then sign (insert v t.1) v * Bridge.extZ X m (Bridge.dcoord X m ψ) (insert v t.1) else 0
  refine ⟨Bridge.ofCoord X n a, ?_⟩
  have key : Bridge.dcoord X m (cobd X n m (Bridge.ofCoord X n a)) = Bridge.dcoord X m ψ := by
    funext s
    rw [Bridge.dcoord_cobd, Bridge.dcoord_ofCoord]
    rw [Finset.sum_eq_single ⟨s.1.erase v, hfe s⟩]
    · -- the one surviving term
      have hB : bdMatrix X m n ⟨s.1.erase v, hfe s⟩ s = sign s.1 v := by
        show (∑ u ∈ s.1, if s.1.erase u = s.1.erase v then sign s.1 u else 0) = sign s.1 v
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          rw [ite_eq_right]
          intro h
          have hmem : v ∈ s.1.erase u := Finset.mem_erase.2 ⟨Ne.symm huv, hv s⟩
          rw [h] at hmem
          exact Finset.notMem_erase v s.1 hmem
        · intro h
          exact absurd (hv s) h
      have ha : a ⟨s.1.erase v, hfe s⟩ = sign s.1 v * Bridge.dcoord X m ψ s := by
        show (if v ∉ s.1.erase v then sign (insert v (s.1.erase v)) v *
            Bridge.extZ X m (Bridge.dcoord X m ψ) (insert v (s.1.erase v)) else 0) = _
        rw [ite_eq_left (Finset.notMem_erase v s.1), Finset.insert_erase (hv s)]
        rw [Bridge.extZ_of_mem _ s.2]
      rw [hB, ha, ← mul_assoc, Chain.sign_mul_self, one_mul]
    · intro t _ ht
      by_cases hvt : v ∈ t.1
      · have : a t = 0 := by
          show (if v ∉ t.1 then _ else 0) = 0
          rw [ite_eq_right (not_not.2 hvt)]
        rw [this, mul_zero]
      · have : bdMatrix X m n t s = 0 := by
          show (∑ u ∈ s.1, if s.1.erase u = t.1 then sign s.1 u else 0) = 0
          apply Finset.sum_eq_zero
          intro u _
          rw [ite_eq_right]
          intro h
          by_cases huv : u = v
          · subst huv
            exact ht (Subtype.ext h.symm)
          · have hmem : v ∈ s.1.erase u := Finset.mem_erase.2 ⟨Ne.symm huv, hv s⟩
            rw [h] at hmem
            exact hvt hmem
        rw [this, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsub : cobd X n m (Bridge.ofCoord X n a) - ψ = 0 := by
    apply Bridge.dcoord_inj
    rw [map_sub, key, sub_self]
  exact sub_eq_zero.1 hsub

/-- a complex all of whose faces avoiding `v` have at most `q + 1` vertices has no `j`-faces for
`j ≥ q + 2`. -/
theorem faces_isEmpty (X : Finset (Finset V)) (v : V) (q : ℤ) (hX : IsComplex X)
    (hcard : ∀ s ∈ X, v ∉ s → (s.card : ℤ) ≤ q + 1) (j : ℤ) (hj : q + 2 ≤ j) :
    IsEmpty (faces X j) := by
  refine ⟨fun s => ?_⟩
  have h1 := (Bridge.mem_faces' X j s.1).1 s.2
  by_cases hvs : v ∈ s.1
  · have h2 := hcard (s.1.erase v) (hX.2 _ h1.1 _ (Finset.erase_subset v s.1))
      (Finset.notMem_erase v s.1)
    have hc := Finset.card_erase_add_one hvs
    have hc' : ((s.1.erase v).card : ℤ) + 1 = (s.1.card : ℤ) := by exact_mod_cast hc
    omega
  · have h2 := hcard s.1 h1.1 hvs
    omega

/-- (suggested): a complex all of whose faces avoiding `v` have at most `q + 1` vertices has no reduced
cohomology above degree `q`. -/
theorem coVanish (X : Finset (Finset V)) (v : V) (q : ℤ) (hX : IsComplex X)
    (hcard : ∀ s ∈ X, v ∉ s → (s.card : ℤ) ≤ q + 1) (j : ℤ) (hj : q < j) :
    Subsingleton (cohomology X j) := by
  rcases (show j = q + 1 ∨ q + 2 ≤ j by omega) with h | h
  · have hs := cobd_surjective X v (j - 1) j (by omega) hX
      (fun s hs hv => by have := hcard s hs hv; omega)
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    exact LinearMap.mem_range.2 (hs _)
  · have := faces_isEmpty X v q hX hcard j h
    exact Glue.cohomology_subsingleton_of_isEmpty X j

/-- (suggested): a face of `Δ[(W \ {v})ᶜ]` avoiding `v` is a face of `Δ[Wᶜ]`. -/
theorem mem_induced_compl_of_avoid [Fintype V] (Δ : Finset (Finset V)) (W : Finset V) (v : V)
    (s : Finset V) (hs : s ∈ induced Δ (W.erase v)ᶜ) (hv : v ∉ s) : s ∈ induced Δ Wᶜ := by
  rw [Glue.mem_induced_iff] at hs ⊢
  refine ⟨hs.1, fun x hx => ?_⟩
  have h1 := hs.2 hx
  rw [Finset.mem_compl, Finset.mem_erase] at h1
  rw [Finset.mem_compl]
  intro hxW
  exact h1 ⟨fun hxv => hv (hxv ▸ hx), hxW⟩

/-- under (HS) and the dimension equality, `H~_i(Δ[W \ {v}]; ℤ) = 0` for every `i < dim Δ[W]`
and every `v`. -/
theorem delVanishProp [Fintype V] : DelVanishProp V := by
  intro Δ N W v hΔ hdim i hi
  obtain ⟨e⟩ := F1.alexander_duality Δ N hΔ (W.erase v) i
  have hcard : ∀ s ∈ induced Δ (W.erase v)ᶜ, v ∉ s → (s.card : ℤ) ≤ dim (induced Δ Wᶜ) + 1 :=
    fun s hs hv => card_le_dim_add_one' _ s (mem_induced_compl_of_avoid Δ W v s hs hv)
  have := coVanish (induced Δ (W.erase v)ᶜ) v (dim (induced Δ Wᶜ))
    (Sphere.isComplex_induced Δ _ hΔ.1) hcard (N - 1 - i) (by omega)
  exact e.toEquiv.subsingleton

end F4.DelCochain
