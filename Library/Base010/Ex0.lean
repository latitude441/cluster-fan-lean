/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue
public import Library.Base005.Main
public import Library.Base006.Main
public import Library.Base002.JoinLinks

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.Ex0

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

/-! ## Internal lemmas -/

/-- dropping subsingleton factors of a product. -/
theorem nonempty_piDrop {ι : Type*} (p : ι → Prop) (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℤ (M i)] (h : ∀ i, ¬ p i → Subsingleton (M i)) :
    Nonempty (((i : ι) → M i) ≃ₗ[ℤ] ((i : {i // p i}) → M i.1)) := by
  classical
  exact ⟨{ toFun := fun x i => x i.1
           invFun := fun y i => if hi : p i then y ⟨i, hi⟩ else 0
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl
           left_inv := fun x => by
             funext i
             by_cases hi : p i
             · simp only [dif_pos hi]
             · haveI := h i hi
               exact Subsingleton.elim _ _
           right_inv := fun y => by
             funext i
             simp only [dif_pos i.2] }⟩

omit [Fintype V] in
/-- equal complexes and degrees have isomorphic homology. -/
theorem hom_congr (K K' : Finset (Finset V)) (h : K = K') (a b : ℤ) (hab : a = b) :
    Nonempty (homology K a ≃ₗ[ℤ] homology K' b) := by
  subst h
  subst hab
  exact ⟨LinearEquiv.refl ℤ _⟩

omit [Fintype V] in
/-- the void `Finset` has no homology. -/
theorem homology_empty_subsingleton (a : ℤ) :
    Subsingleton (homology (∅ : Finset (Finset V)) a) :=
  F2.JoinLinks.homology_subsingleton_of_card_le _ (a - 1) (fun s hs => absurd hs (Finset.notMem_empty s))
    a (by omega)

omit [Fintype V] in
/-- with pairwise non-adjacent caps, every face has at most one cap, so `K_{≤1} = Δ`. -/
theorem stage_one_eq (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) : F6.stage Δ C 1 = Δ := by
  apply Finset.filter_true_of_mem
  intro s hs
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rw [Finset.mem_inter] at ha hb
  apply hC a ha.2 b hb.2 hab
  apply hΔ.2 s hs
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ha.1
  · exact hb.1

omit [Fintype V] in
/-- with pairwise non-adjacent caps, `L_{c} = lk_Δ {c}` for a cap `c`. -/
theorem capLink_eq (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (c : V) (hc : c ∈ C) :
    F6.capLink Δ C {c} = link Δ {c} := by
  apply Finset.filter_true_of_mem
  intro σ hσ
  simp only [link, Finset.mem_filter] at hσ
  rw [Finset.disjoint_left]
  intro x hxσ hxC
  have hxc : x ≠ c := by
    rintro rfl
    exact Finset.disjoint_left.1 hσ.2.1 hxσ (Finset.mem_singleton_self _)
  apply hC c hc x hxC (Ne.symm hxc)
  apply hΔ.2 _ hσ.2.2
  intro y hy
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · exact Finset.mem_union_left _ hxσ

/-- (R): `H_m(Δ, A) ≅ Π_{c ∈ C} H~_{m-1}(lk_Δ {c})` for pairwise non-adjacent caps. -/
theorem rel_iso (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (m : ℤ) :
    Nonempty (relHomology Δ (induced Δ Cᶜ) m ≃ₗ[ℤ]
      ((c : C) → homology (link Δ {(c : V)}) (m - 1))) := by
  obtain ⟨e⟩ := F6.cap_filtration Δ C hΔ 1 le_rfl m
  rw [show (1 : ℕ) - 1 = 0 from rfl, F6.stage_zero, stage_one_eq Δ C hΔ hC, Nat.cast_one] at e
  let g : {c : C // ({(c : V)} : Finset V) ∈ Δ} → F6.capFaces Δ C 1 := fun c =>
    ⟨{c.1.1}, Finset.mem_filter.2 ⟨c.2, Finset.singleton_subset_iff.2 c.1.2, Finset.card_singleton _⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have h1 : ({a.1.1} : Finset V) = {b.1.1} := congrArg Subtype.val hab
      rw [Finset.singleton_inj] at h1
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨τ, hτ⟩
      have hτ' := Finset.mem_filter.1 hτ
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hτ'.2.2
      exact ⟨⟨⟨c, Finset.singleton_subset_iff.1 hτ'.2.1⟩, hτ'.1⟩, rfl⟩
  let eg := Equiv.ofBijective g hg
  have e2 := LinearEquiv.piCongrLeft ℤ
    (fun τ : F6.capFaces Δ C 1 => homology (F6.capLink Δ C (τ : Finset V)) (m - 1)) eg
  have e3 : ((c : {c : C // ({(c : V)} : Finset V) ∈ Δ}) →
        homology (F6.capLink Δ C {(c.1 : V)}) (m - 1)) ≃ₗ[ℤ]
      ((c : {c : C // ({(c : V)} : Finset V) ∈ Δ}) → homology (link Δ {(c.1 : V)}) (m - 1)) :=
    LinearEquiv.piCongrRight fun c =>
      (hom_congr _ _ (capLink_eq Δ C hΔ hC c.1.1 c.1.2) _ _ rfl).some
  have hs := F5.cap_subcomplexes Δ C hΔ hC
  obtain ⟨e4⟩ := nonempty_piDrop (fun c : C => ({(c : V)} : Finset V) ∈ Δ)
    (fun c : C => homology (link Δ {(c : V)}) (m - 1)) (by
      intro c hc
      have h0 : link Δ {(c : V)} = ∅ := ((hs.2.2 c.1 c.2).2.2 hc)
      exact (hom_congr _ _ h0 (m - 1) (m - 1) rfl).some.toEquiv.subsingleton_congr.2
        (homology_empty_subsingleton _))
  exact ⟨e.trans (e2.symm.trans (e3.trans e4.symm))⟩

/-- a cap link with lower vanishing has no homology in degrees other than its dimension. -/
theorem factor_subsingleton (Δ : Finset (Finset V)) (C : Finset V)
    (hLV : ∀ c ∈ C, LowerVanishing (link Δ {c})) (c : V) (hc : c ∈ C) (k : ℤ)
    (hk : dim (link Δ {c}) ≠ k) : Subsingleton (homology (link Δ {c}) k) := by
  rcases lt_or_gt_of_ne hk with h | h
  · refine F2.JoinLinks.homology_subsingleton_of_card_le _ (dim (link Δ {c})) (fun s hs => ?_) k h
    have := Finset.le_sup (f := Finset.card) hs
    simp only [dim]
    omega
  · exact (hLV c hc : ∀ i : ℤ, i < dim (link Δ {c}) → Subsingleton (homology (link Δ {c}) i)) k h

/-- the library's `ex0_relHomology`. Let `H~_k(lk c; ℤ) = 0` for every cap `c` and every
`k ≤ d - 2`. Then `H_i(Δ, A; ℤ) = 0` for every `i < d`. -/
theorem ex0_relHomology' (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    ∀ i : ℤ, i < dim Δ → Subsingleton (relHomology Δ (induced Δ Cᶜ) i) := by
  intro i hi
  obtain ⟨e⟩ := rel_iso Δ C hΔ hC i
  haveI : ∀ c : C, Subsingleton (homology (link Δ {(c : V)}) (i - 1)) := fun c =>
    hLV c.1 c.2 (i - 1) (by omega)
  exact e.toEquiv.subsingleton

/-- the library's `ex0_inclHom`. `H~_i(A) → H~_i(Δ)` is
bijective for every `i ≤ d - 2` and surjective for `i = d - 1`. -/
theorem ex0_inclHom' (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim Δ - 2 → Subsingleton (homology (link Δ {c}) k)) :
    (∀ i : ℤ, i ≤ dim Δ - 2 → Function.Bijective (inclHom (induced Δ Cᶜ) Δ i)) ∧
      Function.Surjective (inclHom (induced Δ Cᶜ) Δ (dim Δ - 1)) := by
  have hs := F5.cap_subcomplexes Δ C hΔ hC
  refine ⟨fun i hi => F6.incl_bijective_of_rel _ _ hs.1 hΔ hs.2.1 i
    (ex0_relHomology' Δ C hΔ hC hLV i (by omega))
    (ex0_relHomology' Δ C hΔ hC hLV (i + 1) (by omega)), ?_⟩
  rw [← LinearMap.range_eq_top, Glue.inclHom_eq_F6, F6.exact_at_total _ _ hs.1 hΔ hs.2.1,
    LinearMap.ker_eq_top]
  have hsub := ex0_relHomology' Δ C hΔ hC hLV (dim Δ - 1) (by omega)
  exact LinearMap.ext fun _ => @Subsingleton.elim _ hsub _ _

/-- the library's `ex0h_surjective_iff`. For every `n < dim Δ`: -/
theorem ex0h_surjective_iff' (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, LowerVanishing (link Δ {c})) (n : ℤ) (hn : n < dim Δ) :
    Function.Surjective (inclHom (induced Δ Cᶜ) Δ n) ↔
      Set.InjOn (capSum Δ C (n - 1))
        {x | ∀ c : C, dim (link Δ {(c : V)}) ≠ n - 1 → x c = 0} := by
  have hsupp : {x : (c : C) → homology (link Δ {(c : V)}) (n - 1) |
      ∀ c : C, dim (link Δ {(c : V)}) ≠ n - 1 → x c = 0} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x c hc
    haveI := factor_subsingleton Δ C hLV c.1 c.2 (n - 1) hc
    exact Subsingleton.elim _ _
  rw [hsupp, Set.injOn_univ]
  obtain ⟨δ, hker, hran⟩ := F5.cap_connecting Δ C hΔ hC n
  rw [← LinearMap.range_eq_top, Glue.inclHom_eq_F5, Glue.capSum_eq_F5, ← hker, LinearMap.ker_eq_top]
  have key : LinearMap.ker (F5.capSum Δ C (n - 1)) = ⊥ ↔ δ = 0 := by
    rw [← hran, LinearMap.range_eq_bot]
  have key2 : LinearMap.ker (F5.capSum Δ C (n - 1)) = ⊥ ↔ Function.Injective (F5.capSum Δ C (n - 1)) := by
    constructor
    · intro h a b hab
      have hm : a - b ∈ LinearMap.ker (F5.capSum Δ C (n - 1)) := by
        rw [LinearMap.mem_ker]
        exact (LinearMap.map_sub _ a b).trans (by rw [hab, sub_self])
      rw [h] at hm
      exact sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 hm)
    · intro h
      refine (Submodule.eq_bot_iff _).2 fun x hx => h ?_
      rw [LinearMap.mem_ker] at hx
      rw [hx, LinearMap.map_zero]
  exact key.symm.trans key2

/-- the library's `ex0h_relHomology`.
`H_n(Δ, A; ℤ) ≅ Π_{c ∈ C, dim lk_Δ {c} = n - 1} H~_{n-1}(lk_Δ {c}; ℤ)`. -/
theorem ex0h_relHomology' (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ)
    (hLV : ∀ c ∈ C, LowerVanishing (link Δ {c})) (n : ℤ) (hn : n < dim Δ) :
    Nonempty (relHomology Δ (induced Δ Cᶜ) n ≃ₗ[ℤ]
      ((c : C.filter (fun c => dim (link Δ {c}) = n - 1)) →
        homology (link Δ {(c : V)}) (n - 1))) := by
  obtain ⟨e⟩ := rel_iso Δ C hΔ hC n
  obtain ⟨e2⟩ := nonempty_piDrop (fun c : C => dim (link Δ {(c : V)}) = n - 1)
    (fun c : C => homology (link Δ {(c : V)}) (n - 1))
    (fun c hc => factor_subsingleton Δ C hLV c.1 c.2 (n - 1) hc)
  let f : {c : C // dim (link Δ {(c : V)}) = n - 1} ≃ (C.filter (fun c => dim (link Δ {c}) = n - 1)) :=
    { toFun := fun c => ⟨c.1.1, Finset.mem_filter.2 ⟨c.1.2, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_filter.1 c.2).1⟩, (Finset.mem_filter.1 c.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e3 := LinearEquiv.piCongrLeft ℤ
    (fun c : (C.filter (fun c => dim (link Δ {c}) = n - 1)) => homology (link Δ {(c : V)}) (n - 1)) f
  exact ⟨e.trans (e2.trans e3)⟩

end F10.Ex0
