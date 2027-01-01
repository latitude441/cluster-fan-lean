/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base010.Defs
public import Library.Base010.Glue
public import Library.Base001.Sphere
public import Library.Base001.Bridge
public import Library.Base005.Cone
public import Library.Base006.RelChain
public import Library.Base006.LesMaps
public import Library.Base006.LesExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F10.Glueing

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-! ## Cones are acyclic -/

/-- (suggested): a cone is acyclic. If `a` is a vertex of the complex `K` and `insert a s ∈ K` for every
`s ∈ K`, then `H~_i(K; ℤ) = 0` for every `i` (the empty face included: `K ≠ {∅}`). -/
theorem cone_acyclic [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (a : V) (_ha : {a} ∈ K)
    (hcone : ∀ s ∈ K, insert a s ∈ K) (i : ℤ) : Subsingleton (homology K i) := by
  rw [F1.Bridge.vanish_iff K i hK]
  intro z hz hgz
  obtain ⟨hzK, hzg⟩ := Submodule.mem_inf.1 hz
  have hF := F5.Cone.coneFacts (V := V)
  set w : Finset V → ℤ := F5.capRestr a z with hw
  have hwa : ∀ t : Finset V, a ∈ t → w t = 0 := fun t ht => by
    rw [hw, F5.Cone.capRestr_apply, if_pos ht]
  have hcw : F5.capCone a w = fun u => if a ∈ u then z u else 0 := by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [if_pos hu, if_pos hu, hw, F5.Cone.capRestr_apply, if_neg (Finset.notMem_erase a u),
        Finset.insert_erase hu, ← mul_assoc, F1.Chain.sign_mul_self, one_mul]
    · rw [if_neg hu, if_neg hu]
  have hcc : ∀ x : Finset V → ℤ, F5.capCone a (F5.capCone a x) = 0 := fun x => by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [if_pos hu, F5.Cone.capCone_apply, if_neg (Finset.notMem_erase a u), mul_zero]
      rfl
    · rw [if_neg hu]
      rfl
  set z0 : Finset V → ℤ := z - F5.capCone a w with hz0
  have hz0a : ∀ t : Finset V, a ∈ t → z0 t = 0 := fun t ht => by
    rw [hz0, Pi.sub_apply, hcw]
    show z t - (if a ∈ t then z t else 0) = 0
    rw [if_pos ht, sub_self]
  have hz0g : z0 ∈ gradeC V i := by
    refine Submodule.sub_mem _ hzg ?_
    rw [hcw, F1.Chain.mem_gradeC]
    intro s hs
    show (if a ∈ s then z s else 0) = 0
    rw [(F1.Chain.mem_gradeC).1 hzg s hs, ite_self]
  refine ⟨F5.capCone a z0, Submodule.mem_inf.2 ⟨?_, hF.cone_grade a i z0 hz0g⟩, ?_⟩
  · rw [F1.Chain.mem_supp]
    intro u hu
    rw [F5.Cone.capCone_apply]
    by_cases hau : a ∈ u
    · rw [if_pos hau]
      have hne : u.erase a ∉ K := fun h => hu (Finset.insert_erase hau ▸ hcone _ h)
      rw [hz0, Pi.sub_apply, hcw]
      show sign u a * (z (u.erase a) - (if a ∈ u.erase a then z (u.erase a) else 0)) = 0
      rw [if_neg (Finset.notMem_erase a u), sub_zero, (F1.Chain.mem_supp).1 hzK _ hne, mul_zero]
    · rw [if_neg hau]
  · have hg0 : gbd z0 = -(w - F5.capCone a (gbd w)) := by
      rw [hz0, map_sub, hgz, hF.cone_bd a w hwa, zero_sub]
    rw [hF.cone_bd a z0 hz0a, hg0, map_neg, map_sub, hcc, sub_zero, hz0]
    abel

/-! ## The long exact sequence of a pair with an acyclic member -/

/-- (suggested): for complexes `A ⊆ B` with `A` acyclic, `j : -/
theorem relProjHom_bijective_of_acyclic (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (hacyc : ∀ i : ℤ, Subsingleton (homology A i)) (n : ℤ) :
    Function.Bijective (relProjHom B A n) := by
  have hT : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) :=
    F6.LesExact.exactTotal_of F6.RelChain.bdBd F6.RelChain.sesFacts
      (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB n
  have hR : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) :=
    F6.LesExact.exactRel_of F6.RelChain.bdBd F6.RelChain.sesFacts
      (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB n
  haveI := hacyc n
  haveI := hacyc (n - 1)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← hT, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, hR, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- for complexes `A ⊆ B` with `B` acyclic, `∂ : H_m(B, A) → H~_n(A)` (`m = n + 1`) is bijective. -/
theorem connHom_bijective_of_acyclic (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (hacyc : ∀ i : ℤ, Subsingleton (homology B i)) (m n : ℤ) (hmn : m = n + 1) :
    Function.Bijective (connHom B A m n) := by
  constructor
  · have hn : n = m - 1 := by omega
    subst hn
    have hR : LinearMap.range (relProjHom B A m) = LinearMap.ker (connHom B A m (m - 1)) :=
      F6.LesExact.exactRel_of F6.RelChain.bdBd F6.RelChain.sesFacts
        (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB m
    haveI := hacyc m
    rw [← LinearMap.ker_eq_bot, ← hR, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · subst hmn
    have hB0 : LinearMap.range (connHom B A (n + 1) n) = LinearMap.ker (inclHom A B n) :=
      F6.LesExact.exactBase_of F6.RelChain.bdBd F6.RelChain.sesFacts
        (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB n
    haveI := hacyc n
    rw [← LinearMap.range_eq_top, hB0, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- relative homology depends only on `B \ A` (it is definitionally `homology (B \ A)`). -/
noncomputable def relEquivOfSdiff (B A B' A' : Finset (Finset V)) (h : B \ A = B' \ A') (n : ℤ) :
    relHomology B A n ≃ₗ[ℤ] relHomology B' A' n := by
  have key : ∀ D : Finset (Finset V), B \ A = D → (relHomology B A n ≃ₗ[ℤ] homology D n) := by
    intro D hD
    subst hD
    exact LinearEquiv.refl ℤ _
  exact key _ h

/-! ## The homology of a one-face `Finset` -/

/-- no `n`-faces, no `n`-homology. -/
theorem subsingleton_of_isEmpty (K : Finset (Finset V)) (n : ℤ) (hE : IsEmpty (faces K n)) :
    Subsingleton (homology K n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hxy : x = y := Subtype.ext (funext fun f => (hE.false f).elim)
  rw [hxy]

/-- `faces {σ} k` is empty unless `|σ| = k + 1`. -/
theorem isEmpty_faces_single (σ : Finset V) (k : ℤ) (hk : (σ.card : ℤ) ≠ k + 1) :
    IsEmpty (faces ({σ} : Finset (Finset V)) k) := by
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  rw [F1.Sphere.mem_faces, Finset.mem_singleton] at hs
  obtain ⟨rfl, h⟩ := hs
  exact hk h

/-- `H~_k({σ}; ℤ) ≅ ℤ` for `|σ| = k + 1` (both boundary maps are zero: their other end has no faces). -/
theorem homology_single (σ : Finset V) (k : ℤ) (hk : (σ.card : ℤ) = k + 1) :
    Nonempty (homology ({σ} : Finset (Finset V)) k ≃ₗ[ℤ] ℤ) := by
  have e0 : IsEmpty (faces ({σ} : Finset (Finset V)) (k - 1)) :=
    isEmpty_faces_single σ (k - 1) (by omega)
  have e1 : IsEmpty (faces ({σ} : Finset (Finset V)) (k + 1)) :=
    isEmpty_faces_single σ (k + 1) (by omega)
  letI hU : Unique (faces ({σ} : Finset (Finset V)) k) :=
    { default := ⟨σ, by rw [F1.Sphere.mem_faces]; exact ⟨Finset.mem_singleton_self σ, hk⟩⟩
      uniq := by
        rintro ⟨s, hs⟩
        rw [F1.Sphere.mem_faces, Finset.mem_singleton] at hs
        exact Subtype.ext hs.1 }
  have hker : LinearMap.ker (bd ({σ} : Finset (Finset V)) k (k - 1)) = ⊤ := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    funext x
    exact isEmptyElim x
  have hbot : (LinearMap.range (bd ({σ} : Finset (Finset V)) (k + 1) k)).comap
      (LinearMap.ker (bd ({σ} : Finset (Finset V)) k (k - 1))).subtype = ⊥ := by
    ext ⟨c, hc⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      apply Subtype.ext
      show c = 0
      have : y = 0 := by funext x; exact isEmptyElim x
      rw [← hy, this, map_zero]
    · intro h
      refine ⟨0, ?_⟩
      have := congrArg Subtype.val h
      simp at this
      simp [this]
  exact ⟨(Submodule.quotEquivOfEqBot _ hbot).trans
    ((LinearEquiv.ofTop _ hker).trans (LinearEquiv.funUnique (faces ({σ} : Finset (Finset V)) k) ℤ ℤ))⟩

/-! ## The boundary of a simplex -/

theorem mem_bdSimplex' (σ α : Finset V) : α ∈ σ.powerset.filter (fun α => α ≠ σ) ↔ α ⊆ σ ∧ α ≠ σ := by
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- membership in `∂σ`. -/
theorem mem_bdSimplex (σ α : Finset V) : α ∈ bdSimplex σ ↔ α ⊆ σ ∧ α ≠ σ :=
  mem_bdSimplex' σ α

/-- `∂σ` is a complex for `σ` nonempty. -/
theorem isComplex_bdSimplex (σ : Finset V) (hσ : σ.Nonempty) : IsComplex (bdSimplex σ) := by
  refine ⟨(mem_bdSimplex σ ∅).2 ⟨Finset.empty_subset σ, fun h => hσ.ne_empty h.symm⟩, ?_⟩
  intro s hs t hts
  rw [mem_bdSimplex] at hs ⊢
  exact ⟨hts.trans hs.1, fun h => hs.2 (Finset.Subset.antisymm hs.1 (h ▸ hts))⟩

/-- the full simplex `σ̄` (all subsets of `σ`) is a complex. -/
theorem isComplex_powerset (σ : Finset V) : IsComplex σ.powerset :=
  ⟨Finset.mem_powerset.2 (Finset.empty_subset σ), fun _ hs _ ht =>
    Finset.mem_powerset.2 (ht.trans (Finset.mem_powerset.1 hs))⟩

/-- `∂σ ⊆ σ̄`. -/
theorem bdSimplex_subset (σ : Finset V) : bdSimplex σ ⊆ σ.powerset :=
  Finset.filter_subset _ _

/-- `σ̄ \ ∂σ = {σ}`. -/
theorem powerset_sdiff_bdSimplex (σ : Finset V) : σ.powerset \ bdSimplex σ = {σ} := by
  ext α
  rw [Finset.mem_sdiff, Finset.mem_powerset, mem_bdSimplex, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h
    exact h2 ⟨h1, h⟩
  · rintro rfl
    exact ⟨subset_rfl, fun h => h.2 rfl⟩

/-- the links of `∂σ` are boundaries of simplices: `lk_{∂σ}(ρ) = ∂(σ \ ρ)` for `ρ ∈ ∂σ`. -/
theorem link_bdSimplex (σ ρ : Finset V) (hρ : ρ ∈ bdSimplex σ) :
    link (bdSimplex σ) ρ = bdSimplex (σ \ ρ) := by
  rw [mem_bdSimplex] at hρ
  ext t
  rw [F1.Sphere.mem_link, mem_bdSimplex, mem_bdSimplex, mem_bdSimplex]
  constructor
  · rintro ⟨⟨htσ, _⟩, hdis, ⟨_, hne⟩⟩
    refine ⟨fun x hx => Finset.mem_sdiff.2 ⟨htσ hx, Finset.disjoint_left.1 hdis hx⟩, ?_⟩
    rintro rfl
    exact hne (Finset.sdiff_union_of_subset hρ.1)
  · rintro ⟨hts, hne⟩
    have htσ : t ⊆ σ := hts.trans Finset.sdiff_subset
    have hdis : Disjoint t ρ :=
      Finset.disjoint_left.2 fun x hx => (Finset.mem_sdiff.1 (hts hx)).2
    have hu : t ∪ ρ ≠ σ := by
      intro h
      apply hne
      rw [← h, Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint hdis]
    refine ⟨⟨htσ, ?_⟩, hdis, ⟨Finset.union_subset htσ hρ.1, hu⟩⟩
    rintro rfl
    exact hu (Finset.union_eq_left.2 hρ.1)

/-- the reduced homology of `∂σ` for `σ` nonempty: `ℤ` in degree `|σ| - 2`, zero elsewhere. -/
theorem homology_bdSimplex [Fintype V] (σ : Finset V) (hσ : σ.Nonempty) (i : ℤ) :
    ((σ.card : ℤ) = i + 2 → Nonempty (homology (bdSimplex σ) i ≃ₗ[ℤ] ℤ)) ∧
      ((σ.card : ℤ) ≠ i + 2 → Subsingleton (homology (bdSimplex σ) i)) := by
  obtain ⟨v, hv⟩ := hσ
  have hacyc : ∀ j : ℤ, Subsingleton (homology σ.powerset j) := fun j =>
    cone_acyclic σ.powerset (isComplex_powerset σ) v
      (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hv))
      (fun s hs => Finset.mem_powerset.2 (Finset.insert_subset hv (Finset.mem_powerset.1 hs))) j
  have hbij := connHom_bijective_of_acyclic (bdSimplex σ) σ.powerset (isComplex_bdSimplex σ ⟨v, hv⟩)
    (isComplex_powerset σ) (bdSimplex_subset σ) hacyc (i + 1) i rfl
  let e : relHomology σ.powerset (bdSimplex σ) (i + 1) ≃ₗ[ℤ] homology (bdSimplex σ) i :=
    LinearEquiv.ofBijective _ hbij
  have key : ∀ D : Finset (Finset V), σ.powerset \ bdSimplex σ = D →
      Nonempty (homology D (i + 1) ≃ₗ[ℤ] homology (bdSimplex σ) i) := by
    intro D hD
    subst hD
    exact ⟨e⟩
  obtain ⟨e'⟩ := key _ (powerset_sdiff_bdSimplex σ)
  constructor
  · intro h
    obtain ⟨f⟩ := homology_single σ (i + 1) (by omega)
    exact ⟨e'.symm.trans f⟩
  · intro h
    haveI := subsingleton_of_isEmpty _ _ (isEmpty_faces_single σ (i + 1) (by omega))
    exact e'.symm.toEquiv.subsingleton

/-- the boundary of a nonempty simplex is a `ℤ`-homology `(|σ| - 2)`-sphere. -/
theorem bdSimplex_isHomologySphere : BdSimplexSphereProp := by
  intro W _ _ σ hσ
  refine ⟨isComplex_bdSimplex σ hσ, ?_⟩
  intro ρ hρ i
  rw [link_bdSimplex σ ρ hρ]
  have hρ' := (mem_bdSimplex σ ρ).1 hρ
  have hne : (σ \ ρ).Nonempty :=
    Finset.sdiff_nonempty.2 (fun h => hρ'.2 (Finset.Subset.antisymm hρ'.1 h))
  have hc : ((σ \ ρ).card : ℤ) = σ.card - ρ.card := by
    rw [Finset.card_sdiff_of_subset hρ'.1, Nat.cast_sub (Finset.card_le_card hρ'.1)]
  obtain ⟨h1, h2⟩ := homology_bdSimplex (σ \ ρ) hne i
  exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩

/-! ## Stellar subdivision does not change the homology -/

section Stellar

variable (Δ : Finset (Finset V)) (τ : Finset V) (n : V)

/-- a proper subset of `τ` together with a set disjoint from `τ` never contains `τ`. -/
theorem not_subset_union (α β : Finset V) (hα : α ⊂ τ) (hβ : Disjoint β τ) : ¬ τ ⊆ α ∪ β := by
  intro h
  apply hα.2
  intro x hx
  rcases Finset.mem_union.1 (h hx) with h1 | h1
  · exact h1
  · exact absurd hx (Finset.disjoint_left.1 hβ h1)

/-- `(s ∩ τ) ∪ (s \ τ) = s`. -/
theorem inter_union_sdiff' (s : Finset V) : s ∩ τ ∪ s \ τ = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

variable {Δ τ n}

/-- the stellar subdivision is a complex (from the face description `hM`). -/
theorem stellar_isComplex_of
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) (hτne : τ.Nonempty) : IsComplex (stellar Δ τ n) := by
  refine ⟨(hM ∅).2 (Or.inl ⟨hΔ.1, fun h => hτne.ne_empty (Finset.subset_empty.1 h)⟩), ?_⟩
  intro ρ hρ t ht
  rcases (hM ρ).1 hρ with ⟨hρΔ, hρτ⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact (hM t).2 (Or.inl ⟨hΔ.2 ρ hρΔ t ht, fun h => hρτ (h.trans ht)⟩)
  · obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link Δ τ β).1 hβ
    have hαβ : α ∪ β ⊆ β ∪ τ := Finset.union_subset (hα.1.trans Finset.subset_union_right)
      Finset.subset_union_left
    by_cases hnt : n ∈ t
    · refine (hM t).2 (Or.inr ⟨t.erase n ∩ τ, ?_, t.erase n \ τ, ?_, ?_⟩)
      · refine Finset.ssubset_of_subset_of_ssubset ?_ hα
        intro x hx
        rw [Finset.mem_inter, Finset.mem_erase] at hx
        have hx' := ht hx.1.2
        rw [Finset.mem_insert, Finset.mem_union] at hx'
        rcases hx' with h | h | h
        · exact absurd h hx.1.1
        · exact h
        · exact absurd hx.2 (Finset.disjoint_left.1 hβτ h)
      · have hsub : t.erase n \ τ ⊆ β := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_erase] at hx
          have hx' := ht hx.1.2
          rw [Finset.mem_insert, Finset.mem_union] at hx'
          rcases hx' with h | h | h
          · exact absurd h hx.1.1
          · exact absurd (hα.1 h) hx.2
          · exact h
        exact (F1.Sphere.isComplex_link Δ τ hΔ hτ).2 β hβ _ hsub
      · rw [inter_union_sdiff', Finset.insert_erase hnt]
    · have htab : t ⊆ α ∪ β := (Finset.subset_insert_iff_of_notMem hnt).1 ht
      exact (hM t).2 (Or.inl ⟨hΔ.2 _ hβτΔ t (htab.trans hαβ),
        fun h => not_subset_union τ α β hα hβτ (h.trans htab)⟩)

/-- no face of the stellar subdivision contains `τ` after removing `n`. -/
theorem not_subset_erase
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hτ : τ ∈ Δ) (hn : ∀ s ∈ Δ, n ∉ s) (ρ : Finset V) (hρ : ρ ∈ stellar Δ τ n) :
    ¬ τ ⊆ ρ.erase n ∧ (ρ.erase n ∪ τ ∈ Δ ↔ ρ ∉ Δ ∨ ρ ∪ τ ∈ Δ) := by
  rcases (hM ρ).1 hρ with ⟨hρΔ, hρτ⟩ | ⟨α, hα, β, hβ, rfl⟩
  · rw [Finset.erase_eq_of_notMem (hn ρ hρΔ)]
    exact ⟨hρτ, by tauto⟩
  · obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link Δ τ β).1 hβ
    have hnab : n ∉ α ∪ β := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact hn τ hτ (hα.1 h)
      · exact hn β hβΔ h
    rw [Finset.erase_insert hnab]
    have hu : α ∪ β ∪ τ = β ∪ τ := by
      ext x
      simp only [Finset.mem_union]
      have := @hα.1 x
      tauto
    refine ⟨not_subset_union τ α β hα hβτ, ?_⟩
    rw [hu]
    exact ⟨fun _ => Or.inl (fun h => hn _ h (Finset.mem_insert_self n _)), fun _ => hβτΔ⟩

/-- the homology of the stellar subdivision, from the face description `hM`. -/
theorem stellarHomology_of_mem [Fintype V]
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) (hτne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) (i : ℤ) :
    Nonempty (homology (stellar Δ τ n) i ≃ₗ[ℤ] homology Δ i) := by
  have hΔ' : IsComplex (stellar Δ τ n) := stellar_isComplex_of hM hΔ hτ hτne
  have hNS := not_subset_erase hM hτ hn
  obtain ⟨v, hv⟩ := hτne
  -- the closed star of `τ` in `Δ`
  set St : Finset (Finset V) := Δ.filter (fun ρ => ρ ∪ τ ∈ Δ) with hSt
  have mSt : ∀ ρ, ρ ∈ St ↔ ρ ∈ Δ ∧ ρ ∪ τ ∈ Δ := fun ρ => Finset.mem_filter
  have hStC : IsComplex St := by
    refine ⟨(mSt ∅).2 ⟨hΔ.1, by rw [Finset.empty_union]; exact hτ⟩, ?_⟩
    intro s hs t hts
    rw [mSt] at hs ⊢
    exact ⟨hΔ.2 s hs.1 t hts, hΔ.2 _ hs.2 _ (Finset.union_subset_union hts subset_rfl)⟩
  have hStv : {v} ∈ St := by
    rw [mSt, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hv)]
    exact ⟨hΔ.2 τ hτ _ (Finset.singleton_subset_iff.2 hv), hτ⟩
  have hStcone : ∀ s ∈ St, insert v s ∈ St := by
    intro s hs
    rw [mSt] at hs ⊢
    have he : insert v s ∪ τ = s ∪ τ := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right s hv)]
    rw [he]
    refine ⟨hΔ.2 _ hs.2 _ ?_, hs.2⟩
    exact Finset.insert_subset (Finset.mem_union_right s hv) Finset.subset_union_left
  -- the cone with apex `n` in the subdivision
  set Co : Finset (Finset V) := (stellar Δ τ n).filter (fun ρ => ρ.erase n ∪ τ ∈ Δ) with hCo
  have mCo : ∀ ρ, ρ ∈ Co ↔ ρ ∈ stellar Δ τ n ∧ ρ.erase n ∪ τ ∈ Δ := fun ρ => Finset.mem_filter
  have hCoC : IsComplex Co := by
    refine ⟨(mCo ∅).2 ⟨hΔ'.1, by rw [Finset.erase_empty, Finset.empty_union]; exact hτ⟩, ?_⟩
    intro s hs t hts
    rw [mCo] at hs ⊢
    exact ⟨hΔ'.2 s hs.1 t hts,
      hΔ.2 _ hs.2 _ (Finset.union_subset_union (Finset.erase_subset_erase n hts) subset_rfl)⟩
  have hCon : {n} ∈ Co := by
    rw [mCo, Finset.erase_singleton, Finset.empty_union]
    refine ⟨(hM {n}).2 (Or.inr ⟨∅, Finset.empty_ssubset.2 ⟨v, hv⟩, ∅,
      (F1.Sphere.isComplex_link Δ τ hΔ hτ).1, by simp⟩), hτ⟩
  have hCocone : ∀ s ∈ Co, insert n s ∈ Co := by
    intro s hs
    rw [mCo] at hs ⊢
    rw [Finset.erase_insert_eq_erase]
    refine ⟨?_, hs.2⟩
    have hns := (hNS s hs.1).1
    have hdis : Disjoint (s.erase n \ τ) τ := Finset.sdiff_disjoint
    have hβ : s.erase n \ τ ∈ link Δ τ := by
      rw [F1.Sphere.mem_link, Finset.sdiff_union_self_eq_union]
      exact ⟨hΔ.2 _ hs.2 _ (Finset.sdiff_subset.trans Finset.subset_union_left), hdis, hs.2⟩
    have hα : s.erase n ∩ τ ⊂ τ :=
      ssubset_of_subset_not_subset Finset.inter_subset_right
        (fun h => hns (h.trans Finset.inter_subset_left))
    refine (hM _).2 (Or.inr ⟨s.erase n ∩ τ, hα, s.erase n \ τ, hβ, ?_⟩)
    rw [inter_union_sdiff', Finset.insert_erase_eq_insert]
  -- excision: the two pairs have the same relative faces
  have key : Δ \ St = stellar Δ τ n \ Co := by
    ext ρ
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mSt, mCo]
    constructor
    · rintro ⟨hρΔ, hns⟩
      have hρτ : ρ ∪ τ ∉ Δ := fun h => hns ⟨hρΔ, h⟩
      have hρ' : ρ ∈ stellar Δ τ n := (hM ρ).2 (Or.inl ⟨hρΔ, fun h => hρτ (by
        rw [Finset.union_eq_left.2 h]; exact hρΔ)⟩)
      refine ⟨hρ', fun h => ?_⟩
      rcases (hNS ρ hρ').2.1 h.2 with h1 | h1
      · exact h1 hρΔ
      · exact hρτ h1
    · rintro ⟨hρ', hnc⟩
      have h2 : ¬ (ρ.erase n ∪ τ ∈ Δ) := fun h => hnc ⟨hρ', h⟩
      rw [(hNS ρ hρ').2, not_or, not_not] at h2
      exact ⟨h2.1, fun h => h2.2 h.2⟩
  have hacSt : ∀ j : ℤ, Subsingleton (homology St j) := fun j => cone_acyclic St hStC v hStv hStcone j
  have hacCo : ∀ j : ℤ, Subsingleton (homology Co j) := fun j => cone_acyclic Co hCoC n hCon hCocone j
  let e1 := LinearEquiv.ofBijective _
    (relProjHom_bijective_of_acyclic St Δ hStC hΔ (Finset.filter_subset _ _) hacSt i)
  let e3 := LinearEquiv.ofBijective _
    (relProjHom_bijective_of_acyclic Co (stellar Δ τ n) hCoC hΔ' (Finset.filter_subset _ _) hacCo i)
  exact ⟨e3.trans ((relEquivOfSdiff _ _ _ _ key i).symm.trans e1.symm)⟩

end Stellar

/-- the empty-face step of SUB-HS: `H~_i(stellar Δ τ n) ≅ H~_i(Δ)` for every `i`. -/
theorem stellarHomology_of (hMem : StellarMemProp) : StellarHomologyProp := by
  intro W _ _ Δ τ n hΔ hτ hτne hn i
  exact stellarHomology_of_mem (fun ρ => hMem W Δ τ n ρ) hΔ hτ hτne hn i

end F10.Glueing
