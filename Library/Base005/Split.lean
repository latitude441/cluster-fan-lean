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

namespace F5.Split

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- (suggested): a face of `Δ` meets at most one cap. -/
theorem cap_unique (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (u : Finset V) (hu : u ∈ Δ)
    (c c' : V) (hc : c ∈ C) (hc' : c' ∈ C) (hcu : c ∈ u) (hc'u : c' ∈ u) : c = c' := by
  by_contra h
  apply hC c hc c' hc' h
  apply hΔ.2 u hu
  intro x hx
  rw [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hcu
  · exact hc'u

omit [Fintype V] in
/-- (suggested): `capCone c (capRestr c w)` is `w` on the sets containing `c` and `0` elsewhere. -/
theorem cone_restr_apply (c : V) (w : Finset V → ℤ) (u : Finset V) :
    capCone c (capRestr c w) u = if c ∈ u then w u else 0 := by
  simp only [capCone, capRestr, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : c ∈ u
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (Finset.notMem_erase c u), Finset.insert_erase h, ← mul_assoc,
      F1.Chain.sign_mul_self, one_mul]
  · rw [ite_eq_right h, ite_eq_right h]

omit [Fintype V] in
/-- Auxiliary statement. -/
theorem union_singleton_eq (t : Finset V) (c : V) : t ∪ {c} = insert c t := by
  rw [Finset.union_comm, ← Finset.insert_eq]

/-- Auxiliary statement. -/
theorem link_subset_base (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (c : V) (hc : c ∈ C) :
    link Δ {c} ⊆ induced Δ Cᶜ := by
  intro t ht
  rw [F1.Sphere.mem_link] at ht
  rw [F1.Sphere.mem_induced]
  refine ⟨ht.1, fun x hx => ?_⟩
  rw [Finset.mem_compl]
  intro hxC
  have hxc : x ≠ c := by
    rintro rfl
    exact Finset.disjoint_singleton_right.1 ht.2.1 hx
  apply hC c hc x hxC (Ne.symm hxc)
  apply hΔ.2 _ ht.2.2
  intro y hy
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · exact Finset.mem_union_left _ hx

omit [Fintype V] in
/-- the link of a vertex that is not a face is void. -/
theorem link_eq_empty (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (c : V) (h : ({c} : Finset V) ∉ Δ) :
    link Δ {c} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [F1.Sphere.mem_link] at ht
  exact h (hΔ.2 _ ht.2.2 _ Finset.subset_union_right)

theorem capSubProp : CapSubProp V := by
  intro Δ C hΔ hC
  refine ⟨F1.Sphere.isComplex_induced Δ Cᶜ hΔ, fun t ht => ((F1.Sphere.mem_induced Δ Cᶜ t).1 ht).1,
    fun c hc => ⟨link_subset_base Δ C hΔ hC c hc, fun h => F1.Sphere.isComplex_link Δ {c} hΔ h,
      fun h => link_eq_empty Δ hΔ c h⟩⟩

/-! ## The fields of `SplitAt` -/

omit [Fintype V] in
/-- (`avoid`): chains of `L c` vanish on the sets containing `c`. -/
theorem avoid_of (Δ : Finset (Finset V)) (c : V) (x : Finset V → ℤ) (hx : x ∈ supp (link Δ {c}))
    (t : Finset V) (hct : c ∈ t) : x t = 0 := by
  apply F1.Chain.mem_supp.1 hx t
  intro ht
  rw [F1.Sphere.mem_link] at ht
  exact Finset.disjoint_singleton_right.1 ht.2.1 hct

omit [Fintype V] in
/-- (`cone_supp`): the cone of a chain of `L c` is a chain of `Δ`. -/
theorem cone_supp_of (Δ : Finset (Finset V)) (c : V) (x : Finset V → ℤ) (hx : x ∈ supp (link Δ {c})) :
    capCone c x ∈ supp Δ := by
  rw [F1.Chain.mem_supp]
  intro u hu
  simp only [capCone, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : c ∈ u
  · rw [ite_eq_left h, F1.Chain.mem_supp.1 hx (u.erase c) ?_, mul_zero]
    intro hl
    rw [F1.Sphere.mem_link, union_singleton_eq, Finset.insert_erase h] at hl
    exact hu hl.2.2
  · rw [ite_eq_right h]

omit [Fintype V] in
/-- (`restr_supp`): the cap coordinate of a chain of `Δ` is a chain of `L c`. -/
theorem restr_supp_of (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (c : V) (w : Finset V → ℤ)
    (hw : w ∈ supp Δ) : capRestr c w ∈ supp (link Δ {c}) := by
  rw [F1.Chain.mem_supp]
  intro t ht
  simp only [capRestr, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : c ∈ t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, F1.Chain.mem_supp.1 hw (insert c t) ?_, mul_zero]
    intro hi
    apply ht
    rw [F1.Sphere.mem_link, union_singleton_eq]
    exact ⟨hΔ.2 _ hi t (Finset.subset_insert c t), Finset.disjoint_singleton_right.2 h, hi⟩

omit [Fintype V] in
/-- (`restr_cone_ne`): the cap coordinate of `c` kills the cone of another cap `c'`. -/
theorem restr_cone_ne_of (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (c : V) (hc : c ∈ C) (c' : V)
    (hc' : c' ∈ C) (hne : c ≠ c') (x : Finset V → ℤ) (hx : x ∈ supp (link Δ {c'})) :
    capRestr c (capCone c' x) = 0 := by
  funext t
  simp only [capRestr, capCone, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h1 : c ∈ t
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : c' ∈ insert c t
    · rw [ite_eq_left h2, F1.Chain.mem_supp.1 hx ((insert c t).erase c') ?_, mul_zero, mul_zero]
      intro hl
      rw [F1.Sphere.mem_link, union_singleton_eq, Finset.insert_erase h2] at hl
      apply hC c hc c' hc' hne
      apply hΔ.2 _ hl.2.2
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact h2
    · rw [ite_eq_right h2, mul_zero]

/-- (`restr_base`): -/
theorem restr_base_of (Δ : Finset (Finset V)) (C : Finset V) (c : V) (hc : c ∈ C) (w : Finset V → ℤ)
    (hw : w ∈ supp (induced Δ Cᶜ)) : capRestr c w = 0 := by
  funext t
  simp only [capRestr, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h : c ∈ t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, F1.Chain.mem_supp.1 hw (insert c t) ?_, mul_zero]
    intro hi
    rw [F1.Sphere.mem_induced] at hi
    exact Finset.mem_compl.1 (hi.2 (Finset.mem_insert_self c t)) hc

/-- (`decomp`): -/
theorem decomp_of (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (w : Finset V → ℤ) (hw : w ∈ supp Δ) :
    w - ∑ c ∈ C, capCone c (capRestr c w) ∈ supp (induced Δ Cᶜ) := by
  rw [F1.Chain.mem_supp]
  intro u hu
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [cone_restr_apply]
  by_cases hΔu : u ∈ Δ
  · have hnot : ¬ u ⊆ Cᶜ := fun hsub => hu ((F1.Sphere.mem_induced Δ Cᶜ u).2 ⟨hΔu, hsub⟩)
    obtain ⟨c0, hc0u, hc0⟩ := Finset.not_subset.1 hnot
    have hc0C : c0 ∈ C := by
      by_contra hn
      exact hc0 (Finset.mem_compl.2 hn)
    rw [Finset.sum_eq_single_of_mem c0 hc0C ?_, ite_eq_left hc0u, sub_self]
    intro b hb hb0
    rw [ite_eq_right]
    intro hbu
    exact hb0 (cap_unique Δ C hΔ hC u hΔu b c0 hb hc0C hbu hc0u)
  · have h0 : w u = 0 := F1.Chain.mem_supp.1 hw u hΔu
    rw [h0, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun c _ => by rw [ite_self]

/-- (`link_le_base`). -/
theorem link_le_base_of (Δ : Finset (Finset V)) (C : Finset V) (hΔ : IsComplex Δ)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ Δ) (c : V) (hc : c ∈ C) :
    supp (link Δ {c}) ≤ supp (induced Δ Cᶜ) := by
  intro x hx
  rw [F1.Chain.mem_supp] at hx ⊢
  intro s hs
  exact hx s fun hl => hs (link_subset_base Δ C hΔ hC c hc hl)

/-- (`base_le`). -/
theorem base_le_of (Δ : Finset (Finset V)) (C : Finset V) : supp (induced Δ Cᶜ) ≤ supp Δ := by
  intro x hx
  rw [F1.Chain.mem_supp] at hx ⊢
  intro s hs
  exact hx s fun hi => hs ((F1.Sphere.mem_induced Δ Cᶜ s).1 hi).1

/-- (`gbd_link`): `gbd` preserves the chains of `L c` (a complex, or void). -/
theorem gbd_link_of (Δ : Finset (Finset V)) (hΔ : IsComplex Δ) (c : V) (x : Finset V → ℤ)
    (hx : x ∈ supp (link Δ {c})) : gbd x ∈ supp (link Δ {c}) := by
  by_cases h : ({c} : Finset V) ∈ Δ
  · exact F1.Chain.gbd_supp _ (F1.Sphere.isComplex_link Δ {c} hΔ h) x hx
  · have hL : link Δ {c} = ∅ := link_eq_empty Δ hΔ c h
    have hx0 : x = 0 := by
      funext s
      apply F1.Chain.mem_supp.1 hx s
      rw [hL]
      exact Finset.notMem_empty s
    rw [hx0, map_zero]
    exact Submodule.zero_mem _

theorem splitFacts : SplitFacts V := by
  intro Δ C hΔ hC
  exact
    { avoid := fun c _ x hx t hct => avoid_of Δ c x hx t hct
      cone_supp := fun c _ x hx => cone_supp_of Δ c x hx
      restr_supp := fun c _ w hw => restr_supp_of Δ hΔ c w hw
      restr_cone_ne := fun c hc c' hc' hne x hx => restr_cone_ne_of Δ C hΔ hC c hc c' hc' hne x hx
      restr_base := fun c hc w hw => restr_base_of Δ C c hc w hw
      decomp := fun w hw => decomp_of Δ C hΔ hC w hw
      link_le_base := fun c hc => link_le_base_of Δ C hΔ hC c hc
      base_le := base_le_of Δ C
      gbd_link := fun c _ x hx => gbd_link_of Δ hΔ c x hx
      gbd_base := fun x hx => F1.Chain.gbd_supp _ (F1.Sphere.isComplex_induced Δ Cᶜ hΔ) x hx
      gbd_top := fun x hx => F1.Chain.gbd_supp Δ hΔ x hx }

end F5.Split
