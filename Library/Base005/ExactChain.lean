/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base005.Defs
public import Library.Base001.Main
public import Mathlib.Tactic.Abel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F5.ExactChain

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
/-- (suggested): `gradeC V (n - 1 + 1) = gradeC V n` (the index trick, as an equality of submodules). -/
theorem gradeC_sub_add (n : ℤ) : gradeC V (n - 1 + 1) = gradeC V n := by
  rw [sub_add_cancel]

/-! ## Membership in `cyc` and `bdy` -/

/-- membership in the global cycles, unfolded. -/
theorem mem_cyc_iff {K : Finset (Finset V)} {n : ℤ} {x : Finset V → ℤ} :
    x ∈ cyc K n ↔ x ∈ supp K ∧ x ∈ gradeC V n ∧ gbd x = 0 := by
  simp only [cyc, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- a boundary of an `(n + 1)`-chain of `K` is in `bdy K n`. -/
theorem mem_bdy_of {K : Finset (Finset V)} {n : ℤ} {x u : Finset V → ℤ} (hu : u ∈ supp K)
    (hug : u ∈ gradeC V (n + 1)) (h : gbd u = x) : x ∈ bdy K n :=
  Submodule.mem_map.mpr ⟨u, Submodule.mem_inf.mpr ⟨hu, hug⟩, h⟩

/-- an element of `bdy K n` is the boundary of an `(n + 1)`-chain of `K`. -/
theorem exists_of_mem_bdy {K : Finset (Finset V)} {n : ℤ} {x : Finset V → ℤ} (h : x ∈ bdy K n) :
    ∃ u, u ∈ supp K ∧ u ∈ gradeC V (n + 1) ∧ gbd u = x := by
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp h
  exact ⟨u, (Submodule.mem_inf.mp hu).1, (Submodule.mem_inf.mp hu).2, rfl⟩

/-! ## Cone and cap-coordinate identities used below -/

/-- the cap coordinate of a cycle is a cycle (`restr_gbd`). -/
theorem gbd_restr_eq_zero (hC : ConeFacts V) (c : V) {z : Finset V → ℤ} (hz : gbd z = 0) :
    gbd (capRestr c z) = 0 := by
  have h := hC.restr_gbd c z
  rw [hz, map_zero] at h
  exact neg_eq_zero.mp h.symm

section Fixed

variable {Δ : Finset (Finset V)} {C : Finset V}

/-- the boundary of a cone over a chain of the cap link (`cone_bd`, `avoid`). -/
theorem gbd_cone_eq (hC : ConeFacts V) (S : SplitAt Δ C) {c : V} (hc : c ∈ C) {y : Finset V → ℤ}
    (hy : y ∈ supp (link Δ {c})) : gbd (capCone c y) = y - capCone c (gbd y) :=
  hC.cone_bd c y (S.avoid c hc y hy)

/-- the boundary of a cone over a cycle of the cap link is the cycle. -/
theorem gbd_cone_of_cyc (hC : ConeFacts V) (S : SplitAt Δ C) {c : V} (hc : c ∈ C) {y : Finset V → ℤ}
    (hy : y ∈ supp (link Δ {c})) (hgy : gbd y = 0) : gbd (capCone c y) = y := by
  rw [gbd_cone_eq hC S hc hy, hgy, map_zero, sub_zero]

/-- (→) of `ExactBaseChain` at a fixed `(Δ, C, n)`. -/
theorem base_fwd (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) {x : Finset V → ℤ}
    (hx : x ∈ cyc (induced Δ Cᶜ) n) (hxb : x ∈ bdy Δ n) :
    ∃ y : C → (Finset V → ℤ), (∀ c : C, y c ∈ cyc (link Δ {(c : V)}) n) ∧
      x - ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) n := by
  obtain ⟨hxK, -, -⟩ := mem_cyc_iff.mp hx
  obtain ⟨w, hwΔ, hwg, rfl⟩ := exists_of_mem_bdy hxb
  -- the cap coordinates of `w` are cycles of the cap links
  have hy0 : ∀ c ∈ C, gbd (capRestr c w) = 0 := by
    intro c hc
    have h := hC.restr_gbd c w
    rw [S.restr_base c hc _ hxK] at h
    exact neg_eq_zero.mp h.symm
  refine ⟨fun c => capRestr (c : V) w, fun c => ?_, ?_⟩
  · exact mem_cyc_iff.mpr ⟨S.restr_supp c c.2 w hwΔ, hC.restr_grade c n w hwg, hy0 c c.2⟩
  · have hw'K : w - ∑ c ∈ C, capCone c (capRestr c w) ∈ supp (induced Δ Cᶜ) := S.decomp w hwΔ
    have hw'g : w - ∑ c ∈ C, capCone c (capRestr c w) ∈ gradeC V (n + 1) :=
      sub_mem hwg (Submodule.sum_mem _ fun c _ => hC.cone_grade c n _ (hC.restr_grade c n w hwg))
    have hsum : ∑ c ∈ C, gbd (capCone c (capRestr c w)) = ∑ c ∈ C, capRestr c w :=
      Finset.sum_congr rfl fun c hc => gbd_cone_of_cyc hC S hc (S.restr_supp c hc w hwΔ) (hy0 c hc)
    have hcs : ∑ c : C, capRestr (c : V) w = ∑ c ∈ C, capRestr c w :=
      Finset.sum_coe_sort C (fun c => capRestr c w)
    refine mem_bdy_of hw'K hw'g ?_
    show gbd (w - ∑ c ∈ C, capCone c (capRestr c w)) = gbd w - ∑ c : C, capRestr (c : V) w
    rw [map_sub, map_sum, hsum, hcs]

/-- (←) of `ExactBaseChain` at a fixed `(Δ, C, n)`. -/
theorem base_bwd (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) {x : Finset V → ℤ}
    (y : C → (Finset V → ℤ)) (hy : ∀ c : C, y c ∈ cyc (link Δ {(c : V)}) n)
    (hxy : x - ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) n) : x ∈ bdy Δ n := by
  obtain ⟨u, huK, hug, hu⟩ := exists_of_mem_bdy hxy
  have hyL : ∀ c : C, y c ∈ supp (link Δ {(c : V)}) := fun c => (mem_cyc_iff.mp (hy c)).1
  have hyg : ∀ c : C, y c ∈ gradeC V n := fun c => (mem_cyc_iff.mp (hy c)).2.1
  have hy0 : ∀ c : C, gbd (y c) = 0 := fun c => (mem_cyc_iff.mp (hy c)).2.2
  have hTΔ : ∑ c : C, capCone (c : V) (y c) ∈ supp Δ :=
    Submodule.sum_mem _ fun c _ => S.cone_supp c c.2 _ (hyL c)
  have hTg : ∑ c : C, capCone (c : V) (y c) ∈ gradeC V (n + 1) :=
    Submodule.sum_mem _ fun c _ => hC.cone_grade c n _ (hyg c)
  have hgT : gbd (∑ c : C, capCone (c : V) (y c)) = ∑ c : C, y c := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => gbd_cone_of_cyc hC S c.2 (hyL c) (hy0 c)
  refine mem_bdy_of (add_mem (S.base_le huK) hTΔ) (add_mem hug hTg) ?_
  rw [map_add, hu, hgT, sub_add_cancel]

/-- `ExactBaseChain` at a fixed `(Δ, C, n)`. -/
theorem base_iff (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) {x : Finset V → ℤ}
    (hx : x ∈ cyc (induced Δ Cᶜ) n) :
    x ∈ bdy Δ n ↔ ∃ y : C → (Finset V → ℤ), (∀ c : C, y c ∈ cyc (link Δ {(c : V)}) n) ∧
      x - ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) n :=
  ⟨base_fwd hC S n hx, fun ⟨y, hy, hxy⟩ => base_bwd hC S n y hy hxy⟩

/-! ## The connecting map (chain level): the six fields of `ConnAt` -/

/-- `ConnAt.restr_base_cyc`. -/
theorem conn_restr_base_cyc (S : SplitAt Δ C) (n : ℤ) :
    ∀ x ∈ cyc (induced Δ Cᶜ) n, ∀ c : C, capRestr (c : V) x = 0 :=
  fun x hx c => S.restr_base c c.2 x (mem_cyc_iff.mp hx).1

/-- `ConnAt.restr_cyc`. -/
theorem conn_restr_cyc (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) :
    ∀ z ∈ cyc Δ n, ∀ c : C, capRestr (c : V) z ∈ cyc (link Δ {(c : V)}) (n - 1) := by
  intro z hz c
  obtain ⟨hzΔ, hzg, hz0⟩ := mem_cyc_iff.mp hz
  have hzg' : z ∈ gradeC V (n - 1 + 1) := by rw [gradeC_sub_add]; exact hzg
  exact mem_cyc_iff.mpr ⟨S.restr_supp c c.2 z hzΔ, hC.restr_grade c (n - 1) z hzg',
    gbd_restr_eq_zero hC c hz0⟩

/-- `ConnAt.restr_bdy`. -/
theorem conn_restr_bdy (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) :
    ∀ z ∈ cyc Δ n, z ∈ bdy Δ n → ∀ c : C, capRestr (c : V) z ∈ bdy (link Δ {(c : V)}) (n - 1) := by
  intro z _ hzb c
  obtain ⟨w, hwΔ, hwg, rfl⟩ := exists_of_mem_bdy hzb
  have hg : -capRestr (c : V) w ∈ gradeC V (n - 1 + 1) := by
    rw [gradeC_sub_add]; exact neg_mem (hC.restr_grade c n w hwg)
  refine mem_bdy_of (neg_mem (S.restr_supp c c.2 w hwΔ)) hg ?_
  rw [map_neg, hC.restr_gbd]

/-- `ConnAt.ker_sub`. -/
theorem conn_ker_sub (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) :
    ∀ z ∈ cyc Δ n, (∀ c : C, capRestr (c : V) z ∈ bdy (link Δ {(c : V)}) (n - 1)) →
      ∃ x ∈ cyc (induced Δ Cᶜ) n, z - x ∈ bdy Δ n := by
  intro z hz ht
  obtain ⟨hzΔ, hzg, hz0⟩ := mem_cyc_iff.mp hz
  choose t htL htg htb using fun c : C => exists_of_mem_bdy (ht c)
  have htg' : ∀ c : C, t c ∈ gradeC V n := fun c => by rw [← gradeC_sub_add]; exact htg c
  have hTΔ : ∑ c : C, capCone (c : V) (t c) ∈ supp Δ :=
    Submodule.sum_mem _ fun c _ => S.cone_supp c c.2 _ (htL c)
  have hTg : ∑ c : C, capCone (c : V) (t c) ∈ gradeC V (n + 1) :=
    Submodule.sum_mem _ fun c _ => hC.cone_grade c n _ (htg' c)
  have hcone : ∀ c : C, gbd (capCone (c : V) (t c)) = t c - capCone (c : V) (capRestr (c : V) z) :=
    fun c => by rw [gbd_cone_eq hC S c.2 (htL c), htb c]
  have hgT : gbd (∑ c : C, capCone (c : V) (t c)) =
      ∑ c : C, t c - ∑ c : C, capCone (c : V) (capRestr (c : V) z) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => hcone c
  have hcs : ∑ c : C, capCone (c : V) (capRestr (c : V) z) = ∑ c ∈ C, capCone c (capRestr c z) :=
    Finset.sum_coe_sort C (fun c => capCone c (capRestr c z))
  have e : z + gbd (∑ c : C, capCone (c : V) (t c)) =
      (z - ∑ c ∈ C, capCone c (capRestr c z)) + ∑ c : C, t c := by
    rw [hgT, hcs]; abel
  refine ⟨z + gbd (∑ c : C, capCone (c : V) (t c)), mem_cyc_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [e]
    exact add_mem (S.decomp z hzΔ) (Submodule.sum_mem _ fun c _ => S.link_le_base c c.2 (htL c))
  · exact add_mem hzg (Chain.gbd_grade n _ hTg)
  · rw [map_add, hz0, Chain.gbd_gbd, add_zero]
  · refine mem_bdy_of (neg_mem hTΔ) (neg_mem hTg) ?_
    rw [map_neg]; abel

/-- `ConnAt.sum_restr`. -/
theorem conn_sum_restr (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) :
    ∀ z ∈ cyc Δ n, ∑ c : C, capRestr (c : V) z ∈ bdy (induced Δ Cᶜ) (n - 1) := by
  intro z hz
  obtain ⟨hzΔ, hzg, hz0⟩ := mem_cyc_iff.mp hz
  have hzg' : z ∈ gradeC V (n - 1 + 1) := by rw [gradeC_sub_add]; exact hzg
  have hDK : z - ∑ c ∈ C, capCone c (capRestr c z) ∈ supp (induced Δ Cᶜ) := S.decomp z hzΔ
  have hDg : z - ∑ c ∈ C, capCone c (capRestr c z) ∈ gradeC V n := by
    refine sub_mem hzg (Submodule.sum_mem _ fun c _ => ?_)
    rw [← gradeC_sub_add]
    exact hC.cone_grade c (n - 1) _ (hC.restr_grade c (n - 1) z hzg')
  have hgD : gbd (z - ∑ c ∈ C, capCone c (capRestr c z)) = -∑ c ∈ C, capRestr c z := by
    rw [map_sub, hz0, map_sum, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun c hc =>
      gbd_cone_of_cyc hC S hc (S.restr_supp c hc z hzΔ) (gbd_restr_eq_zero hC c hz0)
  have hDg' : -(z - ∑ c ∈ C, capCone c (capRestr c z)) ∈ gradeC V (n - 1 + 1) := by
    rw [gradeC_sub_add]; exact neg_mem hDg
  refine mem_bdy_of (neg_mem hDK) hDg' ?_
  rw [map_neg, hgD, neg_neg]
  exact (Finset.sum_coe_sort C (fun c => capRestr c z)).symm

/-- `ConnAt.lift`. -/
theorem conn_lift (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) :
    ∀ y : C → (Finset V → ℤ), (∀ c : C, y c ∈ cyc (link Δ {(c : V)}) (n - 1)) →
      ∑ c : C, y c ∈ bdy (induced Δ Cᶜ) (n - 1) →
      ∃ z ∈ cyc Δ n, ∀ c : C, capRestr (c : V) z - y c ∈ bdy (link Δ {(c : V)}) (n - 1) := by
  intro y hy hsum
  obtain ⟨u, huK, hug, hu⟩ := exists_of_mem_bdy hsum
  have hyL : ∀ c : C, y c ∈ supp (link Δ {(c : V)}) := fun c => (mem_cyc_iff.mp (hy c)).1
  have hyg : ∀ c : C, y c ∈ gradeC V (n - 1) := fun c => (mem_cyc_iff.mp (hy c)).2.1
  have hy0 : ∀ c : C, gbd (y c) = 0 := fun c => (mem_cyc_iff.mp (hy c)).2.2
  have hTΔ : ∑ c : C, capCone (c : V) (y c) ∈ supp Δ :=
    Submodule.sum_mem _ fun c _ => S.cone_supp c c.2 _ (hyL c)
  have hTg : ∑ c : C, capCone (c : V) (y c) ∈ gradeC V (n - 1 + 1) :=
    Submodule.sum_mem _ fun c _ => hC.cone_grade c (n - 1) _ (hyg c)
  have hgT : gbd (∑ c : C, capCone (c : V) (y c)) = ∑ c : C, y c := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => gbd_cone_of_cyc hC S c.2 (hyL c) (hy0 c)
  have hzg : ∑ c : C, capCone (c : V) (y c) - u ∈ gradeC V n := by
    rw [← gradeC_sub_add]; exact sub_mem hTg hug
  refine ⟨∑ c : C, capCone (c : V) (y c) - u,
    mem_cyc_iff.mpr ⟨sub_mem hTΔ (S.base_le huK), hzg, ?_⟩, fun c => ?_⟩
  · rw [map_sub, hgT, hu, sub_self]
  · have hr : capRestr (c : V) (∑ c' : C, capCone (c' : V) (y c') - u) = y c := by
      rw [map_sub, map_sum, S.restr_base c c.2 u huK, sub_zero, Finset.sum_eq_single c]
      · exact hC.restr_cone c (y c) (S.avoid c c.2 _ (hyL c))
      · intro c' _ hne
        exact S.restr_cone_ne c c.2 c' c'.2 (fun h => hne (Subtype.ext h.symm)) _ (hyL c')
      · intro h
        exact absurd (Finset.mem_univ c) h
    rw [hr, sub_self]
    exact Submodule.zero_mem _

/-- `ConnAt Δ C n` from the cone facts and the split facts of `(Δ, C)`. -/
theorem connAt_of (hC : ConeFacts V) (S : SplitAt Δ C) (n : ℤ) : ConnAt Δ C n where
  restr_base_cyc := conn_restr_base_cyc S n
  restr_cyc := conn_restr_cyc hC S n
  restr_bdy := conn_restr_bdy hC S n
  ker_sub := conn_ker_sub hC S n
  sum_restr := conn_sum_restr hC S n
  lift := conn_lift hC S n

end Fixed

theorem exactBaseChain_of (hC : ConeFacts V) (hS : SplitFacts V) : ExactBaseChain V := by
  intro Δ C hΔ hC0 n x hx
  exact base_iff hC (hS Δ C hΔ hC0) n hx

/-- the connecting map `z ↦ (capRestr c z)_c` at the chain level. -/
theorem connChain_of (hC : ConeFacts V) (hS : SplitFacts V) : ConnChain V := by
  intro Δ C hΔ hC0 n
  exact connAt_of hC (hS Δ C hΔ hC0) n

end F5.ExactChain
