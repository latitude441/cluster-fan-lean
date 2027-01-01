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
public import Library.Base010.PureConn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Deg0

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Halves

variable {V : Type} [LinearOrder V]

/-- Auxiliary statement. -/
theorem ontoAt_iff_zero {A K : Finset (Finset V)} (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) : OntoAt K A i ↔ inclHom A K i = 0 := by
  unfold OntoAt
  rw [← LinearMap.range_eq_top, Cite.exact_at_base A K hA hK hAK i, LinearMap.ker_eq_top]

/-- Auxiliary statement. -/
theorem injAt_iff_surj {A K : Finset (Finset V)} (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) : InjAt K A i ↔ Function.Surjective (inclHom A K i) := by
  unfold InjAt
  rw [← LinearMap.ker_eq_bot, ← Cite.exact_at_rel A K hA hK hAK i, LinearMap.range_eq_bot,
    ← LinearMap.ker_eq_top, ← Cite.exact_at_total A K hA hK hAK i, LinearMap.range_eq_top]

end Halves

/-! ## Internal: the chain level in degree `0` -/

section Chains0

variable {V : Type} [LinearOrder V]

omit [LinearOrder V] in
/-- a face with one vertex is a singleton. -/
theorem exists_eq_singleton {Δ : Finset (Finset V)} (s : faces Δ 0) : ∃ x : V, (s : Finset V) = {x} := by
  obtain ⟨-, h2⟩ := (Sphere.mem_faces Δ _ _).1 s.2
  exact Finset.card_eq_one.1 (by omega)

/-- the boundary of a `0`-chain, evaluated at the empty face, is the sum of its coefficients. -/
theorem bd0_apply (Δ : Finset (Finset V)) (c : Chains Δ 0) (t : faces Δ (0 - 1)) :
    bd Δ 0 (0 - 1) c t = ∑ s : faces Δ 0, c s := by
  have ht : (t : Finset V) = ∅ := by
    obtain ⟨-, h2⟩ := (Sphere.mem_faces Δ _ _).1 t.2
    exact Finset.card_eq_zero.1 (by omega)
  rw [F10.PureConn.bd_apply_sum']
  refine Finset.sum_congr rfl (fun s _ => ?_)
  obtain ⟨x, hx⟩ := exists_eq_singleton s
  have hm : bdMatrix Δ 0 (0 - 1) t s = 1 := by
    simp only [bdMatrix, hx, ht, sign, Finset.sum_singleton, Finset.erase_singleton, ite_true]
    rw [Finset.filter_false_of_mem (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact lt_irrefl x)]
    simp
  rw [hm, one_mul]

/-- for a face set containing `∅`, the `0`-cycles are the `0`-chains with coefficient sum `0`. -/
theorem mem_ker_bd0_iff (Δ : Finset (Finset V)) (hΔ : (∅ : Finset V) ∈ Δ) (c : Chains Δ 0) :
    c ∈ LinearMap.ker (bd Δ 0 (0 - 1)) ↔ ∑ s : faces Δ 0, c s = 0 := by
  have he : (∅ : Finset V) ∈ faces Δ (0 - 1) := by
    rw [Sphere.mem_faces]
    exact ⟨hΔ, by simp⟩
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := congrFun h ⟨∅, he⟩
    rw [bd0_apply] at h1
    exact h1
  · intro h
    funext t
    rw [bd0_apply, h]
    rfl

/-- the difference of two vertex chains is a `0`-cycle. -/
theorem pt_sub_mem_ker {Δ : Finset (Finset V)} {x y : V} (hx : {x} ∈ Δ) (hy : {y} ∈ Δ) :
    F10.PureConn.pt Δ x - F10.PureConn.pt Δ y ∈ LinearMap.ker (bd Δ 0 (0 - 1)) := by
  rw [LinearMap.mem_ker, map_sub]
  funext t
  rw [Pi.sub_apply, F10.PureConn.bd_pt hx, F10.PureConn.bd_pt hy]
  rfl

/-- extension by zero sends the vertex chain of `x` in `A` to the vertex chain of `x` in `K`. -/
theorem extZero_pt {A K : Finset (Finset V)} {x : V} (hx : {x} ∈ A) :
    extZero A K 0 (F10.PureConn.pt A x) = F10.PureConn.pt K x := by
  funext t
  simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases htA : (t : Finset V) ∈ faces A 0
  · rw [dite_eq_left htA]
    rfl
  · rw [dite_eq_right htA]
    have hne : (t : Finset V) ≠ {x} := fun h => htA (by rw [h]; exact F10.PureConn.singleton_mem_faces hx)
    simp only [F10.PureConn.pt, ite_eq_right hne]

/-- a coefficient of a chain extended by zero from `A` that is not `0` sits on a vertex of `A`. -/
theorem extZero_ne_zero {A K : Finset (Finset V)} (y : Chains A 0) (s : faces K 0)
    (hs : extZero A K 0 y s ≠ 0) : ∃ x : V, (s : Finset V) = {x} ∧ ({x} : Finset V) ∈ A := by
  by_cases h : (s : Finset V) ∈ faces A 0
  · obtain ⟨x, hx⟩ := exists_eq_singleton s
    refine ⟨x, hx, ?_⟩
    have h1 := ((Sphere.mem_faces A _ _).1 h).1
    rwa [hx] at h1
  · exfalso
    apply hs
    simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h]

/-- the elementary `1`-chain of a face `e` (coefficient `1` on `e`, `0` elsewhere). -/
def edgeChain (Δ : Finset (Finset V)) (e : Finset V) : Chains Δ (0 + 1) :=
  fun s => if (s : Finset V) = e then 1 else 0

/-- the boundary of the edge `{a, b}`, `a < b`, is `[b] - [a]`. -/
theorem bd_edgeChain {Δ : Finset (Finset V)} {a b : V} (hab : a < b) (he : ({a, b} : Finset V) ∈ Δ) :
    bd Δ (0 + 1) 0 (edgeChain Δ {a, b}) = F10.PureConn.pt Δ b - F10.PureConn.pt Δ a := by
  have he1 : ({a, b} : Finset V) ∈ faces Δ (0 + 1) := by
    rw [Sphere.mem_faces, Finset.card_pair hab.ne]
    exact ⟨he, by norm_num⟩
  have h1 : ({a, b} : Finset V).erase a = {b} :=
    Finset.erase_insert (by rw [Finset.mem_singleton]; exact hab.ne)
  have h2 : ({a, b} : Finset V).erase b = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by rw [Finset.mem_singleton]; exact hab.ne')
  have s1 : sign ({a, b} : Finset V) a = 1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, not_lt_of_gt hab]
  have s2 : sign ({a, b} : Finset V) b = -1 := by
    simp [sign, Finset.filter_insert, Finset.filter_singleton, hab]
  funext t
  rw [F10.PureConn.bd_apply_sum', Finset.sum_eq_single ⟨{a, b}, he1⟩]
  · simp only [edgeChain, ite_true, mul_one, bdMatrix]
    rw [Finset.sum_pair hab.ne, h1, h2, s1, s2]
    simp only [F10.PureConn.pt, Pi.sub_apply]
    by_cases hta : (t : Finset V) = {a}
    · have htb : (t : Finset V) ≠ {b} := by
        rw [hta, Ne, Finset.singleton_inj]
        exact hab.ne
      rw [ite_eq_right (Ne.symm htb), ite_eq_left hta.symm, ite_eq_right htb, ite_eq_left hta]
      ring
    · by_cases htb : (t : Finset V) = {b}
      · rw [ite_eq_left htb.symm, ite_eq_right (Ne.symm hta), ite_eq_left htb, ite_eq_right hta]
        ring
      · rw [ite_eq_right (Ne.symm htb), ite_eq_right (Ne.symm hta), ite_eq_right htb, ite_eq_right hta]
        ring
  · intro s _ hs
    have hne : (s : Finset V) ≠ {a, b} := fun h => hs (Subtype.ext h)
    simp only [edgeChain, ite_eq_right hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- the two ends of an edge differ by a boundary. -/
theorem pt_sub_mem_range_of_edge (Δ : Finset (Finset V)) {a b : V} (he : ({a, b} : Finset V) ∈ Δ) :
    F10.PureConn.pt Δ a - F10.PureConn.pt Δ b ∈ LinearMap.range (bd Δ (0 + 1) 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · refine ⟨-(edgeChain Δ {a, b}), ?_⟩
    rw [map_neg, bd_edgeChain h he, neg_sub]
  · rw [sub_self]
    exact Submodule.zero_mem _
  · have he' : ({b, a} : Finset V) ∈ Δ := by
      rw [Finset.pair_comm]
      exact he
    exact ⟨edgeChain Δ {b, a}, bd_edgeChain h he'⟩

/-- (B): the two ends of an edge path differ by a boundary (telescoping). -/
theorem pt_sub_mem_range_of_path (Δ : Finset (Finset V)) {u v : V}
    (h : Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ Δ) u v) :
    F10.PureConn.pt Δ u - F10.PureConn.pt Δ v ∈ LinearMap.range (bd Δ (0 + 1) 0) := by
  induction h with
  | refl =>
    rw [sub_self]
    exact Submodule.zero_mem _
  | tail _ hbc ih =>
    have h2 := Submodule.add_mem _ ih (pt_sub_mem_range_of_edge Δ hbc)
    rwa [sub_add_sub_cancel] at h2

/-- a `0`-chain with coefficient sum `0` lies in a submodule `M` as soon as `[s] - Q ∈ M` for every
face `s` of its support (`[s]` the elementary chain of `s`). -/
theorem mem_of_sum_eq_zero {Δ : Finset (Finset V)} (M : Submodule ℤ (Chains Δ 0)) (Q w : Chains Δ 0)
    (hw : ∑ s : faces Δ 0, w s = 0)
    (h : ∀ s : faces Δ 0, w s ≠ 0 → (fun j => if s = j then (1 : ℤ) else 0) - Q ∈ M) : w ∈ M := by
  have hdec : w = ∑ s : faces Δ 0, w s • ((fun j => if s = j then (1 : ℤ) else 0) - Q) := by
    rw [Finset.sum_congr rfl (fun s _ => smul_sub (w s) _ Q), Finset.sum_sub_distrib, ← Finset.sum_smul,
      hw, zero_smul, sub_zero]
    exact pi_eq_sum_univ w
  rw [hdec]
  refine Submodule.sum_mem _ (fun s _ => ?_)
  by_cases hs : w s = 0
  · rw [hs, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (h s hs)

/-- the elementary chain of the face `{x}` is the vertex chain of `x`. -/
theorem single_eq_pt {Δ : Finset (Finset V)} (s : faces Δ 0) {x : V} (hx : (s : Finset V) = {x}) :
    (fun j : faces Δ 0 => if s = j then (1 : ℤ) else 0) = F10.PureConn.pt Δ x := by
  funext j
  simp only [F10.PureConn.pt]
  by_cases hj : (j : Finset V) = {x}
  · rw [ite_eq_left hj, ite_eq_left (Subtype.ext (hx.trans hj.symm))]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj (by rw [← h]; exact hx))]

/-- (E): the component functional `ε_R` vanishes on chains extended by zero from `A` when no
vertex of `A` lies in `R`. -/
theorem epsR_extZero {A K : Finset (Finset V)} (R : Finset V) (hR : ∀ a : V, {a} ∈ A → a ∉ R)
    (y : Chains A 0) : F10.PureConn.epsR K R (extZero A K 0 y) = 0 := by
  unfold F10.PureConn.epsR
  refine Finset.sum_eq_zero (fun s _ => ?_)
  by_cases hs : extZero A K 0 y s = 0
  · rw [hs, mul_zero]
  · obtain ⟨x, hx, hxA⟩ := extZero_ne_zero y s hs
    have hn : ¬ (s : Finset V) ⊆ R := by
      rw [hx, Finset.singleton_subset_iff]
      exact hR x hxA
    rw [ite_eq_right hn, zero_mul]

/-- an extension by zero of a `0`-cycle of a complex `A ⊆ K` is a `0`-cycle of `K`. -/
theorem extZero_mem_ker {A K : Finset (Finset V)} (hA : IsComplex A) (hAK : A ⊆ K)
    (y : Chains A 0) (hy : y ∈ LinearMap.ker (bd A 0 (0 - 1))) :
    extZero A K 0 y ∈ LinearMap.ker (bd K 0 (0 - 1)) := by
  rw [LinearMap.mem_ker, bd_extZero hA.2 hAK, LinearMap.mem_ker.1 hy, map_zero]

end Chains0

section Deg0Extra

variable {V : Type} [LinearOrder V]

/-- the source `H_i(K, A)` has no
chains (the only face with at most `0` vertices is `∅`, which lies in `A`); any `K`. -/
theorem injAt_of_le_neg_one (K A : Finset (Finset V)) (hA : IsComplex A) (i : ℤ) (hi : i ≤ -1) :
    InjAt K A i := by
  have hE : ∀ s ∈ K \ A, (s.card : ℤ) ≠ i + 1 := by
    intro s hs hc
    have h0 : s.card = 0 := by omega
    rw [Finset.card_eq_zero] at h0
    rw [Finset.mem_sdiff, h0] at hs
    exact hs.2 hA.1
  have hS : Subsingleton (relHomology K A i) := Cite.homology_subsingleton_of_isEmpty (K \ A) i hE
  intro a b _
  exact Subsingleton.elim a b

end Deg0Extra

section DEG0

variable {V : Type} [LinearOrder V]

/-- `b_0 = 0` iff any two vertices of `A` are joined by a path of edges of `K`. -/
theorem deg0_inclHom_eq_zero_iff [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) :
    inclHom A K 0 = 0 ↔
      ∀ u v : V, {u} ∈ A → {v} ∈ A → Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K) u v := by
  constructor
  · intro h0 u v hu hv
    by_contra hnot
    have huK : ({u} : Finset V) ∈ K := hAK hu
    have hvK : ({v} : Finset V) ∈ K := hAK hv
    have hR : ∀ ρ ∈ K, ∀ w ∈ ρ, w ∈ F10.compVerts K u → ρ ⊆ F10.compVerts K u :=
      fun ρ hρ w hw hwR => F10.PureConn.subset_compVerts hK hρ hw hwR
    have hvR : v ∉ F10.compVerts K u := fun h => hnot (F10.PureConn.mem_compVerts'.1 h).2
    have huR : u ∈ F10.compVerts K u := F10.PureConn.self_mem_compVerts huK
    have hz := pt_sub_mem_ker hu hv
    have hzK := extZero_mem_ker hA hAK _ hz
    have h1 := Cite.inclHom_mk A K hA hAK 0 ⟨_, hz⟩ hzK
    rw [h0, LinearMap.zero_apply] at h1
    have h2 : extZero A K 0 (F10.PureConn.pt A u - F10.PureConn.pt A v) ∈
        LinearMap.range (bd K (0 + 1) 0) := (Cite.mk_eq_zero_iff K 0 _).1 h1.symm
    rw [map_sub, extZero_pt hu, extZero_pt hv] at h2
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 h2
    have h3 := F10.PureConn.epsR_bd hK (F10.compVerts K u) hR (0 + 1) (by norm_num) y
    rw [hy, F10.PureConn.epsR_sub, F10.PureConn.epsR_pt _ huK, F10.PureConn.epsR_pt _ hvK, ite_eq_left huR,
      ite_eq_right hvR] at h3
    norm_num at h3
  · intro hpath
    apply LinearMap.ext
    intro c
    induction c using Submodule.Quotient.induction_on with
    | H z =>
      have hz' := extZero_mem_ker hA hAK _ z.2
      rw [Cite.inclHom_mk A K hA hAK 0 z hz', LinearMap.zero_apply, Cite.mk_eq_zero_iff]
      change extZero A K 0 (z : Chains A 0) ∈ LinearMap.range (bd K (0 + 1) 0)
      have hsum := (mem_ker_bd0_iff K hK.1 _).1 hz'
      by_cases hA0 : ∃ u0 : V, ({u0} : Finset V) ∈ A
      · obtain ⟨u0, hu0⟩ := hA0
        refine mem_of_sum_eq_zero _ (F10.PureConn.pt K u0) _ hsum (fun s hs => ?_)
        obtain ⟨x, hx, hxA⟩ := extZero_ne_zero _ s hs
        rw [single_eq_pt s hx]
        exact pt_sub_mem_range_of_path K (hpath x u0 hxA hu0)
      · refine mem_of_sum_eq_zero _ 0 _ hsum (fun s hs => ?_)
        obtain ⟨x, -, hxA⟩ := extZero_ne_zero _ s hs
        exact absurd ⟨x, hxA⟩ hA0

/-- `H~_0(K; -/
theorem deg0_homology_subsingleton_iff [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) :
    Subsingleton (homology K 0) ↔ SkeletonConnected K := by
  constructor
  · exact Cite.skeletonConnected_of_homology_zero K hK
  · intro hc
    have h0 : inclHom K K 0 = 0 := (deg0_inclHom_eq_zero_iff K K hK hK (subset_refl K)).2 hc
    rw [Cite.inclHom_self K hK 0] at h0
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by simpa using LinearMap.congr_fun h0 x
    have hy : y = 0 := by simpa using LinearMap.congr_fun h0 y
    rw [hx, hy]

theorem deg0_injAt_iff [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (hv : ∃ u : V, {u} ∈ A) :
    InjAt K A 0 ↔
      ∀ v : V, {v} ∈ K →
        ∃ u : V, {u} ∈ A ∧ Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K) v u := by
  obtain ⟨u0, hu0⟩ := hv
  have hu0K : ({u0} : Finset V) ∈ K := hAK hu0
  rw [injAt_iff_surj hA hK hAK 0]
  constructor
  · intro hs v hvK
    by_contra hnot
    have hAR : ∀ a : V, {a} ∈ A → a ∉ F10.compVerts K v :=
      fun a ha h => hnot ⟨a, ha, (F10.PureConn.mem_compVerts'.1 h).2⟩
    have hR : ∀ ρ ∈ K, ∀ w ∈ ρ, w ∈ F10.compVerts K v → ρ ⊆ F10.compVerts K v :=
      fun ρ hρ w hw hwR => F10.PureConn.subset_compVerts hK hρ hw hwR
    have hzK := pt_sub_mem_ker hvK hu0K
    obtain ⟨c, hc⟩ := hs (Submodule.Quotient.mk ⟨_, hzK⟩)
    induction c using Submodule.Quotient.induction_on with
    | H y =>
      have hy' := extZero_mem_ker hA hAK _ y.2
      rw [Cite.inclHom_mk A K hA hAK 0 y hy', Cite.mk_eq_mk_iff] at hc
      change extZero A K 0 (y : Chains A 0) - (F10.PureConn.pt K v - F10.PureConn.pt K u0) ∈
        LinearMap.range (bd K (0 + 1) 0) at hc
      obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hc
      have h3 := F10.PureConn.epsR_bd hK (F10.compVerts K v) hR (0 + 1) (by norm_num) w
      rw [hw, F10.PureConn.epsR_sub, F10.PureConn.epsR_sub, epsR_extZero _ hAR,
        F10.PureConn.epsR_pt _ hvK, F10.PureConn.epsR_pt _ hu0K,
        ite_eq_left (F10.PureConn.self_mem_compVerts hvK), ite_eq_right (hAR u0 hu0)] at h3
      norm_num at h3
  · intro hreach c
    induction c using Submodule.Quotient.induction_on with
    | H z =>
      have hsum := (mem_ker_bd0_iff K hK.1 _).1 z.2
      have hzM : (z : Chains K 0) ∈ LinearMap.range (bd K (0 + 1) 0) ⊔
          (LinearMap.ker (bd A 0 (0 - 1))).map (extZero A K 0) := by
        refine mem_of_sum_eq_zero _ (F10.PureConn.pt K u0) _ hsum (fun s _ => ?_)
        obtain ⟨x, hx⟩ := exists_eq_singleton s
        have hxK : ({x} : Finset V) ∈ K := by
          have h1 := ((Sphere.mem_faces K _ _).1 s.2).1
          rwa [hx] at h1
        obtain ⟨u, huA, hxu⟩ := hreach x hxK
        rw [single_eq_pt s hx]
        have e1 : F10.PureConn.pt K x - F10.PureConn.pt K u0 =
            (F10.PureConn.pt K x - F10.PureConn.pt K u) +
              extZero A K 0 (F10.PureConn.pt A u - F10.PureConn.pt A u0) := by
          rw [map_sub, extZero_pt huA, extZero_pt hu0, sub_add_sub_cancel]
        rw [e1]
        exact Submodule.add_mem_sup (pt_sub_mem_range_of_path K hxu)
          (Submodule.mem_map.2 ⟨_, pt_sub_mem_ker huA hu0, rfl⟩)
      obtain ⟨b, hb, e, he, hbe⟩ := Submodule.mem_sup.1 hzM
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 he
      have hy' := extZero_mem_ker hA hAK _ hy
      refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
      rw [Cite.inclHom_mk A K hA hAK 0 ⟨y, hy⟩ hy', Cite.mk_eq_mk_iff]
      change extZero A K 0 y - (z : Chains K 0) ∈ LinearMap.range (bd K (0 + 1) 0)
      rw [← hbe]
      have e2 : extZero A K 0 y - (b + extZero A K 0 y) = -b := by abel
      rw [e2]
      exact Submodule.neg_mem _ hb

/-- `A = {∅}`, `δ_0` the augmentation.** For complexes
`A ⊆ K` such that `A` has no vertex: -/
theorem deg0_injAt_iff_of_noVertex [Fintype V] (A K : Finset (Finset V)) (hA : IsComplex A)
    (hK : IsComplex K) (hAK : A ⊆ K) (hv : ∀ u : V, {u} ∉ A) :
    InjAt K A 0 ↔ SkeletonConnected K := by
  have hA0 : Subsingleton (homology A 0) := by
    refine Cite.homology_subsingleton_of_isEmpty A 0 (fun s hs hc => ?_)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
    exact hv x hs
  rw [injAt_iff_surj hA hK hAK 0, ← deg0_homology_subsingleton_iff K hK]
  constructor
  · intro hs
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [Subsingleton.elim a b]
  · intro _ y
    exact ⟨0, Subsingleton.elim _ _⟩

/-- the source `H_{-1}(K, A)` of `δ_{-1}` is `0`).** For complexes `A ⊆ K`: -/
theorem deg0_injAt_neg_one (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) : InjAt K A (-1) := by
  exact injAt_of_le_neg_one K A hA (-1) le_rfl

theorem deg0_ontoAt_neg_one (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K)
    (hAK : A ⊆ K) (hv : ∃ v : V, {v} ∈ K) : OntoAt K A (-1) := by
  have hS : Subsingleton (homology K (-1)) := Cite.homology_neg_one_subsingleton K hK hv
  rw [ontoAt_iff_zero hA hK hAK]
  exact LinearMap.ext (fun _ => Subsingleton.elim _ _)

end DEG0

end F15.Deg0
