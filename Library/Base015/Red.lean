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
public import Library.Base001.Sphere

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F15.Red

open F1 F15

attribute [local instance high] Finset.decidableDforallFinset

section Aux

variable {V : Type} [LinearOrder V]

/-- The onto half on a pair of complexes `A ⊆ K`, from `Cite.exact_at_base` (`im δ_{i+1} = ker b_i`): (Internal). -/
theorem ontoAt_iff_zero (A K : Finset (Finset V)) (hA : IsComplex A) (hK : IsComplex K) (hAK : A ⊆ K)
    (i : ℤ) : OntoAt K A i ↔ inclHom A K i = 0 := by
  unfold OntoAt
  rw [← LinearMap.range_eq_top, Cite.exact_at_base A K hA hK hAK i, LinearMap.ker_eq_top]

/-- the only face of `K \ A` with at most `0` vertices
would be `∅ ∈ A`, so the source `H_i(K, A)` is zero. (Internal.) -/
theorem injAt_of_le_neg_one' (K A : Finset (Finset V)) (hA : IsComplex A) (i : ℤ) (hi : i ≤ -1) :
    InjAt K A i := by
  have hrel : Subsingleton (relHomology K A i) := by
    refine Cite.homology_subsingleton_of_isEmpty (K \ A) i fun s hs hcard => ?_
    rw [Finset.mem_sdiff] at hs
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    exact hs.2 (by rw [hs0]; exact hA.1)
  exact fun a b _ => Subsingleton.elim a b

/-- The full subcomplex `X[W]` of a complex is a complex contained in `X`. -/
theorem base_facts (X : Finset (Finset V)) (hX : IsComplex X) (W : Finset V) :
    IsComplex (induced X W) ∧ induced X W ⊆ X :=
  ⟨Sphere.isComplex_induced X W hX, fun s hs => ((Sphere.mem_induced X W s).1 hs).1⟩

/-- A property of vertices kept along the edges of `K` is kept along every edge path. -/
theorem rtg_closed {K : Finset (Finset V)} (P : V → Prop)
    (hP : ∀ a b : V, P a → ({a, b} : Finset V) ∈ K → P b) {a b : V} (ha : P a)
    (h : Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ K) a b) : P b := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hP _ _ ih hbc

/-- Only `c` itself is reachable by an edge path from an isolated vertex `c` (`lk_X(c) = {∅}`). -/
theorem reach_isolated {X : Finset (Finset V)} (hX : IsComplex X) {c : V}
    (hlk : link X {c} = {∅}) {y : V}
    (h : Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ X) c y) : y = c := by
  refine rtg_closed (fun x => x = c) (fun a b ha hab => ?_) rfl h
  have ha' : a = c := ha
  show b = c
  rw [ha'] at hab
  by_contra hne
  have hmem := F10.PureConn.singleton_mem_link_of_edge hX (Ne.symm hne) hab
  rw [hlk, Finset.mem_singleton] at hmem
  exact Finset.singleton_ne_empty b hmem

/-- A vertex `c` whose link is not `{∅}` has a neighbour `x ≠ c` (`{c, x}` an edge). -/
theorem exists_nbr {X : Finset (Finset V)} (hX : IsComplex X) {c : V} (hc : ({c} : Finset V) ∈ X)
    (hlk : link X {c} ≠ {∅}) : ∃ x : V, x ≠ c ∧ ({c, x} : Finset V) ∈ X := by
  have hL := Sphere.isComplex_link X {c} hX hc
  have hex : ∃ s ∈ link X {c}, s.Nonempty := by
    by_contra hno
    apply hlk
    ext s
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      by_contra hne
      exact hno ⟨s, hs, Finset.nonempty_iff_ne_empty.2 hne⟩
    · rintro rfl
      exact hL.1
  obtain ⟨s, hs, x, hx⟩ := hex
  rw [Sphere.mem_link] at hs
  obtain ⟨_, hdisj, hun⟩ := hs
  have hxc : x ≠ c := fun h =>
    Finset.disjoint_left.1 hdisj hx (by rw [h]; exact Finset.mem_singleton_self c)
  refine ⟨x, hxc, hX.2 _ hun _ fun y hy => ?_⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | hy
  · rw [hy]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self c)
  · rw [hy]
    exact Finset.mem_union_left _ hx

/-- if `H~_0(X) = 0` and every vertex link is CM, every vertex `c` has
`dim lk_X(c) = dim X - 1` (the component of `c` is `X`). -/
theorem capPure {X : Finset (Finset V)} (hX : IsComplex X)
    (hRI : ∀ v : V, {v} ∈ X → IsCM (link X {v})) (h0 : Subsingleton (homology X 0)) {c : V}
    (hc : ({c} : Finset V) ∈ X) : dim (link X {c}) = dim X - 1 := by
  have hcomp : F10.component X c = X := by
    ext ρ
    rw [F10.PureConn.mem_component']
    constructor
    · exact fun h => h.1
    · intro hρ
      refine ⟨hρ, fun v hv => ?_⟩
      exact F10.PureConn.mem_compVerts_of_H0 hX h0 hc
        (hX.2 ρ hρ {v} (Finset.singleton_subset_iff.2 hv))
  exact (Cite.link_dim_iff_component_dim X hX hRI c hc).2 (by rw [hcomp])

end Aux

section AuxFin

variable {V : Type} [LinearOrder V] [Fintype V]

/-- A vertex of the base `X[V \ C]` is a vertex of `X` outside `C`. -/
theorem singleton_mem_base {X : Finset (Finset V)} {C : Finset V} {u : V} :
    ({u} : Finset V) ∈ induced X Cᶜ ↔ ({u} : Finset V) ∈ X ∧ u ∉ C := by
  rw [Sphere.mem_induced, Finset.singleton_subset_iff, Finset.mem_compl]

/-- With pairwise non-adjacent caps and `1 ≤ dim X`, the base `X[V \ C]` has a vertex (an edge of `X`
has an end outside `C`). -/
theorem base_has_vertex {X : Finset (Finset V)} {C : Finset V} (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    ∃ u : V, ({u} : Finset V) ∈ induced X Cᶜ := by
  obtain ⟨t, ht, hcard⟩ := F10.PureConn.exists_card_dim (K := X) ⟨∅, hX.1⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < t.card)
  have hedge : ({a, b} : Finset V) ∈ X := by
    refine hX.2 t ht _ fun y hy => ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · rw [hy]
      exact ha
    · rw [hy]
      exact hb
  have hsing : ∀ y ∈ t, ({y} : Finset V) ∈ X := fun y hy =>
    hX.2 t ht _ (Finset.singleton_subset_iff.2 hy)
  by_cases haC : a ∈ C
  · by_cases hbC : b ∈ C
    · exact absurd hedge (hC a haC b hbC hab)
    · exact ⟨b, singleton_mem_base.2 ⟨hsing b hb, hbC⟩⟩
  · exact ⟨a, singleton_mem_base.2 ⟨hsing a ha, haC⟩⟩

/-- a non-isolated cap has a neighbour outside `C`; an isolated cap reaches
only itself. -/
theorem isoD0_iff_reach {X : Finset (Finset V)} {C : Finset V} (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) :
    IsoD0 X C ↔ ∀ v : V, ({v} : Finset V) ∈ X →
      ∃ u : V, ({u} : Finset V) ∈ induced X Cᶜ ∧
        Relation.ReflTransGen (fun a b : V => ({a, b} : Finset V) ∈ X) v u := by
  unfold IsoD0
  constructor
  · intro hiso v hv
    by_cases hvC : v ∈ C
    · obtain ⟨x, hxv, he⟩ := exists_nbr hX hv (hiso v hvC hv)
      have hxC : x ∉ C := fun hxC => hC v hvC x hxC (Ne.symm hxv) he
      have hx : ({x} : Finset V) ∈ X :=
        hX.2 _ he _ (Finset.singleton_subset_iff.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)))
      exact ⟨x, singleton_mem_base.2 ⟨hx, hxC⟩, Relation.ReflTransGen.single he⟩
    · exact ⟨v, singleton_mem_base.2 ⟨hv, hvC⟩, Relation.ReflTransGen.refl⟩
  · intro hreach c hcC hc hlk
    obtain ⟨u, hu, hpath⟩ := hreach c hc
    have huc : u = c := reach_isolated hX hlk hpath
    rw [huc] at hu
    exact (singleton_mem_base.1 hu).2 hcC

/-- INJ-RED (d), first clause: the base has a vertex. -/
theorem isoD0_iff_injAt_zero {X : Finset (Finset V)} {C : Finset V} (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    IsoD0 X C ↔ InjAt X (induced X Cᶜ) 0 := by
  obtain ⟨hA, hAX⟩ := base_facts X hX Cᶜ
  rw [Deg0.deg0_injAt_iff (induced X Cᶜ) X hA hX hAX (base_has_vertex hX hC hd)]
  exact isoD0_iff_reach hX hC

end AuxFin

/-- An example of dimension 1: `H~_0(sameK; ℤ) ≠ 0` and `sameK` has
no lower vanishing. -/
theorem sameK_witness :
    IsComplex sameK ∧ dim sameK = 1 ∧
      OntoAt sameK (induced sameK {0}) 0 ∧ InjAt sameK (induced sameK {0, 2}) 0 ∧
      ¬ InjAt sameK (induced sameK {0}) 0 ∧ ¬ OntoAt sameK (induced sameK {0, 2}) 0 ∧
      ¬ Subsingleton (homology sameK 0) ∧ ¬ LowerVanishing sameK := by
  have hK : IsComplex sameK := by
    unfold IsComplex
    decide
  have hdim : dim sameK = 1 := by decide
  have hcl : ∀ a b : Fin 3, a = 2 → ({a, b} : Finset (Fin 3)) ∈ sameK → b = 2 := by decide
  have reach2 : ∀ y : Fin 3,
      Relation.ReflTransGen (fun a b : Fin 3 => ({a, b} : Finset (Fin 3)) ∈ sameK) 2 y → y = 2 :=
    fun y h => rtg_closed (fun x => x = 2) hcl rfl h
  have h0K : ({0} : Finset (Fin 3)) ∈ sameK := by decide
  have h2K : ({2} : Finset (Fin 3)) ∈ sameK := by decide
  have h10 : ({1, 0} : Finset (Fin 3)) ∈ sameK := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  obtain ⟨hA0, hA0K⟩ := base_facts sameK hK {0}
  obtain ⟨hA2, hA2K⟩ := base_facts sameK hK {0, 2}
  have h0A0 : ({0} : Finset (Fin 3)) ∈ induced sameK {0} := by decide
  have hvA0 : ∀ u : Fin 3, ({u} : Finset (Fin 3)) ∈ induced sameK {0} → u = 0 := by decide
  have h0A2 : ({0} : Finset (Fin 3)) ∈ induced sameK {0, 2} := by decide
  have h2A2 : ({2} : Finset (Fin 3)) ∈ induced sameK {0, 2} := by decide

  have hH0 : ¬ Subsingleton (homology sameK 0) := by
    intro h
    exact h02 (reach2 0 ((Deg0.deg0_homology_subsingleton_iff sameK hK).1 h 2 0 h2K h0K))
  refine ⟨hK, hdim, ?_, ?_, ?_, ?_, hH0, ?_⟩
  ·
    rw [ontoAt_iff_zero _ _ hA0 hK hA0K, Deg0.deg0_inclHom_eq_zero_iff _ _ hA0 hK hA0K]
    intro u v hu hv
    obtain rfl := hvA0 u hu
    obtain rfl := hvA0 v hv
    exact Relation.ReflTransGen.refl
  ·
    rw [Deg0.deg0_injAt_iff _ _ hA2 hK hA2K ⟨0, h0A2⟩]
    intro v _
    rcases hfin v with rfl | rfl | rfl
    · exact ⟨0, h0A2, Relation.ReflTransGen.refl⟩
    · exact ⟨0, h0A2, Relation.ReflTransGen.single h10⟩
    · exact ⟨2, h2A2, Relation.ReflTransGen.refl⟩
  ·
    rw [Deg0.deg0_injAt_iff _ _ hA0 hK hA0K ⟨0, h0A0⟩]
    intro h
    obtain ⟨u, hu, hp⟩ := h 2 h2K
    have h1 := hvA0 u hu
    have h2 := reach2 u hp
    rw [h1] at h2
    exact h02 h2
  ·
    rw [ontoAt_iff_zero _ _ hA2 hK hA2K, Deg0.deg0_inclHom_eq_zero_iff _ _ hA2 hK hA2K]
    intro h
    exact h02 (reach2 0 (h 2 0 h2A2 h0A2))
  · -- no lower vanishing: `0 < dim sameK = 1` and `H~_0(sameK) ≠ 0`
    intro h
    exact hH0 (h 0 (by omega))

section INJRED

variable {V : Type} [LinearOrder V] [Fintype V]

/-- every vertex link of `X` is CM over
ℤ. "At least one cap" is NOT assumed. If `H~_0(X; -/
theorem injRed_a (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X)
    (hRI : ∀ v : V, {v} ∈ X → IsCM (link X {v})) (h0 : Subsingleton (homology X 0)) :
    (∀ c ∈ C, {c} ∈ X → dim (link X {c}) = dim X - 1) ∧
      ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i := by
  have hpure : ∀ c ∈ C, ({c} : Finset V) ∈ X → dim (link X {c}) = dim X - 1 :=
    fun c _ hc => capPure hX hRI h0 hc
  refine ⟨hpure, fun i hi => ?_⟩
  -- the cap links vanish below `dim X - 1` (the hypothesis): CM of dimension `dim X - 1`, or void
  have hLV : ∀ c ∈ C, ∀ k : ℤ, k ≤ dim X - 2 → Subsingleton (homology (link X {c}) k) := by
    intro c hcC k hk
    by_cases hc : ({c} : Finset V) ∈ X
    · exact (Cite.lowerVanishing_of_isCM _ (hRI c hc)).2 k (by rw [hpure c hcC hc]; omega)
    · have hempty : link X {c} = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
        rw [Sphere.mem_link] at ht
        exact hc (hX.2 _ ht.2.2 _ Finset.subset_union_right)
      rw [hempty]
      exact Cite.homology_empty_subsingleton k

  have hrel := Cite.ex0_relHomology X C hX hC hLV i hi
  exact fun a b _ => Subsingleton.elim a b

/-- `X`, `C`, `hC`, `1 ≤ dim X` as in (a): `H~_0(X; ℤ) = 0` if and only if `IsoD0 X C` holds and
`OntoAt X (induced X Cᶜ) 0` holds. -/
theorem injRed_b (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    Subsingleton (homology X 0) ↔ IsoD0 X C ∧ OntoAt X (induced X Cᶜ) 0 := by
  obtain ⟨hA, hAX⟩ := base_facts X hX Cᶜ
  rw [isoD0_iff_injAt_zero hX hC hd, Cite.vanish_iff_conn (induced X Cᶜ) X hA hX hAX 0]
  exact And.comm

/-- `X`, `C`, `hC`, `1 ≤ dim X` as in (a); -/
theorem injRed_c (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X)
    (hRI : ∀ v : V, {v} ∈ X → IsCM (link X {v})) :
    (IsoD0 X C → OntoAt X (induced X Cᶜ) 0 → ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i) ∧
      (LowerVanishing X ↔ IsoD0 X C ∧ ∀ i : ℤ, i < dim X → OntoAt X (induced X Cᶜ) i) := by
  obtain ⟨hA, hAX⟩ := base_facts X hX Cᶜ
  have hb := injRed_b X C hX hC hd
  have first : IsoD0 X C → OntoAt X (induced X Cᶜ) 0 →
      ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i :=
    fun hiso hon => (injRed_a X C hX hC hd hRI (hb.2 ⟨hiso, hon⟩)).2
  have hvan : ∀ i : ℤ, Subsingleton (homology X i) ↔
      OntoAt X (induced X Cᶜ) i ∧ InjAt X (induced X Cᶜ) i :=
    fun i => Cite.vanish_iff_conn (induced X Cᶜ) X hA hX hAX i
  refine ⟨first, fun hlv => ?_, fun h => ?_⟩
  · have h0 : Subsingleton (homology X 0) := hlv 0 (by omega)
    exact ⟨(hb.1 h0).1, fun i hi => ((hvan i).1 (hlv i hi)).1⟩
  · intro i hi
    exact (hvan i).2 ⟨h.2 i hi, first h.1 (h.2 0 (by omega)) i hi⟩

/-- "At d = 1:
no `hRI`. `X`, `C`, `hC`, `1 ≤ dim X` as in (a): -/
theorem injRed_d (X : Finset (Finset V)) (C : Finset V) (hX : IsComplex X)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ({c, c'} : Finset V) ∉ X) (hd : 1 ≤ dim X) :
    (IsoD0 X C ↔ InjAt X (induced X Cᶜ) 0) ∧
      (dim X = 1 → (IsoD0 X C ↔ ∀ i : ℤ, i < dim X → InjAt X (induced X Cᶜ) i)) := by
  obtain ⟨hA, -⟩ := base_facts X hX Cᶜ
  have h0 := isoD0_iff_injAt_zero hX hC hd
  refine ⟨h0, fun h1 => ?_⟩
  rw [h0]
  constructor
  · intro hinj i hi
    by_cases hi0 : i = 0
    · subst hi0
      exact hinj
    · exact injAt_of_le_neg_one' X (induced X Cᶜ) hA i (by omega)
  · intro hall
    exact hall 0 (by omega)

end INJRED

end F15.Red
