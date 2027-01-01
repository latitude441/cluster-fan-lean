/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base069.Basic
public import Library.Base025.MainOpt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F69

namespace Tree

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- membership in `comp Q X a`. -/
theorem mem_comp_iff (Q : CoxFactor) {X : Finset Q.B} {a b : Q.B} :
    b ∈ comp Q X a ↔
      b ∈ X ∧ Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) a b := by
  simp only [comp, Finset.mem_filter]

/-- the adjacency relation inside `X` is symmetric. -/
theorem rel_symm (Q : CoxFactor) (X : Finset Q.B) {i j : Q.B} (h : i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) :
    j ∈ X ∧ i ∈ X ∧ j ≠ i ∧ Q.M j i ≠ 2 := by
  refine ⟨h.2.1, h.1, fun e => h.2.2.1 e.symm, ?_⟩
  rw [Q.M.symmetric j i]
  exact h.2.2.2

/-- so is its reflexive-transitive closure. -/
theorem rtg_symm (Q : CoxFactor) (X : Finset Q.B) {a b : Q.B}
    (h : Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) a b) :
    Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact Relation.ReflTransGen.head (rel_symm Q X hcd) ih

theorem comp_subset (Q : CoxFactor) (X : Finset Q.B) (a : Q.B) : comp Q X a ⊆ X := by
  intro b hb
  exact ((mem_comp_iff Q).mp hb).1

theorem mem_comp_self (Q : CoxFactor) {X : Finset Q.B} {a : Q.B} (ha : a ∈ X) : a ∈ comp Q X a :=
  (mem_comp_iff Q).mpr ⟨ha, Relation.ReflTransGen.refl⟩

/-- the component of a node outside `X` is empty. -/
theorem comp_eq_empty (Q : CoxFactor) {X : Finset Q.B} {a : Q.B} (ha : a ∉ X) : comp Q X a = ∅ := by
  ext b
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  obtain ⟨hbX, hr⟩ := (mem_comp_iff Q).mp hb
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hac, -⟩
  · subst h
    exact ha hbX
  · exact ha hac.1

/-- two nodes of one component have the same component. -/
theorem comp_eq_of_mem (Q : CoxFactor) {X : Finset Q.B} {a b : Q.B} (hb : b ∈ comp Q X a) :
    comp Q X b = comp Q X a := by
  obtain ⟨-, hab⟩ := (mem_comp_iff Q).mp hb
  have hba := rtg_symm Q X hab
  ext c
  rw [mem_comp_iff Q, mem_comp_iff Q]
  exact ⟨fun h => ⟨h.1, hab.trans h.2⟩, fun h => ⟨h.1, hba.trans h.2⟩⟩

/-- a neighbour (`m ≠ 2`) inside `X` of a node of a component lies in it. -/
theorem mem_comp_of_adj (Q : CoxFactor) {X : Finset Q.B} {a b c : Q.B} (hb : b ∈ comp Q X a) (hc : c ∈ X)
    (hbc : b ≠ c) (hM : Q.M b c ≠ 2) : c ∈ comp Q X a := by
  obtain ⟨hbX, hab⟩ := (mem_comp_iff Q).mp hb
  exact (mem_comp_iff Q).mpr ⟨hc, hab.tail ⟨hbX, hc, hbc, hM⟩⟩

/-- a component with a second node has a neighbour of its base node inside `X`. -/
theorem exists_adj_of_mem_comp (Q : CoxFactor) {X : Finset Q.B} {a b : Q.B} (hb : b ∈ comp Q X a) (hab : a ≠ b) :
    ∃ d ∈ X, a ≠ d ∧ Q.M a d ≠ 2 := by
  obtain ⟨-, hr⟩ := (mem_comp_iff Q).mp hb
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨d, had, -⟩
  · exact absurd h hab
  · exact ⟨d, had.2.1, had.2.2.1, had.2.2.2⟩

theorem comp_mono (Q : CoxFactor) {X Y : Finset Q.B} (h : X ⊆ Y) (a : Q.B) : comp Q X a ⊆ comp Q Y a := by
  intro b hb
  obtain ⟨hbX, hab⟩ := (mem_comp_iff Q).mp hb
  refine (mem_comp_iff Q).mpr ⟨h hbX, ?_⟩
  clear hb hbX
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact ih.tail ⟨h hcd.1, h hcd.2.1, hcd.2.2⟩

theorem isCompOf_comp (Q : CoxFactor) (X : Finset Q.B) (a : Q.B) : IsCompOf Q X (comp Q X a) := by
  refine ⟨comp_subset Q X a, fun i hi j hj hjn => ?_⟩
  by_contra hM
  have hij : i ≠ j := fun h => hjn (h ▸ hi)
  exact hjn (mem_comp_of_adj Q hi hj hij hM)

/-- a component is its own component. -/
theorem comp_comp (Q : CoxFactor) {X : Finset Q.B} {a b : Q.B} (hb : b ∈ comp Q X a) :
    comp Q (comp Q X a) b = comp Q X a := by
  apply Finset.Subset.antisymm (comp_subset Q _ b)
  intro c hc
  have hcb : c ∈ comp Q X b := by
    rw [comp_eq_of_mem Q hb]
    exact hc
  obtain ⟨-, hbc⟩ := (mem_comp_iff Q).mp hcb
  have key : ∀ d, Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) b d →
      d ∈ comp Q X a ∧ Relation.ReflTransGen
        (fun i j => i ∈ comp Q X a ∧ j ∈ comp Q X a ∧ i ≠ j ∧ Q.M i j ≠ 2) b d := by
    intro d hd
    induction hd with
    | refl => exact ⟨hb, Relation.ReflTransGen.refl⟩
    | tail _ hde ih =>
      obtain ⟨hdC, hbd⟩ := ih
      have heC := mem_comp_of_adj Q hdC hde.2.1 hde.2.2.1 hde.2.2.2
      exact ⟨heC, hbd.tail ⟨hdC, heC, hde.2.2.1, hde.2.2.2⟩⟩
  obtain ⟨hcC, hr⟩ := key c hbc
  exact (mem_comp_iff Q).mpr ⟨hcC, hr⟩

/-- induction along a component. -/
theorem comp_induction (Q : CoxFactor) {X : Finset Q.B} {a : Q.B} (P : Q.B → Prop) (ha : P a)
    (hstep : ∀ i j, i ∈ X → j ∈ X → i ≠ j → Q.M i j ≠ 2 → P i → P j) : ∀ b ∈ comp Q X a, P b := by
  intro b hb
  obtain ⟨-, hr⟩ := (mem_comp_iff Q).mp hb
  clear hb
  induction hr with
  | refl => exact ha
  | tail _ h ih => exact hstep _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 ih

/-- a permutation preserving `M` and `X` maps components to components. -/
theorem mem_comp_perm (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : ∀ i i', Q.M (δ i) (δ i') = Q.M i i')
    {X : Finset Q.B} (hX : ∀ j, δ j ∈ X ↔ j ∈ X) {a b : Q.B} :
    δ b ∈ comp Q X (δ a) ↔ b ∈ comp Q X a := by
  have hsymm : ∀ j, δ.symm j ∈ X ↔ j ∈ X := fun j => by
    rw [← hX (δ.symm j), Equiv.apply_symm_apply]
  have hMs : ∀ i i', Q.M (δ.symm i) (δ.symm i') = Q.M i i' := fun i i' => by
    rw [← hδ (δ.symm i) (δ.symm i'), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key : ∀ (e : Equiv.Perm Q.B), (∀ j, e j ∈ X ↔ j ∈ X) → (∀ i i', Q.M (e i) (e i') = Q.M i i') →
      ∀ x y, Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) x y →
        Relation.ReflTransGen (fun i j => i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) (e x) (e y) := by
    intro e hXe hMe x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hcd ih =>
      refine ih.tail ⟨(hXe _).mpr hcd.1, (hXe _).mpr hcd.2.1, fun h => hcd.2.2.1 (e.injective h), ?_⟩
      rw [hMe]
      exact hcd.2.2.2
  constructor
  · intro h
    obtain ⟨hbX, hr⟩ := (mem_comp_iff Q).mp h
    have hl := key δ.symm hsymm hMs _ _ hr
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl
    exact (mem_comp_iff Q).mpr ⟨(hX b).mp hbX, hl⟩
  · intro h
    obtain ⟨hbX, hr⟩ := (mem_comp_iff Q).mp h
    exact (mem_comp_iff Q).mpr ⟨(hX b).mpr hbX, key δ hX hδ _ _ hr⟩

/-- a set containing one node and
missing another has a bond (`m ≠ 2`) leaving it. -/
theorem exists_edge_out (Q : CoxFactor) (X : Finset Q.B) {a w : Q.B} (ha : a ∈ X) (hw : w ∉ X) :
    ∃ c z, c ∈ X ∧ z ∉ X ∧ Q.M c z ≠ 2 := by
  obtain ⟨c, z, hc, hz, hadj⟩ := F25.TVGraph.exists_edge_out Q.irr.2 X ha hw
  have h' : (F25.coxeterGraph Q.M).Adj c z := hadj
  exact ⟨c, z, hc, hz, (F25.Glue.coxeterGraph_adj_iff.mp h').2⟩

/-- with
`SimpleGraph.IsAcyclic.path_unique` or `SimpleGraph.isAcyclic_iff_forall_adj_isBridge`: between a component of a set `X`
and a component of a set `Y` disjoint from `X` there is at most one bond. -/
theorem tree_one_edge (Q : CoxFactor) {X Y : Finset Q.B} (hXY : Disjoint X Y) {x x' y y' : Q.B}
    (hx' : x' ∈ comp Q X x) (hy' : y' ∈ comp Q Y y) (h1 : Q.M x y ≠ 2) (h2 : Q.M x' y' ≠ 2) :
    x = x' ∧ y = y' := by
  classical
  by_contra hne
  have hxX : x ∈ X := by
    by_contra h
    rw [comp_eq_empty Q h] at hx'
    exact Finset.notMem_empty _ hx'
  have hyY : y ∈ Y := by
    by_contra h
    rw [comp_eq_empty Q h] at hy'
    exact Finset.notMem_empty _ hy'
  obtain ⟨hx'X, hxx'⟩ := (mem_comp_iff Q).mp hx'
  obtain ⟨hy'Y, hyy'⟩ := (mem_comp_iff Q).mp hy'
  have nXY : ∀ {i}, i ∈ X → i ∈ Y → False := fun hi hj => Finset.disjoint_left.mp hXY hi hj
  have hxy : x ≠ y := fun e => nXY hxX (e ▸ hyY)
  have hx'y' : x' ≠ y' := fun e => nXY hx'X (e ▸ hy'Y)
  have hadj : (F25.coxeterGraph Q.M).Adj x y := F25.Glue.coxeterGraph_adj_iff.mpr ⟨hxy, h1⟩
  have hbr : (F25.coxeterGraph Q.M).IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (F25.Glue.coxeterGraph_isAcyclic Q.cs) hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have stepX : ∀ i j, (i ∈ X ∧ j ∈ X ∧ i ≠ j ∧ Q.M i j ≠ 2) →
      ((F25.coxeterGraph Q.M).deleteEdges {s(x, y)}).Adj i j := by
    intro i j h
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨F25.Glue.coxeterGraph_adj_iff.mpr ⟨h.2.2.1, h.2.2.2⟩, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨-, rfl⟩ | ⟨rfl, -⟩)
    · exact nXY h.2.1 hyY
    · exact nXY h.1 hyY
  have stepY : ∀ i j, (i ∈ Y ∧ j ∈ Y ∧ i ≠ j ∧ Q.M i j ≠ 2) →
      ((F25.coxeterGraph Q.M).deleteEdges {s(x, y)}).Adj i j := by
    intro i j h
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨F25.Glue.coxeterGraph_adj_iff.mpr ⟨h.2.2.1, h.2.2.2⟩, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, -⟩ | ⟨-, rfl⟩)
    · exact nXY hxX h.1
    · exact nXY hxX h.2.1
  have e2 : ((F25.coxeterGraph Q.M).deleteEdges {s(x, y)}).Adj x' y' := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨F25.Glue.coxeterGraph_adj_iff.mpr ⟨hx'y', h2⟩, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩)
    · exact hne ⟨rfl, rfl⟩
    · exact nXY hx'X hyY
  exact (Relation.ReflTransGen.mono stepX _ _ hxx').trans
    (Relation.ReflTransGen.head e2 (Relation.ReflTransGen.mono stepY _ _ (rtg_symm Q Y hyy')))

end Tree

end F69
