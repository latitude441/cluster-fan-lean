/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue
public import Library.Base013.CentreAuxTree

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.Centre

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*}

/-- if `M u v` is not odd, every walk of odd-labelled steps from `u` stays in the Coxeter graph minus
the edge `u - v` (a step `x → y` with `x ≠ y` and `M x y` odd is an edge other than `u - v`). -/
theorem reachable_deleteEdges_of_oddJoined (M : CoxeterMatrix B) {u v : B} (hodd : ¬ Odd (M u v)) :
    ∀ w, OddJoined M u w → ((coxeterGraph M).deleteEdges {s(u, v)}).Reachable u w := by
  intro w hw
  unfold OddJoined at hw
  induction hw with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    have hbc' : Odd (M b c) := hbc
    by_cases hbceq : b = c
    · rw [← hbceq]
      exact ih
    · refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(Glue.coxeterGraph_adj_iff M b c).mpr ⟨hbceq, fun h2 => ?_⟩, fun he => ?_⟩
      · rw [h2] at hbc'
        exact (Nat.not_odd_iff_even.mpr even_two) hbc'
      · rcases Sym2.eq_iff.mp he with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · rw [hb, hc] at hbc'
          exact hodd hbc'
        · rw [hb, hc, M.symmetric] at hbc'
          exact hodd hbc'

/-- Auxiliary statement. -/
def valHom (M : CoxeterMatrix B) (K0 : Finset B) (e : Sym2 (K0 : Set B)) :
    ((coxeterGraph M).induce (K0 : Set B)).deleteEdges {e} →g coxeterGraph M where
  toFun := Subtype.val
  map_rel' h := (SimpleGraph.deleteEdges_adj.mp h).1

/-- **Swap everywhere** (export). -/
theorem swap_all (M : CoxeterMatrix B) (K0 : Finset B) (hconn : IsConnectedOn M K0) (c : B → Bool)
    (hc : ∀ i ∈ K0, ∀ j ∈ K0, i ≠ j → c i = c j → M i j = 2) (ι : B → B)
    (hmaps : ∀ i ∈ K0, ι i ∈ K0) (hinv : ∀ i ∈ K0, ι (ι i) = i)
    (hM : ∀ i ∈ K0, ∀ j ∈ K0, M (ι i) (ι j) = M i j) (hswap : ∃ i ∈ K0, c (ι i) ≠ c i) :
    ∀ i ∈ K0, c (ι i) ≠ c i ∧ ι i ≠ i := by
  obtain ⟨hdisj, -⟩ := Glue.bip_coxeterGraph (restrictMatrix M (K0 : Set B))
    (by rw [Glue.coxeterGraph_restrict]; exact hconn) (fun i => c i)
    (fun i j hij hcij => hc i i.2 j j.2 (fun h => hij (Subtype.ext h)) hcij)
    (fun i => ⟨ι i, hmaps i i.2⟩) (fun i => Subtype.ext (hinv i i.2))
    (fun i j => hM i i.2 j j.2)
  have hall : ∀ i ∈ K0, c (ι i) ≠ c i := by
    rcases hdisj with h | h
    · obtain ⟨i, hi, hne⟩ := hswap
      exact absurd (h ⟨i, hi⟩) hne
    · exact fun i hi => h ⟨i, hi⟩
  exact fun i hi => ⟨hall i hi, fun heq => hall i hi (by rw [heq])⟩

/-- **The flipped central edge** (export; tree centre by path reversal). -/
theorem exists_flip (M : CoxeterMatrix B) (hacyc : (coxeterGraph M).IsAcyclic) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (ι : B → B) (hmaps : ∀ i ∈ K0, ι i ∈ K0)
    (hinv : ∀ i ∈ K0, ι (ι i) = i) (hM : ∀ i ∈ K0, ∀ j ∈ K0, M (ι i) (ι j) = M i j)
    (hfree : ∀ i ∈ K0, ι i ≠ i) :
    ∃ u ∈ K0, ∃ T : Finset B, T ⊆ K0 ∧ u ∈ T ∧ M u (ι u) ≠ 2 ∧ (∀ i ∈ K0, i ∈ T ↔ ι i ∉ T) ∧
      (∀ x ∈ T, ∀ y ∈ K0, y ∉ T → M x y ≠ 2 → x = u ∧ y = ι u) ∧ IsConnectedOn M T := by
  classical

  obtain ⟨φ, hφ⟩ : ∃ φ : ↥(K0 : Set B) → ↥(K0 : Set B), ∀ i, (φ i : B) = ι i :=
    ⟨fun i => ⟨ι i, hmaps i i.2⟩, fun _ => rfl⟩
  have hinvφ : ∀ i, φ (φ i) = i := fun i => Subtype.ext (by rw [hφ, hφ]; exact hinv i i.2)
  have hadjφ : ∀ x y, ((coxeterGraph M).induce (K0 : Set B)).Adj x y →
      ((coxeterGraph M).induce (K0 : Set B)).Adj (φ x) (φ y) := by
    intro x y hxy
    have hxy' := (Glue.coxeterGraph_adj_iff M (x : B) (y : B)).mp hxy
    show (coxeterGraph M).Adj (φ x : B) (φ y : B)
    rw [Glue.coxeterGraph_adj_iff, hφ, hφ, hM x x.2 y y.2]
    refine ⟨fun h => hxy'.1 ?_, hxy'.2⟩
    have h' := congrArg ι h
    rwa [hinv x x.2, hinv y y.2] at h'
  have hfreeφ : ∀ x, φ x ≠ x := fun x h => hfree x x.2 (by rw [← hφ, h])
  have hconn' : ((coxeterGraph M).induce (K0 : Set B)).Connected := hconn
  have hacyc' := hacyc.induce (K0 : Set B)
  -- the flipped central edge `u - φ u` and its two sides
  obtain ⟨u, hu⟩ := CentreAuxTree.exists_adj_flip hconn' hacyc' φ hinvφ hadjφ hfreeφ
  obtain ⟨-, hpart, hedge⟩ := CentreAuxTree.flip_sides hconn' hacyc' φ hinvφ hadjφ hu
  obtain ⟨T, hT⟩ : ∃ T : Finset B, T = K0.filter (fun y => ∃ hy : y ∈ K0,
      (((coxeterGraph M).induce (K0 : Set B)).deleteEdges {s(u, φ u)}).Reachable u ⟨y, hy⟩) :=
    ⟨_, rfl⟩
  have hTK : T ⊆ K0 := by
    rw [hT]
    exact Finset.filter_subset _ _
  have hmemT : ∀ y (hy : y ∈ K0), y ∈ T ↔
      (((coxeterGraph M).induce (K0 : Set B)).deleteEdges {s(u, φ u)}).Reachable u ⟨y, hy⟩ := by
    intro y hy
    rw [hT, Finset.mem_filter]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hy, hy, h⟩⟩
  have huT : (u : B) ∈ T := (hmemT u u.2).mpr (SimpleGraph.Reachable.refl _)
  refine ⟨u, Finset.mem_coe.mp u.2, T, hTK, huT, ?_, ?_, ?_, ?_⟩
  · -- the central edge has a label `≠ 2`
    have h1 := (Glue.coxeterGraph_adj_iff M (u : B) (φ u : B)).mp hu
    rw [hφ] at h1
    exact h1.2
  · -- the partition `i ∈ T ↔ ι i ∉ T`
    intro i hi
    have hφi : φ ⟨i, hi⟩ = ⟨ι i, hmaps i hi⟩ := Subtype.ext (hφ _)
    rw [hmemT i hi, hmemT (ι i) (hmaps i hi), ← hφi]
    exact hpart ⟨i, hi⟩
  ·
    intro x hxT y hy hyT hxy
    have hx : x ∈ K0 := hTK hxT
    have hne : x ≠ y := fun h => hyT (h ▸ hxT)
    have hadj : ((coxeterGraph M).induce (K0 : Set B)).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      (Glue.coxeterGraph_adj_iff M x y).mpr ⟨hne, hxy⟩
    obtain ⟨h1, h2⟩ := hedge ⟨x, hx⟩ ⟨y, hy⟩ ((hmemT x hx).mp hxT)
      (fun h => hyT ((hmemT y hy).mpr h)) hadj
    refine ⟨congrArg Subtype.val h1, ?_⟩
    rw [← hφ u]
    exact congrArg Subtype.val h2
  · -- `T` is connected: a walk from `u` minus the central edge stays in `T`
    unfold IsConnectedOn
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨u, huT⟩, ?_⟩
    rintro ⟨y, hyT⟩
    have hy : y ∈ K0 := hTK (Finset.mem_coe.mp hyT)
    obtain ⟨q⟩ := (hmemT y hy).mp (Finset.mem_coe.mp hyT)
    exact CentreAuxTree.reachable_induce_of_walk (valHom M K0 s(u, φ u))
      (fun v => (((coxeterGraph M).induce (K0 : Set B)).deleteEdges {s(u, φ u)}).Reachable u v)
      (T : Set B) (fun v hv => Finset.mem_coe.mpr ((hmemT v.1 v.2).mpr hv))
      (fun _ _ hab ha => ha.trans hab.reachable) q (SimpleGraph.Reachable.refl _) _ _

/-- **Odd label on a bridge** (export). If the Coxeter graph is a forest, `u - v` is an edge and `u`, `v` are joined
by a walk of odd-labelled edges, then `M u v` is odd. -/
theorem odd_of_oddJoined (M : CoxeterMatrix B) (hacyc : (coxeterGraph M).IsAcyclic) {u v : B}
    (huv : u ≠ v) (hadj : M u v ≠ 2) (h : OddJoined M u v) : Odd (M u v) := by
  by_contra hodd
  have hG : (coxeterGraph M).Adj u v := (Glue.coxeterGraph_adj_iff M u v).mpr ⟨huv, hadj⟩
  exact (SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc hG))
    (reachable_deleteEdges_of_oddJoined M hodd v h)

end F13.Centre
