/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base013.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F13.CC

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Reindexing a `noncommProd` over the subtype of a finset onto a filter of the finset. -/
theorem noncommProd_subtype_filter {β : Type*} [Monoid β] (K0 : Finset B) [Fintype (K0 : Set B)]
    (p : B → Prop) [DecidablePred p] (f : B → β)
    (comm1 : (((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))) :
      Set (K0 : Set B)).Pairwise (Function.onFun Commute (fun i : (K0 : Set B) => f (i : B))))
    (comm2 : ((K0.filter p : Finset B) : Set B).Pairwise (Function.onFun Commute f)) :
    ((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))).noncommProd
        (fun i : (K0 : Set B) => f (i : B)) comm1 =
      (K0.filter p).noncommProd f comm2 := by
  have hset : ((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))).map
      (Function.Embedding.subtype (· ∈ (K0 : Set B))) = K0.filter p := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨⟨y, hy⟩, hp, rfl⟩
      exact ⟨hy, hp⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hx⟩, hp, rfl⟩
  unfold Finset.noncommProd
  congr 1
  rw [← hset, Finset.map_val, Multiset.map_map]
  rfl

/-- The restricted bicolouring of the parabolic Coxeter system `cs'`. -/
def restrictBic (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B)
    (cs' : CoxeterSystem (restrictMatrix M K) (parabolic cs K))
    (hsimple : ∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B)) :
    Bicolouring cs' where
  colour i := χ.colour i
  comm i j h := by
    have hc := χ.comm i j h
    show cs'.simple i * cs'.simple j = cs'.simple j * cs'.simple i
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hsimple]
    exact hc

/-- The class products of the restricted bicolouring are the restricted class products. -/
theorem restrictBic_prod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (cs' : CoxeterSystem (restrictMatrix M (K0 : Set B)) (parabolic cs (K0 : Set B)))
    (hsimple : ∀ i : (K0 : Set B), ((cs'.simple i : parabolic cs (K0 : Set B)) : W) = cs.simple (i : B))
    [Fintype (K0 : Set B)] (b : Bool) :
    (((restrictBic cs χ (K0 : Set B) cs' hsimple).prod b : parabolic cs (K0 : Set B)) : W) =
      χ.prodOn K0 b := by
  unfold Bicolouring.prod Bicolouring.prodOn
  refine (Finset.map_noncommProd _ _ _ (parabolic cs (K0 : Set B)).subtype).trans ?_
  refine (Finset.noncommProd_congr rfl (fun i _ => hsimple i) _).trans ?_
  exact noncommProd_subtype_filter K0 (fun i => χ.colour i = b) cs.simple _ _

theorem restrictBic_order (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (cs' : CoxeterSystem (restrictMatrix M (K0 : Set B)) (parabolic cs (K0 : Set B)))
    (hsimple : ∀ i : (K0 : Set B), ((cs'.simple i : parabolic cs (K0 : Set B)) : W) = cs.simple (i : B))
    [Fintype (K0 : Set B)] :
    (restrictBic cs χ (K0 : Set B) cs' hsimple).order = χ.orderOn K0 := by
  unfold Bicolouring.order Bicolouring.orderOn
  rw [← Subgroup.orderOf_coe, Subgroup.coe_mul, restrictBic_prod, restrictBic_prod]

theorem longest_parabolic_eq [Finite W] (cs : CoxeterSystem M W) (K : Set B)
    (cs' : CoxeterSystem (restrictMatrix M K) (parabolic cs K))
    (hsimple : ∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B))
    (hlen : ∀ w : parabolic cs K, cs'.length w = cs.length (w : W)) :
    ((longest cs' Set.univ : parabolic cs K) : W) = longest cs K := by
  have : Finite (parabolic cs K) := Glue.finite_parabolic cs K
  have h1 := Glue.isLongest_longest cs' Set.univ (Glue.finite_parabolic cs' Set.univ)
  have h2 : IsLongest cs K ((longest cs' Set.univ : parabolic cs K) : W) := by
    refine ⟨(longest cs' Set.univ).2, ?_⟩
    intro s hs
    have h := h1.2 ⟨s, hs⟩ (Set.mem_univ _)
    rw [hlen, hlen, Subgroup.coe_mul, hsimple] at h
    exact h
  have h3 := Glue.isLongest_longest cs K (Glue.finite_parabolic cs K)
  exact (Glue.existsUnique_isLongest cs K).unique h2 h3

theorem opp_parabolic_eq [Finite W] (cs : CoxeterSystem M W) (K : Set B)
    (cs' : CoxeterSystem (restrictMatrix M K) (parabolic cs K))
    (hsimple : ∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B))
    (hlen : ∀ w : parabolic cs K, cs'.length w = cs.length (w : W)) (i : K) :
    ((opp cs' Set.univ i : K) : B) = opp cs K i := by
  have : Finite (parabolic cs K) := Glue.finite_parabolic cs K
  have h1 := (Glue.opp_univ_spec cs').2.1 i
  have h2 := ((Glue.opp_spec cs K (Glue.finite_parabolic cs K)).1 i i.2).2
  have h3 := congrArg Subtype.val h1
  simp only [Subgroup.coe_mul, longest_parabolic_eq cs K cs' hsimple hlen, hsimple] at h3
  apply Glue.simple_injective cs
  rw [← h3, h2]

theorem lemmaCC_parabolic [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (hconn : IsConnectedOn M K0) (hpar : ParabolicCoxeter cs (K0 : Set B)) :
    (Odd (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ∧
      ((∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i) ↔ IsColourSwap χ K0) ∧
      (Even (χ.orderOn K0) ↔ ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) = χ.colour i) := by
  obtain ⟨cs', hsimple, hlen⟩ := hpar
  have : Finite (parabolic cs (K0 : Set B)) := Glue.finite_parabolic cs (K0 : Set B)
  have hirr : IsIrreducible (restrictMatrix M (K0 : Set B)) :=
    (Glue.isConnectedOn_iff_isIrreducible M K0).mp hconn
  obtain ⟨hEven, hOdd, -, -⟩ := Glue.lemmaCC cs' hirr (restrictBic cs χ (K0 : Set B) cs' hsimple)
  rw [restrictBic_order] at hEven hOdd
  have hcol : ∀ i : (K0 : Set B), (restrictBic cs χ (K0 : Set B) cs' hsimple).colour
      (opp cs' Set.univ i) = χ.colour (opp cs (K0 : Set B) i) := fun i => by
    show χ.colour ((opp cs' Set.univ i : (K0 : Set B)) : B) = _
    rw [opp_parabolic_eq cs (K0 : Set B) cs' hsimple hlen]
  have hkeep : (∀ i, (restrictBic cs χ (K0 : Set B) cs' hsimple).colour (opp cs' Set.univ i) =
      (restrictBic cs χ (K0 : Set B) cs' hsimple).colour i) ↔
      ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) = χ.colour i := by
    constructor
    · intro h i hi
      have h' := h ⟨i, hi⟩
      rw [hcol] at h'
      exact h'
    · intro h i
      rw [hcol]
      exact h i i.2
  have hswap : (∀ i, (restrictBic cs χ (K0 : Set B) cs' hsimple).colour (opp cs' Set.univ i) ≠
      (restrictBic cs χ (K0 : Set B) cs' hsimple).colour i) ↔
      ∀ i ∈ K0, χ.colour (opp cs (K0 : Set B) i) ≠ χ.colour i := by
    constructor
    · intro h i hi
      have h' := h ⟨i, hi⟩
      rw [hcol] at h'
      exact h'
    · intro h i
      rw [hcol]
      exact h i i.2
  refine ⟨hOdd.trans hswap, ?_, hEven.trans hkeep⟩
  constructor
  · intro h
    obtain ⟨⟨i, hi⟩⟩ := hconn.nonempty
    exact ⟨i, hi, h i hi⟩
  · rintro ⟨i, hi, hne⟩
    rcases Nat.even_or_odd (χ.orderOn K0) with he | ho
    · exact absurd ((hEven.trans hkeep).mp he i hi) hne
    · exact (hOdd.trans hswap).mp ho

end F13.CC
