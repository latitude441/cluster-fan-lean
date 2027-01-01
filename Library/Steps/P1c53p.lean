/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p
public import Library.Steps.O3rb
public import Library.Steps.M5b
public import Library.Steps.Hxfussb
public import Library.Steps.O1b
public import Library.Steps.O2a
public import Library.Steps.P1t51brs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C53P

open F1 F16 FUSS P1OF P1T51B

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- **Corollary 5.3 of the earlier paper on shellings, the positive part**: with every listing of the facets of the positive part in the order of
Theorem 5.1 (B) there are restriction faces `R i` such that the faces of the positive part, the empty face included, are the
disjoint union of the Boolean intervals from `R i` to the `i`-th facet, and `h(CPF^(m),+(W); q) = ∑ᵢ q^|R i|`. -/
def COR53P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (swapC χ) m ρ' →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), IsPosList cs χ m ρ' N Cs ws →
        ∃ R : ℕ → Finset (FussVtx B),
          (∀ i < N, R i ⊆ pf χ (Cs i) (ws i) ∧ ∀ S, S ⊆ pf χ (Cs i) (ws i) →
              ((S ∈ cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔ R i ⊆ S)) ∧
          (∀ S ∈ cpfPos cs χ m, ∃! i, i < N ∧ R i ⊆ S ∧ S ⊆ pf χ (Cs i) (ws i)) ∧
          P1OD3.hX (cpfPos cs χ m) (Fintype.card B) = ∑ i ∈ Finset.range N, Polynomial.X ^ (R i).card

/-- Corollary 5.3 of the earlier paper on shellings, the positive part, relative to Theorem 5.1 (B). -/
def UNIT_P1C53P : Prop := P1T51B.THM51B → COR53P

end P1C53P

namespace HXP1C53PAux

/-- The contribution of one Boolean interval to the h-polynomial. -/
theorem hX_Icc {V : Type*} [DecidableEq V] {R C : Finset V} (hRC : R ⊆ C) :
    P1OD3.hX (Finset.Icc R C) C.card = Polynomial.X ^ R.card := by
  classical
  have hd (t : Finset V) (ht : t ∈ (C \ R).powerset) : Disjoint R t :=
    Finset.disjoint_of_subset_right (Finset.mem_powerset.mp ht) Finset.disjoint_sdiff
  have hinj : Set.InjOn (fun t : Finset V => R ∪ t) ↑((C \ R).powerset) := by
    intro s hs t ht h
    simpa only [Finset.union_sdiff_cancel_left (hd s hs), Finset.union_sdiff_cancel_left (hd t ht)]
      using congrArg (fun u : Finset V => u \ R) h
  have hcard := Finset.card_sdiff_add_card_eq_card hRC
  let q : Polynomial ℤ := Polynomial.X
  have hone : q + (1 - q) = 1 := by ring
  have hprod := Finset.prod_add (fun _ => q) (fun _ => 1 - q) (C \ R)
  simp only [hone, Finset.prod_const_one, Finset.prod_const] at hprod
  unfold P1OD3.hX
  rw [Finset.Icc_eq_image_powerset hRC, Finset.sum_image hinj]
  calc
    _ = ∑ t ∈ (C \ R).powerset, q ^ R.card *
        (q ^ t.card * (1 - q) ^ ((C \ R) \ t).card) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hrest := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
      have hexp : C.card - (R.card + t.card) = ((C \ R) \ t).card := by omega
      rw [Finset.card_union_of_disjoint (hd t ht), pow_add, mul_assoc, hexp]
    _ = q ^ R.card := by rw [← Finset.mul_sum, ← hprod, mul_one]

end HXP1C53PAux

theorem P1C53P.unitProof_P1C53P : P1C53P.UNIT_P1C53P := by
  intro hB B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs ws hL
  classical
  obtain ⟨hfacet, hcover⟩ := hB B W M cs hirr χ m hm ρ hρ N Cs ws hL
  let F (i : ℕ) := P1OF.pf χ (Cs i) (ws i)
  let K := P1T51B.cpfPos cs χ m
  let R (i : ℕ) : Finset (FUSS.FussVtx B) :=
    if hi : i < N then ((hfacet i hi).2).choose else ∅
  have hR (i : ℕ) (hi : i < N) : R i ⊆ F i ∧ ∀ S, S ⊆ F i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S) := by
    simpa only [R, dite_eq_left hi] using ((hfacet i hi).2).choose_spec
  have hunique (S : Finset (FUSS.FussVtx B)) (hS : S ∈ K) :
      ∃! i, i < N ∧ R i ⊆ S ∧ S ⊆ F i := by
    have hex : ∃ i, i < N ∧ S ⊆ F i := hcover S hS
    let i := Nat.find hex
    have hi : i < N ∧ S ⊆ F i := Nat.find_spec hex
    have hfirst : ∀ j < i, ¬ S ⊆ F j :=
      fun j hj h => Nat.find_min hex hj ⟨lt_trans hj hi.1, h⟩
    refine ⟨i, ⟨hi.1, ((hR i hi.1).2 S hi.2).1 ⟨hS, hfirst⟩, hi.2⟩, ?_⟩
    rintro j ⟨hj, hRS, hSF⟩
    rcases lt_trichotomy j i with h | h | h
    · exact (hfirst j h hSF).elim
    · exact h
    · exact ((((hR j hj).2 S hSF).2 hRS).2 i h hi.2).elim
  refine ⟨R, hR, hunique, ?_⟩
  let I (i : ℕ) := Finset.Icc (R i) (F i)
  have hU : K = (Finset.range N).biUnion I := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, I, Finset.mem_Icc]
    constructor
    · intro hS
      exact (hunique S hS).exists
    · rintro ⟨i, hi, hRS, hSF⟩
      exact (((hR i hi).2 S hSF).2 hRS).1
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range N) I := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨hRi, hFi⟩ := Finset.mem_Icc.mp hSi
    obtain ⟨hRj, hFj⟩ := Finset.mem_Icc.mp hSj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hS := (((hR i hi').2 S hFi).2 hRi).1
    exact hij ((hunique S hS).unique ⟨hi', hRi, hFi⟩ ⟨hj', hRj, hFj⟩)
  change P1OD3.hX K (Fintype.card B) = _
  unfold P1OD3.hX
  rw [hU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  change P1OD3.hX (I i) (Fintype.card B) = _
  rw [← (hfacet i hi').1]
  exact HXP1C53PAux.hX_Icc (hR i hi').1
