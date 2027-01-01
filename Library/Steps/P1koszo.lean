/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P5p81k

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1KOSZ

open MvPolynomial P5P81K

/-- The Koszul `i`-chains of `Δ` over `k`: functions from the `i`-element vertex sets to the face ring. -/
abbrev KChain (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) (i : ℕ) : Type :=
  {T : Finset V // T.card = i} → FaceRing k Δ

/-- The Koszul differential `K_{i+1} → K_i`: `(Dk f)(S) = ∑_{v ∉ S} (-1)^{#{u ∈ S : u < v}} x_v f(S ∪ {v})`. -/
noncomputable def Dk (k : Type) [Field k] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V)) (i : ℕ) :
    KChain k Δ (i + 1) →ₗ[k] KChain k Δ i where
  toFun f S := ∑ v : V, if h : v ∉ S.1 then
      (-1 : FaceRing k Δ) ^ (S.1.filter (· < v)).card * cls k Δ (X v) *
        f ⟨insert v S.1, by rw [Finset.card_insert_of_notMem h, S.2]⟩ else 0
  map_add' f g := by
    funext S
    simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · simp
    · exact mul_smul_comm c _ _

/-- The chains of internal degree `j`: every coefficient lies in the degree-`(j - i)` piece of the face ring (zero for `j < i`). -/
noncomputable def gradedChain (k : Type) [Field k] {V : Type} (Δ : Finset (Finset V)) (i j : ℕ) : Submodule k (KChain k Δ i) :=
  if i ≤ j then Submodule.pi Set.univ (fun _ => piece k Δ (j - i)) else ⊥

/-- The degree-`j` cycles in homological degree `i`. -/
noncomputable def kCyc (k : Type) [Field k] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V)) :
    (i j : ℕ) → Submodule k (KChain k Δ i)
  | 0, j => gradedChain k Δ 0 j
  | i + 1, j => gradedChain k Δ (i + 1) j ⊓ LinearMap.ker (Dk k Δ i)

/-- The degree-`j` boundaries in homological degree `i`: the image of the degree-`j` chains of `K_{i+1}`. -/
noncomputable def kBnd (k : Type) [Field k] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V))
    (i j : ℕ) : Submodule k (KChain k Δ i) :=
  (gradedChain k Δ (i + 1) j).map (Dk k Δ i)

/-- The graded Betti number `β_{i,j}(k[Δ]) = dim_k H_i(K(x; k[Δ]))_j`, the dimension of cycles over boundaries in degree `j`. -/
noncomputable def kBetti (k : Type) [Field k] {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V))
    (i j : ℕ) : ℕ :=
  Module.finrank k (↥(kCyc k Δ i j) ⧸ (kBnd k Δ i j).comap (kCyc k Δ i j).subtype)

/-- The sanity statement of the objects. -/
def UNIT_P1KOSZO : Prop :=
  ∀ (k : Type) [Field k] (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V] (Δ : Finset (Finset V)),
    (∀ (i : ℕ) (f : KChain k Δ (i + 2)), Dk k Δ i (Dk k Δ (i + 1) f) = 0) ∧
    (∀ (i j : ℕ) (f : KChain k Δ (i + 1)), f ∈ gradedChain k Δ (i + 1) j → Dk k Δ i f ∈ gradedChain k Δ i j) ∧
    (F1.IsComplex Δ → ∅ ∈ Δ → kBetti k Δ 0 0 = 1)

end P1KOSZ

namespace HXP1KOSZOAux

open MvPolynomial P5P81K P1KOSZ

variable {k V : Type} [Field k] [Fintype V] [DecidableEq V] [LinearOrder V]
variable {Δ : Finset (Finset V)}

private theorem differential_apply (i : ℕ) (f : KChain k Δ (i + 1))
    (S : {T : Finset V // T.card = i}) :
    Dk k Δ i f S = ∑ v : V, if hv : v ∉ S.1 then
      (-1 : FaceRing k Δ) ^ (S.1.filter (· < v)).card * cls k Δ (X v) *
        f ⟨insert v S.1, by rw [Finset.card_insert_of_notMem hv, S.2]⟩ else 0 := rfl

omit [Fintype V] in
private theorem filter_card_insert {S : Finset V} {v w : V} (hv : v ∉ S) :
    ((insert v S).filter (· < w)).card =
      (S.filter (· < w)).card + (if v < w then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases h : v < w
  · have hnot : v ∉ S.filter (· < w) := fun hm => hv (Finset.mem_filter.1 hm).1
    rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem hnot]
  · simp only [ite_eq_right h, Nat.add_zero]

theorem differential_squared (i : ℕ) (f : KChain k Δ (i + 2)) :
    Dk k Δ i (Dk k Δ (i + 1) f) = 0 := by
  funext S
  let addPair (v w : V) (hv : v ∉ S.1) (hw : w ∉ insert v S.1) :
      {T : Finset V // T.card = i + 2} :=
    ⟨insert w (insert v S.1),
      by rw [Finset.card_insert_of_notMem hw, Finset.card_insert_of_notMem hv, S.2]⟩
  let term (v w : V) : FaceRing k Δ :=
    if hv : v ∉ S.1 then
      if hw : w ∉ insert v S.1 then
        (-1 : FaceRing k Δ) ^ (S.1.filter (· < v)).card * cls k Δ (X v) *
          ((-1 : FaceRing k Δ) ^ ((insert v S.1).filter (· < w)).card *
            cls k Δ (X w) * f (addPair v w hv hw))
      else 0
    else 0
  have expand :
      Dk k Δ i (Dk k Δ (i + 1) f) S = ∑ p ∈ Finset.univ ×ˢ Finset.univ, term p.1 p.2 := by
    rw [differential_apply, Finset.sum_product']
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∉ S.1
    · rw [dite_eq_left hv, differential_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∉ insert v S.1
      · simp only [term, dite_eq_left hv, dite_eq_left hw, addPair]
      · simp only [term, dite_eq_left hv, dite_eq_right hw, mul_zero]
    · simp only [term, dite_eq_right hv, Finset.sum_const_zero]
  have diagonal (v : V) : term v v = 0 := by
    by_cases hv : v ∈ S.1 <;> simp [term, hv]
  have cancel (v w : V) : term v w + term w v = 0 := by
    by_cases hv : v ∈ S.1
    · simp [term, hv, Finset.mem_insert]
    by_cases hw : w ∈ S.1
    · simp [term, hw, Finset.mem_insert]
    by_cases hvw : v = w
    · subst w
      simp only [diagonal, add_zero]
    have hw' : w ∉ insert v S.1 := by simp [Finset.mem_insert, Ne.symm hvw, hw]
    have hv' : v ∉ insert w S.1 := by simp [Finset.mem_insert, hvw, hv]
    have same : addPair w v hw hv' = addPair v w hv hw' :=
      Subtype.ext (Finset.insert_comm v w S.1)
    simp only [term, dite_eq_left hv, dite_eq_left hw, dite_eq_left hw', dite_eq_left hv', same]
    -- Of the two insertions, the one that adds the smaller vertex changes the sign.
    rw [filter_card_insert hv, filter_card_insert hw]
    rcases lt_or_gt_of_ne hvw with h | h <;>
      simp only [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le), Nat.add_zero, pow_succ] <;> ring
  change Dk k Δ i (Dk k Δ (i + 1) f) S = 0
  rw [expand]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ _
    exact cancel v w
  · rintro ⟨v, w⟩ _ hnonzero hfix
    have heq : w = v := congrArg Prod.fst hfix
    subst w
    exact hnonzero (diagonal v)
  · intro p _
    simp
  · intro p _
    rfl

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
private theorem cls_X_mul_mem_piece (d : ℕ) (v : V) (x : FaceRing k Δ)
    (hx : x ∈ piece k Δ d) : cls k Δ (X v) * x ∈ piece k Δ (d + 1) := by
  unfold piece at hx ⊢
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
  refine Submodule.mem_map.2 ⟨p * X v, ?_, ?_⟩
  · exact (mem_homogeneousSubmodule _ _).2
      (((mem_homogeneousSubmodule _ _).1 hp).mul (isHomogeneous_X k v))
  · change cls k Δ (p * X v) = cls k Δ (X v) * cls k Δ p
    rw [mul_comm p, map_mul]

theorem differential_mem_gradedChain (i j : ℕ) (f : KChain k Δ (i + 1))
    (hf : f ∈ gradedChain k Δ (i + 1) j) : Dk k Δ i f ∈ gradedChain k Δ i j := by
  by_cases hij : i + 1 ≤ j
  · have hi : i ≤ j := by omega
    rw [gradedChain, ite_eq_left hij, Submodule.mem_pi] at hf
    rw [gradedChain, ite_eq_left hi, Submodule.mem_pi]
    intro S _
    rw [differential_apply]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : v ∉ S.1
    · rw [dite_eq_left hv]
      let T : {T : Finset V // T.card = i + 1} :=
        ⟨insert v S.1, by rw [Finset.card_insert_of_notMem hv, S.2]⟩
      have hx : cls k Δ (X v) * f T ∈ piece k Δ (j - i) := by
        rw [show j - i = (j - (i + 1)) + 1 by omega]
        exact cls_X_mul_mem_piece _ v _ (hf T (Set.mem_univ _))
      rcases (neg_one_pow_eq_or (R := FaceRing k Δ) (S.1.filter (· < v)).card) with h | h
      · simpa only [h, one_mul] using hx
      · simpa only [h, neg_one_mul, neg_mul, one_mul] using (piece k Δ (j - i)).neg_mem hx
    · rw [dite_eq_right hv]
      exact Submodule.zero_mem _
  · have hf0 : f = 0 := by
      simpa only [gradedChain, ite_eq_right hij, Submodule.mem_bot] using hf
    rw [hf0, map_zero]
    exact Submodule.zero_mem _

omit [LinearOrder V] in
private theorem piece_zero_finrank (hΔ : F1.IsComplex Δ) (hEmpty : ∅ ∈ Δ) :
    Module.finrank k (piece k Δ 0) = 1 := by
  have hperm : ∀ s ∈ Δ, s.image (Equiv.refl V) ∈ Δ := by
    intro s hs
    simpa using hs
  obtain ⟨b, _⟩ := (unitProof_P5P81K V Δ (Equiv.refl V) hΔ hperm k).2
    (AlgHom.id k (FaceRing k Δ)) (fun _ => rfl) 0
  let : Unique (FaceMon Δ 0) :=
    { default := ⟨0, by simpa using hEmpty, (Finsupp.degree_eq_zero_iff _).2 rfl⟩
      uniq := fun a => Subtype.ext ((Finsupp.degree_eq_zero_iff a.1).1 a.2.2) }
  let : Fintype (FaceMon Δ 0) := Fintype.ofSubsingleton default
  rw [Module.finrank_eq_card_basis b, Fintype.card_unique]

theorem betti_zero_zero (hΔ : F1.IsComplex Δ) (hEmpty : ∅ ∈ Δ) :
    kBetti k Δ 0 0 = 1 := by
  have hBnd : kBnd k Δ 0 0 = ⊥ := by simp [kBnd, gradedChain]
  have hQuot : (kBnd k Δ 0 0).comap (kCyc k Δ 0 0).subtype = ⊥ := by
    rw [hBnd, Submodule.comap_bot, Submodule.ker_subtype]
  have hCyc (f : KChain k Δ 0) :
      f ∈ kCyc k Δ 0 0 ↔ ∀ S, f S ∈ piece k Δ 0 := by
    simp [kCyc, gradedChain, Submodule.mem_pi]
  let emptySet : {T : Finset V // T.card = 0} := ⟨∅, Finset.card_empty⟩
  let evalEmpty : (kCyc k Δ 0 0) ≃ₗ[k] piece k Δ 0 :=
    { toFun := fun f => ⟨f.1 emptySet, (hCyc f.1).1 f.2 emptySet⟩
      invFun := fun x => ⟨fun _ => x.1, (hCyc _).2 fun _ => x.2⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext S
        change f.1 emptySet = f.1 S
        have hS : S = emptySet := Subtype.ext (Finset.card_eq_zero.1 S.2)
        rw [hS]
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  unfold kBetti
  exact ((Submodule.quotEquivOfEqBot _ hQuot).trans evalEmpty).finrank_eq.trans
    (piece_zero_finrank hΔ hEmpty)

end HXP1KOSZOAux

theorem P1KOSZ.unitProof_P1KOSZO : P1KOSZ.UNIT_P1KOSZO := by
  intro k _ V _ _ _ Δ
  exact ⟨HXP1KOSZOAux.differential_squared, HXP1KOSZOAux.differential_mem_gradedChain,
    HXP1KOSZOAux.betti_zero_zero⟩
