/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.L3split

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace E4AB

open F16

/--  `W_M` is given by ANY
presentation: a finite Coxeter system `cs'` on an index type `B'` with a bicolouring `χ'`, and an injective
`e : B' → B` (its range is the set of nodes `M`) with the inherited matrix (`M' k l = M (e k) (e l)`) and the
restricted colouring (`χ'.colour k = χ.colour (e k)`, i.e. `M = (J ∩ M) ⊔ (J' ∩ M)`); the space `V_M` is the image of
`Finsupp.mapDomain e`.  (a) The labels of `W_M` (`aPos cs'`, carried to `V` by `e`) are the labels `b` of `W` with
`b_k = 0` for every node `k ∉ M`.

Source. Lemma 9.4 of "Cluster parking functions and the doubled cluster fan".

Hand proof. Let `e` be an injective map of the nodes of `W'` to the nodes of `W` that keeps the Coxeter matrix and the colours. Induction on the number of the nodes of `W` that are not in the image.
If `e` is a bijection, it is a relabelling. The products of the simple reflections of one colour, and so the rotation of the labels, commute with it; it takes simple roots to simple roots. So it keeps the
labels and the compatibility, which is defined by iterating the rotation until one label is a negative simple root.
If a node `i` is not in the image, let `K` be the set of the other nodes. The labels of `W_K` are the labels of `W` with the coordinate zero at `i`, and two such labels are compatible for `W` if and only
if they are compatible for `W_K`: this is the restriction to a parabolic subgroup with one node less. The induction hypothesis for `W'` and `W_K` gives the claim.

Fidelity. The subsystem is given by an injective map `e` of node sets that keeps matrix and colours, instead of a subset of nodes; no irreducibility is assumed. The first clause, that the labels of `W'` are
exactly the labels of `W` with zero coordinates outside the image, is stated together with the equivalence of the two compatibilities. -/
def UNIT_E4AB : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs)
    (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    (∀ b : B →₀ ℝ, (∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ↔
        (b ∈ aPos cs ∧ ∀ k : B, (∀ k' : B', e k' ≠ k) → b k = 0)) ∧
    (∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        (Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b'))

end E4AB

namespace HXE4ABAux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The geometric representation of a product. -/
theorem gr_mul (cs : CoxeterSystem M W) (x y : W) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (x * y) v =
      F16.CoxeterSystem.geometricRepresentation cs x (F16.CoxeterSystem.geometricRepresentation cs y v) := by
  rw [map_mul]; rfl

/-- For a bijective relabelling `e`, `c_t` commutes with `e_*`. -/
theorem prod_bij [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Bijective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (t : Bool) (v : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod t) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod t) v) := by
  classical
  rw [F49.BaseApi.prod_mapDomain cs χ cs' χ' e he.1 hM hc t v, Finset.sum_eq_zero, sub_zero]
  intro l hl
  obtain ⟨k, hk⟩ := he.2 l
  exact absurd hk ((Finset.mem_filter.1 hl).2.2 k)

/-- For a bijective relabelling `e`, `R` commutes with `e_*`. -/
theorem rphi_bij [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Bijective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (v : B' →₀ ℝ) :
    Rphi χ (Finsupp.mapDomain e v) = Finsupp.mapDomain e (Rphi χ' v) := by
  classical
  have h1 : (∃ i, χ.colour i = false ∧ Finsupp.mapDomain e v = simpleRoot i) ↔
      (∃ i, χ'.colour i = false ∧ v = simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, hv⟩
      obtain ⟨i', rfl, hv'⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_simpleRoot_iff he.1 v i).1 hv
      exact ⟨i', by rw [hc]; exact hi, hv'⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, by rw [← hc]; exact hi, F49.ProdApiAuxBlock.mapDomain_simpleRoot e i⟩
  have h2 : (∃ i, χ.colour i = true ∧ Finsupp.mapDomain e v = -simpleRoot i) ↔
      (∃ i, χ'.colour i = true ∧ v = -simpleRoot i) := by
    constructor
    · rintro ⟨i, hi, hv⟩
      obtain ⟨i', rfl, hv'⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he.1 v i).1 hv
      exact ⟨i', by rw [hc]; exact hi, hv'⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e i, by rw [← hc]; exact hi, F49.ProdApiAuxBlock.mapDomain_neg_simpleRoot e i⟩
  unfold Rphi
  by_cases c1 : ∃ i, χ'.colour i = false ∧ v = simpleRoot i
  · rw [if_pos (h1.2 c1), if_pos c1, F49.ProdApiAuxBlock.mapDomain_neg']
  · rw [if_neg (fun h => c1 (h1.1 h)), if_neg c1]
    by_cases c2 : ∃ i, χ'.colour i = true ∧ v = -simpleRoot i
    · rw [if_pos (h2.2 c2), if_pos c2, F49.ProdApiAuxBlock.mapDomain_neg']
    · rw [if_neg (fun h => c2 (h2.1 h)), if_neg c2, gr_mul, gr_mul, prod_bij cs χ cs' χ' e he hM hc false,
        prod_bij cs χ cs' χ' e he hM hc true]

theorem rphi_iter_bij [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Bijective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (n : ℕ) (v : B' →₀ ℝ) :
    (Rphi χ)^[n] (Finsupp.mapDomain e v) = Finsupp.mapDomain e ((Rphi χ')^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rphi_bij cs χ cs' χ' e he hM hc, ih]

/-- The base case: a bijective relabelling keeps the labels and compatibility. -/
theorem base [Fintype B] [Finite W] {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Bijective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    (∀ b : B →₀ ℝ, (∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ↔
        (b ∈ aPos cs ∧ ∀ k : B, (∀ k' : B', e k' ≠ k) → b k = 0)) ∧
    (∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        (Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b')) := by
  classical
  let E := Equiv.ofBijective e he
  have hEs : ∀ k, e (E.symm k) = k := fun k => E.apply_symm_apply k
  refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b', hb', rfl⟩
    refine ⟨F49.BaseApi.mapDomain_mem_aPos cs cs' e hM b' hb', fun k hk => absurd (hEs k) (hk _)⟩
  · rintro ⟨hb, -⟩
    have hMs : ∀ k l, M k l = M' (E.symm k) (E.symm l) := by
      intro k l; rw [hM, hEs, hEs]
    refine ⟨Finsupp.mapDomain E.symm b, F49.BaseApi.mapDomain_mem_aPos cs' cs E.symm hMs b hb, ?_⟩
    rw [← Finsupp.mapDomain_comp]
    have : e ∘ E.symm = id := funext hEs
    rw [this, Finsupp.mapDomain_id]
  · intro a' _ b' _
    unfold Compat
    simp only [rphi_iter_bij cs χ cs' χ' e he hM hc]
    constructor
    · rintro ⟨n, i, h1, h2⟩
      obtain ⟨i', rfl, h1'⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff he.1 _ i).1 h1
      exact ⟨n, i', h1', by rwa [Finsupp.mapDomain_apply_of_injective he.1] at h2⟩
    · rintro ⟨n, i, h1, h2⟩
      refine ⟨n, e i, by rw [h1, F49.ProdApiAuxBlock.mapDomain_neg_simpleRoot], ?_⟩
      rwa [Finsupp.mapDomain_apply_of_injective he.1]

/-- The restricted system on `B - {i}`. -/
noncomputable def resColour [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) :
    Bicolouring (F13.restrictMatrix M {k | k ≠ i}).toCoxeterSystem where
  colour k := χ.colour k.1
  comm a b h := by
    have hc := χ.comm a.1 b.1 h
    apply F13.Para.psi_injective cs {k | k ≠ i}
    rw [map_mul, map_mul, F13.Para.psi_simple, F13.Para.psi_simple]
    exact hc

/-- The statement for `card B ≤ card B' + n`, by induction on `n`. -/
theorem main (n : ℕ) : ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (B' W' : Type) [Fintype B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B), Function.Injective e →
    (∀ k l, M' k l = M (e k) (e l)) → (∀ k, χ'.colour k = χ.colour (e k)) →
    Fintype.card B ≤ Fintype.card B' + n →
    (∀ b : B →₀ ℝ, (∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ↔
        (b ∈ aPos cs ∧ ∀ k : B, (∀ k' : B', e k' ≠ k) → b k = 0)) ∧
    (∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        (Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b')) := by
  classical
  induction n with
  | zero =>
    intro B W _ M _ _ cs χ B' W' _ M' _ _ cs' χ' e he hM hc hcard
    have hbij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).2 ⟨he, le_antisymm (Fintype.card_le_of_injective e he) (by omega)⟩
    exact base cs χ cs' χ' e hbij hM hc
  | succ n ih =>
    intro B W _ M _ _ cs χ B' W' _ M' _ _ cs' χ' e he hM hc hcard
    by_cases hs : Function.Surjective e
    · exact base cs χ cs' χ' e ⟨he, hs⟩ hM hc
    obtain ⟨i, hi⟩ : ∃ i, ∀ k', e k' ≠ i := by
      by_contra h; push_neg at h; exact hs h
    let K : Set B := {k | k ≠ i}
    haveI : Finite (F13.restrictMatrix M K).Group :=
      Finite.of_injective _ (F13.Para.psi_injective cs K)
    let csK := (F13.restrictMatrix M K).toCoxeterSystem
    let χK : Bicolouring csK := resColour cs χ i
    let eK : B' → K := fun k => ⟨e k, hi k⟩
    have heK : Function.Injective eK := fun a b h => he (congrArg Subtype.val h)
    have hval : e = Subtype.val ∘ eK := rfl
    have hcardK : Fintype.card K < Fintype.card B := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      rintro hsur; obtain ⟨k, hk⟩ := hsur i; exact k.2 hk
    have hcK : Fintype.card K ≤ Fintype.card B' + n := by omega
    obtain ⟨L1, -, L3⟩ := F49.link_neg_restrict cs χ i csK χK Subtype.val Subtype.val_injective
      (fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩) (fun _ _ => rfl) (fun _ => rfl)
    obtain ⟨I1, I2⟩ := ih K _ (F13.restrictMatrix M K) csK χK B' W' M' cs' χ' eK heK hM hc hcK
    refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨b', hb', rfl⟩
      refine ⟨F49.BaseApi.mapDomain_mem_aPos cs cs' e hM b' hb', fun k hk => ?_⟩
      exact Finsupp.mapDomain_of_notMem_range b' k (by rintro ⟨k', rfl⟩; exact hk k' rfl)
    · rintro ⟨hb, hz⟩
      obtain ⟨bK, hbK, rfl⟩ := (L1 b hb).1 (hz i hi)
      have hzK : ∀ k : K, (∀ k', eK k' ≠ k) → bK k = 0 := by
        intro k hk
        have := hz k.1 (fun k' h => hk k' (Subtype.ext h))
        rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at this
      obtain ⟨b', hb', hb'e⟩ := (I1 bK).2 ⟨hbK, hzK⟩
      exact ⟨b', hb', by rw [hval, Finsupp.mapDomain_comp, hb'e]⟩
    · intro a' ha' b' hb'
      rw [hval, Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]
      rw [L3 _ (F49.BaseApi.mapDomain_mem_aPos csK cs' eK hM a' ha')
        _ (F49.BaseApi.mapDomain_mem_aPos csK cs' eK hM b' hb')]
      exact I2 a' ha' b' hb'

end HXE4ABAux

theorem E4AB.unitProof_E4AB : E4AB.UNIT_E4AB := by
  intro B W _ M _ _ cs χ B' W' _ M' _ _ cs' χ' e he hM hc
  exact HXE4ABAux.main (Fintype.card B) B W M cs χ B' W' M' cs' χ' e he hM hc (by omega)
