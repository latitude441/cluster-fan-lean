/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base052.Basic
public import Library.Base052.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F52

namespace LpApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

section LocalFacts

/-- `R S R = S` on `Φ_{≥-1}` (from `S S = 1` and `S R S R = 1`). -/
theorem rsr_aux (Q : CoxFactor) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    Rphi Q.chi (Sphi Q.chi (Rphi Q.chi x)) = Sphi Q.chi x := by
  have h1 := F47.Shared.sr_sr Q.cs Q.chi hx
  have hy : Rphi Q.chi (Sphi Q.chi (Rphi Q.chi x)) ∈ aPos Q.cs :=
    F47.Shared.rphi_mem_aPos Q.cs Q.chi
      (F47.Shared.sphi_mem_aPos Q.cs Q.chi (F47.Shared.rphi_mem_aPos Q.cs Q.chi hx))
  have h2 := F47.Shared.sphi_sphi Q.cs Q.chi hy
  rw [h1] at h2
  exact h2.symm

theorem rsr_iter (Q : CoxFactor) (k : ℕ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[k] (Sphi Q.chi ((Rphi Q.chi)^[k] a)) = Sphi Q.chi a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 : (Rphi Q.chi)^[k + 1] a = Rphi Q.chi ((Rphi Q.chi)^[k] a) :=
      Function.iterate_succ_apply' _ _ _
    have e2 : ∀ z, (Rphi Q.chi)^[k + 1] z = (Rphi Q.chi)^[k] (Rphi Q.chi z) :=
      fun z => Function.iterate_succ_apply _ _ _
    have hk : (Rphi Q.chi)^[k] a ∈ aPos Q.cs := by
      clear ih e1 e2
      induction k with
      | zero => exact ha
      | succ k ih' =>
        rw [Function.iterate_succ_apply']
        exact F47.Shared.rphi_mem_aPos Q.cs Q.chi ih'
    rw [e1, e2, rsr_aux Q hk]
    exact ih

theorem neg_longest_map (Q : CoxFactor) (a : Q.B →₀ ℝ) :
    -(F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) a) =
      Finsupp.mapDomain (Shared.oppPerm Q) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, neg_add, Finsupp.mapDomain_add, hf, hg]
  | single i c =>
    have h1 : (Finsupp.single i c : Q.B →₀ ℝ) = c • simpleRoot i := (Finsupp.smul_single_one i c).symm
    have h2 : F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs Set.univ) (simpleRoot i) =
        -simpleRoot (F16.opp Q.cs Set.univ i) := F9.longest_simpleRoot Q.cs i
    rw [h1, map_smul, h2, smul_neg, neg_neg, Finsupp.mapDomain_smul, F47.Shared.mapDomain_simpleRoot]
    rfl

theorem opp_colDiag_even (Q : CoxFactor) (heven : Even Q.chi.order) : IsColDiag Q (Shared.oppPerm Q) :=
  ⟨Shared.oppPerm_matrix Q, fun i => (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).1.1 heven i⟩

end LocalFacts

section DihAlg

/-- `g` acts on `Φ_{≥-1}(Q)` as an element of `Dih(Q) = {R^k, S R^k}` (the shape of the factorisations of `thm_lp`). -/
def IsDih (Q : CoxFactor) (g : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)) : Prop :=
  ∃ (k : ℕ) (s : Bool), ∀ a ∈ aPos Q.cs, g a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] a)

/-- `R^k` maps `Φ_{≥-1}` into itself. -/
theorem rphi_iter_mem (Q : CoxFactor) (k : ℕ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[k] a ∈ aPos Q.cs := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact F47.Shared.rphi_mem_aPos Q.cs Q.chi ih

theorem rphi_period (Q : CoxFactor) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[Q.chi.order + 2] a = a :=
  (F47.rot_order_gamma Q.cs Q.chi (Shared.l1_47 Q)).1 a ha

/-- `R^{(h+2) q} = 1` on `Φ_{≥-1}`. -/
theorem rphi_period_mul (Q : CoxFactor) (q : ℕ) {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    (Rphi Q.chi)^[(Q.chi.order + 2) * q] a = a := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, rphi_period Q ha, ih]

/-- `R^j S = S R^{(h+2) j - j}` on `Φ_{≥-1}` (from `R^j S R^j = S` and the period). -/
theorem rphi_iter_sphi (Q : CoxFactor) (j : ℕ) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    (Rphi Q.chi)^[j] (Sphi Q.chi x) =
      Sphi Q.chi ((Rphi Q.chi)^[(Q.chi.order + 2) * j - j] x) := by
  have hz := rphi_iter_mem Q ((Q.chi.order + 2) * j - j) hx
  have h1 := rsr_iter Q j hz
  have hle : j ≤ (Q.chi.order + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : (Rphi Q.chi)^[j] ((Rphi Q.chi)^[(Q.chi.order + 2) * j - j] x) = x := by
    rw [← Function.iterate_add_apply, show j + ((Q.chi.order + 2) * j - j) = (Q.chi.order + 2) * j by omega]
    exact rphi_period_mul Q j hx
  rw [h2] at h1
  exact h1

/-- `S` maps `Φ_{≥-1}` into itself (restated for factors). -/
theorem sphi_mem (Q : CoxFactor) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Sphi Q.chi x ∈ aPos Q.cs :=
  F47.Shared.sphi_mem_aPos Q.cs Q.chi hx

/-- `S S = 1` on `Φ_{≥-1}` (restated for factors). -/
theorem sphi_sphi' (Q : CoxFactor) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Sphi Q.chi (Sphi Q.chi x) = x :=
  F47.Shared.sphi_sphi Q.cs Q.chi hx

/-- `Dih(Q)` is closed under composition (on `Φ_{≥-1}`). -/
theorem isDih_comp (Q : CoxFactor) {g1 g2 : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} (h1 : IsDih Q g1) (h2 : IsDih Q g2) :
    IsDih Q (g1 ∘ g2) := by
  obtain ⟨k1, s1, h1⟩ := h1
  obtain ⟨k2, s2, h2⟩ := h2
  cases s1 <;> cases s2
  · refine ⟨k1 + k2, false, fun a ha => ?_⟩
    have e2 := h2 a ha
    simp only [Bool.false_eq_true, ite_false, id] at e2
    simp only [Function.comp, e2, Bool.false_eq_true, ite_false, id]
    rw [h1 _ (rphi_iter_mem Q k2 ha)]
    simp only [Bool.false_eq_true, ite_false, id]
    rw [← Function.iterate_add_apply]
  · refine ⟨(Q.chi.order + 2) * k1 - k1 + k2, true, fun a ha => ?_⟩
    have e2 := h2 a ha
    simp only [ite_true, id] at e2
    simp only [Function.comp, e2]
    rw [h1 _ (sphi_mem Q (rphi_iter_mem Q k2 ha))]
    simp only [Bool.false_eq_true, ite_false, id, ite_true]
    rw [rphi_iter_sphi Q k1 (rphi_iter_mem Q k2 ha), ← Function.iterate_add_apply]
  · refine ⟨k1 + k2, true, fun a ha => ?_⟩
    have e2 := h2 a ha
    simp only [Bool.false_eq_true, ite_false, id] at e2
    simp only [Function.comp, e2, Bool.false_eq_true, ite_false, id, ite_true]
    rw [h1 _ (rphi_iter_mem Q k2 ha)]
    simp only [ite_true]
    rw [← Function.iterate_add_apply]
  · refine ⟨(Q.chi.order + 2) * k1 - k1 + k2, false, fun a ha => ?_⟩
    have e2 := h2 a ha
    simp only [ite_true, id] at e2
    simp only [Function.comp, e2]
    rw [h1 _ (sphi_mem Q (rphi_iter_mem Q k2 ha))]
    simp only [ite_true, Bool.false_eq_true, ite_false, id]
    rw [rphi_iter_sphi Q k1 (rphi_iter_mem Q k2 ha),
      sphi_sphi' Q (rphi_iter_mem Q _ (rphi_iter_mem Q k2 ha)), ← Function.iterate_add_apply]

/-- `S^s R^k` has a left inverse inside `Dih(Q)` (on `Φ_{≥-1}`). -/
theorem isDih_inv (Q : CoxFactor) (k : ℕ) (s : Bool) :
    ∃ g' : (Q.B →₀ ℝ) → (Q.B →₀ ℝ), IsDih Q g' ∧ ∀ a ∈ aPos Q.cs,
      g' ((if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] a)) = a := by
  have hle : k ≤ (Q.chi.order + 2) * k := Nat.le_mul_of_pos_left k (by omega)
  have hsum : ((Q.chi.order + 2) * k - k) + k = (Q.chi.order + 2) * k := by omega
  cases s
  · refine ⟨(Rphi Q.chi)^[(Q.chi.order + 2) * k - k], ⟨(Q.chi.order + 2) * k - k, false, fun a _ => rfl⟩, ?_⟩
    intro a ha
    simp only [Bool.false_eq_true, ite_false, id]
    rw [← Function.iterate_add_apply, hsum]
    exact rphi_period_mul Q k ha
  · refine ⟨fun x => (Rphi Q.chi)^[(Q.chi.order + 2) * k - k] (Sphi Q.chi x),
      ⟨(Q.chi.order + 2) * ((Q.chi.order + 2) * k - k) - ((Q.chi.order + 2) * k - k), true,
        fun a ha => ?_⟩, ?_⟩
    · simp only [ite_true]
      exact rphi_iter_sphi Q _ ha
    · intro a ha
      simp only [ite_true]
      rw [sphi_sphi' Q (rphi_iter_mem Q k ha), ← Function.iterate_add_apply, hsum]
      exact rphi_period_mul Q k ha

end DihAlg

section PermAlg

/-- A permutation of the index set is determined by `mapDomain` on `Φ_{≥-1}` (read off at the roots `-α_i`). -/
theorem perm_eq_of_mapDomain_eq (Q : CoxFactor) {E E' : Equiv.Perm Q.B}
    (h : ∀ a ∈ aPos Q.cs, Finsupp.mapDomain E a = Finsupp.mapDomain E' a) : E = E' := by
  refine Equiv.ext fun i => ?_
  have h1 := h (-simpleRoot i) (F47.Shared.neg_simpleRoot_mem_aPos' Q.cs i)
  rw [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot,
    F47.Shared.mapDomain_simpleRoot] at h1
  exact F44.Vert.simpleRoot_injective (neg_injective h1)

theorem mapDomain_mem_aPos (Q : CoxFactor) (E : Equiv.Perm Q.B)
    (hE : ∀ i i', Q.M (E i) (E i') = Q.M i i') {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    Finsupp.mapDomain E a ∈ aPos Q.cs := by
  have h := F20.L0Api.thetaV_mem_aPos Q.cs E hE ha
  rwa [F47.Shared.thetaV_eq_mapDomain] at h

/-- `mapDomain (E * E') = mapDomain E ∘ mapDomain E'`. -/
theorem mapDomain_perm_mul {X : Type} (E E' : Equiv.Perm X) (a : X →₀ ℝ) :
    Finsupp.mapDomain (E * E') a = Finsupp.mapDomain E (Finsupp.mapDomain E' a) := by
  rw [← Finsupp.mapDomain_comp]
  rfl

/-- `mapDomain E⁻¹ (mapDomain E a) = a`. -/
theorem mapDomain_perm_inv_apply {X : Type} (E : Equiv.Perm X) (a : X →₀ ℝ) :
    Finsupp.mapDomain ((E⁻¹ : Equiv.Perm X) : X → X) (Finsupp.mapDomain E a) = a := by
  have h := mapDomain_perm_mul E⁻¹ E a
  rw [inv_mul_cancel] at h
  rw [← h]
  exact Finsupp.mapDomain_id

/-- A colour-preserving diagram automorphism commutes with `S` on `V`. -/
theorem mapDomain_sphi (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (a : Q.B →₀ ℝ) :
    Finsupp.mapDomain D (Sphi Q.chi a) = Sphi Q.chi (Finsupp.mapDomain D a) :=
  F47.Shared.l0_sphi Q.cs Q.chi D hD.1 hD.2 a

/-- A colour-preserving diagram automorphism commutes with `R^k` on `V`. -/
theorem mapDomain_rphi_iter (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (k : ℕ)
    (a : Q.B →₀ ℝ) :
    Finsupp.mapDomain D ((Rphi Q.chi)^[k] a) = (Rphi Q.chi)^[k] (Finsupp.mapDomain D a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      F47.Shared.l0_rphi Q.cs Q.chi D hD.1 hD.2, ih]

/-- The inverse of a colour-preserving diagram automorphism is one. -/
theorem isColDiag_inv (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) : IsColDiag Q D⁻¹ := by
  refine ⟨fun i i' => ?_, fun i => ?_⟩
  · have h := hD.1 (D⁻¹ i) (D⁻¹ i')
    have e1 : D (D⁻¹ i) = i := D.apply_symm_apply i
    have e2 : D (D⁻¹ i') = i' := D.apply_symm_apply i'
    rw [e1, e2] at h
    exact h.symm
  · have h := hD.2 (D⁻¹ i)
    have e1 : D (D⁻¹ i) = i := D.apply_symm_apply i
    rw [e1] at h
    exact h.symm

/-- Colour-preserving diagram automorphisms are closed under products. -/
theorem isColDiag_mul (Q : CoxFactor) {D E : Equiv.Perm Q.B} (hD : IsColDiag Q D) (hE : IsColDiag Q E) :
    IsColDiag Q (D * E) := by
  refine ⟨fun i i' => ?_, fun i => ?_⟩
  · show Q.M (D (E i)) (D (E i')) = Q.M i i'
    rw [hD.1, hE.1]
  · show Q.chi.colour (D (E i)) = Q.chi.colour i
    rw [hD.2, hE.2]

end PermAlg

section E1a

def HE1a : Prop :=
  ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a)

/-- `Dih ∩ Diag = {1, ι}` on a factor: a matrix-preserving `E` that agrees with a `Dih` element on `Φ_{≥-1}` is `1` or
`ι` (the named hypothesis `hE1a` at the factor, then the roots `-α_i`). -/
theorem e1a_consequence (hE1a : HE1a) (Q : CoxFactor) {E : Equiv.Perm Q.B}
    (hE : ∀ i i', Q.M (E i) (E i') = Q.M i i') {g : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} (hg : IsDih Q g)
    (heq : ∀ a ∈ aPos Q.cs, g a = Finsupp.mapDomain E a) : E = 1 ∨ E = Shared.oppPerm Q := by
  obtain ⟨k, s, hks⟩ := hg
  have h := hE1a Q.cs Q.irr Q.chi E hE k s (fun a ha => by rw [← heq a ha, hks a ha])
  rcases h with h | h
  · left
    refine perm_eq_of_mapDomain_eq Q (fun a ha => ?_)
    rw [h a ha]
    have : Finsupp.mapDomain (1 : Equiv.Perm Q.B) a = a := Finsupp.mapDomain_id
    exact this.symm
  · right
    refine perm_eq_of_mapDomain_eq Q (fun a ha => ?_)
    rw [h a ha, neg_longest_map Q a]

end E1a

section Hyps

open Classical in

def HISO : Prop :=
  ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs') (F' : (B' →₀ ℝ) → (B' →₀ ℝ))
      (hF' : Set.BijOn F' (aPos cs' : Set (B' →₀ ℝ)) (aPos cs' : Set (B' →₀ ℝ)))
      (hface' : ∀ f : Finset (B' →₀ ℝ), f ⊆ aPos cs' → (f ∈ gammaC χ' ↔ f.image F' ∈ gammaC χ')),
      ∃ δ : B' ≃ B', (∀ i j, M' (δ i) (δ j) = M' i j) ∧ ∃ (k : ℕ) (s : Bool),
        ∀ a ∈ aPos cs', F' a = (if s then Sphi χ' else id) ((Rphi χ')^[k] (Finsupp.mapDomain δ a))

def HNJ : Prop :=
  ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (Q' : CoxFactor) (e' : Q'.B → B')
      (he' : Function.Injective e') (hM' : ∀ i i', Q'.M i i' = M' (e' i) (e' i')) (hrank' : 2 ≤ Fintype.card Q'.B)
      (heven' : Even Q'.chi.order) (ν : W') (D' : Equiv.Perm Q'.B)
      (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' ν (simpleRoot (e' i)) = simpleRoot (e' (D' i))),
      ∀ i, Q'.chi.colour (D' i) = Q'.chi.colour i

def HMAX : Prop :=
  ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (k j : B'),
      (∃ q : W', (F16.parabolic cs' {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs' {j}ᶜ) ↔
        (j = k ∨ j = F16.opp cs' Set.univ k)

open Classical in

def HXW : Prop :=
  ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (hrank' : 2 ≤ Fintype.card B') (χ' : Bicolouring cs'),
      (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' a))) ∧
        (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false * χ'.prod true * χ'.prod false) (xv χ' a))) ∧
        (∀ i j, χ'.colour i = true →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j) (xv χ' (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
        (∀ i j, χ'.colour i = false →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j)
              (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' (-simpleRoot i))) =
            if j = i then 1 / 2 else 0) ∧
        (∀ (i : B') (w : W'),
          F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (-simpleRoot i)) = xv χ' (-simpleRoot i) ↔
            (if χ'.colour i then w else χ'.prod false * w * χ'.prod false) ∈ F16.parabolic cs' {i}ᶜ) ∧
        ∀ a ∈ aPos cs',
          (∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Sphi χ' a)) = xv χ' (Sphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a) ∧
          ∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Rphi χ' a)) = xv χ' (Rphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a

end Hyps

section Colours

/-- ELV 4.5 (3), item 1: a matrix-preserving permutation of the connected bicoloured diagram of `Q` either preserves every
colour or reverses every colour (the colour agreement `c (δ i) = c i` is constant along the edges). -/
theorem colour_dichotomy (Q : CoxFactor) {δ : Equiv.Perm Q.B}
    (hδ : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') :
    (∀ i, Q.chi.colour (δ i) = Q.chi.colour i) ∨ (∀ i, Q.chi.colour (δ i) ≠ Q.chi.colour i) := by
  have hadj : ∀ i i', (coxeterGraph Q.M).Adj i i' →
      (Q.chi.colour (δ i) = Q.chi.colour i ↔ Q.chi.colour (δ i') = Q.chi.colour i') := by
    intro i i' h
    have h' : (coxeterGraph Q.M).Adj (δ i) (δ i') := by
      unfold coxeterGraph at h ⊢
      rw [SimpleGraph.fromRel_adj] at h ⊢
      obtain ⟨hne, hr⟩ := h
      refine ⟨fun e => hne (δ.injective e), ?_⟩
      rcases hr with hr | hr
      · left
        rw [hδ]
        exact hr
      · right
        rw [hδ]
        exact hr
    have c1 := F16.Glue.colour_ne_of_adj Q.chi h
    have c2 := F16.Glue.colour_ne_of_adj Q.chi h'
    revert c1 c2
    generalize Q.chi.colour i = x
    generalize Q.chi.colour i' = y
    generalize Q.chi.colour (δ i) = z
    generalize Q.chi.colour (δ i') = w
    revert x y z w
    decide
  have hreach : ∀ i i', (coxeterGraph Q.M).Reachable i i' →
      (Q.chi.colour (δ i) = Q.chi.colour i ↔ Q.chi.colour (δ i') = Q.chi.colour i') := by
    intro i i' hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact Iff.rfl
    | cons hadj' w ih => exact (hadj _ _ hadj').trans ih
  obtain ⟨i0⟩ := Q.irr.1
  by_cases h0 : Q.chi.colour (δ i0) = Q.chi.colour i0
  · left
    intro i
    exact (hreach i0 i (Q.irr.2.preconnected i0 i)).1 h0
  · right
    intro i hi
    exact h0 ((hreach i0 i (Q.irr.2.preconnected i0 i)).2 hi)

end Colours

section OddOpp

/-- `x * (y * x)^t = (x * y)^t * x`. -/
theorem mul_pow_mul_aux {G : Type*} [Monoid G] (x y : G) (t : ℕ) : x * (y * x) ^ t = (x * y) ^ t * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc x * (y * x) ^ (t + 1) = (x * y) * (x * (y * x) ^ t) := by
          rw [pow_succ']
          simp only [mul_assoc]
      _ = (x * y) * ((x * y) ^ t * x) := by rw [ih]
      _ = (x * y) ^ (t + 1) * x := by
          rw [pow_succ']
          simp only [mul_assoc]

/-- `altProd x y (2 t + 1) = (x y)^t x`. -/
theorem altProd_odd {G : Type*} [Monoid G] (x y : G) (t : ℕ) :
    F16.altProd x y (2 * t + 1) = (x * y) ^ t * x := by
  induction t with
  | zero =>
    have h0 : F16.altProd x y (2 * 0 + 1) = x := by
      show x * (1 : G) = x
      exact mul_one x
    rw [h0]
    simp
  | succ t ih =>
    have h1 : F16.altProd x y (2 * (t + 1) + 1) = x * (y * F16.altProd x y (2 * t + 1)) := rfl
    rw [h1, ih, pow_succ']
    simp only [mul_assoc]

/-- for `h` odd, `ι = S R^{(h+3)/2}` on `Φ_{≥-1}`; so `ι ∈ Dih ∩ Diag`, which the
named hypothesis `hE1a` does not state (it gives only `⊆ {1, ι}`).  Proof: write `h = 2 t + 1`, `m = t + 2`; at level `h + 1` (`a = -α_k`, `k` black) `R^m a = σ(c^t) a` lies on
level `0`, which `S` fixes, and `w₀ = c^t c_b`, `σ(c_b) α_k = -α_k`. -/
theorem opp_eq_dih_odd (Q : CoxFactor) (hodd : Odd Q.chi.order) :
    ∀ a ∈ aPos Q.cs, Sphi Q.chi ((Rphi Q.chi)^[Q.chi.order / 2 + 2] a) =
      Finsupp.mapDomain (Shared.oppPerm Q) a := by
  intro a ha
  obtain ⟨t, ht⟩ := hodd
  have hL := Shared.l1_47 Q
  obtain ⟨i, ⟨hi, hai⟩, -⟩ := hL.2.1 a ha
  have hm : Q.chi.order / 2 + 2 = t + 2 := by omega
  rw [hm, ← neg_longest_map Q a]
  have hAW : Q.chi.AWWord :=
    (F16.Glue.awWord_iff_F9 Q.chi).2 (F9.lemmaAW_word Q.cs Q.irr (F16.Glue.toF9 Q.chi))
  have hw1 : F16.longest Q.cs Set.univ = (Q.chi.prod true * Q.chi.prod false) ^ t * Q.chi.prod true := by
    rw [← altProd_odd, ← ht]
    exact hAW.1.symm
  have hw2 : F16.longest Q.cs Set.univ = (Q.chi.prod false * Q.chi.prod true) ^ t * Q.chi.prod false := by
    rw [← altProd_odd, ← ht]
    exact hAW.2.symm
  have hbb : Q.chi.prod true * Q.chi.prod true = 1 :=
    F20.Glue.prod_mul_self Q.cs (F20.Glue.ofF16 Q.chi) true
  by_cases hih : i ≤ Q.chi.order
  · -- a level `i ≤ h`
    have hq : (i + 2 * (t + 2)) / (Q.chi.order + 2) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hiter := (F47.HalfApi.iterate_eq Q.cs Q.chi hL hi hai (t + 2)).2
    rw [hq, pow_one, neg_one_smul, show t + 2 - 1 = t + 1 by omega] at hiter
    have hlev := F47.Shared.lev_iterate Q.cs Q.chi hL hi hai (t + 2)
    have hmod : (i + 2 * (t + 2)) % (Q.chi.order + 2) = i + 1 := by
      rw [show i + 2 * (t + 2) = (i + 1) + (Q.chi.order + 2) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hlev
    have hnot : (Rphi Q.chi)^[t + 2] a ∉ lev Q.chi 0 := by
      intro h0
      have := F47.Shared.lev_unique Q.cs Q.chi hL (by omega : i + 1 ≤ Q.chi.order + 1)
        (by omega : 0 ≤ Q.chi.order + 1) hlev h0
      omega
    have hgroup : Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false) ^ (t + 1) =
        F16.longest Q.cs Set.univ := by
      rw [hw2, pow_succ']
      calc Q.chi.prod true * (Q.chi.prod true * Q.chi.prod false *
            (Q.chi.prod true * Q.chi.prod false) ^ t)
          = (Q.chi.prod true * Q.chi.prod true) * Q.chi.prod false *
            (Q.chi.prod true * Q.chi.prod false) ^ t := by simp only [mul_assoc]
        _ = Q.chi.prod false * (Q.chi.prod true * Q.chi.prod false) ^ t := by rw [hbb, one_mul]
        _ = (Q.chi.prod false * Q.chi.prod true) ^ t * Q.chi.prod false := mul_pow_mul_aux _ _ t
    rw [F47.Shared.sphi_of_not_mem_lev_zero Q.chi hnot, hiter, map_neg, neg_inj,
      ← F16.Glue.geometricRepresentation_mul_apply, hgroup]
  · -- the top level `h + 1`
    have hi' : i = Q.chi.order + 1 := by omega
    subst hi'
    have hq : (Q.chi.order + 1 + 2 * (t + 2)) / (Q.chi.order + 2) = 2 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hiter := (F47.HalfApi.iterate_eq Q.cs Q.chi hL hi hai (t + 2)).2
    rw [hq, show t + 2 - 2 = t by omega] at hiter
    have hlev := F47.Shared.lev_iterate Q.cs Q.chi hL hi hai (t + 2)
    have hmod : (Q.chi.order + 1 + 2 * (t + 2)) % (Q.chi.order + 2) = 0 := by
      rw [show Q.chi.order + 1 + 2 * (t + 2) = (Q.chi.order + 2) * 2 by omega]
      exact Nat.mul_mod_right _ _
    rw [hmod, F47.Shared.lev_zero] at hlev
    obtain ⟨j, hj, hjeq⟩ := hlev
    have hS : Sphi Q.chi ((Rphi Q.chi)^[t + 2] a) = (Rphi Q.chi)^[t + 2] a := by
      rw [hjeq]
      exact F44.Vert.sphi_white Q.chi hj
    obtain ⟨htop0, htop1⟩ := F47.Shared.top_levels Q.cs Q.chi hL
    rw [htop1] at hai
    obtain ⟨k, hk, rfl⟩ := hai
    have hcb : F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) (simpleRoot k) =
        -simpleRoot k := by
      have hnot : simpleRoot k ∉ lev Q.chi 0 := by
        rw [F47.Shared.lev_zero]
        rintro ⟨j', -, hj'⟩
        exact F47.Shared.simpleRoot_ne_neg_simpleRoot k j' hj'
      rw [← F47.Shared.sphi_of_not_mem_lev_zero Q.chi hnot]
      exact F44.Vert.sphi_black_pos Q.chi hk
    rw [hS, hiter, neg_one_sq, one_smul, hw1, F16.Glue.geometricRepresentation_mul_apply]
    simp only [map_neg, hcb, neg_neg]

end OddOpp

section OddCase

/-- For `h` odd the first clause of `thm_lp` follows from the output of `hISO` alone: -/
theorem lp_odd (Q : CoxFactor) (hodd : Odd Q.chi.order) {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)}
    {δ : Equiv.Perm Q.B} (hδM : ∀ i i', Q.M (δ i) (δ i') = Q.M i i') {k : ℕ} {s : Bool}
    (hb : ∀ a ∈ aPos Q.cs,
      b a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain δ a))) :
    ∃ (k' : ℕ) (s' : Bool) (D : Equiv.Perm Q.B), IsColDiag Q D ∧
      ∀ a ∈ aPos Q.cs,
        b a = (if s' then Sphi Q.chi else id) ((Rphi Q.chi)^[k'] (Finsupp.mapDomain D a)) := by
  rcases colour_dichotomy Q hδM with hc | hc
  · exact ⟨k, s, δ, ⟨hδM, hc⟩, hb⟩
  · have hcc : ∀ i, Q.chi.colour (Shared.oppPerm Q i) ≠ Q.chi.colour i :=
      (F9.lemmaCC Q.cs Q.irr (F16.Glue.toF9 Q.chi)).2.1.1 hodd
    have hD : IsColDiag Q (Shared.oppPerm Q * δ) := by
      refine ⟨fun i i' => ?_, fun i => ?_⟩
      · show Q.M (Shared.oppPerm Q (δ i)) (Shared.oppPerm Q (δ i')) = Q.M i i'
        rw [Shared.oppPerm_matrix, hδM]
      · show Q.chi.colour (Shared.oppPerm Q (δ i)) = Q.chi.colour i
        have h1 := hcc (δ i)
        have h2 := hc i
        revert h1 h2
        generalize Q.chi.colour (Shared.oppPerm Q (δ i)) = x
        generalize Q.chi.colour (δ i) = y
        generalize Q.chi.colour i = z
        revert x y z
        decide
    have hdih : IsDih Q (fun x => (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] x)) :=
      ⟨k, s, fun a _ => rfl⟩
    have hoppdih : IsDih Q (fun x => Sphi Q.chi ((Rphi Q.chi)^[Q.chi.order / 2 + 2] x)) :=
      ⟨Q.chi.order / 2 + 2, true, fun a _ => by simp⟩
    obtain ⟨k', s', hk'⟩ := isDih_comp Q hdih hoppdih
    refine ⟨k', s', Shared.oppPerm Q * δ, hD, fun a ha => ?_⟩
    have hx : Finsupp.mapDomain (Shared.oppPerm Q * δ) a ∈ aPos Q.cs := mapDomain_mem_aPos Q _ hD.1 ha
    have e1 : Finsupp.mapDomain δ a =
        Finsupp.mapDomain (Shared.oppPerm Q) (Finsupp.mapDomain (Shared.oppPerm Q * δ) a) := by
      rw [← mapDomain_perm_mul, ← mul_assoc, Shared.oppPerm_mul_self, one_mul]
    rw [hb a ha, e1, ← opp_eq_dih_odd Q hodd _ hx]
    exact hk' _ hx

end OddCase

section Normalizer

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- A word in `J` moves every vector by an element of `ℝ^J`: `σ(wordProd ω) v - v ∈ supported J`. -/
theorem wordProd_sub_mem (cs : CoxeterSystem M W) (J : Set B) (ω : List B) (hω : ∀ i ∈ ω, i ∈ J)
    (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) v - v ∈ Finsupp.supported ℝ ℝ J := by
  induction ω with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, F16.Glue.geometricRepresentation_one_apply, sub_self]
    exact Submodule.zero_mem _
  | cons i ω ih =>
    have hi : i ∈ J := hω i (List.mem_cons_self ..)
    have hω' : ∀ k ∈ ω, k ∈ J := fun k hk => hω k (List.mem_cons_of_mem _ hk)
    have h1 := ih hω'
    have hα : simpleRoot i ∈ Finsupp.supported ℝ ℝ J := Finsupp.single_mem_supported ℝ 1 hi
    rw [CoxeterSystem.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_simple_apply]
    have h2 := Submodule.smul_mem (Finsupp.supported ℝ ℝ J)
      (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) v)) hα
    have h3 := Submodule.sub_mem (Finsupp.supported ℝ ℝ J) h1 h2
    convert h3 using 1
    abel

/-- The root of a reflection of `W_J` lies in `ℝ^J`: if `w s_i w⁻¹ ∈ W_J` then `σ(w) α_i ∈ supported J`. -/
theorem root_mem_supported (cs : CoxeterSystem M W) (J : Set B) (w : W) (i : B)
    (hr : w * cs.simple i * w⁻¹ ∈ F16.parabolic cs J) :
    F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ Finsupp.supported ℝ ℝ J := by
  obtain ⟨ω, hω, hprod⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 hr
  have h := wordProd_sub_mem cs J ω hω (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i))
  rw [hprod, F16.Glue.geometricRepresentation_conj_apply, F16.Glue.geometricForm_root_self] at h
  have h2 := Submodule.smul_mem (Finsupp.supported ℝ ℝ J) (-(1 / 2) : ℝ) h
  convert h2 using 1
  module

/-- if `n` conjugates every `s_j`, `j ∈ J`, into `W_J`, then `n = q₀ ν` with `q₀ ∈ W_J` and `ν`
permuting the simple roots `{α_j : j ∈ J}` (finite `W`). -/
theorem normalizer_perm_roots (cs : CoxeterSystem M W) (J : Set B) (n : W)
    (hn : ∀ i ∈ J, n * cs.simple i * n⁻¹ ∈ F16.parabolic cs J) :
    ∃ q0 ν : W, q0 ∈ F16.parabolic cs J ∧ n = q0 * ν ∧
      ∀ i ∈ J, ∃ i' ∈ J, F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot i) = simpleRoot i' := by
  classical
  let S : Set W := {w | ∃ q ∈ F16.parabolic cs J, w = q * n}
  have hSne : S.Nonempty := ⟨n, 1, Subgroup.one_mem _, (one_mul n).symm⟩
  obtain ⟨ν, ⟨q1, hq1, hν⟩, hmin⟩ := Set.exists_min_image S cs.length (Set.toFinite S) hSne
  refine ⟨q1⁻¹, ν, (F16.parabolic cs J).inv_mem hq1, by rw [hν]; group, ?_⟩
  -- lengths: `ℓ ν < ℓ (ν s_k)` and `ℓ ν < ℓ (s_k ν)` for `k ∈ J`
  have hlen1 : ∀ k ∈ J, cs.length ν < cs.length (ν * cs.simple k) := by
    intro k hk
    have h1 : ν * cs.simple k ∈ S := by
      refine ⟨q1 * (n * cs.simple k * n⁻¹), Subgroup.mul_mem _ hq1 (hn k hk), ?_⟩
      rw [hν]
      group
    have h2 := hmin _ h1
    have hne := cs.length_mul_simple_ne ν k
    omega
  have hlen2 : ∀ k ∈ J, cs.length ν < cs.length (cs.simple k * ν) := by
    intro k hk
    have h1 : cs.simple k * ν ∈ S := by
      refine ⟨cs.simple k * q1, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic cs hk) hq1, ?_⟩
      rw [hν]
      group
    have h2 := hmin _ h1
    have hne := cs.length_simple_mul_ne ν k
    omega
  have hnn1 : ∀ k ∈ J, IsNonneg (F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot k)) :=
    fun k hk => F16.Glue.nonneg_of_length_lt cs ν k (hlen1 k hk)
  have hnn2 : ∀ k ∈ J,
      IsNonneg (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) := by
    intro k hk
    refine F16.Glue.nonneg_of_length_lt cs ν⁻¹ k ?_
    have e1 : cs.length ν⁻¹ = cs.length ν := cs.length_inv ν
    have e2 : cs.length (ν⁻¹ * cs.simple k) = cs.length (cs.simple k * ν) := by
      calc cs.length (ν⁻¹ * cs.simple k) = cs.length ((ν⁻¹ * cs.simple k)⁻¹) := (cs.length_inv _).symm
        _ = cs.length (cs.simple k * ν) := by rw [mul_inv_rev, inv_inv, cs.inv_simple]
    rw [e1, e2]
    exact hlen2 k hk
  intro i hi
  have hnorm : ν * cs.simple i * ν⁻¹ ∈ F16.parabolic cs J := by
    rw [hν]
    have : q1 * n * cs.simple i * (q1 * n)⁻¹ = q1 * (n * cs.simple i * n⁻¹) * q1⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hq1 (hn i hi)) (Subgroup.inv_mem _ hq1)
  have hsupp := root_mem_supported cs J ν i hnorm
  set γ := F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot i) with hγdef
  have hγnn : ∀ k, 0 ≤ γ k := hnn1 i hi
  have hsuppJ : ∀ k ∈ γ.support, k ∈ J := fun k hk => (Finsupp.mem_supported ℝ γ).1 hsupp hk
  -- `α_i = σ ν⁻¹ γ = ∑ k, γ k • σ ν⁻¹ α_k`
  have hαi : simpleRoot i = ∑ k ∈ γ.support, γ k • F16.CoxeterSystem.geometricRepresentation cs ν⁻¹
      (simpleRoot k) := by
    have h1 : simpleRoot i = F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ γ :=
      (F16.Glue.geometricRepresentation_inv_apply_apply cs ν (simpleRoot i)).symm
    have h2 : γ = ∑ k ∈ γ.support, γ k • simpleRoot k := by
      conv_lhs => rw [← Finsupp.sum_single γ]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (Finsupp.smul_single_one k (γ k)).symm
    rw [h1]
    conv_lhs => rw [h2]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [map_smul])
  have hcoord : ∀ m, (simpleRoot i) m = ∑ k ∈ γ.support,
      γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m := by
    intro m
    conv_lhs => rw [hαi]
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl (fun k _ => by rw [Finsupp.smul_apply, smul_eq_mul])
  have hterm_nn : ∀ k ∈ γ.support, ∀ m,
      0 ≤ γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m :=
    fun k hk m => mul_nonneg (hγnn k) (hnn2 k (hsuppJ k hk) m)
  -- some `k` in the support has `γ k > 0` and `(σ ν⁻¹ α_k) i > 0`
  have hex : ∃ k ∈ γ.support, 0 < γ k * (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ k ∈ γ.support, γ k *
        (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i ≤ 0 :=
      Finset.sum_nonpos hcon
    have h1 := hcoord i
    rw [F16.Glue.simpleRoot_apply_self] at h1
    linarith
  obtain ⟨k, hk, hkpos⟩ := hex
  have hγk : 0 < γ k := by
    rcases (hγnn k).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hkpos
      exact absurd hkpos (lt_irrefl _)
  have hΦi : 0 < (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos (hγnn k) hcon
    linarith
  -- the other coordinates of `σ ν⁻¹ α_k` vanish
  have hzero : ∀ m, m ≠ i → (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) m = 0 := by
    intro m hm
    have h1 := hcoord m
    have h2 : (simpleRoot i) m = 0 := by
      unfold simpleRoot
      rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    rw [h2] at h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' hk' => hterm_nn k' hk' m)).1 h1.symm k hk
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hγk.ne'
    · exact h
  set c := (F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k)) i with hcdef
  have hΦeq : F16.CoxeterSystem.geometricRepresentation cs ν⁻¹ (simpleRoot k) = c • simpleRoot i := by
    ext m
    by_cases hm : m = i
    · subst hm
      rw [Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, smul_eq_mul, mul_one]
    · rw [hzero m hm, Finsupp.smul_apply]
      have : (simpleRoot i) m = 0 := by
        unfold simpleRoot
        rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
      rw [this, smul_zero]
  have hc1 : c = 1 := by
    have hnorm1 := F16.Glue.geometricForm_root_self cs ν⁻¹ k
    rw [hΦeq] at hnorm1
    have : F16.CoxeterMatrix.geometricForm M (c • simpleRoot i) (c • simpleRoot i) = c * c := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self,
        mul_one]
    rw [this] at hnorm1
    nlinarith [hΦi]
  rw [hc1, one_smul] at hΦeq
  refine ⟨k, hsuppJ k hk, ?_⟩
  have := F16.Glue.geometricRepresentation_apply_inv_apply cs ν (simpleRoot k)
  rw [hΦeq] at this
  exact this

end Normalizer

section QLevel

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- in the setting's words
`(gen)`, `(mat)`, `(inj)`, `hn`, there are `ν ∈ W`, a permutation `D` of the factor's index set with `σ(ν) α_{e i} = α_{e (D i)}`
(so `D` preserves the Coxeter matrix) and `q₀ ∈ Q` with `n ι(q) n⁻¹ = ι(q₀ φ_D(q) q₀⁻¹)` for every `q`. -/
theorem normalizer_decomp (cs : CoxeterSystem M W) (Q : CoxFactor) (e : Q.B → B)
    (he : Function.Injective e) (hM : ∀ i i', Q.M i i' = M (e i) (e i'))
    (y : W) (iota : Q.G →* W) (hgen : ∀ i, iota (Q.cs.simple i) = y * cs.simple (e i) * y⁻¹)
    (hiota : Function.Injective iota)
    (n : W) (hn : ∀ q : Q.G, ∃ q' : Q.G, n * iota q * n⁻¹ = iota q') :
    ∃ (ν : W) (D : Equiv.Perm Q.B) (hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i') (q0 : Q.G),
      (∀ i, F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) = simpleRoot (e (D i))) ∧
      ∀ q : Q.G, n * iota q * n⁻¹ = iota (q0 * Shared.phiD Q D hDM q * q0⁻¹) := by
  classical
  let ψ : Q.G →* W := (MulAut.conj y⁻¹).toMonoidHom.comp iota
  have hψ : ∀ q, ψ q = y⁻¹ * iota q * y := by
    intro q
    show y⁻¹ * iota q * y⁻¹⁻¹ = _
    rw [inv_inv]
  have hψgen : ∀ i, ψ (Q.cs.simple i) = cs.simple (e i) := by
    intro i
    rw [hψ, hgen]
    group
  have hι : ∀ q, iota q = y * ψ q * y⁻¹ := by
    intro q
    rw [hψ]
    group
  have hψword : ∀ ω : List Q.B, ψ (Q.cs.wordProd ω) = cs.wordProd (ω.map e) := by
    intro ω
    induction ω with
    | nil => simp [CoxeterSystem.wordProd_nil]
    | cons i ω ih =>
      rw [Q.cs.wordProd_cons, map_mul, hψgen, ih, List.map_cons, cs.wordProd_cons]
  have hψmem : ∀ q, ψ q ∈ F16.parabolic cs (Set.range e) := by
    intro q
    obtain ⟨ω, rfl⟩ := Q.cs.wordProd_surjective q
    rw [hψword]
    refine (F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs).2 ⟨ω.map e, fun i hi => ?_, rfl⟩
    obtain ⟨i0, -, rfl⟩ := List.mem_map.1 hi
    exact ⟨i0, rfl⟩
  have hlist : ∀ ω : List B, (∀ i ∈ ω, i ∈ Set.range e) → ∃ ω' : List Q.B, ω'.map e = ω := by
    intro ω
    induction ω with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons i ω ih =>
      intro hω
      obtain ⟨i0, hi0⟩ := hω i (List.mem_cons_self ..)
      obtain ⟨ω', hω'⟩ := ih (fun k hk => hω k (List.mem_cons_of_mem _ hk))
      exact ⟨i0 :: ω', by rw [List.map_cons, hi0, hω']⟩
  have hψrange : ∀ w ∈ F16.parabolic cs (Set.range e), ∃ q, ψ q = w := by
    intro w hw
    obtain ⟨ω, hω, hprod⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 hw
    obtain ⟨ω', hω'⟩ := hlist ω hω
    exact ⟨Q.cs.wordProd ω', by rw [hψword, hω', hprod]⟩
  have hn'J : ∀ i ∈ Set.range e, (y⁻¹ * n * y) * cs.simple i * (y⁻¹ * n * y)⁻¹ ∈
      F16.parabolic cs (Set.range e) := by
    rintro _ ⟨i0, rfl⟩
    obtain ⟨q', hq'⟩ := hn (Q.cs.simple i0)
    have : (y⁻¹ * n * y) * cs.simple (e i0) * (y⁻¹ * n * y)⁻¹ = ψ q' := by
      rw [hψ, ← hq', hgen]
      group
    rw [this]
    exact hψmem q'
  obtain ⟨q0w, ν, hq0w, hnν, hperm⟩ := normalizer_perm_roots cs (Set.range e) (y⁻¹ * n * y) hn'J
  have hex : ∀ i : Q.B, ∃ i2 : Q.B,
      F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) = simpleRoot (e i2) := by
    intro i
    obtain ⟨i', ⟨i2, rfl⟩, h⟩ := hperm (e i) ⟨i, rfl⟩
    exact ⟨i2, h⟩
  choose Df hDf using hex
  have hinj : Function.Injective Df := by
    intro i i' h
    have h1 := hDf i
    have h2 := hDf i'
    rw [h] at h1
    have h3 : F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i)) =
        F16.CoxeterSystem.geometricRepresentation cs ν (simpleRoot (e i')) := h1.trans h2.symm
    have h4 := F16.Glue.geometricRepresentation_apply_injective cs ν h3
    exact he (F44.Vert.simpleRoot_injective h4)
  let D : Equiv.Perm Q.B := Equiv.ofBijective Df ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hD : ∀ i, D i = Df i := fun i => rfl
  have hconj : ∀ i, ν * cs.simple (e i) * ν⁻¹ = cs.simple (e (D i)) := by
    intro i
    have h := F16.Glue.conj_eq_of_root_eq cs (w := ν) (w' := 1) (i := e i) (j := e (D i))
      (by rw [F16.Glue.geometricRepresentation_one_apply, hD]; exact hDf i)
    simpa using h
  have hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i' := by
    intro i i'
    rw [hM (D i) (D i'), hM i i', ← F16.Glue.orderOf_simple_mul_simple cs,
      ← F16.Glue.orderOf_simple_mul_simple cs, ← hconj i, ← hconj i']
    have : ν * cs.simple (e i) * ν⁻¹ * (ν * cs.simple (e i') * ν⁻¹) =
        ν * (cs.simple (e i) * cs.simple (e i')) * ν⁻¹ := by group
    rw [this]
    exact orderOf_injective (MulAut.conj ν).toMonoidHom (MulAut.conj ν).injective _
  have hνψ : ∀ q, ν * ψ q * ν⁻¹ = ψ (Shared.phiD Q D hDM q) := by
    intro q
    have hext : ((MulAut.conj ν).toMonoidHom.comp ψ) = ψ.comp (Shared.phiD Q D hDM) := by
      apply Q.cs.ext_simple
      intro i
      show ν * ψ (Q.cs.simple i) * ν⁻¹ = ψ (Shared.phiD Q D hDM (Q.cs.simple i))
      rw [hψgen, Shared.phiD_simple, hψgen, hconj]
    exact DFunLike.congr_fun hext q
  obtain ⟨q0, hq0⟩ := hψrange q0w hq0w
  refine ⟨ν, D, hDM, q0, fun i => hDf i, fun q => ?_⟩
  have hnn : n = y * (q0w * ν) * y⁻¹ := by
    rw [← hnν]
    group
  rw [map_mul, map_mul, map_inv, hι q0, hι (Shared.phiD Q D hDM q), hq0, ← hνψ, hnn, hι q]
  group

end QLevel

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

section Group

/-- Pure group theory behind `class_step`: the four relations `hC0`, `hA`, `hB`, `hC1` give
`θ(P) = G P' G⁻¹` with `G = θ(c) u g₁ c'⁻¹`. -/
theorem combine {G : Type*} [Group G] (θ : G →* G) (St0 St' St1 P P' : G → Prop) (c c' u g1 : G)
    (hC0 : ∀ w, St0 w ↔ P (c * w * c⁻¹))
    (hA : ∀ w, St' w ↔ ∃ q, St0 q ∧ u * w * u⁻¹ = θ q)
    (hB : ∀ w, St' w ↔ St1 (g1⁻¹ * w * g1))
    (hC1 : ∀ w, St1 w ↔ P' (c' * w * c'⁻¹)) :
    ∀ w, (∃ w', P w' ∧ θ w' = w) ↔
      P' ((θ c * u * g1 * c'⁻¹)⁻¹ * w * (θ c * u * g1 * c'⁻¹)) := by
  intro w
  constructor
  · rintro ⟨w', hw', rfl⟩
    have hq : St0 (c⁻¹ * w' * c) := by
      rw [hC0]
      have e : c * (c⁻¹ * w' * c) * c⁻¹ = w' := by group
      rw [e]
      exact hw'
    have hA' : St' (u⁻¹ * θ (c⁻¹ * w' * c) * u) := (hA _).2 ⟨c⁻¹ * w' * c, hq, by group⟩
    have hC' := (hC1 _).1 ((hB _).1 hA')
    convert hC' using 1
    rw [map_mul, map_mul, map_inv]
    group
  · intro hP'
    have hC1' : St1 (g1⁻¹ * (u⁻¹ * ((θ c)⁻¹ * w * θ c) * u) * g1) := by
      rw [hC1]
      convert hP' using 1
      group
    have hB' : St' (u⁻¹ * ((θ c)⁻¹ * w * θ c) * u) := (hB _).2 hC1'
    obtain ⟨q, hq, hqe⟩ := (hA _).1 hB'
    refine ⟨c * q * c⁻¹, (hC0 q).1 hq, ?_⟩
    have h1 : θ q = (θ c)⁻¹ * w * θ c := by
      rw [← hqe]
      group
    rw [map_mul, map_mul, map_inv, h1]
    group

end Group

section Stab

/-- `Stab_Q(x_{a'}) = q Stab_Q(x_a) q⁻¹`: the stabilisers of the points `x_a`, `x_{a'}` are `Q`-conjugate. -/
def StabRel (Q : CoxFactor) (a a' : Q.B →₀ ℝ) : Prop :=
  ∃ q : Q.G, ∀ w : Q.G,
    ρ Q.cs w (xv Q.chi a') = xv Q.chi a' ↔ ρ Q.cs (q⁻¹ * w * q) (xv Q.chi a) = xv Q.chi a

theorem stabRel_refl (Q : CoxFactor) (a : Q.B →₀ ℝ) : StabRel Q a a := by
  refine ⟨1, fun w => ?_⟩
  rw [inv_one, one_mul, mul_one]

theorem stabRel_trans (Q : CoxFactor) {a a' a'' : Q.B →₀ ℝ} (h1 : StabRel Q a a')
    (h2 : StabRel Q a' a'') : StabRel Q a a'' := by
  obtain ⟨q1, h1⟩ := h1
  obtain ⟨q2, h2⟩ := h2
  refine ⟨q2 * q1, fun w => ?_⟩
  rw [h2 w, h1 (q2⁻¹ * w * q2)]
  have : (q2 * q1)⁻¹ * w * (q2 * q1) = q1⁻¹ * (q2⁻¹ * w * q2) * q1 := by group
  rw [this]

/-- The sixth clause of `hXW`: `S` keeps the class of `Stab(x_a)`. -/
theorem stabRel_S (hXW : HXW) (Q : CoxFactor) (hrank : 2 ≤ Fintype.card Q.B) {a : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) : StabRel Q a (Sphi Q.chi a) :=
  ((hXW Q.cs Q.irr hrank Q.chi).2.2.2.2.2 a ha).1

/-- The sixth clause of `hXW`: `R` keeps the class of `Stab(x_a)`. -/
theorem stabRel_R (hXW : HXW) (Q : CoxFactor) (hrank : 2 ≤ Fintype.card Q.B) {a : Q.B →₀ ℝ}
    (ha : a ∈ aPos Q.cs) : StabRel Q a (Rphi Q.chi a) :=
  ((hXW Q.cs Q.irr hrank Q.chi).2.2.2.2.2 a ha).2

/-- "constant on `Dih(Q)`-orbits". -/
theorem stabRel_dih (hXW : HXW) (Q : CoxFactor) (hrank : 2 ≤ Fintype.card Q.B) (k : ℕ) (s : Bool)
    {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    StabRel Q a ((if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] a)) := by
  have hR : ∀ k : ℕ, StabRel Q a ((Rphi Q.chi)^[k] a) := by
    intro k
    induction k with
    | zero => exact stabRel_refl Q a
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact stabRel_trans Q ih (stabRel_R hXW Q hrank (rphi_iter_mem Q k ha))
  cases s
  · simpa using hR k
  · exact stabRel_trans Q (hR k) (stabRel_S hXW Q hrank (rphi_iter_mem Q k ha))

theorem act_eq_self_iff (Q : CoxFactor) (q : Q.G) (v : CPFVtx Q.B) :
    act Q.cs q v = v ↔ ρ Q.cs q v.pt = v.pt := by
  constructor
  · intro h
    exact congrArg CPFVtx.pt h
  · intro h
    exact F47.OptApi.cpfVtx_ext rfl h

/-- ELV 4.5 (1): for the `n`-semilinear `L` covering `b` and `a ∈ Φ_{≥-1}`: `Stab(x_{b a}) = u⁻¹ θ(Stab(x_a)) u` for some
`u` (the vertex `(a, x_a)` goes to `(b a, σ(u) x_{b a})`; `Stab(L v) = θ(Stab(v))`). -/
theorem stab_L (Q : CoxFactor) {W : Type} [Group W] (iota : Q.G →* W) (hiota : Function.Injective iota)
    (n : W) (θ : Q.G → Q.G) (hθ : ∀ q, iota (θ q) = n * iota q * n⁻¹)
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hsemi : ∀ q q' : Q.G, iota q' = n * iota q * n⁻¹ →
      ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs q v) = act Q.cs q' (L v))
    {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} (hb : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root)
    {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) :
    ∃ u : Q.G, ∀ w : Q.G, ρ Q.cs w (xv Q.chi (b a)) = xv Q.chi (b a) ↔
      ∃ q : Q.G, ρ Q.cs q (xv Q.chi a) = xv Q.chi a ∧ u * w * u⁻¹ = θ q := by
  have hθinj : Function.Injective θ := by
    intro q1 q2 h
    apply hiota
    have e1 := hθ q1
    have e2 := hθ q2
    rw [h, e2] at e1
    exact (mul_left_cancel (mul_right_cancel e1)).symm
  have hθsurj : Function.Surjective θ := Finite.injective_iff_surjective.1 hθinj
  have hv : (⟨a, xv Q.chi a⟩ : CPFVtx Q.B) ∈ verts (cpf Q.cs Q.chi) := by
    have h := F44.Vert.mk_mem_verts Q.cs Q.chi ha 1
    rwa [F16.Glue.geometricRepresentation_one_apply] at h
  set v : CPFVtx Q.B := ⟨a, xv Q.chi a⟩ with hvdef
  have hLv : L v ∈ verts (cpf Q.cs Q.chi) := hL.1.mapsTo hv
  obtain ⟨-, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi (L v)).1 hLv
  have hroot : (L v).root = b a := hb v hv
  rw [hroot] at hu
  refine ⟨u, fun w => ?_⟩
  have key : ∀ q' : Q.G, ρ Q.cs q' (L v).pt = (L v).pt ↔
      ∃ q : Q.G, ρ Q.cs q (xv Q.chi a) = xv Q.chi a ∧ q' = θ q := by
    intro q'
    rw [← act_eq_self_iff]
    constructor
    · intro h
      obtain ⟨q, rfl⟩ := hθsurj q'
      refine ⟨q, ?_, rfl⟩
      have h1 := hsemi q (θ q) (hθ q) v hv
      rw [h] at h1
      have h2 : act Q.cs q v = v := hL.1.injOn (Shared.act_mem_verts Q q hv) hv h1
      exact (act_eq_self_iff Q q v).1 h2
    · rintro ⟨q, hq, rfl⟩
      have h2 : act Q.cs q v = v := (act_eq_self_iff Q q v).2 hq
      have h1 := hsemi q (θ q) (hθ q) v hv
      rw [h2] at h1
      exact h1.symm
  have step : ρ Q.cs w (xv Q.chi (b a)) = xv Q.chi (b a) ↔
      ρ Q.cs (u * w * u⁻¹) (L v).pt = (L v).pt := by
    rw [hu, ← F16.Glue.geometricRepresentation_mul_apply, show u * w * u⁻¹ * u = u * w by group,
      F16.Glue.geometricRepresentation_mul_apply]
    exact (F16.Glue.geometricRepresentation_apply_injective Q.cs u).eq_iff.symm
  rw [step, key]

/-- The `c_w`-twist of the fifth clause of `hXW`: `(if c i then w else c_w w c_w) = c_i w c_i⁻¹` with `c_i ∈ {1, c_w}`. -/
noncomputable def cTwist (Q : CoxFactor) (i : Q.B) : Q.G := if Q.chi.colour i then 1 else Q.chi.prod false

theorem cTwist_conj (Q : CoxFactor) (i : Q.B) (w : Q.G) :
    (if Q.chi.colour i then w else Q.chi.prod false * w * Q.chi.prod false) =
      cTwist Q i * w * (cTwist Q i)⁻¹ := by
  have hbb : Q.chi.prod false * Q.chi.prod false = 1 :=
    F20.Glue.prod_mul_self Q.cs (F20.Glue.ofF16 Q.chi) false
  have hinv : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_right hbb
  unfold cTwist
  cases h : Q.chi.colour i
  · simp [hinv]
  · simp

/-- `θ(W_{K-i})` is `Q`-conjugate to `W_{K-δ i}`, where `b = S^s R^k δ` on
`Φ_{≥-1}`. -/
theorem class_step (hXW : HXW) (Q : CoxFactor) (hrank : 2 ≤ Fintype.card Q.B)
    {W : Type} [Group W] (iota : Q.G →* W) (hiota : Function.Injective iota) (n : W)
    (θ : Q.G →* Q.G) (hθ : ∀ q, iota (θ q) = n * iota q * n⁻¹)
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hsemi : ∀ q q' : Q.G, iota q' = n * iota q * n⁻¹ →
      ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs q v) = act Q.cs q' (L v))
    {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} (hb : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root)
    {δ : Equiv.Perm Q.B} {k : ℕ} {s : Bool}
    (hbδ : ∀ a ∈ aPos Q.cs,
      b a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain δ a))) (i : Q.B) :
    ∃ g : Q.G, ∀ w : Q.G, (∃ w' ∈ F16.parabolic Q.cs {i}ᶜ, θ w' = w) ↔
      g⁻¹ * w * g ∈ F16.parabolic Q.cs {δ i}ᶜ := by
  have ha : -simpleRoot i ∈ aPos Q.cs := F47.Shared.neg_simpleRoot_mem_aPos' Q.cs i
  obtain ⟨u, hu⟩ := stab_L Q iota hiota n θ hθ L hL hsemi hb ha
  have hba : b (-simpleRoot i) =
      (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (-simpleRoot (δ i))) := by
    rw [hbδ _ ha, F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot]
  have hrel := stabRel_dih hXW Q hrank k s (F47.Shared.neg_simpleRoot_mem_aPos' Q.cs (δ i))
  rw [← hba] at hrel
  obtain ⟨g1, hg1⟩ := hrel
  have h5 := (hXW Q.cs Q.irr hrank Q.chi).2.2.2.2.1
  refine ⟨θ (cTwist Q i) * u * g1 * (cTwist Q (δ i))⁻¹, ?_⟩
  exact combine θ (fun w => ρ Q.cs w (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot i))
    (fun w => ρ Q.cs w (xv Q.chi (b (-simpleRoot i))) = xv Q.chi (b (-simpleRoot i)))
    (fun w => ρ Q.cs w (xv Q.chi (-simpleRoot (δ i))) = xv Q.chi (-simpleRoot (δ i)))
    (fun w => w ∈ F16.parabolic Q.cs {i}ᶜ) (fun w => w ∈ F16.parabolic Q.cs {δ i}ᶜ)
    (cTwist Q i) (cTwist Q (δ i)) u g1
    (fun w => (h5 i w).trans (by rw [cTwist_conj]))
    hu hg1
    (fun w => (h5 (δ i) w).trans (by rw [cTwist_conj]))

end Stab

section Para

/-- `φ_D` of a word. -/
theorem phiD_wordProd (Q : CoxFactor) (D : Equiv.Perm Q.B) (hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (ω : List Q.B) :
    Shared.phiD Q D hDM (Q.cs.wordProd ω) = Q.cs.wordProd (ω.map D) := by
  induction ω with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons j ω ih =>
    rw [Q.cs.wordProd_cons, map_mul, Shared.phiD_simple, ih, List.map_cons, Q.cs.wordProd_cons]

/-- `φ_D` maps the maximal parabolic `W_{K-i}` onto `W_{K-D i}`. -/
theorem phiD_parabolic (Q : CoxFactor) (D : Equiv.Perm Q.B) (hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (i : Q.B) (x : Q.G) :
    x ∈ F16.parabolic Q.cs {D i}ᶜ ↔ ∃ w' ∈ F16.parabolic Q.cs {i}ᶜ, Shared.phiD Q D hDM w' = x := by
  constructor
  · intro hx
    obtain ⟨ω, hω, rfl⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 hx
    refine ⟨Q.cs.wordProd (ω.map D.symm), ?_, ?_⟩
    · refine (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).2 ⟨ω.map D.symm, fun l hl => ?_, rfl⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
      have hm' : m ≠ D i := fun h => hω m hm (Set.mem_singleton_iff.2 h)
      intro h
      apply hm'
      have : D (D.symm m) = D i := congrArg D (Set.mem_singleton_iff.1 h)
      rwa [D.apply_symm_apply] at this
    · rw [phiD_wordProd, List.map_map]
      have : (⇑D ∘ ⇑D.symm) = id := by
        funext z
        exact D.apply_symm_apply z
      rw [this, List.map_id]
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨ω, hω, rfl⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 hw'
    rw [phiD_wordProd]
    refine (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).2 ⟨ω.map D, fun l hl => ?_, rfl⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
    intro h
    have : m = i := D.injective (Set.mem_singleton_iff.1 h)
    exact hω m hm (Set.mem_singleton_iff.2 this)

/-- ELV 4.5 (2): -/
theorem delta_cases (hMAX : HMAX) (hXW : HXW) (Q : CoxFactor) (hrank : 2 ≤ Fintype.card Q.B)
    {W : Type} [Group W] (iota : Q.G →* W) (hiota : Function.Injective iota) (n : W)
    (D : Equiv.Perm Q.B) (hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i') (q0 : Q.G)
    (hθ : ∀ q : Q.G, n * iota q * n⁻¹ = iota (q0 * Shared.phiD Q D hDM q * q0⁻¹))
    (L : CPFVtx Q.B → CPFVtx Q.B) (hL : IsSimpAut (cpf Q.cs Q.chi) L)
    (hsemi : ∀ q q' : Q.G, iota q' = n * iota q * n⁻¹ →
      ∀ v ∈ verts (cpf Q.cs Q.chi), L (act Q.cs q v) = act Q.cs q' (L v))
    {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} (hb : ∀ v ∈ verts (cpf Q.cs Q.chi), (L v).root = b v.root)
    {δ : Equiv.Perm Q.B} {k : ℕ} {s : Bool}
    (hbδ : ∀ a ∈ aPos Q.cs,
      b a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain δ a))) :
    ∀ i, δ i = D i ∨ δ i = Shared.oppPerm Q (D i) := by
  intro i
  let θ : Q.G →* Q.G := (MulAut.conj q0).toMonoidHom.comp (Shared.phiD Q D hDM)
  have hθ' : ∀ q, iota (θ q) = n * iota q * n⁻¹ := fun q => (hθ q).symm
  obtain ⟨g, hg⟩ := class_step hXW Q hrank iota hiota n θ hθ' L hL hsemi hb hbδ i
  have hsub : (F16.parabolic Q.cs {δ i}ᶜ).map (MulAut.conj (q0⁻¹ * g)).toMonoidHom =
      F16.parabolic Q.cs {D i}ᶜ := by
    ext x
    rw [Subgroup.mem_map, phiD_parabolic Q D hDM i x]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 := (hg (g * y * g⁻¹)).2 (by
        have e : g⁻¹ * (g * y * g⁻¹) * g = y := by group
        rw [e]
        exact hy)
      obtain ⟨w', hw', hw'e⟩ := h1
      refine ⟨w', hw', ?_⟩
      have hw'e' : q0 * Shared.phiD Q D hDM w' * q0⁻¹ = g * y * g⁻¹ := hw'e
      have : Shared.phiD Q D hDM w' = q0⁻¹ * (g * y * g⁻¹) * q0 := by
        rw [← hw'e']
        group
      rw [this]
      show _ = (q0⁻¹ * g) * y * (q0⁻¹ * g)⁻¹
      group
    · rintro ⟨w', hw', rfl⟩
      have h1 := (hg (θ w')).1 ⟨w', hw', rfl⟩
      refine ⟨g⁻¹ * θ w' * g, h1, ?_⟩
      show (q0⁻¹ * g) * (g⁻¹ * (q0 * Shared.phiD Q D hDM w' * q0⁻¹) * g) * (q0⁻¹ * g)⁻¹ = _
      group
  have hmax := (hMAX Q.cs Q.irr (δ i) (D i)).1 ⟨q0⁻¹ * g, hsub⟩
  rcases hmax with h | h
  · exact Or.inl h.symm
  · right
    rw [h]
    exact (Shared.opp_involutive Q (δ i)).symm

end Para

/-- if `b = S R^k mapDomain D` on `Φ_{≥-1}` with `D`
colour-preserving and `b² = 1`, then `D² = 1`. -/
theorem step1_core (Q : CoxFactor) {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)}
    (hb2 : ∀ a ∈ aPos Q.cs, b (b a) = a) {k : ℕ} {D : Equiv.Perm Q.B} (hD : IsColDiag Q D)
    (hbD : ∀ a ∈ aPos Q.cs, b a = Sphi Q.chi ((Rphi Q.chi)^[k] (Finsupp.mapDomain D a))) :
    D * D = 1 := by
  have key : ∀ a ∈ aPos Q.cs, Finsupp.mapDomain D (Finsupp.mapDomain D a) = a := by
    intro a ha
    have hx : Finsupp.mapDomain D a ∈ aPos Q.cs := mapDomain_mem_aPos Q D hD.1 ha
    have hy : b a ∈ aPos Q.cs := by
      rw [hbD a ha]
      exact sphi_mem Q (rphi_iter_mem Q k hx)
    have hz : Finsupp.mapDomain D (Finsupp.mapDomain D a) ∈ aPos Q.cs := mapDomain_mem_aPos Q D hD.1 hx
    have h1 : b (b a) = Sphi Q.chi ((Rphi Q.chi)^[k] (Finsupp.mapDomain D (b a))) := hbD (b a) hy
    have h2 : Finsupp.mapDomain D (b a) =
        Sphi Q.chi ((Rphi Q.chi)^[k] (Finsupp.mapDomain D (Finsupp.mapDomain D a))) := by
      rw [hbD a ha, mapDomain_sphi Q hD, mapDomain_rphi_iter Q hD]
    rw [h2, rsr_iter Q k hz, sphi_sphi' Q hz, hb2 a ha] at h1
    exact h1.symm
  refine Equiv.ext fun i => ?_
  have h := key (-simpleRoot i) (F47.Shared.neg_simpleRoot_mem_aPos' Q.cs i)
  simp only [F47.Shared.mapDomain_neg, F47.Shared.mapDomain_simpleRoot] at h
  exact F44.Vert.simpleRoot_injective (neg_injective h)

/-- The uniqueness clause of `thm_lp` (ELV 4.5 (3), "any other factorisation differs by `Dih ∩ Diag = {1, ι}`, `hE1a`"): `ι` preserves the colours for `h` even. -/
theorem lp_second (hE1a : HE1a) (Q : CoxFactor) (heven : Even Q.chi.order)
    {b : (Q.B →₀ ℝ) → (Q.B →₀ ℝ)} {k0 : ℕ} {s0 : Bool} {Dc : Equiv.Perm Q.B} (hDc : IsColDiag Q Dc)
    (hb0 : ∀ a ∈ aPos Q.cs,
      b a = (if s0 then Sphi Q.chi else id) ((Rphi Q.chi)^[k0] (Finsupp.mapDomain Dc a)))
    {k : ℕ} {s : Bool} {D : Equiv.Perm Q.B} (hDM : ∀ i i', Q.M (D i) (D i') = Q.M i i')
    (hbD : ∀ a ∈ aPos Q.cs,
      b a = (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain D a))) :
    ∀ i, Q.chi.colour (D i) = Q.chi.colour i := by
  have hDcinv : IsColDiag Q Dc⁻¹ := isColDiag_inv Q hDc
  have hEM : ∀ i i', Q.M ((D * Dc⁻¹) i) ((D * Dc⁻¹) i') = Q.M i i' := by
    intro i i'
    show Q.M (D (Dc⁻¹ i)) (D (Dc⁻¹ i')) = Q.M i i'
    rw [hDM, hDcinv.1]
  obtain ⟨g', hg', hginv⟩ := isDih_inv Q k s
  have hT0 : IsDih Q (fun x => (if s0 then Sphi Q.chi else id) ((Rphi Q.chi)^[k0] x)) :=
    ⟨k0, s0, fun _ _ => rfl⟩
  have hcomp := isDih_comp Q hg' hT0
  have key : ∀ a' ∈ aPos Q.cs,
      (g' ∘ fun x => (if s0 then Sphi Q.chi else id) ((Rphi Q.chi)^[k0] x)) a' =
        Finsupp.mapDomain (D * Dc⁻¹) a' := by
    intro a' ha'
    have ha : Finsupp.mapDomain ((Dc⁻¹ : Equiv.Perm Q.B) : Q.B → Q.B) a' ∈ aPos Q.cs := mapDomain_mem_aPos Q (Dc⁻¹ : Equiv.Perm Q.B) hDcinv.1 ha'
    have e1 : Finsupp.mapDomain Dc (Finsupp.mapDomain ((Dc⁻¹ : Equiv.Perm Q.B) : Q.B → Q.B) a') = a' := by
      have h := mapDomain_perm_inv_apply (Dc⁻¹ : Equiv.Perm Q.B) a'
      rwa [inv_inv] at h
    have e2 : Finsupp.mapDomain (D * Dc⁻¹) a' = Finsupp.mapDomain D (Finsupp.mapDomain ((Dc⁻¹ : Equiv.Perm Q.B) : Q.B → Q.B) a') :=
      mapDomain_perm_mul D (Dc⁻¹ : Equiv.Perm Q.B) a'
    have hx : Finsupp.mapDomain (D * Dc⁻¹) a' ∈ aPos Q.cs := mapDomain_mem_aPos Q _ hEM ha'
    have h0 := hb0 _ ha
    have h1 := hbD _ ha
    rw [e1] at h0
    rw [← e2] at h1
    have h2 : (if s then Sphi Q.chi else id) ((Rphi Q.chi)^[k] (Finsupp.mapDomain (D * Dc⁻¹) a')) =
        (if s0 then Sphi Q.chi else id) ((Rphi Q.chi)^[k0] a') := h1.symm.trans h0
    have h3 := hginv _ hx
    rw [h2] at h3
    exact h3
  rcases e1a_consequence hE1a Q hEM hcomp key with hE | hE
  · intro i
    have hDD : D = Dc := by
      have : D = (D * Dc⁻¹) * Dc := by group
      rw [this, hE, one_mul]
    rw [hDD]
    exact hDc.2 i
  · intro i
    have hDD : D = Shared.oppPerm Q * Dc := by
      have : D = (D * Dc⁻¹) * Dc := by group
      rw [this, hE]
    rw [hDD]
    show Q.chi.colour (Shared.oppPerm Q (Dc i)) = Q.chi.colour i
    rw [(opp_colDiag_even Q heven).2 (Dc i)]
    exact hDc.2 i

open Classical in
/-- for `h` even and a factorisation `b = S^s R^k mapDomain δ` of the
root map of an `n`-semilinear `L` (`δ` matrix-preserving, from `hISO`), `δ` is colour-preserving.  Route: `N_W(W_J) = W_J ⋊ N_J`, `delta_cases` (stabiliser classes of
`x_a` by `hsemi`, `hb`, `hXW`, then `hMAX`). -/
theorem lp_even_colour (hNJ : HNJ) (hMAX : HMAX) (hXW : HXW)
        {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    {δ : Equiv.Perm (pres.Q j).B} (hδM : ∀ i i', (pres.Q j).M (δ i) (δ i') = (pres.Q j).M i i')
    {k : ℕ} {s : Bool}
    (hbδ : ∀ a ∈ aPos (pres.Q j).cs,
      b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain δ a)))
    (heven : Even (pres.Q j).chi.order) :
    ∀ i, (pres.Q j).chi.colour (δ i) = (pres.Q j).chi.colour i := by
  intro i
  have he : Function.Injective (pres.e j) := by
    intro i1 i2 h
    have h1 := hP.2.2.2.1 (a₁ := ⟨j, i1⟩) (a₂ := ⟨j, i2⟩) h
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hM : ∀ i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i') := hP.2.1 j
  obtain ⟨ν, D, hDM, q0, hν, hθ⟩ := normalizer_decomp cs (pres.Q j) (pres.e j) he hM pres.y (pres.iota j)
    (hP.1 j) (hP.2.2.2.2.2.1 j) n hn
  have hcases := delta_cases hMAX hXW (pres.Q j) hrank (pres.iota j) (hP.2.2.2.2.2.1 j) n D hDM q0 hθ L hL
    hsemi hb hbδ
  have hDc : ∀ i, (pres.Q j).chi.colour (D i) = (pres.Q j).chi.colour i :=
    hNJ cs (pres.Q j) (pres.e j) he hM hrank heven ν D hν
  have hιc := (opp_colDiag_even (pres.Q j) heven).2
  rcases hcases i with h | h
  · rw [h]
    exact hDc i
  · rw [h, hιc (D i)]
    exact hDc i

open Classical in
/-- `h` odd: `h` even: `lp_even_colour`. -/
theorem lp_first (hISO : HISO) (hNJ : HNJ) (hMAX : HMAX) (hXW : HXW)
        {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi)) :
    ∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
      ∀ a ∈ aPos (pres.Q j).cs,
        b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a)) := by
  obtain ⟨δ, hδM, k, s, hbδ⟩ := hISO (pres.Q j).cs (pres.Q j).irr (pres.Q j).chi b hbij
    (by convert hface)
  rcases Nat.even_or_odd (pres.Q j).chi.order with heven | hodd
  · exact ⟨k, s, δ, ⟨hδM, lp_even_colour hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hδM hbδ
      heven⟩, hbδ⟩
  · exact lp_odd (pres.Q j) hodd hδM hbδ

end Internal

section Exports

open Classical in
/-- L an n-semilinear automorphism of CPF(Q), n in N_W(Q), covering b in Aut
Gamma(Q) ...: b lies in Dih(Q) . Diag_even(Q);
`Dih(Q) = {R^k, S R^k}` on `Φ_{≥-1}(Q)`; `D` acts on root labels by `Finsupp.mapDomain`. count 1. -/
theorem thm_lp
    (hISO : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs') (F' : (B' →₀ ℝ) → (B' →₀ ℝ))
      (hF' : Set.BijOn F' (aPos cs' : Set (B' →₀ ℝ)) (aPos cs' : Set (B' →₀ ℝ)))
      (hface' : ∀ f : Finset (B' →₀ ℝ), f ⊆ aPos cs' → (f ∈ gammaC χ' ↔ f.image F' ∈ gammaC χ')),
      ∃ δ : B' ≃ B', (∀ i j, M' (δ i) (δ j) = M' i j) ∧ ∃ (k : ℕ) (s : Bool),
        ∀ a ∈ aPos cs', F' a = (if s then Sphi χ' else id) ((Rphi χ')^[k] (Finsupp.mapDomain δ a)))
    (hE1a : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a))
    (hNJ : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (Q' : CoxFactor) (e' : Q'.B → B')
      (he' : Function.Injective e') (hM' : ∀ i i', Q'.M i i' = M' (e' i) (e' i')) (hrank' : 2 ≤ Fintype.card Q'.B)
      (heven' : Even Q'.chi.order) (ν : W') (D' : Equiv.Perm Q'.B)
      (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' ν (simpleRoot (e' i)) = simpleRoot (e' (D' i))),
      ∀ i, Q'.chi.colour (D' i) = Q'.chi.colour i)
    (hMAX : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (k j : B'),
      (∃ q : W', (F16.parabolic cs' {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs' {j}ᶜ) ↔
        (j = k ∨ j = F16.opp cs' Set.univ k))
    (hXW : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (hrank' : 2 ≤ Fintype.card B') (χ' : Bicolouring cs'),
      (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' a))) ∧
        (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false * χ'.prod true * χ'.prod false) (xv χ' a))) ∧
        (∀ i j, χ'.colour i = true →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j) (xv χ' (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
        (∀ i j, χ'.colour i = false →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j)
              (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' (-simpleRoot i))) =
            if j = i then 1 / 2 else 0) ∧
        (∀ (i : B') (w : W'),
          F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (-simpleRoot i)) = xv χ' (-simpleRoot i) ↔
            (if χ'.colour i then w else χ'.prod false * w * χ'.prod false) ∈ F16.parabolic cs' {i}ᶜ) ∧
        ∀ a ∈ aPos cs',
          (∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Sphi χ' a)) = xv χ' (Sphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a) ∧
          ∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Rphi χ' a)) = xv χ' (Rphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a)
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi)) :
    (∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
        ∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (Even (pres.Q j).chi.order → ∀ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B),
        (∀ i i', (pres.Q j).M (D i) (D i') = (pres.Q j).M i i') →
        (∀ a ∈ aPos (pres.Q j).cs,
          b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) →
        ∀ i, (pres.Q j).chi.colour (D i) = (pres.Q j).chi.colour i) := by
  have h1 := lp_first hISO hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface
  refine ⟨h1, fun heven k s D hDM hbD i => ?_⟩
  obtain ⟨k0, s0, Dc, hDc, hb0⟩ := h1
  exact lp_second hE1a (pres.Q j) heven hDc hb0 hDM hbD i

open Classical in
/-- "b = g D, g in Dih(Q) = {S^e R^m}, D in Diag_even(Q) ... e = 1: D commutes with R and S on
Gamma (s3p 4.1, D colour-preserving), so 1 = b^2 = S R^m S R^m D^2 = D^2 ... e = 0: count 1; `b = S^e R^m D` with `D` a
colour-preserving diagram automorphism, and `D² = 1` when `e = 1`. -/
theorem fu_step1
    (hISO : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs') (F' : (B' →₀ ℝ) → (B' →₀ ℝ))
      (hF' : Set.BijOn F' (aPos cs' : Set (B' →₀ ℝ)) (aPos cs' : Set (B' →₀ ℝ)))
      (hface' : ∀ f : Finset (B' →₀ ℝ), f ⊆ aPos cs' → (f ∈ gammaC χ' ↔ f.image F' ∈ gammaC χ')),
      ∃ δ : B' ≃ B', (∀ i j, M' (δ i) (δ j) = M' i j) ∧ ∃ (k : ℕ) (s : Bool),
        ∀ a ∈ aPos cs', F' a = (if s then Sphi χ' else id) ((Rphi χ')^[k] (Finsupp.mapDomain δ a)))
    (hE1a : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (χ' : Bicolouring cs')
      (δ' : Equiv.Perm B') (hδM' : ∀ i i', M' (δ' i) (δ' i') = M' i i') (k : ℕ) (s : Bool)
      (hg : ∀ a ∈ aPos cs', (if s then Sphi χ' else id) ((Rphi χ')^[k] a) = Finsupp.mapDomain δ' a),
      (∀ a ∈ aPos cs', Finsupp.mapDomain δ' a = a) ∨
        ∀ a ∈ aPos cs', Finsupp.mapDomain δ' a =
          -(F16.CoxeterSystem.geometricRepresentation cs' (F16.longest cs' Set.univ) a))
    (hNJ : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (Q' : CoxFactor) (e' : Q'.B → B')
      (he' : Function.Injective e') (hM' : ∀ i i', Q'.M i i' = M' (e' i) (e' i')) (hrank' : 2 ≤ Fintype.card Q'.B)
      (heven' : Even Q'.chi.order) (ν : W') (D' : Equiv.Perm Q'.B)
      (hν : ∀ i, F16.CoxeterSystem.geometricRepresentation cs' ν (simpleRoot (e' i)) = simpleRoot (e' (D' i))),
      ∀ i, Q'.chi.colour (D' i) = Q'.chi.colour i)
    (hMAX : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (k j : B'),
      (∃ q : W', (F16.parabolic cs' {k}ᶜ).map (MulAut.conj q).toMonoidHom = F16.parabolic cs' {j}ᶜ) ↔
        (j = k ∨ j = F16.opp cs' Set.univ k))
    (hXW : ∀ {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
      (cs' : CoxeterSystem M' W') (hirr' : IsIrreducible M') (hrank' : 2 ≤ Fintype.card B') (χ' : Bicolouring cs'),
      (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod true) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' a))) ∧
        (∀ a, xv χ' (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) a) =
          -(F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false * χ'.prod true * χ'.prod false) (xv χ' a))) ∧
        (∀ i j, χ'.colour i = true →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j) (xv χ' (-simpleRoot i)) = if j = i then -1 / 2 else 0) ∧
        (∀ i j, χ'.colour i = false →
          F16.CoxeterMatrix.geometricForm M' (simpleRoot j)
              (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod false) (xv χ' (-simpleRoot i))) =
            if j = i then 1 / 2 else 0) ∧
        (∀ (i : B') (w : W'),
          F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (-simpleRoot i)) = xv χ' (-simpleRoot i) ↔
            (if χ'.colour i then w else χ'.prod false * w * χ'.prod false) ∈ F16.parabolic cs' {i}ᶜ) ∧
        ∀ a ∈ aPos cs',
          (∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Sphi χ' a)) = xv χ' (Sphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a) ∧
          ∃ q : W', ∀ w : W',
            F16.CoxeterSystem.geometricRepresentation cs' w (xv χ' (Rphi χ' a)) = xv χ' (Rphi χ' a) ↔
              F16.CoxeterSystem.geometricRepresentation cs' (q⁻¹ * w * q) (xv χ' a) = xv χ' a)
    {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (hσ : σ ∈ cpf cs χ)
    (hσne : σ.Nonempty) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (j : Fin pres.r)
    (hrank : 2 ≤ Fintype.card (pres.Q j).B)
    (L : CPFVtx (pres.Q j).B → CPFVtx (pres.Q j).B) (hL : IsSimpAut (cpf (pres.Q j).cs (pres.Q j).chi) L)
    (n : W) (hn : ∀ q : (pres.Q j).G, ∃ q' : (pres.Q j).G, n * pres.iota j q * n⁻¹ = pres.iota j q')
    (hsemi : ∀ q q' : (pres.Q j).G, pres.iota j q' = n * pres.iota j q * n⁻¹ →
      ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
        L (act (pres.Q j).cs q v) = act (pres.Q j).cs q' (L v))
    (b : ((pres.Q j).B →₀ ℝ) → ((pres.Q j).B →₀ ℝ))
    (hb : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi), (L v).root = b v.root)
    (hbij : Set.BijOn b (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)) (aPos (pres.Q j).cs : Set ((pres.Q j).B →₀ ℝ)))
    (hface : ∀ f : Finset ((pres.Q j).B →₀ ℝ), f ⊆ aPos (pres.Q j).cs →
      (f ∈ gammaC (pres.Q j).chi ↔ f.image b ∈ gammaC (pres.Q j).chi))
    (hb2 : ∀ a ∈ aPos (pres.Q j).cs, b (b a) = a) :
    ∃ (k : ℕ) (s : Bool) (D : Equiv.Perm (pres.Q j).B), IsColDiag (pres.Q j) D ∧
      (∀ a ∈ aPos (pres.Q j).cs,
        b a = (if s then Sphi (pres.Q j).chi else id) ((Rphi (pres.Q j).chi)^[k] (Finsupp.mapDomain D a))) ∧
      (s = true → D * D = 1) := by
  obtain ⟨k, s, D, hD, hbD⟩ :=
    lp_first hISO hNJ hMAX hXW cs χ σ hσ hσne pres hP j hrank L hL n hn hsemi b hb hbij hface
  refine ⟨k, s, D, hD, hbD, fun hs => ?_⟩
  subst hs
  exact step1_core (pres.Q j) hb2 hD hbD

end Exports

end LpApi

end F52
