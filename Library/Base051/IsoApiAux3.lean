/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base051.IsoApiAux2
public import Library.Base051.Base
public import Library.Base051.DihApi
public import Library.Base044.MainOpt
public import Library.Base047.Main
public import Library.Base047.MainOpt
public import Library.Base020.Main
public import Library.Base020.Glue
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F51

namespace IsoApiAux3

open F1 F16 F18 IsoApiAux1 IsoApiAux2

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Leaf

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-- An irreducible diagram of rank `≥ 2` has a leaf `α` with a unique neighbour `β`. -/
theorem exists_leaf (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) :
    ∃ α β : B, α ≠ β ∧ M α β ≠ 2 ∧ ∀ j, j ≠ α → j ≠ β → M α j = 2 := by
  classical
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hconn : (coxeterGraph M).Connected := hirr.2
  have hacyc : (coxeterGraph M).IsAcyclic := F16.Glue.coxeterGraph_isAcyclic cs
  have htree : (coxeterGraph M).IsTree := ⟨hconn, hacyc⟩
  obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, hw, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).1 hv
  have hadj : ∀ a b, (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := by
    intro a b
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hab, h | h⟩
      · exact ⟨hab, h⟩
      · refine ⟨hab, ?_⟩
        rw [M.symmetric a b]; exact h
    · rintro ⟨hab, h⟩
      exact ⟨hab, Or.inl h⟩
  obtain ⟨hvw, hMvw⟩ := (hadj v w).1 hw
  refine ⟨v, w, hvw, hMvw, fun j hjv hjw => ?_⟩
  by_contra hj
  have hadj' : (coxeterGraph M).Adj v j := (hadj v j).2 ⟨Ne.symm hjv, hj⟩
  exact hjw (huniq j hadj')

/-- `B(α_α, u) = u_α` when `α` is joined only to `β` and `u_β = 0`. -/
theorem form_simple_eq_coord (α β : B) (hαβ : α ≠ β) (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2)
    (u : B →₀ ℝ) (huβ : u β = 0) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot α) u = u α := by
  classical
  have hu : u = u.sum Finsupp.single := (Finsupp.sum_single u).symm
  have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot α) u =
      u.sum (fun j c => F16.CoxeterMatrix.geometricForm M (simpleRoot α) (Finsupp.single j c)) := by
    conv_lhs => rw [hu]
    exact map_finsuppSum _ _ _
  rw [h1]
  unfold Finsupp.sum
  have hterm : ∀ j c, F16.CoxeterMatrix.geometricForm M (simpleRoot α) (Finsupp.single j c) =
      c * -Real.cos (Real.pi / (M α j : ℝ)) := by
    intro j c
    have := F16.Glue.geometricForm_single_single (M := M) α j 1 c
    simpa [simpleRoot] using this
  simp only [hterm]
  rw [Finset.sum_eq_single α]
  · have : (M α α : ℝ) = 1 := by exact_mod_cast M.diagonal α
    rw [this, div_one, Real.cos_pi]; ring
  · intro j _ hjα
    by_cases hjβ : j = β
    · rw [hjβ, huβ]; ring
    · have h2 : (M α j : ℝ) = 2 := by exact_mod_cast hlf j hjα hjβ
      rw [h2, Real.cos_pi_div_two]; ring
  · intro hα
    rw [Finsupp.notMem_support_iff.1 hα]; ring

theorem prod_apply_F16 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (F16.Glue.toF9 χ) b v

/-- `σ(c_e)` at a node `t` of colour `e`: `v_t - 2 B(α_t, v)`. -/
theorem prod_coord_self (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) v t =
      v t - 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot t) v := by
  classical
  rw [prod_apply_F16, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single t]
  · simp [simpleRoot]
  · intro i _ hit
    rw [Finsupp.smul_apply]
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hit]
  · intro ht'
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) ht'

/-- `σ(c_e)` does not change a coordinate of the other colour. -/
theorem prod_coord_other (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {j : B}
    (hj : χ.colour j ≠ e) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) v j = v j := by
  classical
  rw [prod_apply_F16, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have hie : χ.colour i = e := (Finset.mem_filter.mp hi).2
  have hji : j ≠ i := by
    rintro rfl
    exact hj hie
  rw [Finsupp.smul_apply]
  simp [simpleRoot, Finsupp.single_apply, hji]

/-- In the link of `-β`, every vertex `u ≠ ±α` has `u_α = 0` (`s_α` permutes `Φ⁺ ∖ {α}`). -/
theorem leaf_coord_zero (cs : CoxeterSystem M W) (α β : B) (hαβ : α ≠ β)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) {u : B →₀ ℝ} (hu : u ∈ aPos cs) (huβ : u β = 0)
    (hu1 : u ≠ -simpleRoot α) (hu2 : u ≠ simpleRoot α) : u α = 0 := by
  rcases (F16.mem_aPos cs u).1 hu with hpos | ⟨j, rfl⟩
  · have hnn : 0 ≤ u α := hpos.2 α
    have hs := F20.TauApi.TauInt.simple_apply_mem_positiveRoots cs α hpos hu2
    have hform := form_simple_eq_coord α β hαβ hlf u huβ
    have hcoord : F16.CoxeterSystem.geometricRepresentation cs (cs.simple α) u α = - u α := by
      rw [F16.Glue.geometricRepresentation_simple_apply, hform]
      simp [simpleRoot]
      ring
    have hnn' : 0 ≤ F16.CoxeterSystem.geometricRepresentation cs (cs.simple α) u α := hs.1.2 α
    rw [hcoord] at hnn'
    linarith
  · have hjα : α ≠ j := fun e => hu1 (by rw [e])
    exact negSimple_apply_ne hjα

/-- `S` keeps a vanishing coordinate at a white node. -/
theorem sphi_coord_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) {α : B} (hα : χ.colour α = false)
    {v : B →₀ ℝ} (hv : v α = 0) : Sphi χ v α = 0 := by
  unfold Sphi
  split_ifs with h1 h2
  · exact hv
  · simp [hv]
  · rw [prod_coord_other cs χ (e := true) (j := α) (by simp [hα]) v]
    exact hv

/-- `R` keeps a vanishing coordinate at a white leaf in the link of `-β`. -/
theorem rphi_coord_white (cs : CoxeterSystem M W) (χ : Bicolouring cs) (α β : B) (hαβ : α ≠ β)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) (hα : χ.colour α = false) {u : B →₀ ℝ} (huβ : u β = 0)
    (huα : u α = 0) : Rphi χ u α = 0 := by
  unfold Rphi
  split_ifs with h1 h2
  · simp [huα]
  · simp [huα]
  · rw [F16.Glue.geometricRepresentation_mul_apply,
      prod_coord_other cs χ (e := true) (j := α) (by simp [hα]),
      prod_coord_self cs χ (e := false) hα, form_simple_eq_coord α β hαβ hlf u huβ, huα]
    ring

/-- `S` kills the `α`-coordinate at a black leaf in the link of `-β`. -/
theorem sphi_coord_black (cs : CoxeterSystem M W) (χ : Bicolouring cs) (α β : B) (hαβ : α ≠ β)
    (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) (hα : χ.colour α = true) {u : B →₀ ℝ} (huβ : u β = 0)
    (huα : u α = 0) : Sphi χ u α = 0 := by
  unfold Sphi
  split_ifs with h1 h2
  · exact huα
  · simp [huα]
  · rw [prod_coord_self cs χ (e := true) hα, form_simple_eq_coord α β hαβ hlf u huβ, huα]
    ring

/-- for a leaf `α` joined only to `β`, every vertex `u ≠ ±α` of the link of `-β` is
compatible with both `-α` and `α`. -/
theorem leaf_hall (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {χ : Bicolouring cs} (hC1 : CompatC1 χ)
    (α β : B) (hαβ : α ≠ β) (hlf : ∀ j, j ≠ α → j ≠ β → M α j = 2) {u : B →₀ ℝ} (hu : u ∈ aPos cs)
    (huβ : u β = 0) (hu1 : u ≠ -simpleRoot α) (hu2 : u ≠ simpleRoot α) :
    Compat χ (-simpleRoot α) u ∧ Compat χ (simpleRoot α) u := by
  have huα : u α = 0 := leaf_coord_zero cs α β hαβ hlf hu huβ hu1 hu2
  refine ⟨(compat_negSimple_iff hC1 α hu).2 huα, ?_⟩
  have hα_mem : simpleRoot α ∈ aPos cs := F47.Shared.simpleRoot_mem_aPos' cs α
  have hne : simpleRoot α ≠ u := fun e => hu2 e.symm
  by_cases hcol : χ.colour α = true
  · -- black: `S α = -α`
    have hSa : Sphi χ (simpleRoot α) = -simpleRoot α := by
      unfold Sphi
      have h1 : ¬ ∃ i, χ.colour i = false ∧ simpleRoot α = -simpleRoot i := by
        rintro ⟨i, -, hi⟩; exact F47.Shared.simpleRoot_ne_neg_simpleRoot α i hi
      have h2 : ∃ i, χ.colour i = true ∧ (simpleRoot α = simpleRoot i ∨ simpleRoot α = -simpleRoot i) :=
        ⟨α, hcol, Or.inl rfl⟩
      rw [if_neg h1, if_pos h2]
    have key := GIso.compat_iff hC1 hC1 (dihFn_giso hirr hC1 0 true) hα_mem hu hne
    have hmem : dihFn χ 0 true u ∈ aPos cs := (dihFn_bijOn cs χ 0 true).mapsTo hu
    rw [key]
    have e1 : dihFn χ 0 true (simpleRoot α) = -simpleRoot α := by
      simp only [dihFn_apply, Function.iterate_zero, id_eq, if_true]; exact hSa
    have e2 : dihFn χ 0 true u α = 0 := by
      simp only [dihFn_apply, Function.iterate_zero, id_eq, if_true]
      exact sphi_coord_black cs χ α β hαβ hlf hcol huβ huα
    rw [e1]
    exact (compat_negSimple_iff hC1 α hmem).2 e2
  · -- white: `S R α = -α`
    have hcolf : χ.colour α = false := by simpa using hcol
    have hRa : Rphi χ (simpleRoot α) = -simpleRoot α := F47.Shared.rphi_simpleRoot_white χ hcolf
    have hSa : Sphi χ (-simpleRoot α) = -simpleRoot α := by
      unfold Sphi
      exact if_pos ⟨α, hcolf, rfl⟩
    have key := GIso.compat_iff hC1 hC1 (dihFn_giso hirr hC1 1 true) hα_mem hu hne
    have hmem : dihFn χ 1 true u ∈ aPos cs := (dihFn_bijOn cs χ 1 true).mapsTo hu
    rw [key]
    have e1 : dihFn χ 1 true (simpleRoot α) = -simpleRoot α := by
      simp only [dihFn_apply, Function.iterate_one, if_true]; rw [hRa]; exact hSa
    have e2 : dihFn χ 1 true u α = 0 := by
      simp only [dihFn_apply, Function.iterate_one, if_true]
      exact sphi_coord_white cs χ hcolf (rphi_coord_white cs χ α β hαβ hlf hcolf huβ huα)
    rw [e1]
    exact (compat_negSimple_iff hC1 α hmem).2 e2

end Leaf

end IsoApiAux3

end F51
