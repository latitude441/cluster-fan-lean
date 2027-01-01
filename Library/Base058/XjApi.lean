/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base058.Basic
public import Library.Base058.BaseApi
public import Library.Base016.Main
public import Library.Base044.Main
public import Library.Base049.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F58

namespace XjApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Internal lemmas -/

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The simple root `α_{e k}` of `W` is the image `e_*(α'_k)` of the simple root of `W'`. -/
theorem simpleRoot_mapDomain {B' : Type} (e : B' → B) (k : B') :
    (simpleRoot (e k) : B →₀ ℝ) = Finsupp.mapDomain e (simpleRoot k) := by
  unfold simpleRoot
  rw [Finsupp.mapDomain_single]

/-- The white sum of `BaseApi.form_xv_black` restricts along `e`: the terms with `l ∉ range e` vanish
(`(e_* v')_l = 0`), the others reindex by `e` (`B(α_{e l'}, α_{e k}) = B'(α_{l'}, α_k)`). -/
theorem white_sum_restrict [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (v' : B' →₀ ℝ) (k : B') :
    ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l =
      ∑ l ∈ Finset.univ.filter (fun l => χ'.colour l = false),
        F16.CoxeterMatrix.geometricForm M' (simpleRoot l) (simpleRoot k) * v' l := by
  have hsub : (Finset.univ.filter (fun l => χ'.colour l = false)).map ⟨e, he⟩ ⊆
      Finset.univ.filter (fun l => χ.colour l = false) := by
    intro l hl
    rw [Finset.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    rw [Finset.mem_filter] at hl' ⊢
    exact ⟨Finset.mem_univ _, by
      show χ.colour (e l') = false
      rw [← hc l']; exact hl'.2⟩
  have h1 : ∑ l ∈ (Finset.univ.filter (fun l => χ'.colour l = false)).map ⟨e, he⟩,
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l =
      ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = false),
        F16.CoxeterMatrix.geometricForm M (simpleRoot l) (simpleRoot (e k)) * (Finsupp.mapDomain e v') l := by
    refine Finset.sum_subset hsub (fun l hl1 hl2 => ?_)
    have hnr : l ∉ Set.range e := by
      rintro ⟨l', rfl⟩
      refine hl2 (Finset.mem_map.2 ⟨l', ?_, rfl⟩)
      rw [Finset.mem_filter] at hl1 ⊢
      exact ⟨Finset.mem_univ _, by rw [hc l']; exact hl1.2⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnr, mul_zero]
  rw [← h1, Finset.sum_map]
  refine Finset.sum_congr rfl (fun l' _ => ?_)
  simp only [Function.Embedding.coeFn_mk]
  rw [Finsupp.mapDomain_apply_of_injective he, simpleRoot_mapDomain e k, F49.BaseApi.form_mapDomain e hM l' (simpleRoot k)]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- used by `f58-xj` ProjApi, `f58-psi`, `f58-eqv`: For `e : B' → B` injective with the inherited matrix and the restricted colouring, `B(α_{e k}, x_{e v'}) =
B'(α'_k, x'_{v'})` for every `v'` (white `k`: black `k`: `BaseApi.form_xv_black` on both
sides, the white sum restricted to `e(B')` because `(e v')_l = 0` off the range). -/
theorem xv_decomp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (v' : B' →₀ ℝ) (k : B') :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (e k))
      (xv χ (Finsupp.mapDomain e v') - Finsupp.mapDomain e (xv χ' v')) = 0 := by
  rw [map_sub, F49.BaseApi.form_mapDomain e hM k (xv χ' v'), sub_eq_zero]
  cases hk : χ'.colour k with
  | false =>
    have hk2 : χ.colour (e k) = false := by rw [← hc k]; exact hk
    rw [(F44.form_xv cs χ (Finsupp.mapDomain e v')).1 (e k) hk2, (F44.form_xv cs' χ' v').1 k hk,
      Finsupp.mapDomain_apply_of_injective he]
  | true =>
    have hk2 : χ.colour (e k) = true := by rw [← hc k]; exact hk
    rw [BaseApi.form_xv_black cs χ (Finsupp.mapDomain e v') (e k) hk2, BaseApi.form_xv_black cs' χ' v' k hk,
      Finsupp.mapDomain_apply_of_injective he]
    congr 1
    exact white_sum_restrict cs χ cs' χ' e he hM hc v' k

/-- used by `f58-xj` ProjApi: -/
theorem xv_white_perp [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B)
    (hJ0 : ∀ i ∈ J0, χ.colour i = false) {B' : Type} (e : B' → B) (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k)
    (v' : B' →₀ ℝ) :
    (∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v')) = 0) ∧
      F16.CoxeterSystem.geometricRepresentation cs (J0.toList.map cs.simple).prod (xv χ (Finsupp.mapDomain e v')) =
        xv χ (Finsupp.mapDomain e v') := by
  have h1 : ∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v')) = 0 := by
    intro i hi
    have hnr : i ∉ Set.range e := by
      rintro ⟨k', hk'⟩
      exact ((hrange i).2 ⟨k', hk'⟩) hi
    rw [(F44.form_xv cs χ (Finsupp.mapDomain e v')).1 i (hJ0 i hi), Finsupp.mapDomain_of_notMem_range _ _ hnr]
    simp
  refine ⟨h1, ?_⟩
  have h2 : ∑ i ∈ J0, (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e v'))) •
      (simpleRoot i : B →₀ ℝ) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [h1 i hi]; simp)
  rw [BaseApi.zJ0_apply cs χ J0 false hJ0, h2, sub_zero]

/-- x_b = x^J_b +
omega_b with x^J_b := (1 - c_J)^-1 b in V_J (JV's vector for W_J, inherited colouring) and omega_b in V_J^perp; `ω_b := x_{e b'} - e(x'_{b'})` lies in `V_J^⊥`; white:  No named hypothesis. -/
theorem xv_parabolic [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J0 : Finset B) (b : Bool)
    (hJ0 : ∀ i ∈ J0, χ.colour i = b) {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e)
    (hrange : ∀ k, k ∉ J0 ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    ∀ b' ∈ aPos cs',
      (∀ j ∉ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot j)
          (xv χ (Finsupp.mapDomain e b') - Finsupp.mapDomain e (xv χ' b')) = 0) ∧
        (b = false → (∀ i ∈ J0, F16.CoxeterMatrix.geometricForm M (simpleRoot i) (xv χ (Finsupp.mapDomain e b')) = 0) ∧
          F16.CoxeterSystem.geometricRepresentation cs (J0.toList.map cs.simple).prod (xv χ (Finsupp.mapDomain e b')) =
            xv χ (Finsupp.mapDomain e b')) := by
  intro b' _
  refine ⟨fun j hj => ?_, fun hb => ?_⟩
  · obtain ⟨k', rfl⟩ := (hrange j).1 hj
    exact xv_decomp cs χ cs' χ' e he hM hc b' k'
  · subst hb
    exact xv_white_perp cs χ J0 hJ0 e hrange b'

end Exports

end XjApi

end F58
