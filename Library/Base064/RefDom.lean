/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base064.Basic
public import Library.Base059.BaseApi
public import Library.Base049.Main
public import Library.Base041.Main
public import Library.Base044.Main
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F64.RefDom

open F1 F16 F18 F39 F59

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- the parabolic `S - t` is one):  Route: `R^k a = -α_i`; `exact`; -/
theorem orbit_fundWt [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundWt M ω) (a : B →₀ ℝ) (ha : a ∈ F16.aPos cs) :
    ∃ (g : W) (j : B), F16.CoxeterSystem.geometricRepresentation cs g (F16.xv χ a) = (1 / 2 : ℝ) • ω j := by
  have hxs := F41.xv_simpleRoot cs ⟨χ.colour, χ.comm⟩ ω hω
  have key : ∀ (k : ℕ) (b : B →₀ ℝ), b ∈ F16.aPos cs → (∃ i, (F16.Rphi χ)^[k] b = -F16.simpleRoot i) →
      ∃ (g : W) (j : B), F16.CoxeterSystem.geometricRepresentation cs g (F16.xv χ b) = (1 / 2 : ℝ) • ω j ∨
        F16.CoxeterSystem.geometricRepresentation cs g (F16.xv χ b) = -((1 / 2 : ℝ) • ω j) := by
    intro k
    induction k with
    | zero =>
      rintro b - ⟨i, hi⟩
      rw [Function.iterate_zero, id_eq] at hi
      subst hi
      cases hci : χ.colour i
      · have h : F16.xv χ (-F16.simpleRoot i) =
            F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := (hxs.2 i hci).2.2
        refine ⟨χ.prod false, i, Or.inl ?_⟩
        rw [h, ← Module.End.mul_apply, ← map_mul, F44.Bridge.prod_mul_self, map_one, Module.End.one_apply]
      · have h : F16.xv χ (-F16.simpleRoot i) = -((1 / 2 : ℝ) • ω i) := (hxs.1 i hci).2
        refine ⟨1, i, Or.inr ?_⟩
        rw [map_one, Module.End.one_apply, h]
    | succ k ih =>
      rintro b hb ⟨i, hi⟩
      rw [Function.iterate_succ_apply] at hi
      obtain ⟨g, j, hg⟩ := ih (F16.Rphi χ b) (F47.Shared.rphi_mem_aPos cs χ hb) ⟨i, hi⟩
      unfold F16.Rphi at hg
      split_ifs at hg with h1 h2
      · rw [F44.Orth.xv_neg cs χ, map_neg] at hg
        refine ⟨g, j, ?_⟩
        rcases hg with hg | hg
        · exact Or.inr (neg_eq_iff_eq_neg.mp hg)
        · exact Or.inl (neg_inj.mp hg)
      · rw [F44.Orth.xv_neg cs χ, map_neg] at hg
        refine ⟨g, j, ?_⟩
        rcases hg with hg | hg
        · exact Or.inr (neg_eq_iff_eq_neg.mp hg)
        · exact Or.inl (neg_inj.mp hg)
      · rw [F44.Orth.xv_cox cs χ] at hg
        refine ⟨g * (χ.prod true * χ.prod false), j, ?_⟩
        rw [map_mul, Module.End.mul_apply]
        exact hg
  obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 a ha
  obtain ⟨g, j, hg | hg⟩ := key k a ha ⟨i, hk⟩
  · exact ⟨g, j, hg⟩
  · refine ⟨F16.longest cs Set.univ * g, F16.opp cs Set.univ j, ?_⟩
    rw [map_mul, Module.End.mul_apply, hg, map_neg, map_smul, F59.BaseApi.longest_fundWt cs hω j, smul_neg, neg_neg]

/-- the parabolic's fundamental weights ARE the library's
`ω^P_j`: `e ω'_j = ω^P_{e j}`.  Route: the difference `d` has `d_t = 0` and `B(α_{e k}, d) = 0` for every `k`, so `B(d, d) = 0`. -/
theorem omP_mapDomain (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω) (t : Q.B)
    {B' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} (e : B' → Q.B) (he : Function.Injective e)
    (hrange : ∀ k, k ≠ t ↔ ∃ k', e k' = k) (hM : ∀ k l, M' k l = Q.M (e k) (e l)) (ω' : B' → B' →₀ ℝ)
    (hω' : IsFundWt M' ω') (j : B') :
    Finsupp.mapDomain e (ω' j) = omP Q.M ω t (e j) := by
  classical
  have hnt : t ∉ Set.range e := by
    rintro ⟨k', hk'⟩
    exact ((hrange t).2 ⟨k', hk'⟩) rfl
  have hdt : (Finsupp.mapDomain e (ω' j) - omP Q.M ω t (e j)) t = 0 := by
    rw [Finsupp.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ hnt,
      ← F44.Orth.form_weight hω (omP Q.M ω t (e j)) t, F59.BaseApi.form_omP_fundWt Q.cs hω t (e j), sub_zero]
  have hk : ∀ k, k ≠ t → F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k)
      (Finsupp.mapDomain e (ω' j) - omP Q.M ω t (e j)) = 0 := by
    intro k hkt
    obtain ⟨k', rfl⟩ := (hrange k).1 hkt
    rw [map_sub, F49.BaseApi.form_mapDomain e hM k' (ω' j), hω' j k',
      F59.BaseApi.form_simpleRoot_omP hω hkt (e j)]
    simp [he.eq_iff]
  have hall : ∀ v : Q.B →₀ ℝ, F16.CoxeterMatrix.geometricForm Q.M v
      (Finsupp.mapDomain e (ω' j) - omP Q.M ω t (e j)) =
      v t * F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t)
        (Finsupp.mapDomain e (ω' j) - omP Q.M ω t (e j)) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, LinearMap.add_apply, hu, hw, Finsupp.add_apply, add_mul]
    | single k a =>
      rw [F59.BaseApi.bh_single_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases eq_or_ne k t with rfl | hkt
      · simp [F16.simpleRoot]
      · rw [hk k hkt, mul_zero]
        simp [F16.simpleRoot, hkt]
  have hdd := hall (Finsupp.mapDomain e (ω' j) - omP Q.M ω t (e j))
  rw [hdt, zero_mul] at hdd
  by_contra hne
  have hpos := F8.geometricForm_pos Q.cs _ (sub_ne_zero.2 hne)
  exact (ne_of_gt hpos) hdd

end Exports

end F64.RefDom
