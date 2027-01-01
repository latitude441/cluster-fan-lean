/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Orb
public import Library.Base059.Opp
public import Library.Base059.OppAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.MpcAux

open F1 F16 F18 F39
open F59.OppAux

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Setup

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem compCs_length [Finite W] (cs : CoxeterSystem M W) (K : Set B) (w : F13.parabolic cs K) :
    (compCs cs K).length w = cs.length (w : W) :=
  (Classical.choose_spec (F13.parabolicCoxeter_fact cs K)).2 w

theorem isEmb_compl [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B) :
    IsEmb χ (compChi cs χ ({t}ᶜ : Set B)) (Subtype.val : ↥({t}ᶜ : Set B) → B) where
  inj := Subtype.val_injective
  mat := fun k l => rfl
  col := fun k => rfl

theorem van_compl [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : B) (ε : Bool) (hε : χ.colour t ≠ ε) :
    EmbVan χ (Subtype.val : ↥({t}ᶜ : Set B) → B) ε := by
  intro l hl hlc a'
  exfalso
  have hlt : l = t := by
    by_contra hlt
    exact hl ⟨l, hlt⟩ rfl
  subst hlt
  exact hε hlc

/-- `w₀` of the parabolic computed in its own Coxeter system is `w₀(K)` of `W`. -/
theorem longest_compl [Finite W] (cs : CoxeterSystem M W) (K : Set B) :
    ((F13.longest (compCs cs K) Set.univ : F13.parabolic cs K) : W) = F13.longest cs K := by
  have hK : Finite (F13.parabolic cs K) := inferInstance
  have h1 : F13.IsLongest cs K (F13.longest cs K) := F13.Glue.isLongest_longest cs K hK
  have h2 : F13.IsLongest cs K ((F13.longest (compCs cs K) Set.univ : F13.parabolic cs K) : W) := by
    refine ⟨(F13.longest (compCs cs K) Set.univ).2, ?_⟩
    intro s hs
    have h := (F13.Glue.longest_spec (compCs cs K) Set.univ inferInstance).2.1 ⟨s, hs⟩ (Set.mem_univ _)
    rw [compCs_length, compCs_length] at h
    simpa [Subgroup.coe_mul, compCs_simple cs K ⟨s, hs⟩] using h
  exact (F13.Glue.existsUnique_isLongest cs K).unique h2 h1

theorem opp_compl [Finite W] (cs : CoxeterSystem M W) (K : Set B) (u : K) :
    F13.opp cs K u.1 = (F13.opp (compCs cs K) Set.univ u).1 := by
  have hw := longest_compl cs K
  have h1 := ((F13.Glue.opp_spec (compCs cs K) Set.univ inferInstance).1 u (Set.mem_univ u)).2
  have h2 : F13.longest cs K * cs.simple u.1 * F13.longest cs K =
      cs.simple (F13.opp (compCs cs K) Set.univ u).1 := by
    rw [← hw, ← compCs_simple cs K u, ← compCs_simple cs K (F13.opp (compCs cs K) Set.univ u)]
    have := congrArg (fun x : F13.parabolic cs K => (x : W)) h1
    simpa [Subgroup.coe_mul] using this
  have h3 := ((F13.Glue.opp_spec cs K inferInstance).1 u.1 u.2).2
  exact F13.Glue.simple_injective cs (h3.symm.trans h2)

/-- two vectors with the same pairings against `α_k` (`k ≠ t`) and both orthogonal to `ω_t` are equal. -/
theorem eq_of_perp [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) {y1 y2 : B →₀ ℝ}
    (h1 : ∀ k, k ≠ t → F16.CoxeterMatrix.geometricForm M (simpleRoot k) y1 =
      F16.CoxeterMatrix.geometricForm M (simpleRoot k) y2)
    (h2 : F16.CoxeterMatrix.geometricForm M y1 (ω t) = 0)
    (h3 : F16.CoxeterMatrix.geometricForm M y2 (ω t) = 0) : y1 = y2 := by
  set z := y1 - y2 with hz
  have hzk : ∀ k, k ≠ t → F16.CoxeterMatrix.geometricForm M (simpleRoot k) z = 0 := by
    intro k hk
    rw [hz, map_sub, h1 k hk, sub_self]
  have hzt : F16.CoxeterMatrix.geometricForm M z (ω t) = 0 := by
    rw [hz, LinearMap.BilinForm.sub_left, h2, h3, sub_self]
  have hexp := F59.BaseApi.eq_sum_form_smul_fundWt cs hω z
  have hsum : z = F16.CoxeterMatrix.geometricForm M (simpleRoot t) z • ω t := by
    calc z = ∑ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) z • ω i := hexp
      _ = F16.CoxeterMatrix.geometricForm M (simpleRoot t) z • ω t := by
        rw [Finset.sum_eq_single t]
        · intro i _ hit
          rw [hzk i hit, zero_smul]
        · intro h
          exact absurd (Finset.mem_univ t) h
  have hpos : 0 < F16.CoxeterMatrix.geometricForm M (ω t) (ω t) := by
    apply F16.Glue.geometricForm_pos cs
    intro h0
    have := hω t t
    rw [h0] at this
    simp at this
  have hbt : F16.CoxeterMatrix.geometricForm M (simpleRoot t) z = 0 := by
    have h4 : F16.CoxeterMatrix.geometricForm M z (ω t) =
        F16.CoxeterMatrix.geometricForm M (simpleRoot t) z * F16.CoxeterMatrix.geometricForm M (ω t) (ω t) := by
      conv_lhs => rw [hsum]
      rw [LinearMap.BilinForm.smul_left]
    rw [hzt] at h4
    rcases mul_eq_zero.mp h4.symm with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hbt, zero_smul] at hsum
  exact sub_eq_zero.mp hsum

theorem form_omega_coord [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) (y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M y (ω t) = y t := by
  have h : y = ∑ i ∈ y.support, y i • simpleRoot i := F13.Glue.eq_sum_simpleRoot y
  conv_lhs => rw [h]
  rw [LinearMap.BilinForm.sum_left]
  simp only [LinearMap.BilinForm.smul_left, hω t]
  rw [Finset.sum_eq_single t]
  · simp
  · intro i _ hit
    simp [hit]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

theorem omega_embed_compl [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (t : B)
    {ω' : ↥({t}ᶜ : Set B) → ↥({t}ᶜ : Set B) →₀ ℝ} (hω' : IsFundWt (F13.restrictMatrix M ({t}ᶜ : Set B)) ω')
    (k : ↥({t}ᶜ : Set B)) :
    Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) (ω' k) = omP M ω t k.1 := by
  apply eq_of_perp cs hω t
  · intro l hl
    have hlK : l ∈ ({t}ᶜ : Set B) := hl
    have h1 := F49.BaseApi.form_mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B)
      (isEmb_compl cs χ t).mat ⟨l, hlK⟩ (ω' k)
    simp only at h1
    rw [h1, hω' k ⟨l, hlK⟩, F59.BaseApi.form_simpleRoot_omP hω hl k.1]
    simp [Subtype.ext_iff]
  · rw [form_omega_coord cs hω t]
    exact Finsupp.mapDomain_notin_range _ t (by rintro ⟨m, hm⟩; exact m.2 hm)
  · exact F59.BaseApi.form_omP_fundWt cs hω t k.1

end Setup

section Main

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem Fp_embed [Fintype B] [Finite W] {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B']
    [Finite W'] {cs : CoxeterSystem M W} {cs' : CoxeterSystem M' W'} {χ : Bicolouring cs}
    {χ' : Bicolouring cs'} {e : B' → B} (h : IsEmb χ χ' e) (F : Refl)
    (hv : EmbVan χ e (F39.reflColour F)) (θ : Equiv.Perm B) (θ' : Equiv.Perm B')
    (hθ'M : ∀ i i', M' (θ' i) (θ' i') = M' i i') (hθe : ∀ k, e (θ' k) = θ (e k)) {a' : B' →₀ ℝ}
    (ha' : a' ∈ aPos cs') :
    Fp χ F θ (Finsupp.mapDomain e a') = Finsupp.mapDomain e (Fp χ' F θ' a') := by
  unfold Fp
  have hθ : Finsupp.mapDomain θ (Finsupp.mapDomain e a') =
      Finsupp.mapDomain e (Finsupp.mapDomain θ' a') := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext k
    exact (hθe k).symm
  rw [hθ]
  exact h.flab_eq F hv (theta_mem_aPos cs' θ' hθ'M ha')

theorem inFlat_comb [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundWt M ω) (t : B) (J : Finset B) {m : B} (hm : m ∈ J) (hmt : m ≠ t) (a b : ℝ) :
    InFlat ω t J (a • omP M ω t m + b • ω t) := by
  rw [F59.BaseApi.inFlat_iff_form cs hω t J]
  intro k hk
  have hkt : k ≠ t := fun h => hk (by simp [h])
  have hkm : k ≠ m := fun h => hk (by simp [h, hm])
  rw [map_add, map_smul, map_smul, F59.BaseApi.form_simpleRoot_omP hω hkt m, hω t k, if_neg hkm, if_neg hkt]
  simp

end Main

section XLift

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `σ(c_b)` on `e_*(V_P)`: the extra term is `2 B(α_t, e v) α_t` exactly when `t` has the colour `b`. -/
theorem prod_embed_t [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : B) [Fintype ↥({t}ᶜ : Set B)] [Finite ↥(F13.parabolic cs ({t}ᶜ : Set B))]
    (b : Bool) (v : ↥({t}ᶜ : Set B) →₀ ℝ) :
    Sg cs (χ.prod b) (Finsupp.mapDomain Subtype.val v) =
      Finsupp.mapDomain Subtype.val
          (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod b) v) -
        (if χ.colour t = b then
          (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val v)) • simpleRoot t
        else 0) := by
  have hemb := isEmb_compl cs χ t
  rw [F49.BaseApi.prod_mapDomain cs χ (compCs cs ({t}ᶜ : Set B)) (compChi cs χ ({t}ᶜ : Set B)) Subtype.val
    hemb.inj hemb.mat hemb.col b v]
  congr 1
  by_cases hb : χ.colour t = b
  · rw [if_pos hb, Finset.sum_eq_single t]
    · intro l hl hlt
      exfalso
      have hl' := (Finset.mem_filter.mp hl).2.2
      apply hlt
      by_contra hne
      exact hl' ⟨l, hne⟩ rfl
    · intro hnot
      exfalso
      apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, fun k => ?_⟩
      exact k.2
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro l hl
    exfalso
    have hl' := Finset.mem_filter.mp hl
    have hlt : l = t := by
      by_contra hne
      exact hl'.2.2 ⟨l, hne⟩ rfl
    exact hb (hlt ▸ hl'.2.1)

theorem form_rep_invol [Finite W] (cs : CoxeterSystem M W) (g : W) (hg : g * g = 1) (u v : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M u (Sg cs g v) = F16.CoxeterMatrix.geometricForm M (Sg cs g u) v := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs g (Sg cs g u) v
  rw [← F16.Glue.geometricRepresentation_mul_apply, hg, F16.Glue.geometricRepresentation_one_apply] at h
  exact h

theorem psi_prod [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : B)
    [Fintype ↥({t}ᶜ : Set B)] [Finite ↥(F13.parabolic cs ({t}ᶜ : Set B))] (v : ↥({t}ᶜ : Set B) →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val
        (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod (χ.colour t)) v)) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val v) := by
  have h := prod_embed_t cs χ t (χ.colour t) v
  rw [if_pos rfl] at h
  have h2 := congrArg (fun y => F16.CoxeterMatrix.geometricForm M (simpleRoot t) y) h
  simp only [map_sub, map_smul] at h2
  rw [form_rep_invol cs _ (F49.BaseApi.prod_mul_self16 cs χ _), prod_simpleRoot_same χ rfl,
    LinearMap.BilinForm.neg_left, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at h2
  linarith

theorem psi_theta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hθM : ∀ i i', M (θ i) (θ i') = M i i') (t : B) (htθ : θ t = t)
    (θ' : Equiv.Perm ↥({t}ᶜ : Set B)) (hθe : ∀ k, (θ' k).1 = θ k.1) (v : ↥({t}ᶜ : Set B) →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain θ' v)) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val v) := by
  have h1 : Finsupp.mapDomain Subtype.val (Finsupp.mapDomain θ' v) =
      Finsupp.mapDomain θ (Finsupp.mapDomain Subtype.val v) := by
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1
    funext k
    exact hθe k
  rw [h1]
  have h2 := F59.BaseApi.form_mapDomain_mapDomain θ hθM (simpleRoot t) (Finsupp.mapDomain Subtype.val v)
  rw [mapDomain_simpleRoot, htθ] at h2
  exact h2

theorem xlift_a [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (t : B) [Fintype ↥({t}ᶜ : Set B)]
    [Finite ↥(F13.parabolic cs ({t}ᶜ : Set B))] (a' : ↥({t}ᶜ : Set B) →₀ ℝ) :
    F16.xv χ (Finsupp.mapDomain Subtype.val a') =
      Finsupp.mapDomain Subtype.val (F16.xv (compChi cs χ ({t}ᶜ : Set B)) a') +
        (-F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val
          (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
            (F16.xv (compChi cs χ ({t}ᶜ : Set B)) a')))) • ω t := by
  have hxv' := (F49.BaseApi.xv_eq_iff16 (compCs cs ({t}ᶜ : Set B)) (compChi cs χ ({t}ᶜ : Set B)) a'
    (F16.xv (compChi cs χ ({t}ᶜ : Set B)) a')).mp rfl
  generalize F16.xv (compChi cs χ ({t}ᶜ : Set B)) a' = x' at hxv' ⊢
  generalize hz : Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false) x' = z
  generalize hlam : -F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val z) = lam
  rw [F49.BaseApi.xv_eq_iff16 cs χ _ _]
  -- σ(c_w)
  have hy1 : Sg cs (χ.prod false) (Finsupp.mapDomain Subtype.val x' + lam • ω t) =
      Finsupp.mapDomain Subtype.val z + lam • ω t := by
    rw [map_add, map_smul, prod_embed_t cs χ t false x', prod_fundWt χ hω false t, hz]
    by_cases hct : χ.colour t = false
    · have hp := psi_prod cs χ t x'
      rw [hct, hz] at hp
      rw [if_pos hct, if_pos hct]
      have hlam' : lam = -F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val x') := by
        rw [← hlam, hp]
      rw [hlam']
      module
    · rw [if_neg hct, if_neg hct]
      simp
  -- σ(c_b)
  have hy2 : Sg cs (χ.prod true) (Finsupp.mapDomain Subtype.val z + lam • ω t) =
      Finsupp.mapDomain Subtype.val (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod true) z) +
        lam • ω t := by
    rw [map_add, map_smul, prod_embed_t cs χ t true z, prod_fundWt χ hω true t]
    by_cases hct : χ.colour t = true
    · rw [if_pos hct, if_pos hct, ← hlam]
      module
    · rw [if_neg hct, if_neg hct]
      simp
  rw [F16.Glue.geometricRepresentation_mul_apply, hy1, hy2, ← hz, ← F16.Glue.geometricRepresentation_mul_apply]
  rw [← hxv', Finsupp.mapDomain_sub]
  abel

end XLift

section W3

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem W3S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) (hA : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    F16.xv χ (F39.flab χ Refl.S a) = -Sg cs (χ.prod false) (F16.xv χ a) := by
  have h41 := F41.xv_Sphi cs ⟨χ.colour, χ.comm⟩
  by_cases hb : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
  · obtain ⟨i, hi, hia⟩ := hb
    exact h41.2 i hi a hia
  · have hS : Sphi χ a = Sg cs (χ.prod true) a := by
      unfold Sphi
      rw [if_neg hA, if_neg hb]
    exact h41.1 a ha hS

/-- `x_{SR a} = -σ(c_w c_b c_w) x_a` for a label `a` outside `-Π_black`. -/
theorem W3SR [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) {a : B →₀ ℝ} (ha : a ∈ aPos cs)
    (hA : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    F16.xv χ (F39.flab χ Refl.SR a) =
      -Sg cs (χ.prod false) (Sg cs (χ.prod true) (Sg cs (χ.prod false) (F16.xv χ a))) := by
  have h41 := F41.xv_Sphi cs ⟨χ.colour, χ.comm⟩
  have hww : ∀ v, Sg cs (χ.prod false) (Sg cs (χ.prod false) v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, F49.BaseApi.prod_mul_self16 cs χ false,
      F16.Glue.geometricRepresentation_one_apply]
  by_cases hw : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · obtain ⟨i, hi, rfl⟩ := hw
    have h1 : F39.flab χ Refl.SR (simpleRoot i) = -simpleRoot i := by
      show Sphi χ (Rphi χ (simpleRoot i)) = -simpleRoot i
      rw [Rphi_simple_white χ hi]
      unfold Sphi
      rw [if_pos ⟨i, hi, rfl⟩]
    rw [h1, F59.BaseApi.xv_neg cs χ]
    have h2 := (F41.xv_simpleRoot cs ⟨χ.colour, χ.comm⟩ ω hω).2 i hi
    have hx : F16.xv χ (simpleRoot i) = -Sg cs (χ.prod false) ((1 / 2 : ℝ) • ω i) := h2.2.1
    have hcb : Sg cs (χ.prod true) ((1 / 2 : ℝ) • ω i) = (1 / 2 : ℝ) • ω i := by
      rw [map_smul, prod_fundWt χ hω true i, if_neg (by simp [hi]), sub_zero]
    rw [hx]
    simp only [map_neg, hww, hcb, neg_neg]
  · have hR : Rphi χ a = Sg cs (χ.prod true * χ.prod false) a := by
      unfold Rphi
      rw [if_neg hw, if_neg hA]
    have ha1 : Rphi χ a ∈ aPos cs := Rphi_mem cs χ ha
    have hxS : F16.xv χ (Sphi χ (Rphi χ a)) = -Sg cs (χ.prod false) (F16.xv χ (Rphi χ a)) := by
      by_cases hb1 : ∃ i, χ.colour i = true ∧ (Rphi χ a = simpleRoot i ∨ Rphi χ a = -simpleRoot i)
      · obtain ⟨i, hi, hia⟩ := hb1
        exact h41.2 i hi _ hia
      · have hA1 : ¬ ∃ i, χ.colour i = false ∧ Rphi χ a = -simpleRoot i := by
          rintro ⟨i, hi, hia⟩
          apply hw
          refine ⟨i, hi, ?_⟩
          apply Rphi_inj cs χ ha (simple_mem_aPos cs i)
          rw [hia, Rphi_simple_white χ hi]
        have hS : Sphi χ (Rphi χ a) = Sg cs (χ.prod true) (Rphi χ a) := by
          unfold Sphi
          rw [if_neg hA1, if_neg hb1]
        exact h41.1 _ ha1 hS
    show F16.xv χ (Sphi χ (Rphi χ a)) = _
    rw [hxS, hR, F59.BaseApi.xv_cox cs χ, F16.Glue.geometricRepresentation_mul_apply]

end W3

section MpcGeneral

local notation "Sg" => F16.CoxeterSystem.geometricRepresentation

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x_{e γ} = e x^P + μ ω_t` and, for `d = Fp c`, the two `μ` are opposite. the single outside node `t`
contributes `2 B(α_t, e v) α_t`; -/
theorem xlift_pair [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i') (hθc : ∀ i, χ.colour (θ i) = χ.colour i)
    (hθ2 : θ * θ = 1) {ω : B → B →₀ ℝ} (hω : IsFundWt M ω) (t : B) (htθ : θ t = t)
    (htA : χ.colour t = !F39.reflColour F)
    [Fintype ↥({t}ᶜ : Set B)] [DecidableEq ↥({t}ᶜ : Set B)] [Finite ↥(F13.parabolic cs ({t}ᶜ : Set B))]
    {ω' : ↥({t}ᶜ : Set B) → ↥({t}ᶜ : Set B) →₀ ℝ} (hω' : IsFundWt (F13.restrictMatrix M ({t}ᶜ : Set B)) ω')
    (θ' : Equiv.Perm ↥({t}ᶜ : Set B)) (hθe : ∀ k, (θ' k).1 = θ k.1)
    {c' d' : ↥({t}ᶜ : Set B) →₀ ℝ} (hc' : c' ∈ aPos (compCs cs ({t}ᶜ : Set B)))
    (hs : labSign (compChi cs χ ({t}ᶜ : Set B)) F c' = -1)
    (hFp : Fp (compChi cs χ ({t}ᶜ : Set B)) F θ' c' = d') :
    ∃ μ : ℝ, F16.xv χ (Finsupp.mapDomain Subtype.val c') =
        Finsupp.mapDomain Subtype.val (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c') + μ • ω t ∧
      F16.xv χ (Finsupp.mapDomain Subtype.val d') =
        Finsupp.mapDomain Subtype.val (F16.xv (compChi cs χ ({t}ᶜ : Set B)) d') + (-μ) • ω t := by
  have hθ'M : ∀ i i', (F13.restrictMatrix M ({t}ᶜ : Set B)) (θ' i) (θ' i') =
      (F13.restrictMatrix M ({t}ᶜ : Set B)) i i' := fun i i' => by
    show M (θ' i).1 (θ' i').1 = M i.1 i'.1
    rw [hθe, hθe]
    exact hθM _ _
  have hθ'c : ∀ i, (compChi cs χ ({t}ᶜ : Set B)).colour (θ' i) = (compChi cs χ ({t}ᶜ : Set B)).colour i :=
    fun i => by
      show χ.colour (θ' i).1 = χ.colour i.1
      rw [hθe]
      exact hθc _
  have hww : ∀ v, Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
      (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false) v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, F49.BaseApi.prod_mul_self16 _ _ false,
      F16.Glue.geometricRepresentation_one_apply]
  have haθ : Finsupp.mapDomain θ' c' ∈ aPos (compCs cs ({t}ᶜ : Set B)) := theta_mem_aPos _ θ' hθ'M hc'
  have hsθ : labSign (compChi cs χ ({t}ᶜ : Set B)) F (Finsupp.mapDomain θ' c') = -1 := by
    rw [F59.BaseApi.labSign_mapDomain _ F θ' hθ'c, hs]
  have hnotA : ¬ InAset (compChi cs χ ({t}ᶜ : Set B)) F (Finsupp.mapDomain θ' c') := by
    intro hin
    unfold labSign at hsθ
    rw [if_pos hin] at hsθ
    norm_num at hsθ
  have hxθ : F16.xv (compChi cs χ ({t}ᶜ : Set B)) (Finsupp.mapDomain θ' c') =
      Finsupp.mapDomain θ' (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c') :=
    ((F47.diag_cpf (compCs cs ({t}ᶜ : Set B)) (compChi cs χ ({t}ᶜ : Set B)) θ' hθ'M hθ'c).1 c').symm
  refine ⟨-F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val
      (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
        (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c'))), xlift_a cs χ hω t c', ?_⟩
  rw [xlift_a cs χ hω t d']
  have key : F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val
      (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
        (F16.xv (compChi cs χ ({t}ᶜ : Set B)) d'))) =
      -F16.CoxeterMatrix.geometricForm M (simpleRoot t) (Finsupp.mapDomain Subtype.val
      (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
        (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c'))) := by
    cases F with
    | S =>
      have hct : χ.colour t = false := by simpa [F39.reflColour] using htA
      have hAS : ¬ ∃ i, (compChi cs χ ({t}ᶜ : Set B)).colour i = false ∧ Finsupp.mapDomain θ' c' = -simpleRoot i := by
        rintro hex
        exact hnotA hex
      have hxd : F16.xv (compChi cs χ ({t}ᶜ : Set B)) d' =
          -Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
            (Finsupp.mapDomain θ' (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c')) := by
        rw [← hFp]
        unfold Fp
        rw [W3S _ _ haθ hAS, hxθ]
      rw [hxd, map_neg, hww, mapDomain_neg', map_neg, psi_theta cs θ hθM t htθ θ' hθe]
      have hp := psi_prod cs χ t (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c')
      rw [hct] at hp
      rw [hp]
    | SR =>
      have hct : χ.colour t = true := by simpa [F39.reflColour] using htA
      have hAS : ¬ ∃ i, (compChi cs χ ({t}ᶜ : Set B)).colour i = true ∧
          Finsupp.mapDomain θ' c' = -simpleRoot i := by
        rintro hex
        exact hnotA hex
      have hxd : F16.xv (compChi cs χ ({t}ᶜ : Set B)) d' =
          -Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
            (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod true)
              (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
                (Finsupp.mapDomain θ' (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c')))) := by
        rw [← hFp]
        unfold Fp
        rw [W3SR _ _ hω' haθ hAS, hxθ]
      rw [hxd, map_neg, hww, mapDomain_neg', map_neg]
      have hp := psi_prod cs χ t (Sg (compCs cs ({t}ᶜ : Set B)) ((compChi cs χ ({t}ᶜ : Set B)).prod false)
        (Finsupp.mapDomain θ' (F16.xv (compChi cs χ ({t}ᶜ : Set B)) c')))
      rw [hct] at hp
      rw [hp, prod_comm_theta (compChi cs χ ({t}ᶜ : Set B)) θ' hθ'M hθ'c false,
        psi_theta cs θ hθM t htθ θ' hθe]
  rw [key]

theorem mpc_general [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (F : Refl) (θ : Equiv.Perm B) (hθM : ∀ i i', M (θ i) (θ i') = M i i')
    (hθc : ∀ i, χ.colour (θ i) = χ.colour i) (hθ2 : θ * θ = 1) (ω : B → B →₀ ℝ) (hω : IsFundWt M ω)
    (t : B) (htθ : θ t = t) (htA : χ.colour t = !F39.reflColour F) (j : B) (hjt : j ≠ t)
    (hν : F16.opp cs ({t}ᶜ : Set B) (θ j) ≠ j) :
    CapFrameIn cs χ F θ ω t {j, F16.opp cs ({t}ᶜ : Set B) (θ j)} := by
  classical
  have hεne : χ.colour t ≠ F39.reflColour F := by
    rw [htA]
    cases F39.reflColour F <;> simp
  have hemb := isEmb_compl cs χ t
  have hv := van_compl cs χ t (F39.reflColour F) hεne
  have hKθ : ∀ x, θ x ∈ ({t}ᶜ : Set B) ↔ x ∈ ({t}ᶜ : Set B) := by
    intro x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h hx
      apply h
      rw [hx, htθ]
    · intro h hx
      apply h
      apply θ.injective
      rw [hx, htθ]
  let θ' : Equiv.Perm ↥({t}ᶜ : Set B) := θ.subtypePerm hKθ
  have hθe : ∀ k, (θ' k).1 = θ k.1 := fun k => rfl
  have hθ'M : ∀ i i', (F13.restrictMatrix M ({t}ᶜ : Set B)) (θ' i) (θ' i') =
      (F13.restrictMatrix M ({t}ᶜ : Set B)) i i' := fun i i' => hθM i.1 i'.1
  have hθ'c : ∀ i, (compChi cs χ ({t}ᶜ : Set B)).colour (θ' i) = (compChi cs χ ({t}ᶜ : Set B)).colour i :=
    fun i => hθc i.1
  have hθθ : ∀ x, θ (θ x) = x := fun x => by simpa using congrArg (fun p : Equiv.Perm B => p x) hθ2
  have hθ'2 : θ' * θ' = 1 := by
    ext i
    exact hθθ i.1
  obtain ⟨ω', hω'⟩ := F59.BaseApi.exists_isFundWt (compCs cs ({t}ᶜ : Set B))
  have hjK : j ∈ ({t}ᶜ : Set B) := hjt
  let j' : ↥({t}ᶜ : Set B) := ⟨j, hjK⟩
  have hθjK : θ j ∈ ({t}ᶜ : Set B) := (hKθ j).mpr hjK
  have hνK : F16.opp cs ({t}ᶜ : Set B) (θ j) ∈ ({t}ᶜ : Set B) := F59.BaseApi.opp_mem cs _ hθjK
  have hνt : F16.opp cs ({t}ᶜ : Set B) (θ j) ≠ t := hνK
  have hopp : ∀ u : ↥({t}ᶜ : Set B), (F16.opp (compCs cs ({t}ᶜ : Set B)) Set.univ u).1 =
      F16.opp cs ({t}ᶜ : Set B) u.1 := fun u => (opp_compl cs ({t}ᶜ : Set B) u).symm
  have hj' : F16.opp (compCs cs ({t}ᶜ : Set B)) Set.univ (θ' j') ≠ j' := by
    intro heq
    apply hν
    have h1 := congrArg Subtype.val heq
    rw [hopp] at h1
    exact h1
  obtain ⟨c', d', v', κ, hκ, hpair', hs1, hs2, hx1, hx2⟩ :=
    F59.Opp.opp_cap (compCs cs ({t}ᶜ : Set B)) (compChi cs χ ({t}ᶜ : Set B)) F θ' hθ'M hθ'c hθ'2 ω' hω' j' hj'
  obtain ⟨hc'A, hd'A, hne', hcd', hdc', hFp1, hFp2⟩ := capPair_elim hpair'
  -- the lifted labels
  have hcA : Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c' ∈ aPos cs :=
    F49.BaseApi.mapDomain_mem_aPos cs _ Subtype.val hemb.mat c' hc'A
  have hdA : Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d' ∈ aPos cs :=
    F49.BaseApi.mapDomain_mem_aPos cs _ Subtype.val hemb.mat d' hd'A
  have hne : Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c' ≠
      Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d' :=
    fun hh => hne' (Finsupp.mapDomain_injective hemb.inj hh)
  have hrange : ∀ k, k ≠ t ↔ ∃ k' : ↥({t}ᶜ : Set B), (Subtype.val : ↥({t}ᶜ : Set B) → B) k' = k :=
    fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩
  have hlink := F49.link_neg_restrict cs χ t (compCs cs ({t}ᶜ : Set B)) (compChi cs χ ({t}ᶜ : Set B))
    Subtype.val hemb.inj hrange hemb.mat hemb.col
  have hcd := (hlink.2.2 c' hc'A d' hd'A).mpr hcd'
  have hdc := (hlink.2.2 d' hd'A c' hc'A).mpr hdc'
  have hFpc : Fp χ F θ (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c') =
      Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d' := by
    rw [Fp_embed hemb F hv θ θ' hθ'M (fun k => rfl) hc'A, hFp1]
  have hFpd : Fp χ F θ (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d') =
      Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c' := by
    rw [Fp_embed hemb F hv θ θ' hθ'M (fun k => rfl) hd'A, hFp2]
  have hsc : labSign χ F (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c') = -1 := by
    rw [hemb.labSign_eq, hs1]
  have hpair : IsCapLabelPair χ F θ (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c')
      (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d') :=
    ⟨hne, pair_mem_gammaC χ hcA hdA hne hcd hdc, hFpc, hFpd⟩
  -- the frame
  obtain ⟨μ, hxc, hxd⟩ := xlift_pair cs χ F θ hθM hθc hθ2 hω t htθ htA hω' θ' hθe hc'A hs1 hFp1
  let φ : ↥(F13.parabolic cs ({t}ᶜ : Set B)) →* W := (F13.parabolic cs ({t}ᶜ : Set B)).subtype
  have hφ : ∀ k, φ ((compCs cs ({t}ᶜ : Set B)).simple k) = cs.simple ((Subtype.val : ↥({t}ᶜ : Set B) → B) k) :=
    compCs_simple cs _
  have hut : Sg cs (φ v') (ω t) = ω t :=
    (F59.BaseApi.fixer_fundWt cs hω {t} (φ v')).mpr v'.2 t rfl
  have hωc : Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) (ω' j') = omP M ω t j :=
    omega_embed_compl cs χ hω t hω' j'
  have hωd : Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B)
      (ω' (F16.opp (compCs cs ({t}ᶜ : Set B)) Set.univ (θ' j'))) =
      omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) := by
    rw [omega_embed_compl cs χ hω t hω', hopp]
    rfl
  have hyc : Sg cs (φ v') (F16.xv χ (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c')) =
      κ • omP M ω t j + μ • ω t := by
    rw [hxc, map_add, map_smul, hut, F49.BaseApi.transport_apply cs _ Subtype.val hemb.mat φ hφ v', hx1,
      Finsupp.mapDomain_smul, hωc]
  have hyd : Sg cs (φ v') (F16.xv χ (Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d')) =
      κ • omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) + (-μ) • ω t := by
    rw [hxd, map_add, map_smul, hut, F49.BaseApi.transport_apply cs _ Subtype.val hemb.mat φ hφ v', hx2,
      Finsupp.mapDomain_smul, hωd]
  -- ρ
  have hνν : F16.opp cs ({t}ᶜ : Set B) (θ (F16.opp cs ({t}ᶜ : Set B) (θ j))) = j := by
    have h1 := F59.BaseApi.opp_diag cs θ hθM ({t}ᶜ : Set B) hKθ hθjK
    rw [hθθ] at h1
    rw [← h1, F59.BaseApi.opp_opp cs _ hjK]
  have hρj : rho cs θ t (omP M ω t j) = -omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j)) :=
    F59.BaseApi.rho_omP cs hω θ hθM htθ hjt
  have hρν : rho cs θ t (omP M ω t (F16.opp cs ({t}ᶜ : Set B) (θ j))) = -omP M ω t j := by
    rw [F59.BaseApi.rho_omP cs hω θ hθM htθ hνt, hνν]
  have hρt : rho cs θ t (ω t) = ω t := F59.BaseApi.rho_fundWt_self cs hω θ hθM htθ
  refine ⟨Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) c',
    Finsupp.mapDomain (Subtype.val : ↥({t}ᶜ : Set B) → B) d', φ v', hpair, ?_, ?_, ?_, ?_⟩
  · rw [hyc]
    exact inFlat_comb cs hω t _ (by simp) hjt κ μ
  · rw [hyd]
    exact inFlat_comb cs hω t _ (by simp) hνt κ (-μ)
  · unfold capD
    rw [hsc, map_add, map_smul, hyc, hyd, F59.BaseApi.rho_add, F59.BaseApi.rho_smul, F59.BaseApi.rho_add,
      F59.BaseApi.rho_add, F59.BaseApi.rho_smul, F59.BaseApi.rho_smul, F59.BaseApi.rho_smul,
      F59.BaseApi.rho_smul, hρj, hρν, hρt]
    module
  · unfold capS
    rw [hsc, map_sub, map_smul, hyc, hyd, F59.BaseApi.rho_sub, F59.BaseApi.rho_smul, F59.BaseApi.rho_add,
      F59.BaseApi.rho_add, F59.BaseApi.rho_smul, F59.BaseApi.rho_smul, F59.BaseApi.rho_smul,
      F59.BaseApi.rho_smul, hρj, hρν, hρt]
    module

end MpcGeneral

end F59.MpcAux
