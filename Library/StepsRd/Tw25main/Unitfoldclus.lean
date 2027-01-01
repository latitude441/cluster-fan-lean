/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs
public import Library.StepsRd.Tw25main.Unitfoldroot
public import Library.StepsRd.Tw25main.Unitfoldonto
public import Library.StepsRd.Tw25main.Unitfoldorb

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_clusAux

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
  {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

private theorem orbit_disjoint (hF : IsFold Q δ Q' orb Lm ψ) {o p : Q'.B} {i : Q.B}
    (hi : i ∈ orb o) : i ∈ orb p ↔ p = o := by
  constructor
  · exact fun hj => hF.orb_inj ((hF.orb_eq p i hj).trans (hF.orb_eq o i hi).symm)
  · rintro rfl
    exact hi

private theorem lm_coeff (hF : IsFold Q δ Q' orb Lm ψ) {o : Q'.B} {i : Q.B} (hi : i ∈ orb o)
    (v : Q'.B →₀ ℝ) : Lm v i = (Real.sqrt ((orb o).card : ℝ))⁻¹ * v o := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, Finsupp.add_apply, ha, hb, mul_add]
  | single p r =>
    have he : Finsupp.single p r = r • F16.simpleRoot p := by simp [F16.simpleRoot]
    rw [he, map_smul, hF.lm_simple]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply, F16.simpleRoot, Finsupp.single_apply]
    by_cases hp : p = o
    · subst p
      simp [hi, mul_comm]
    · have hn := (orbit_disjoint hF hi).not.mpr hp
      simp [hn, hp]

private theorem dv_as_theta (v : Q.B →₀ ℝ) : dV δ v = F20.thetaV δ v :=
  (HXT488Aux.thetaV_eq_mapDomain _ _).symm

private theorem simple_ray (hF : IsFold Q δ Q' orb Lm ψ) {o : Q'.B} {i : Q.B} (hi : i ∈ orb o) :
    OnRay δ Lm (simpleRoot o) (simpleRoot i) := by
  classical
  rw [OnRay, hF.lm_simple, piD, dv_as_theta]
  change ∃ t : ℝ, 0 < t ∧ _ = t • ((1 / 2 : ℝ) • (simpleRoot i + F20.thetaV δ (F20.simpleRoot i)))
  rw [F20.Glue.thetaV_simpleRoot, hF.orb_eq o i hi]
  change ∃ t : ℝ, 0 < t ∧ _ = t • ((1 / 2 : ℝ) • (simpleRoot i + simpleRoot (δ i)))
  by_cases hf : i = δ i
  · rw [← hf]
    refine ⟨1, by norm_num, ?_⟩
    simp [← two_smul ℝ, smul_smul]
  · refine ⟨2 * (Real.sqrt 2)⁻¹, by positivity, ?_⟩
    simp [hf, smul_smul, mul_comm]

private theorem ray_neg {x : Q'.B →₀ ℝ} {y : Q.B →₀ ℝ} (h : OnRay δ Lm x y) : OnRay δ Lm (-x) (-y) := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨t, ht, ?_⟩
  simpa only [piD, dv_as_theta, map_neg, ← neg_add, smul_neg] using congrArg Neg.neg he

private theorem pos_simple (P : CoxFactor) (i : P.B) : simpleRoot i ∈ aPos P.cs :=
  (F20.Glue.mem_aPos P.cs _).2 (Or.inl (F20.TauApi.TauInt.simpleRoot_mem_positiveRoots P.cs i))

private theorem neg_simple (P : CoxFactor) (i : P.B) : -simpleRoot i ∈ aPos P.cs :=
  (F20.Glue.mem_aPos P.cs _).2 (Or.inr ⟨i, rfl⟩)

private theorem dv_simple (i : Q.B) : dV δ (simpleRoot i) = simpleRoot (δ i) := by
  rw [dv_as_theta]
  exact F20.Glue.thetaV_simpleRoot δ i

private theorem dv_neg (a : Q.B →₀ ℝ) : dV δ (-a) = -dV δ a := by
  simp only [dv_as_theta, map_neg]

variable (hF : IsFold Q δ Q' orb Lm ψ) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)

include hF hδ hδ2 hδ1 in
private theorem simple_match {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {a' : Q'.B →₀ ℝ}
    (ha' : a' ∈ aPos Q'.cs) (h : OnRay δ Lm a' a) (o : Q'.B) :
    (a' = simpleRoot o ↔ ∃ i ∈ orb o, a = simpleRoot i) ∧
    (a' = -simpleRoot o ↔ ∃ i ∈ orb o, a = -simpleRoot i) := by
  obtain ⟨i, hi⟩ := hF.orb_ne o
  have hd : δ i ∈ orb o := by rw [hF.orb_eq o i hi]; simp
  have un := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a ha
  constructor
  · constructor
    · rintro rfl
      rcases fold_orb Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ a (pos_simple Q i) ha _ (simple_ray hF hi) h with he | he
      · exact ⟨i, hi, he⟩
      · exact ⟨δ i, hd, he.trans (dv_simple i)⟩
    · rintro ⟨j, hj, rfl⟩
      exact un.unique ⟨ha', h⟩ ⟨pos_simple Q' o, simple_ray hF hj⟩
  · constructor
    · rintro rfl
      rcases fold_orb Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ a (neg_simple Q i) ha _
        (ray_neg (simple_ray hF hi)) h with he | he
      · exact ⟨i, hi, he⟩
      · exact ⟨δ i, hd, by rw [he, dv_neg, dv_simple]⟩
    · rintro ⟨j, hj, rfl⟩
      exact un.unique ⟨ha', h⟩ ⟨neg_simple Q' o, ray_neg (simple_ray hF hj)⟩

private noncomputable abbrev cAct (P : CoxFactor) :=
  F16.CoxeterSystem.geometricRepresentation P.cs (P.chi.prod true * P.chi.prod false)

include hδ in
private theorem pi_cox (a : Q.B →₀ ℝ) : piD δ (cAct Q a) = cAct Q (piD δ a) := by
  simp only [piD, dv_as_theta, map_smul, map_add]
  have he : F20.thetaV δ (cAct Q a) = cAct Q (F20.thetaV δ a) :=
    (F20.lemma0_comm Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).2.1 a
  rw [he]

private noncomputable abbrev colourAct (P : CoxFactor) (e : Bool) := sig P (P.chi.prod e)

private theorem negate_colour (P : CoxFactor) {e : Bool} {i : P.B} (hi : P.chi.colour i = e) :
    colourAct P e (simpleRoot i) = -simpleRoot i :=
  F20.TauApi.TauInt.prod_simpleRoot_self P.cs (F20.Glue.ofF16 P.chi) hi

private theorem keep_coeff (P : CoxFactor) {e : Bool} {i : P.B} (hi : P.chi.colour i ≠ e) (v : P.B →₀ ℝ) :
    (colourAct P e v) i = v i :=
  F20.TauApi.TauInt.prod_apply_of_colour_ne P.cs (F20.Glue.ofF16 P.chi) e v hi

private theorem basis_expand (P : CoxFactor) (v : P.B →₀ ℝ) : ∑ j, v j • simpleRoot j = v := by
  classical
  ext i
  simp [F16.simpleRoot]

include hF hδ in
private theorem lm_colour (e : Bool) (y : Q'.B →₀ ℝ) : Lm (colourAct Q' e y) = colourAct Q e (Lm y) := by
  classical
  -- Both colour products negate the folded simples of colour e. Their difference
  -- lies in the span of those simples and is orthogonal to that span.
  let z := Lm (colourAct Q' e y) - colourAct Q e (Lm y)
  let G := F20.CoxeterMatrix.geometricForm Q.M
  have hfix (v : Q'.B →₀ ℝ) : dV δ (Lm v) = Lm v := (hF.lm_range _).mp ⟨v, rfl⟩
  have hcomm (v : Q.B →₀ ℝ) : dV δ (colourAct Q e v) = colourAct Q e (dV δ v) := by
    simp only [dv_as_theta]
    exact (F20.lemma0_comm Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).1 e v
  have hfixz : dV δ z = z := by
    change dV δ (_ - _) = _ - _
    have hsub (v w : Q.B →₀ ℝ) : dV δ (v - w) = dV δ v - dV δ w := by simp only [dv_as_theta, map_sub]
    rw [hsub, hcomm, hfix, hfix]
  obtain ⟨w, hw⟩ := (hF.lm_range z).mpr hfixz
  have horth (o : Q'.B) (hc : Q'.chi.colour o = e) : G (Lm (simpleRoot o)) z = 0 := by
    have hn : colourAct Q e (Lm (simpleRoot o)) = -Lm (simpleRoot o) := by
      rw [hF.lm_simple, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact negate_colour Q ((hF.colour o i hi).symm.trans hc)
    have hf (v : Q'.B →₀ ℝ) : sig Q (ψ (Q'.chi.prod e)) (Lm v) = Lm (colourAct Q' e v) :=
      (hF.equivar _ _).symm
    have h1 := F20.Glue.geometricForm_geometricRepresentation Q.cs (ψ (Q'.chi.prod e)) (Lm (simpleRoot o)) (Lm y)
    change G (sig Q _ _) (sig Q _ _) = _ at h1
    rw [hf, hf, negate_colour Q' hc, map_neg, map_neg, LinearMap.neg_apply] at h1
    have h2 := F20.Glue.geometricForm_geometricRepresentation Q.cs (Q.chi.prod e) (Lm (simpleRoot o)) (Lm y)
    change G (colourAct Q e _) (colourAct Q e _) = _ at h2
    rw [hn, map_neg, LinearMap.neg_apply] at h2
    change G _ (_ - _) = 0
    rw [map_sub]
    linarith
  have hw0 (o : Q'.B) (hc : Q'.chi.colour o ≠ e) : w o = 0 := by
    obtain ⟨i, hi⟩ := hF.orb_ne o
    have hci : Q.chi.colour i ≠ e := by rwa [← hF.colour o i hi]
    have he := DFunLike.congr_fun hw i
    change Lm w i = (Lm (colourAct Q' e y) - colourAct Q e (Lm y)) i at he
    rw [Finsupp.sub_apply, keep_coeff Q hci, lm_coeff hF hi, lm_coeff hF hi, lm_coeff hF hi,
      keep_coeff Q' hc, sub_self] at he
    have hcard : 0 < ((orb o).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr (hF.orb_ne o))
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  have hz : G z z = 0 := by
    conv_lhs => lhs; rw [← hw, ← basis_expand Q' w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro o _
    by_cases hc : Q'.chi.colour o = e
    · rw [horth o hc, mul_zero]
    · rw [hw0 o hc, zero_mul]
  exact sub_eq_zero.mp (by
    by_contra h
    exact (F20.Glue.geometricForm_pos Q.cs z h).ne' hz)

include hF hδ in
private theorem lm_cox (y : Q'.B →₀ ℝ) : Lm (cAct Q' y) = cAct Q (Lm y) := by
  change Lm ((F16.CoxeterSystem.geometricRepresentation Q'.cs) (_ * _) y) =
    (F16.CoxeterSystem.geometricRepresentation Q.cs) (_ * _) (Lm y)
  simp only [map_mul, Module.End.mul_apply]
  exact (lm_colour hF hδ true _).trans (congrArg (colourAct Q true) (lm_colour hF hδ false y))

include hF in
private theorem colour_exists {p : Q.B → Prop} {p' : Q'.B → Prop}
    (hm : ∀ o, p' o ↔ ∃ i ∈ orb o, p i) (e : Bool) :
    (∃ o, Q'.chi.colour o = e ∧ p' o) ↔ ∃ i, Q.chi.colour i = e ∧ p i := by
  constructor
  · rintro ⟨o, hc, hp⟩
    obtain ⟨i, hi, hpi⟩ := (hm o).mp hp
    exact ⟨i, (hF.colour o i hi).symm.trans hc, hpi⟩
  · rintro ⟨i, hc, hp⟩
    obtain ⟨o, hi⟩ := hF.orb_cover i
    exact ⟨o, (hF.colour o i hi).trans hc, (hm o).mpr ⟨i, hi, hp⟩⟩

include hF hδ hδ2 hδ1 in
private theorem rot_ray {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {a' : Q'.B →₀ ℝ}
    (ha' : a' ∈ aPos Q'.cs) (h : OnRay δ Lm a' a) : OnRay δ Lm (Rphi Q'.chi a') (Rphi Q.chi a) := by
  classical
  have hm := simple_match hF hδ hδ2 hδ1 ha ha' h
  have hp := colour_exists hF (fun o => (hm o).1) false
  have hn := colour_exists hF (fun o => (hm o).2) true
  unfold F16.Rphi
  by_cases hp₀ : ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i
  · rw [ite_eq_left (hp.mpr hp₀), ite_eq_left hp₀]
    exact ray_neg h
  rw [ite_eq_right (hp.not.mpr hp₀), ite_eq_right hp₀]
  by_cases hn₀ : ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i
  · rw [ite_eq_left (hn.mpr hn₀), ite_eq_left hn₀]
    exact ray_neg h
  rw [ite_eq_right (hn.not.mpr hn₀), ite_eq_right hn₀]
  obtain ⟨t, ht, he⟩ := h
  refine ⟨t, ht, ?_⟩
  change Lm (cAct Q' a') = t • piD δ (cAct Q a)
  rw [lm_cox hF hδ, pi_cox hδ, he, map_smul]

private noncomputable abbrev chi32 (P : CoxFactor) := F32.Glue.ofF20 (F20.Glue.ofF16 P.chi)

private theorem rot_stable (P : CoxFactor) :
    Set.BijOn (Rphi P.chi) (aPos P.cs : Set (P.B →₀ ℝ)) (aPos P.cs : Set (P.B →₀ ℝ)) :=
  (F32.tau_aPos P.cs (chi32 P)).2

private theorem rot_mem (P : CoxFactor) {a : P.B →₀ ℝ} (ha : a ∈ aPos P.cs) (k : ℕ) :
    (Rphi P.chi)^[k] a ∈ aPos P.cs := (rot_stable P).mapsTo.iterate k ha

include hF hδ hδ2 hδ1 in
private theorem iter_ray {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) {a' : Q'.B →₀ ℝ}
    (ha' : a' ∈ aPos Q'.cs) (h : OnRay δ Lm a' a) (k : ℕ) :
    OnRay δ Lm ((Rphi Q'.chi)^[k] a') ((Rphi Q.chi)^[k] a) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rot_ray hF hδ hδ2 hδ1 (rot_mem Q ha k) (rot_mem Q' ha' k) ih

private def compatibleEq (P : CoxFactor) (a b : P.B →₀ ℝ) := a = b ∨ Compat P.chi a b

private theorem iter_compat (P : CoxFactor) {a b : P.B →₀ ℝ} (ha : a ∈ aPos P.cs) (hb : b ∈ aPos P.cs)
    (k : ℕ) : compatibleEq P ((Rphi P.chi)^[k] a) ((Rphi P.chi)^[k] b) ↔ compatibleEq P a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    let x := (Rphi P.chi)^[k] a
    let y := (Rphi P.chi)^[k] b
    change compatibleEq P (Rphi P.chi x) (Rphi P.chi y) ↔ compatibleEq P x y
    by_cases he : x = y
    · simp [compatibleEq, he]
    have hx := rot_mem P ha k
    have hy := rot_mem P hb k
    have hne : Rphi P.chi x ≠ Rphi P.chi y := fun h => he ((rot_stable P).injOn hx hy h)
    simp only [compatibleEq, hne, he, false_or]
    exact ((F32.ifr22_fzDC P.cs P.irr (chi32 P)).1 x hx y hy he).2.1

private theorem neg_compat (P : CoxFactor) (i : P.B) {b : P.B →₀ ℝ} (hb : b ∈ aPos P.cs) :
    compatibleEq P (-simpleRoot i) b ↔ b i ≤ 0 := by
  classical
  rcases (F20.Glue.mem_aPos P.cs _).mp hb with hp | ⟨j, rfl⟩
  · have hn : -simpleRoot i ≠ b := (F20.TauApi.TauInt.ne_neg_simpleRoot_of_nonneg hp.2 i).symm
    simp only [compatibleEq, hn, false_or]
    have he : Compat P.chi (-simpleRoot i) b ↔ b i = 0 :=
      (F32.ifr22_fzDC P.cs P.irr (chi32 P)).2.1 i b hp
    rw [he]
    exact ⟨fun h => h.le, fun h => le_antisymm h (hp.2 i)⟩
  · have hn : (-simpleRoot j) i ≤ 0 := neg_nonpos.mpr (F20.TauApi.TauInt.simpleRoot_nonneg j i)
    refine iff_of_true ?_ hn
    by_cases he : i = j
    · exact Or.inl (by subst j; rfl)
    · exact Or.inr ((F32.ifr22_fzDC P.cs P.irr (chi32 P)).2.2.1 i j he)

include hF hδ2 in
private theorem coeff_nonpos {b : Q.B →₀ ℝ} (hb : b ∈ aPos Q.cs) {b' : Q'.B →₀ ℝ}
    (h : OnRay δ Lm b' b) {o : Q'.B} {i : Q.B} (hi : i ∈ orb o) :
    b' o ≤ 0 ↔ b i ≤ 0 ∧ b (δ i) ≤ 0 := by
  obtain ⟨t, ht, he⟩ := h
  have hc := DFunLike.congr_fun he i
  have hinv : δ (δ i) = i := congrArg (fun p : Equiv.Perm Q.B => p i) hδ2
  have hd : dV δ b i = b (δ i) := by
    rw [dv_as_theta]
    simpa only [hinv] using F20.Glue.thetaV_apply δ b (δ i)
  simp only [lm_coeff hF hi, piD, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply, hd] at hc
  have hcard : 0 < ((orb o).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr (hF.orb_ne o))
  have hs : 0 < (Real.sqrt ((orb o).card : ℝ))⁻¹ := by positivity
  have sign_iff (m x : ℝ) (hm : 0 < m) : m * x ≤ 0 ↔ x ≤ 0 := by
    constructor
    · intro hmx
      by_contra! hx
      exact (mul_pos hm hx).not_ge hmx
    · exact mul_nonpos_of_nonneg_of_nonpos hm.le
  have iff_sum : b' o ≤ 0 ↔ b i + b (δ i) ≤ 0 := by
    calc b' o ≤ 0 ↔ (Real.sqrt ((orb o).card : ℝ))⁻¹ * b' o ≤ 0 := (sign_iff _ _ hs).symm
         _ ↔ _ := by rw [hc, sign_iff _ _ ht, sign_iff _ _ (by norm_num : (0:ℝ) < 1/2)]
  rw [iff_sum]
  constructor
  · intro hle
    rcases (F20.Glue.mem_aPos Q.cs b).mp hb with hp | ⟨j, rfl⟩
    · have h1 := hp.2 i
      have h2 := hp.2 (δ i)
      exact ⟨by linarith, by linarith⟩
    · exact ⟨neg_nonpos.mpr (F20.TauApi.TauInt.simpleRoot_nonneg j i),
        neg_nonpos.mpr (F20.TauApi.TauInt.simpleRoot_nonneg j (δ i))⟩
  · exact fun hc => add_nonpos hc.1 hc.2

include hδ in
private theorem dv_mem {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : dV δ a ∈ aPos Q.cs := by
  have h := (F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).1
  rw [dv_as_theta]
  exact (Set.image_subset_iff.mp h.subset) ha

include hδ in
private theorem rot_dv (a : Q.B →₀ ℝ) (k : ℕ) : (Rphi Q.chi)^[k] (dV δ a) = dV δ ((Rphi Q.chi)^[k] a) := by
  rw [dv_as_theta, dv_as_theta]
  have h : Function.Semiconj (F20.thetaV δ) (Rphi Q.chi) (Rphi Q.chi) :=
    fun x => ((F20.lemma0_stable Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).2.2.2 x).2.1
  exact (h.iterate_right k a).symm

include hF hδ hδ2 hδ1 in
private theorem compatible_fibre {a b : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hb : b ∈ aPos Q.cs)
    {a' b' : Q'.B →₀ ℝ} (ha' : a' ∈ aPos Q'.cs) (hb' : b' ∈ aPos Q'.cs)
    (hra : OnRay δ Lm a' a) (hrb : OnRay δ Lm b' b) :
    compatibleEq Q' a' b' ↔ compatibleEq Q a b ∧ compatibleEq Q (dV δ a) b := by
  -- Rotate the first folded root to a negative simple. Its two lifts then test
  -- the two coefficients contributing to the folded orbit coefficient.
  obtain ⟨k, o, hneg⟩ := (F32.path_E Q'.cs Q'.irr (chi32 Q')).2 a' ha'
  change (Rphi Q'.chi)^[k] a' = -simpleRoot o at hneg
  have hmatch := simple_match hF hδ hδ2 hδ1 (rot_mem Q ha k) (rot_mem Q' ha' k)
    (iter_ray hF hδ hδ2 hδ1 ha ha' hra k) o
  obtain ⟨i, hi, hni⟩ := hmatch.2.mp hneg
  rw [← iter_compat Q' ha' hb' k, ← iter_compat Q ha hb k, ← iter_compat Q (dv_mem hδ ha) hb k,
    rot_dv hδ, hneg, hni, dv_neg, dv_simple, neg_compat Q' o (rot_mem Q' hb' k),
    neg_compat Q i (rot_mem Q hb k), neg_compat Q (δ i) (rot_mem Q hb k)]
  exact coeff_nonpos hF hδ2 (rot_mem Q hb k) (iter_ray hF hδ hδ2 hδ1 hb hb' hrb k) hi

private theorem face_iff (P : CoxFactor) (S : Finset (P.B →₀ ℝ)) (hS : S ⊆ aPos P.cs) :
    S ∈ gammaC P.chi ↔ ∀ a ∈ S, ∀ b ∈ S, compatibleEq P a b := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset, hS, true_and]
  constructor
  · intro h a ha b hb
    exact or_iff_not_imp_left.mpr (h a ha b hb)
  · intro h a ha b hb hne
    exact (h a ha b hb).resolve_left hne

end fold_clusAux

/-- a `δ`-invariant set `T` of almost positive roots of `Q` is a face of
`Γ(Q)` iff the set `T'` of roots of `Q'` on the rays of `π(T)` is a face of `Γ(Q')`. -/
theorem fold_clus (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (T : Finset (Q.B →₀ ℝ)) (hT : T ⊆ aPos Q.cs) (hTδ : T.image (dV δ) = T)
    (T' : Finset (Q'.B →₀ ℝ)) (hT' : ∀ a', a' ∈ T' ↔ a' ∈ aPos Q'.cs ∧ ∃ a ∈ T, OnRay δ Lm a' a) :
    T ∈ gammaC Q.chi ↔ T' ∈ gammaC Q'.chi := by
  classical
  have hsub : T' ⊆ aPos Q'.cs := fun a ha => ((hT' a).mp ha).1
  have hmap (a) (ha : a ∈ T) : ∃ a' ∈ T', OnRay δ Lm a' a := by
    obtain ⟨a', ⟨ha', hr⟩, _⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a (hT ha)
    exact ⟨a', (hT' a').mpr ⟨ha', a, ha, hr⟩, hr⟩
  rw [fold_clusAux.face_iff Q T hT, fold_clusAux.face_iff Q' T' hsub]
  constructor
  · intro hc a' ha' b' hb'
    obtain ⟨a, ha, hra⟩ := ((hT' a').mp ha').2
    obtain ⟨b, hb, hrb⟩ := ((hT' b').mp hb').2
    have hda : dV δ a ∈ T := hTδ ▸ Finset.mem_image_of_mem (dV δ) ha
    exact (fold_clusAux.compatible_fibre hF hδ hδ2 hδ1 (hT ha) (hT hb) (hsub ha') (hsub hb') hra hrb).mpr
      ⟨hc a ha b hb, hc _ hda b hb⟩
  · intro hc a ha b hb
    obtain ⟨a', ha', hra⟩ := hmap a ha
    obtain ⟨b', hb', hrb⟩ := hmap b hb
    exact ((fold_clusAux.compatible_fibre hF hδ hδ2 hδ1 (hT ha) (hT hb) (hsub ha') (hsub hb') hra hrb).mp
      (hc a' ha' b' hb')).1

end HXTW25
