/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsRd.Tw25main.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXTW25

open F1 F16 F18 HXT486 HXT487 HXT490

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace fold_rootAux

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
    {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

theorem mem_parts (P : CoxFactor) (x : P.B →₀ ℝ) :
    x ∈ aPos P.cs ↔ (x ∈ roots P.cs ∧ IsNonneg x) ∨ ∃ i, -simpleRoot i = x := by
  classical
  simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, roots, Set.mem_ofPred_eq, Prod.exists]

theorem mem_root (P : CoxFactor) {x : P.B →₀ ℝ} (hx : x ∈ aPos P.cs) : x ∈ roots P.cs := by
  rcases (mem_parts P x).1 hx with h | ⟨i, rfl⟩
  · exact h.1
  · exact (F16.Glue.neg_mem_roots_iff P.cs _).2 (F16.Glue.simpleRoot_mem_roots P.cs i)

theorem coord_delta (x : Q.B →₀ ℝ) (i : Q.B) : dV δ x i = x (δ.symm i) := by
  exact Finsupp.mapDomain_equiv_apply x i

theorem proj_coord (x : Q.B →₀ ℝ) (i : Q.B) :
    piD δ x i = (1/2 : ℝ) * (x i + x (δ.symm i)) := by
  simp [piD, Finsupp.smul_apply, Finsupp.add_apply, coord_delta, mul_add]

theorem proj_fixed (hδ2 : δ * δ = 1) (x : Q.B →₀ ℝ) : dV δ (piD δ x) = piD δ x := by
  have h : ∀ i, δ (δ i) = i := fun i => DFunLike.congr_fun (F := Equiv.Perm Q.B) hδ2 i
  ext i
  rw [coord_delta, proj_coord, proj_coord]
  have hi : δ.symm (δ.symm i) = i := δ.injective (δ.injective (by simp [h]))
  rw [hi, add_comm]

theorem coeff_pos (hF : IsFold Q δ Q' orb Lm ψ) (b : Q'.B) : 0 < (Real.sqrt ((orb b).card : ℝ))⁻¹ := by
  have h := Finset.card_pos.mpr (hF.orb_ne b)
  positivity

theorem coord_lm (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b)
    (x : Q'.B →₀ ℝ) : Lm x i = (Real.sqrt ((orb b).card : ℝ))⁻¹ * x b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finsupp.add_apply, hf, hg, mul_add]
  | single j r =>
    have eqs : (Finsupp.single j r : Q'.B →₀ ℝ) = r • simpleRoot j := by simp [simpleRoot]
    rw [eqs, map_smul, hF.lm_simple]
    have hij : i ∈ orb j ↔ j = b := by
      constructor
      · intro hj
        exact hF.orb_inj ((hF.orb_eq j i hj).trans (hF.orb_eq b i hi).symm)
      · rintro rfl
        exact hi
    by_cases e : j = b
    · subst j
      simp [simpleRoot, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, hi, mul_comm]
    · have hn := mt hij.1 e
      simp [simpleRoot, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, hn, e]

theorem proj_comm (hF : IsFold Q δ Q' orb Lm ψ) (g : Q'.G) (x : Q.B →₀ ℝ) :
    sig Q (ψ g) (piD δ x) = piD δ (sig Q (ψ g) x) := by
  have hc := (hF.psi_range (ψ g)).1 ⟨g,rfl⟩ x
  simp [piD, map_add, map_smul, hc]

theorem ray_simple (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b) :
    OnRay δ Lm (simpleRoot b) (simpleRoot i) := by
  classical
  rw [OnRay, hF.lm_simple, hF.orb_eq b i hi]
  have hd : dV δ (simpleRoot i) = simpleRoot (δ i) := by
    simp [dV, simpleRoot, Finsupp.mapDomain_single]
  rw [piD, hd]
  by_cases he : i = δ i
  · rw [← he]
    refine ⟨1, by norm_num, ?_⟩
    simp [← two_smul ℝ (simpleRoot i), smul_smul]
  · refine ⟨(Real.sqrt (({i, δ i} : Finset Q.B).card : ℝ))⁻¹ * 2, ?_, ?_⟩
    · rw [← hF.orb_eq b i hi]
      exact mul_pos (coeff_pos hF b) (by norm_num)
    · simp [he, smul_smul]

theorem ray_neg (hF : IsFold Q δ Q' orb Lm ψ) {b : Q'.B} {i : Q.B} (hi : i ∈ orb b) :
    OnRay δ Lm (-simpleRoot b) (-simpleRoot i) := by
  obtain ⟨t,ht,he⟩ := ray_simple hF hi
  refine ⟨t, ht, ?_⟩
  rw [map_neg, he]
  ext j
  simp [Finsupp.smul_apply, proj_coord, Finsupp.neg_apply]
  ring

theorem coord_sign (hF : IsFold Q δ Q' orb Lm ψ) {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs)
    {x : Q'.B →₀ ℝ} (hx : Lm x = piD δ a) (g : Q'.G) :
    IsNonneg (sig Q' g x) ∨ ∀ b, sig Q' g x b ≤ 0 := by
  have he : Lm (sig Q' g x) = piD δ (sig Q (ψ g) a) := by
    rw [hF.equivar, hx, proj_comm hF]
  have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs (ψ g) ha
  rcases (F20.Glue.root_nonneg_or_nonpos Q.cs _ hr).1 with hp | hn
  · left
    intro b
    obtain ⟨i,hi⟩ := hF.orb_ne b
    have e := DFunLike.congr_fun he i
    rw [coord_lm hF hi, proj_coord] at e
    have h1 := hp i
    have h2 := hp (δ.symm i)
    exact nonneg_of_mul_nonneg_right (e.ge.trans' (mul_nonneg (by norm_num) (add_nonneg h1 h2))) (coeff_pos hF b)
  · right
    intro b
    obtain ⟨i,hi⟩ := hF.orb_ne b
    have e := DFunLike.congr_fun he i
    rw [coord_lm hF hi, proj_coord] at e
    have h1 := hn i
    have h2 := hn (δ.symm i)
    exact nonpos_of_mul_nonpos_right (e.le.trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos h1 h2))) (coeff_pos hF b)

theorem pos_coord (P : CoxFactor) {x : P.B →₀ ℝ} (hx : x ≠ 0) (hp : IsNonneg x) :
    ∃ i, 0 < x i := by
  by_contra! h
  apply hx
  ext i
  exact (h i).antisymm (hp i)

theorem orbit_hits_simple (P : CoxFactor) (x : P.B →₀ ℝ) (hx : x ≠ 0) (hp : IsNonneg x)
    (hs : ∀ g : P.G, IsNonneg (sig P g x) ∨ ∀ b, sig P g x b ≤ 0) :
    ∃ (g : P.G) (i : P.B) (r : ℝ), 0 < r ∧ sig P g x = r • simpleRoot i := by
  classical
  by_contra h
  have step (g : P.G) (i : P.B) (hg : IsNonneg (sig P g x)) :
      IsNonneg (sig P (P.cs.simple i * g) x) := by
    rcases hs (P.cs.simple i * g) with hpos | hneg
    · exact hpos
    exfalso
    have hz (j : P.B) (hj : i ≠ j) : sig P g x j = 0 := by
      have he := hneg j
      unfold sig at he
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply] at he
      simp [Finsupp.sub_apply, simpleRoot, hj] at he
      exact le_antisymm he (hg j)
    have hne : sig P g x ≠ 0 := by
      intro e
      apply hx
      exact (F16.Glue.geometricRepresentation_apply_injective P.cs g) (e.trans (map_zero _).symm)
    obtain ⟨j,hj⟩ := pos_coord P hne hg
    have eqi : i = j := by
      by_contra hn
      exact hj.ne' (hz j hn)
    subst j
    apply h
    refine ⟨g,i,sig P g x i,hj,?_⟩
    ext k
    by_cases hk : i = k
    · subst k
      simp [simpleRoot]
    · simp [simpleRoot, hk, hz k hk]
  have hall (g : P.G) : IsNonneg (sig P g x) := by
    obtain ⟨w,rfl⟩ := P.cs.wordProd_surjective g
    induction w with
    | nil => simpa [sig, CoxeterSystem.wordProd_nil, F16.Glue.geometricRepresentation_one_apply] using hp
    | cons i w ih => exact step _ i ih
  let _ := Fintype.ofFinite P.G
  let u := ∑ g : P.G, sig P g x
  have hu (g : P.G) : sig P g u = u := by
    dsimp [u]
    rw [map_sum]
    simp only [sig, ← F16.Glue.geometricRepresentation_mul_apply]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => sig P k x)
  have hu0 := F16.Glue.lemma0_fix P.cs P.chi u (hu _)
  obtain ⟨i,hi⟩ := pos_coord P hx hp
  have hy := DFunLike.congr_fun hu0 i
  change (∑ g : P.G, sig P g x) i = 0 at hy
  rw [Finsupp.finsetSum_apply] at hy
  have hle := Finset.single_le_sum (f := fun g : P.G => sig P g x i)
    (fun g _ => hall g i) (Finset.mem_univ (1 : P.G))
  rw [hy] at hle
  exact hi.not_ge (by simpa [sig, F16.Glue.geometricRepresentation_one_apply] using hle)

theorem positive_lift (hδ2 : δ * δ = 1) (hF : IsFold Q δ Q' orb Lm ψ) {a : Q.B →₀ ℝ}
    (hr : a ∈ roots Q.cs) (hp : IsNonneg a) : ∃ y ∈ aPos Q'.cs, OnRay δ Lm y a := by
  obtain ⟨x,hx⟩ := (hF.lm_range _).2 (proj_fixed hδ2 a)
  have hpos (i : Q.B) : 0 ≤ piD δ a i := by
    rw [proj_coord]
    exact mul_nonneg (by norm_num) (add_nonneg (hp _) (hp _))
  have hxp : IsNonneg x := by
    intro b
    obtain ⟨i,hi⟩ := hF.orb_ne b
    have he := DFunLike.congr_fun hx i
    rw [coord_lm hF hi] at he
    exact nonneg_of_mul_nonneg_right (he.ge.trans' (hpos i)) (coeff_pos hF b)
  have hxn : x ≠ 0 := by
    intro h
    obtain ⟨i,hi⟩ := pos_coord Q (F16.Glue.root_ne_zero Q.cs hr) hp
    rw [h, map_zero] at hx
    have hc := DFunLike.congr_fun hx i
    rw [proj_coord] at hc
    have hd := hp (δ.symm i)
    change 0 = _ at hc
    linarith
  obtain ⟨g,b,r,hp',he⟩ := orbit_hits_simple Q' x hxn hxp (coord_sign hF hr hx)
  let y := sig Q' g⁻¹ (simpleRoot b)
  have he' : x = r • y := by
    have h := congrArg (sig Q' g⁻¹) he
    simpa [sig, F16.Glue.geometricRepresentation_inv_apply_apply, map_smul, y] using h
  refine ⟨y,(mem_parts _ _).2 (Or.inl ⟨⟨g⁻¹,b,rfl⟩,?_⟩), r⁻¹, inv_pos.mpr hp', ?_⟩
  · intro j
    have h := hxp j
    rw [he', Finsupp.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h hp'
  · rw [← hx, he', map_smul, smul_smul, inv_mul_cancel₀ hp'.ne', one_smul]

theorem ray_unique (hF : IsFold Q δ Q' orb Lm ψ) {a : Q.B →₀ ℝ} {y z : Q'.B →₀ ℝ}
    (hy : y ∈ aPos Q'.cs) (hz : z ∈ aPos Q'.cs) (hry : OnRay δ Lm y a) (hrz : OnRay δ Lm z a) :
    y = z := by
  obtain ⟨s,hs,hes⟩ := hry
  obtain ⟨t,ht,het⟩ := hrz
  have ey : y = (s/t) • z := by
    apply hF.lm_inj
    rw [map_smul, het, smul_smul, div_mul_cancel₀ _ ht.ne', hes]
  have norm (v : Q'.B →₀ ℝ) (hv : v ∈ aPos Q'.cs) :
      F16.CoxeterMatrix.geometricForm Q'.M v v = 1 := by
    obtain ⟨w,i,rfl⟩ := mem_root Q' hv
    exact F16.Glue.geometricForm_root_self Q'.cs w i
  have hsq := norm y hy
  simp only [ey, map_smul, LinearMap.smul_apply, norm z hz, smul_eq_mul, mul_one] at hsq
  have hst := div_pos hs ht
  have hfact : (s/t - 1) * (s/t + 1) = 0 := by nlinarith only [hsq]
  have h1 : s/t = 1 := by rcases mul_eq_zero.mp hfact with h | h <;> linarith
  simpa [h1] using ey

end fold_rootAux

/-- every almost positive root `a` of `Q` has
exactly one almost positive root `a'` of `Q'` on the ray of `π a`. -/
theorem fold_root (Q : CoxFactor) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1)
    (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G)
    (hF : IsFold Q δ Q' orb Lm ψ) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) :
    ∃! a' : Q'.B →₀ ℝ, a' ∈ aPos Q'.cs ∧ OnRay δ Lm a' a := by
  obtain ⟨y, hy, hr⟩ : ∃ y ∈ aPos Q'.cs, OnRay δ Lm y a := by
    rcases (fold_rootAux.mem_parts Q a).1 ha with ⟨hr,hp⟩ | ⟨i,rfl⟩
    · exact fold_rootAux.positive_lift hδ2 hF hr hp
    · obtain ⟨b,hi⟩ := hF.orb_cover i
      exact ⟨-simpleRoot b, (fold_rootAux.mem_parts _ _).2 (Or.inr ⟨b,rfl⟩),
        fold_rootAux.ray_neg hF hi⟩
  exact ⟨y, ⟨hy, hr⟩, fun z hz => fold_rootAux.ray_unique hF hz.1 hy hz.2 hr⟩

end HXTW25
