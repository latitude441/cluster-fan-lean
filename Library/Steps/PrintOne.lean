/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintCut
public import Library.Steps.Mlweak
public import Library.Steps.Fancuts
public import Library.Steps.Viii1step
public import Library.Steps.Mopoly
public import Library.Steps.Fantrunc
public import Library.Steps.Fantwo

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Two clusters (`m = 1`): the two expansions are inverse to each other, and part (1) of the lemma on `X_s`

Source: "Cluster parking functions and the doubled cluster fan", Proposition 3.11 (the inverse pair) and Lemma 4.6 (1) at `m = 1`.
The file translates the lifts `(i, m)` of the labels of a cluster to places `(t, j)`.
-/

namespace PRINTONE

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C
open FANCHAR (Lists HH eA eB lft time num IsWindow spA spB)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

/-- the places of the lifts of the labels that `a` lists -/
def IsP (χ : Bicolouring cs) (a : B → B →₀ ℝ) (P : B × ℤ → ℤ × B) : Prop :=
  ∀ p, Pl χ (P p) ∧ (P p).1 = time χ (a p.1) p.2 ∧ dd χ (P p) = ρ (χ.prod false) (lft χ p.2 (a p.1))

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {P P' : B × ℤ → ℤ × B}
variable (hP : IsP cs χ a P) (hP' : IsP cs χ a' P')

include hM ha in
theorem isP_ex : ∃ P, IsP cs χ a P := by
  choose P hP using fun p : B × ℤ => VIII1STEP.lift_exists cs χ hM (FANCHAR.mem_ap cs χ ha p.1) p.2
  exact ⟨P, hP⟩

theorem per_one : per χ 1 = hh + 2 := by unfold per; push_cast; ring

include hP in
theorem P_lif (p : B × ℤ) : P p ∈ MLWEAK.Lfs χ a := ⟨(hP p).1, p.1, p.2, (hP p).2.1, (hP p).2.2⟩

include hM hP in
theorem P_sur {x : ℤ × B} (hx : x ∈ MLWEAK.Lfs χ a) : ∃ p, P p = x := by
  obtain ⟨h0, i, m, h1, h2⟩ := hx
  exact ⟨(i, m), VIII1STEP.place_ext cs χ hM ((hP (i, m)).2.1.trans h1.symm) ((hP (i, m)).2.2.trans h2.symm)⟩

include hM ha hP in
theorem P_inj : Function.Injective P := by
  rintro ⟨i, m⟩ ⟨i', m'⟩ h
  have h1 := VIII1STEP.lift_num cs χ hM (FANCHAR.mem_ap cs χ ha i) (hP (i, m)).2.1
  have h2 := VIII1STEP.lift_num cs χ hM (FANCHAR.mem_ap cs χ ha i') (hP (i', m')).2.1
  rw [h] at h1
  have hm : m = m' := h1.symm.trans h2
  subst hm
  have h3 := (hP (i, m)).2.2
  rw [h, (hP (i', m)).2.2] at h3
  have h4 := ha.1 (MOPOLY.lft_inj cs χ m (MOPOLY.c0_inj cs χ h3))
  exact Prod.ext h4.symm rfl

/-! ### the two expansions of a pair of clusters

The next two lemmas are the parts of the file `Fanchar` that Proposition 3.11 needs. They are stated apart, so that the proofs here do not depend on the first proof of the sign law. -/

include hM ha ha' in
/-- the matrix `(G_ab)` of two clusters: existence, the data of the pair, uniqueness -/
theorem pair_ex : ∃ G : Matrix B B ℝ, SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (HXT41.levIdx χ v : ℤ)) a a' G ∧ IsWindow χ a a' G ∧ ∀ G', IsWindow χ a a' G' → G' = G := by
  obtain ⟨G, hG⟩ := F79.Kit.exists_window F80.Opt77.hx77 cs hM χ a a' ha.1 ha.2
  have hP : SGAL.Gal.Pair (SGINST.deck cs χ hM) (fun v => (HXT41.levIdx χ v : ℤ)) a a' G := by
    refine ⟨ha.1, ha'.1, SGINST.base_of_cluster cs χ hM ha.2, SGINST.base_of_cluster cs χ hM ha'.2, fun j => ?_⟩
    conv_lhs => rw [hG j]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold F79.winLift
    by_cases h : HXT41.levIdx χ (a i) ≤ HXT41.levIdx χ (a' j) + 1
    · rw [ite_eq_left h, ite_eq_left (show (HXT41.levIdx χ (a i) : ℤ) ≤ HXT41.levIdx χ (a' j) + 1 by exact_mod_cast h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ (HXT41.levIdx χ (a i) : ℤ) ≤ HXT41.levIdx χ (a' j) + 1 by exact_mod_cast h), SGINST.deck_neg_one]
  have hw : IsWindow χ a a' G := fun j => hP.exp' j
  refine ⟨G, hP, hw, fun G' hG' => ?_⟩
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
  ext i j
  have hs : (0 : B →₀ ℝ) = ∑ i, (G' i j - G i j) • (SGINST.deck cs χ hM).f (0 + SGAL.Gal.kap (SGINST.gal cs χ hM) (fun v => (HXT41.levIdx χ v : ℤ)) (a i) (a' j)) (a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib, zero_add]
    have e1 := hG' j
    have e2 := hP.exp' j
    exact (sub_eq_zero.2 (e1.symm.trans e2)).symm
  have := SGAL.Gal.coef_zero hC _ (hP.lift_inj j 0)
    (fun i => (HXT41.levIdx χ (a i) : ℤ) + SGAL.Gal.kap (SGINST.gal cs χ hM) (fun v => (HXT41.levIdx χ v : ℤ)) (a i) (a' j) * ((SGINST.gal cs χ hM).h + 2))
    (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) ((HXT41.levIdx χ (a' j) : ℤ) - (SGINST.gal cs χ hM).h) (fun i' => (hP.time i' j).1)
    (fun i' => by have := (hP.time i' j).2; omega) _ hs ((HXT41.levIdx χ (a' j) : ℤ) - (SGINST.gal cs χ hM).h) (fun _ _ => map_zero _) i (hP.time i j).1
  linarith [this]

include hM ha ha' hG in
/-- the expansions of the lifts of `C` in the lifts of `D`, forward in time, and the independence of the vectors `b̃` -/
theorem inv_pair : (∃ (K : B → B → ℝ) (n : B → B → ℤ), (∀ i j, K j i ≠ 0 → (HXT41.levIdx χ (a i) : ℤ) ≤ time χ (a' j) (n i j) ∧ time χ (a' j) (n i j) ≤ HXT41.levIdx χ (a i) + χ.order) ∧
      (∀ i, a i = ∑ j, K j i • lft χ (n i j) (a' j)) ∧ ∀ i m, eA (i, m) = ∑ j, K j i • eB χ a a' G (j, m + n i j)) ∧
    LinearIndependent ℝ (eB χ a a' G) := by
  obtain ⟨G0, hP, hw, hu⟩ := pair_ex cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := FANCHAR.fwd cs χ hM ha ha' hP hG
  have hGK := FANCHAR.laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (FANCHAR.sub G κ) (FANCHAR.sub (fun b i => K i b) (fun b i => σ i b))
    (FANCHAR.sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (FANCHAR.sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Module.Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Module.Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))
  let bB : Module.Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := fun p => congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Module.Basis.map_apply, hA]; exact FANCHAR.sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := FANCHAR.sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  refine ⟨⟨fun j i => K i j, σ, hKt, hKx, hAB⟩, ?_⟩
  rw [show eB χ a a' G = bB from funext fun p => (hB p).symm]
  exact bB.linearIndependent

end PRINTONE

namespace PRINTONE

open F1 F16 F74 FANCHAR FANTRUNC SGAL SGAL.Gal
open HXT41 (levIdx)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

/-- The truncation lemma of the release (`FANTRUNC.UNIT_FANTRUNC`). Its proof is copied here with `pair_ex` for the existence of the pair matrix. -/
theorem trunc1 : UNIT_FANTRUNC := by
  intro B W _ _ M _ _ cs hM χ a ha b hb y hy n m h1 h2 N g hN hg
  obtain ⟨Γ, hP, -⟩ := PRINTONE.pair_ex cs χ hM ha ha
  let G := SGINST.gal cs χ hM
  let T := SGINST.deck cs χ hM
  let C := CL T (Finset.univ.image a) (fun v => (levIdx χ v : ℤ))
  have hC : Clu G C := clu_CL T hP.hA
  have hgh : G.h = χ.order := rfl
  have h2o := SGINST.two_le_order cs χ hM
  set τ := time χ b n with hτ
  set s := time χ y m with hs
  have hbF : lft χ n b ∈ G.Fr τ := mem_Fr cs χ hM hb n
  have hyF : lft χ m y ∈ G.Fr s := mem_Fr cs χ hM hy m
  have hmem : ∀ i, lft χ (N i) (a i) ∈ C (time χ (a i) (N i)) := fun i => hP.memA.mpr ⟨i, N i, rfl, rfl⟩
  have hly : lft χ m (xv χ y) = G.X (lft χ m y) := (X_lft cs χ m y).symm
  have hlb : lft χ n (xv χ b) = G.X (lft χ n b) := (X_lft cs χ n b).symm
  rw [hly, hlb]
  set ly := G.X (lft χ m y) with hlyd
  have hip : ∀ u v, ip M u v = G.B u v := fun u v => rfl
  simp only [hip]
  -- the coefficient at the last time of the window is zero
  have hlast : ∀ i, time χ (a i) (N i) = τ + 1 → g i = 0 := by
    intro i hi
    have hinj : Function.Injective fun i => lft χ (N i) (a i) := by
      intro i i' h
      by_contra hne
      have m1 := hmem i; have m2 := hmem i'
      simp only at h
      rw [← h] at m2
      have hL := G.wt_self (hC.sub _ m1)
      have k1 := hN i; have k2 := hN i'
      rcases lt_trichotomy (time χ (a i) (N i)) (time χ (a i') (N i')) with hlt | heq | hlt
      · have := hC.van _ _ _ _ m1 m2 hlt (by omega)
        rw [hL] at this; exact one_ne_zero this
      · have hNN : N i = N i' := by
          have b1 := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; have b2 := (F79.Base.spec cs hM χ (mem_ap cs χ ha i')).1
          unfold time at heq
          have hLp : (0 : ℤ) < χ.order + 2 := by positivity
          by_contra hn
          rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
        rw [hNN] at h
        exact hne (ha.1 (T.inj _ h))
      · have := hC.van _ _ _ _ m2 m1 hlt (by omega)
        rw [hL] at this; exact one_ne_zero this
    refine coef_zero hC _ hinj (fun i => time χ (a i) (N i)) hmem (τ - χ.order) (fun i => (hN i).1) (fun i => by have := (hN i).2; rw [hgh]; linarith) g hg (τ + 1) (fun i' hi' => ?_) i hi.ge
    have e : time χ (a i') (N i') = τ + 1 := le_antisymm (hN i').2 hi'
    exact G.wt_adj (e ▸ hC.sub _ (hmem i')) hbF
  have hXb : G.X (lft χ n b) = ∑ i, g i • G.X (lft χ (N i) (a i)) := by
    rw [hg, map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hsum : (∑ i, if s ≤ time χ (a i) (N i) then g i * G.B (lft χ (N i) (a i)) ly else 0) +
      (∑ i, if time χ (a i) (N i) < s then g i * G.B (lft χ (N i) (a i)) ly else 0) = G.B (lft χ n b) ly := by
    rw [hg, map_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : s ≤ time χ (a i) (N i)
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.1 h), zero_add]
  -- the lower part
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = s - 1 - τ + χ.order := ⟨(s - 1 - τ + χ.order).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hdX : ∀ i, G.X (lft χ (N i) (a i)) - G.c (G.X (lft χ (N i) (a i))) = lft χ (N i) (a i) := fun i => G.X_sub _
  have hadj : ∀ i, time χ (a i) (N i) = s - 1 → G.B (lft χ (N i) (a i)) ly = 0 := by
    intro i hi
    rw [G.symm]
    exact G.wt_adj (show lft χ m y ∈ G.Fr (s - 1 + 1) by rw [sub_add_cancel]; exact hyF) (hi ▸ hC.sub _ (hmem i))
  have hrunb : ∀ i, G.run C (τ - χ.order) k (G.X (lft χ (N i) (a i))) = if time χ (a i) (N i) < s - 1 then G.c (G.X (lft χ (N i) (a i))) else G.X (lft χ (N i) (a i)) := by
    intro i
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = time χ (a i) (N i) - (τ - χ.order) := ⟨(time χ (a i) (N i) - (τ - χ.order)).toNat, Int.toNat_of_nonneg (by linarith [(hN i).1])⟩
    have hm0 : lft χ (N i) (a i) ∈ C (τ - χ.order + n0) := by rw [hn0, add_sub_cancel]; exact hmem i
    have hh := (hN i).2
    by_cases h : time χ (a i) (N i) < s - 1
    · rw [ite_eq_left h]; exact run_after hC _ n0 hm0 k (by omega) (by omega)
    · rw [ite_eq_right h]; exact run_before hC _ n0 (by omega) hm0 k (by omega)
  have hQ : (∑ i, if time χ (a i) (N i) < s then g i * G.B (lft χ (N i) (a i)) ly else 0) = G.B ly (G.X (lft χ n b)) - G.B ly (G.run C (τ - χ.order) k (G.X (lft χ n b))) := by
    rw [hXb, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, hrunb, smul_eq_mul, smul_eq_mul, ← mul_sub, ← map_sub]
    by_cases h : time χ (a i) (N i) < s - 1
    · rw [ite_eq_left h, ite_eq_left (by linarith), hdX, G.symm]
    · rw [ite_eq_right h, sub_self, map_zero, mul_zero]
      by_cases h' : time χ (a i) (N i) < s
      · rw [ite_eq_left h', hadj i (by omega), mul_zero]
      · rw [ite_eq_right h']
  have hch := chain_low hC (τ - χ.order) τ hbF (by omega) k (by omega)
  have hσ : ∀ r p, τ - χ.order + k ≤ r → r < τ - χ.order + k + G.h → p ∈ G.Fr r → 0 ≤ G.B ly p := by
    intro r p hr1 hr2 hp
    rcases eq_or_lt_of_le (show s - 1 ≤ r by omega) with h | h
    · exact (G.wt_adj (show lft χ m y ∈ G.Fr (r + 1) by rw [← h, sub_add_cancel]; exact hyF) hp).ge
    · exact G.wt_pos hyF (by omega) (by omega) hp
  -- the upper part
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = τ + 1 - s := ⟨(τ + 1 - s).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hcF : -G.c (lft χ (0 : ℤ) (0 : B →₀ ℝ)) = 0 := by unfold lft; simp
  have hrunc : ∀ i, g i ≠ 0 → G.run C s k' (if s ≤ time χ (a i) (N i) then G.X (lft χ (N i) (a i)) else G.c (G.X (lft χ (N i) (a i)))) = G.c (G.X (lft χ (N i) (a i))) := by
    intro i hgi
    have hh := hN i
    have hne : time χ (a i) (N i) ≠ τ + 1 := fun h => hgi (hlast i h)
    by_cases h : s ≤ time χ (a i) (N i)
    · rw [ite_eq_left h]
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = time χ (a i) (N i) - s := ⟨(time χ (a i) (N i) - s).toNat, Int.toNat_of_nonneg (by linarith)⟩
      exact run_after hC _ n0 (by rw [hn0, add_sub_cancel]; exact hmem i) k' (by omega) (by omega)
    · rw [ite_eq_right h]
      obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (n0 : ℤ) = time χ (a i) (N i) + (χ.order + 2) - s := ⟨(time χ (a i) (N i) + (χ.order + 2) - s).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hm1 : -G.c (lft χ (N i) (a i)) ∈ C (s + n0) := by rw [hn0, add_sub_cancel]; exact hC.deck _ _ (hmem i)
      have := run_before hC _ n0 (by omega) hm1 k' (by omega)
      rw [map_neg, G.cX, map_neg, neg_inj] at this
      exact this
  have hPf : (∑ i, if s ≤ time χ (a i) (N i) then g i * G.B (lft χ (N i) (a i)) ly else 0) =
      G.B (G.c (G.X (lft χ n b))) (G.run C s k' ly) - G.B (G.c (G.X (lft χ n b))) ly := by
    let z := ∑ i, g i • (if s ≤ time χ (a i) (N i) then G.X (lft χ (N i) (a i)) else G.c (G.X (lft χ (N i) (a i))))
    have hz : G.run C s k' z = G.c (G.X (lft χ n b)) := by
      simp only [z]
      rw [hXb, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : g i = 0
      · rw [h, zero_smul, zero_smul, map_zero, map_zero]
      · rw [map_smul, map_smul, hrunc i h]
    rw [← hz, run_iso (fun t => hC.sub t), hz, ← LinearMap.sub_apply, ← map_sub, hXb]
    simp only [z]
    rw [map_sum, ← Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_sub, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : s ≤ time χ (a i) (N i)
    · rw [ite_eq_left h, ite_eq_left h, hdX]
    · rw [ite_eq_right h, ite_eq_right h, sub_self, map_zero, LinearMap.zero_apply, mul_zero]
  refine ⟨?_, ?_, hsum, fun hQ0 => ?_⟩
  · rw [hPf, sub_nonneg]
    refine Ch.le (chain_up hC s hyF k' (by omega)) (G.B (G.c (G.X (lft χ n b)))) fun r p hr1 hr2 hp => ?_
    exact G.cwt_nonneg hbF (by omega) (by omega) hp
  · rw [hQ, sub_nonneg]
    exact Ch.le hch (G.B ly) hσ
  · rw [hQ] at hQ0
    obtain ⟨w, ⟨w, rfl⟩, hw1, hw2⟩ := Ch.equal hch (SW cs) (SW_one cs) (SW_mul cs) (SW_refl cs χ hM) ly hσ (by linarith)
    obtain ⟨R, hR⟩ := SW_run cs χ hM hC (τ - χ.order) k
    have hwalk : F16.CoxeterSystem.geometricRepresentation cs R (walk χ a s ly (s - τ + χ.order).toNat) = ly := by
      have e1 : (s - τ + χ.order).toNat = k + 1 := by omega
      have e2 := run_walk cs χ hM ha hC s ly (k + 1)
      rw [run_succ] at e2
      have e3 : s - ((k + 1 : ℕ) : ℤ) = τ - χ.order := by push_cast; linarith
      rw [e3] at e2
      have e4 := congrArg (G.rf (C (τ - χ.order + k))) e2
      rw [rf_invol (hC.sub _), rf_fix (fun x hx => ?_)] at e4
      · rw [hR, e1]; exact e4
      · rw [G.symm]
        have hx' := hC.sub _ hx
        rw [show τ - χ.order + k = s - 1 by linarith] at hx'
        exact G.wt_adj (show lft χ m y ∈ G.Fr (s - 1 + 1) by rw [sub_add_cancel]; exact hyF) hx'
    have hinv : ∀ (x : W) (u v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs x u = v → F16.CoxeterSystem.geometricRepresentation cs x⁻¹ v = u := by
      rintro x u _ rfl
      rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
    refine ⟨w⁻¹ * R, ?_, ?_⟩
    · rw [F16.Glue.geometricRepresentation_mul_apply, hR]
      exact hinv _ _ _ hw2
    · rw [F16.Glue.geometricRepresentation_mul_apply, hwalk]
      exact hinv _ _ _ hw1

end PRINTONE

namespace PRINTONE

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C
open FANCHAR (Lists HH eA eB lft time num IsWindow spA spB)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {P P' : B × ℤ → ℤ × B}
variable (hP : IsP cs χ a P) (hP' : IsP cs χ a' P')

/-- the map from the lifts to the places -/
noncomputable def psi (P : B × ℤ → ℤ × B) : HH B →ₗ[ℝ] ((ℤ × B) →₀ ℝ) := (Finsupp.lmapDomain ℝ ℝ P : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ))

theorem psi_eA (p : B × ℤ) : psi P (eA p) = Finsupp.single (P p) 1 := by
  unfold psi eA; exact (Finsupp.lmapDomain_apply ℝ ℝ P _).trans Finsupp.mapDomain_single

include hP in
theorem Rh_psi (w : HH B) : Rh χ (psi P w) = FANCUTS.rhoV χ a w := by
  have : (Rh χ ∘ₗ psi P : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) = FANCUTS.rhoV χ a := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have h1 : Rh χ (psi P (eA p)) = FANCUTS.rhoV χ a (eA p) := by
      rw [psi_eA, Rh_single, one_smul, FANCUTS.rhoV_eA cs χ, (hP p).2.2]
    exact h1
  exact LinearMap.congr_fun this w

include hM ha ha' hG in
theorem G_top {i j : B} (hg : G i j ≠ 0) : time χ (a i) (num χ (a i) (a' j)) ≠ time χ (a' j) 0 + 1 := by
  obtain ⟨G0, hQ, -, hu⟩ := pair_ex cs χ hM ha ha'
  obtain rfl := hu G hG
  intro h
  unfold time at h
  exact hg (hQ.G_late (by change (HXT41.levIdx χ (a' j) : ℤ) + 1 - (HXT41.levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega)
    (Or.inl (by change (HXT41.levIdx χ (a' j) : ℤ) + 1 - (HXT41.levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0; omega)))

include hM hω ha ha' hG hP hP' in
/-- the vector `b̃` of a lift of `D` -/
theorem psi_eB_tl (q : B × ℤ) : Tl χ 1 (MLWEAK.Lfs χ a) (P' q) (psi P (eB χ a a' G q)) := by
  obtain ⟨j, m⟩ := q
  constructor
  · unfold eB
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, psi_eA]
    by_cases h : G i j = 0
    · dsimp only; rw [h, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ?_)
    have h1 := FANTWO.numwin cs χ hM ha ha' i j m
    have h3 := G_top cs χ hM ha ha' hG h
    have h4 : time χ (a i) (m + num χ (a i) (a' j)) = time χ (a i) (num χ (a i) (a' j)) + m * (hh + 2) := by unfold time; ring
    have h5 : time χ (a' j) m = time χ (a' j) 0 + m * (hh + 2) := by unfold time; ring
    refine ⟨P_lif cs χ hP _, ?_, ?_⟩ <;> rw [(hP' _).2.1, (hP _).2.1] <;> try rw [per_one cs χ]
    all_goals dsimp only; omega
  · rw [Rh_psi cs χ hP, (hP' _).2.2]
    unfold eB
    dsimp only
    rw [map_sum, show lft χ m (a' j) = lft χ m (∑ i, G i j • lft χ (num χ (a i) (a' j)) (a i)) from congrArg _ (hG j), FANTWO.lft_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, FANCUTS.rhoV_eA cs χ, FANTWO.lft_add]

variable {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)} (H : Lk χ ω st 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') θ κ)

include hM hω ha ha' hG hP hP' H in
theorem th_eB (q : B × ℤ) : θ (Finsupp.single (P' q) 1) = psi P (eB χ a a' G q) :=
  (tl_uniq cs χ hM hω H.mC.1 (psi_eB_tl cs χ hM hω ha ha' hG hP hP' q) (H.t1 (P' q))).symm

include hM hω ha ha' hG hP hP' H in
/-- Proposition 3.11 for the places: the expansion `d_a = ∑ K_ba d_b` lifts to `ã = ∑ K_ba b̃` -/
theorem ka_eA (p : B × ℤ) : ∃ u : HH B, κ (Finsupp.single (P p) 1) = psi P' u ∧ θ (psi P' u) = Finsupp.single (P p) 1 := by
  obtain ⟨i, m⟩ := p
  obtain ⟨K, n, k1, k2, k3⟩ := (inv_pair cs χ hM ha ha' hG).1
  refine ⟨∑ j, K j i • eA (j, m + n i j), ?_, ?_⟩
  · refine win_inj cs χ hM hω H.mD.1 (t := (P (i, m)).1) (H.k1 _).1 ?_ ?_
    · rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul, psi_eA]
      by_cases h : K j i = 0
      · rw [h, zero_smul]; exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ (sg_mem (P_lif cs χ hP' _) ?_ 1)
      have h1 := k1 i j h
      have h4 : time χ (a' j) (m + n i j) = time χ (a' j) (n i j) + m * (hh + 2) := by unfold time; ring
      have h5 : time χ (a i) m = HXT41.levIdx χ (a i) + m * (hh + 2) := rfl
      constructor <;> rw [(hP' _).2.1, (hP _).2.1] <;> try rw [per_one cs χ]
      all_goals dsimp only; omega
    · rw [(H.k1 _).2, map_sum, map_sum, (hP _).2.2]
      dsimp only
      rw [show lft χ m (a i) = lft χ m (∑ j, K j i • lft χ (n i j) (a' j)) from congrArg _ (k2 i), FANTWO.lft_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, map_smul, psi_eA, Rh_single, one_smul, (hP' _).2.2, FANTWO.lft_add]
  · rw [← psi_eA, k3 i m, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, psi_eA, th_eB cs χ hM hω ha ha' hG hP hP' H]

include hM hω ha ha' hG hP hP' H in
theorem tk_one {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As (MLWEAK.Lfs χ a) fun _ => True) : θ (κ w) = w := by
  have : (θ ∘ₗ κ) w = LinearMap.id (R := ℝ) w := lin_eq fun x hx => by
    obtain ⟨p, rfl⟩ := P_sur cs χ hM hP (mem_As.1 hw x hx).1
    obtain ⟨u, h1, h2⟩ := ka_eA cs χ hM hω ha ha' hG hP hP' H p
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]
  exact this

include hM hω ha ha' hG hP hP' H in
theorem kt_one {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As (MLWEAK.Lfs χ a') fun _ => True) : κ (θ w) = w := by
  have : (κ ∘ₗ θ) w = LinearMap.id (R := ℝ) w := lin_eq fun x hx => by
    obtain ⟨q, rfl⟩ := P_sur cs χ hM hP' (mem_As.1 hw x hx).1
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    -- `κ` has its values in the span of the lifts of `D`
    have hr : ∀ v ∈ As (MLWEAK.Lfs χ a) fun _ => True, κ v ∈ LinearMap.range (psi P') := fun v hv => lin_mem fun y hy => by
      obtain ⟨p, rfl⟩ := P_sur cs χ hM hP (mem_As.1 hv y hy).1
      obtain ⟨u, h1, -⟩ := ka_eA cs χ hM hω ha ha' hG hP hP' H p
      exact ⟨u, h1.symm⟩
    have h1 : θ (Finsupp.single (P' q) 1) ∈ As (MLWEAK.Lfs χ a) fun _ => True :=
      As_mono (fun _ _ => trivial) (tl_rng cs χ hM hω H.mC.1 H.mD.1 H.l (P_lif cs χ hP' q) (H.t1 (P' q)))
    obtain ⟨u, hu⟩ := hr _ h1
    -- `θ` is injective on this span, because the vectors `b̃` are linearly independent
    have h2 : θ (psi P' u) = θ (psi P' (eA q)) := by rw [hu, tk_one cs χ hM hω ha ha' hG hP hP' H h1, psi_eA]
    have h3 : ∀ u : HH B, θ (psi P' u) = psi P (Finsupp.linearCombination ℝ (eB χ a a' G) u) := fun u => by
      have : ((θ ∘ₗ psi P' : HH B →ₗ[ℝ] _) : ((B × ℤ) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)) = psi P ∘ₗ Finsupp.linearCombination ℝ (eB χ a a' G) := by
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        have e : θ (psi P' (eA p)) = psi P (Finsupp.linearCombination ℝ (eB χ a a' G) (Finsupp.single p 1)) := by
          rw [psi_eA, th_eB cs χ hM hω ha ha' hG hP hP' H, Finsupp.linearCombination_single, one_smul]
        exact e
      exact LinearMap.congr_fun this u
    have h4 : LinearIndependent ℝ (eB χ a a' G) := (inv_pair cs χ hM ha ha' hG).2
    have h5 : Function.Injective (psi P) := by
      unfold psi; exact Finsupp.mapDomain_injective (P_inj cs χ hM ha hP)
    rw [h3, h3] at h2
    have h6 : u = eA q := h4 (h5 h2)
    rw [← hu, h6, psi_eA]
  exact this

/-! ### part (1) of the lemma on `X_s` at `m = 1`, as printed -/

/-- the number `f` of the printed proof: the part of the product with `l_c` that comes from the places from the time `t_c` on -/
noncomputable def tail (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (c : ℤ × B) : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x => if c.1 ≤ x.1 then ip M (dd χ x) (ll χ ω c) else 0

theorem tail_sg (c x : ℤ × B) : tail cs χ ω c (Finsupp.single x 1) = if c.1 ≤ x.1 then ip M (dd χ x) (ll χ ω c) else 0 := by
  unfold tail; rw [Finsupp.linearCombination_single, one_smul]

theorem tail_ap (c : ℤ × B) (w : (ℤ × B) →₀ ℝ) : tail cs χ ω c w = ∑ x ∈ w.support, w x * if c.1 ≤ x.1 then ip M (dd χ x) (ll χ ω c) else 0 := by
  unfold tail; rw [Finsupp.linearCombination_apply, Finsupp.sum]; rfl

include hM hω H in
/-- the contribution of one `b̃` to the number `f` -/
theorem tail_th {b c : ℤ × B} (hb : b ∈ MLWEAK.Lfs χ a') (hc : c ∈ MLWEAK.Lfs χ a) :
    tail cs χ ω c (θ (Finsupp.single b 1)) = if c.1 ≤ b.1 then ip M (dd χ b) (ll χ ω c) else 0 := by
  have h0 := tl_rng cs χ hM hω H.mC.1 H.mD.1 H.l hb (H.t1 b)
  split_ifs with h
  · rw [← (H.t1 b).2, ip_Rh, tail_ap]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨p1, p2, p3⟩ := mem_As.1 h0 x (Finsupp.mem_support_iff.1 hx)
    split_ifs with h1
    · rfl
    · rw [H.mC.1.2 c hc x p1 (fun e => h1 (by rw [e])) (by omega) (by rw [per_one cs χ]; omega)]
  · rw [tail_ap]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨p1, p2, p3⟩ := mem_As.1 h0 x (Finsupp.mem_support_iff.1 hx)
    rw [if_neg (by omega), mul_zero]

include hM hω hst ha ha' hG hP hP' H in
/-- **Lemma 4.6 (1) at `m = 1`**, by the printed proof: `d_x ∈ 𝒱_s` for `x ∈ X_s`.

Hand proof (the printed one). Expand `d_x = ∑ g_b d_b` in the lifts of `D` in `[s, s+h+1]`. For a latest `b` with `g_b ≠ 0`, `g_b = ⟨d_x, l_b⟩ ≥ 0` by (X4), and this is `≤ 0` if `t_b > t_x`. So `t_b ≤ T = t_x`. Let
`w' = ∑ g_b b̃ = ∑ w_a ã`. Suppose `w_a ≠ 0` for some `a` with `t_a ≥ s`, and let `c` be a latest one. Then `w_c` is the sum of `w_a ⟨d_a, l_c⟩` over `t_a ≥ t_c`. The contribution of `b` to this sum is `0` for `t_b < t_c`, and it is
`g_b ⟨d_b, l_c⟩` for `t_b ≥ t_c` by compatibility. So `w_c` is the number `P` of Proposition 3.4 for the cluster `D`, the place `x` and `y = c`. By that proposition `P ≥ 0`, `Q ≥ 0`, and `P + Q = ⟨d_x, l_c⟩ ≤ 0`. So `w_c = 0`, a contradiction. -/
theorem xv_one (s : ℤ) (x : ℤ × B) (hx : Xm χ ω 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') s x) : dd χ x ∈ VV χ 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') s := by
  classical
  have hXs := (MLWEAK.xm_xs cs χ hM hω a a' s x).1 hx
  obtain ⟨px, s1, s2, x1, x4⟩ := hXs
  have hL := per_one cs χ
  have ho := h2 cs χ hM
  obtain ⟨g, hg, hgx⟩ := PRINTCUT.expn cs χ hM hω hst le_rfl H.mD s (dd χ x)
  -- the coefficients are zero after the time `t_x`
  have g1 : ∀ b, g b ≠ 0 → b.1 ≤ x.1 := latest (fun b hb hl => by
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hg b hb
    by_contra h
    have h1 := late cs χ hM hω H.mD.1 hg p1 p2 p3 hl
    rw [hgx] at h1
    have h2 := n2 cs χ hM hω px p1.1 (by omega) (by omega)
    have h3 := x4 b p1 p2 (by omega)
    exact hb (by linarith)) fun y z h1 h2 _ => h2.trans h1
  have g2 : g ∈ As (MLWEAK.Lfs χ a') fun t => s ≤ t ∧ t ≤ x.1 := mem_As.2 fun b hb => by
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hg b hb; exact ⟨p1, p2, g1 b hb⟩
  -- the coefficients in the window `[T - h, T + 1]`
  choose N hN1 hN2 using FANTWO.winnum cs χ hM ha' (x.1 - χ.order)
  have hNi : Function.Injective fun i => P' (i, N i) := fun i j h => congrArg Prod.fst (P_inj cs χ hM ha' hP' h)
  have g3 : ∀ b, g b ≠ 0 → ∃ i, P' (i, N i) = b := fun b hb => by
    obtain ⟨p1, p2, p3⟩ := mem_As.1 g2 b hb
    obtain ⟨⟨i, m⟩, rfl⟩ := P_sur cs χ hM hP' p1
    refine ⟨i, ?_⟩
    have h1 := (hP' (i, m)).2.1
    rw [h1] at p2 p3
    dsimp only at p2 p3
    have h2 : N i = m := FANTWO.time_inj cs χ (v := a' i) (hN1 i) (hN2 i) (by omega) (by omega)
    rw [h2]
  have g4 : g = ∑ i, g (P' (i, N i)) • Finsupp.single (P' (i, N i)) 1 := by
    ext b
    rw [Finsupp.finsetSum_apply]
    by_cases hb : ∃ i, P' (i, N i) = b
    · obtain ⟨i, rfl⟩ := hb
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hj (hNi h.symm)), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : g b = 0 := by by_contra h; exact hb (g3 b h)
      rw [h0]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hb ⟨i, h.symm⟩), smul_zero]
  have mD : ∀ b, g b ≠ 0 → b ∈ MLWEAK.Lfs χ a' := fun b hb => (mem_As.1 hg b hb).1
  -- `w' = θ g`
  have w1 : θ g ∈ As (MLWEAK.Lfs χ a) fun t => s - hh ≤ t ∧ t ≤ x.1 := lin_mem fun b hb => by
    obtain ⟨p1, p2, p3⟩ := mem_As.1 g2 b hb
    exact As_mono (fun t ht => ⟨by omega, by omega⟩) (tl_rng cs χ hM hω H.mC.1 H.mD.1 H.l p1 (H.t1 b))
  have w2 : θ g ∈ Bs χ 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') fun t => s ≤ t := lin_mem fun b hb =>
    Submodule.subset_span ⟨b, mD b hb, (mem_As.1 g2 b hb).2.1, H.t1 b⟩
  have w3 : Rh χ (θ g) = dd χ x := by
    rw [← hgx]
    have : (Rh χ ∘ₗ θ) g = Rh χ g := lin_eq fun b hb => by rw [LinearMap.comp_apply, (H.t1 b).2, Rh_single, one_smul]
    exact this
  have key : ∀ c, θ g c ≠ 0 → c.1 < s := latest (fun c hc hl => by
    obtain ⟨p1, p2, p3⟩ := mem_As.1 w1 c hc
    by_contra h
    -- `w_c = f`
    have f1 : tail cs χ ω c (θ g) = θ g c := by
      rw [tail_ap, Finset.sum_eq_single c]
      · rw [if_pos le_rfl, n1e cs χ hM hω p1.1 p1.1 rfl]; simp
      · intro y hy hne
        have hy0 := Finsupp.mem_support_iff.1 hy
        split_ifs with h1
        · rw [n1e cs χ hM hω (mem_As.1 w1 y hy0).1.1 p1.1 (le_antisymm (hl y hy0) h1), ite_eq_right hne, mul_zero]
        · rw [mul_zero]
      · intro h1; rw [Finsupp.notMem_support_iff.1 h1, zero_mul]
    have f2 : tail cs χ ω c (θ g) = ∑ i, g (P' (i, N i)) * if c.1 ≤ (P' (i, N i)).1 then ip M (dd χ (P' (i, N i))) (ll χ ω c) else 0 := by
      conv_lhs => rw [g4]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, tail_th cs χ hM hω H (P_lif cs χ hP' _) p1, smul_eq_mul]
    -- Proposition 3.4
    obtain ⟨b, hb, n, b1, b2⟩ := VIII1STEP.label_exists cs χ hM hω px
    obtain ⟨⟨i0, n0⟩, rfl⟩ := P_sur cs χ hM hP p1
    have q1 := (hP (i0, n0)).2.1
    have q2 := VIII1STEP.ll_lift cs χ hω (hP (i0, n0)).1 (hP (i0, n0)).2.2
    dsimp only at q1 q2
    have q3 : ∀ i, ip M (dd χ (P' (i, N i))) (ll χ ω (P (i0, n0))) = FANTRUNC.ip M (lft χ (N i) (a' i)) (lft χ n0 (xv χ (a i0))) := fun i => by
      rw [q2, (hP' _).2.2, ip_rep, ip_bridge]
    have q4 : lft χ n b = ∑ i, g (P' (i, N i)) • lft χ (N i) (a' i) := by
      refine MOPOLY.c0_inj cs χ ?_
      rw [← b2, ← hgx]
      conv_lhs => rw [g4]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Rh_single, one_smul, (hP' _).2.2]
    have tr := trunc1 B W M cs hM χ a' ha' b hb (a i0) (FANCHAR.mem_ap cs χ ha i0) n n0 (by rw [← b1, ← q1]; omega) (by rw [← b1, ← q1]; omega) N
      (fun i => g (P' (i, N i))) (fun i => by rw [← b1]; exact ⟨hN1 i, by have := hN2 i; omega⟩) q4
    obtain ⟨t1, t2, t3, -⟩ := tr
    have f3 : θ g (P (i0, n0)) = ∑ i, if time χ (a i0) n0 ≤ time χ (a' i) (N i) then g (P' (i, N i)) * FANTRUNC.ip M (lft χ (N i) (a' i)) (lft χ n0 (xv χ (a i0))) else 0 := by
      rw [← f1, f2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [q3, q1, (hP' (i, N i)).2.1, mul_ite, mul_zero]
    have f4 : FANTRUNC.ip M (lft χ n b) (lft χ n0 (xv χ (a i0))) ≤ 0 := by
      have := x1 _ p1 (by omega) (by omega)
      rwa [b2, q2, ip_rep, ip_bridge] at this
    rw [← f3] at t1 t3
    exact hc (by linarith)) fun y z h1 h2 _ => h2.trans_lt h1
  exact ⟨θ g, ⟨mem_As.2 fun c hc => ⟨(mem_As.1 w1 c hc).1, key c hc⟩, w2⟩, w3⟩

/-! ### The lifts of the labels of a cluster form a cluster of places

These four lemmas are those of the files `Fancone` and `Mlweak`, with `pair_ex` for the existence of the pair matrix. So the proofs here do not depend on the first proof of the sign law. -/

include hM in
theorem clu1 {a : B → B →₀ ℝ} (ha : Lists χ a) : SGAL.Clu (SGINST.gal cs χ hM) (CC cs χ hM a) := by
  obtain ⟨Γ, hP, -⟩ := pair_ex cs χ hM ha ha
  exact SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA

theorem mem_lif1 {a : B → B →₀ ℝ} (ha : Lists χ a) (x : ℤ × B) : Lif χ a x ↔ Pl χ x ∧ SGINST.rt cs χ x.1 x.2 ∈ CC cs χ hM a x.1 := by
  obtain ⟨Γ, hP, -⟩ := pair_ex cs χ hM ha ha
  refine and_congr Iff.rfl ?_
  rw [hP.memA]
  refine exists_congr fun i => exists_congr fun m => and_congr Iff.rfl ?_
  rw [dd_rt]
  constructor
  · intro h; exact F16.Glue.geometricRepresentation_apply_injective cs _ h
  · intro h; rw [h]; rfl

include hM hω in
/-- the products of two lifts of one cluster -/
theorem lif_van1 {a : B → B →₀ ℝ} (ha : Lists χ a) {x y : ℤ × B} (hx : Lif χ a x) (hy : Lif χ a y) (hne : x ≠ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order + 1) :
    ip M (dd χ y) (ll χ ω x) = 0 := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [n1e cs χ hM hω hy.1 hx.1 (by omega), ite_eq_right hne.symm]
  · rw [ipdl cs χ hM hω hx.1]
    exact (clu1 cs χ hM ha).van y.1 x.1 _ _ ((mem_lif1 cs χ hM ha y).1 hy).2 ((mem_lif1 cs χ hM ha x).1 hx).2 (by omega) (by rw [SGINST.gal_h]; omega)

include hM hω hst in
/-- the set of all lifts of a cluster is a maximal compatible set of places -/
theorem lif_mcl1 {a : B → B →₀ ℝ} (ha : Lists χ a) : VIII11C.MCl χ ω st 1 (MLWEAK.Lfs χ a) := by
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  refine ⟨⟨fun x hx => ⟨hx.1, fun k => (MLWEAK.lif_shk cs χ hM hω hst a k x).2 hx⟩, fun x hx y hy hne h0 h1 => lif_van1 cs χ hM hω ha hx hy hne h0 (by omega)⟩, fun C' hC' hs => ?_⟩
  refine Set.Subset.antisymm (fun x hx => ?_) hs
  by_contra hn
  have hxp := (hC'.1 x hx).1
  have h0 : SGINST.rt cs χ x.1 x.2 = 0 := (clu1 cs χ hM ha).span x.1 _ fun s h1 h2 v hv => by
    obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp ((clu1 cs χ hM ha).sub _ hv)
    have hl : Lif χ a (s, i) := (mem_lif1 cs χ hM ha (s, i)).2 ⟨hi, hv⟩
    rw [SGINST.gal_h] at h2
    have h3 := hC'.2 (s, i) (hs hl) x hx (fun e => hn (e ▸ hl)) (by dsimp only; omega) (by dsimp only; omega)
    rw [ipdl cs χ hM hω hl.1] at h3
    exact h3
  have h1 := n1e cs χ hM hω hxp hxp rfl
  rw [ite_eq_left rfl, dd_rt, h0, map_zero] at h1
  simp [ip] at h1

/-- the maximal compatible sets of places for `m = 1` are the sets of lifts of the clusters (`MLWEAK.LIFTS`), again without the first proof of the sign law -/
theorem lifts1 : MLWEAK.LIFTS := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst C
  have hp : VIII11C.per χ 1 = χ.order + 2 := by unfold VIII11C.per; push_cast; ring
  constructor
  swap
  · rintro ⟨a, ha, rfl⟩; exact lif_mcl1 cs χ hM hω hst ha
  intro hC
  classical
  have hb : ∀ x : ℤ × B, SGINST.rt cs χ x.1 x.2 = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x) := fun x => (kd cs χ x).symm
  obtain ⟨R1, R2, R3⟩ := FANPLACE.roots B W M cs hM χ ω hω st hst (fun x => SGINST.rt cs χ x.1 x.2) hb
  let f : Finset (B →₀ ℝ) := (aPos cs).filter fun b => ∃ x ∈ C, 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1 ∧ SGINST.rt cs χ x.1 x.2 = b
  have hf : f ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ f).2 ⟨Finset.filter_subset _ _, fun u hu v hv hne => ?_⟩
    obtain ⟨hu0, x, hx, x0, x1, rfl⟩ := Finset.mem_filter.1 hu
    obtain ⟨hv0, y, hy, y0, y1, rfl⟩ := Finset.mem_filter.1 hv
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rcases le_total y.1 x.1 with h | h
    · exact (R3 x y (hC.1.1 x hx).1 (hC.1.1 y hy).1 y0 h x1 hxy).2 (hC.1.2 x hx y hy hxy (by omega) (by omega))
    · rw [(F49.C1Api.compat_c1 cs χ).1 _ hu0 _ hv0]
      exact (R3 y x (hC.1.1 y hy).1 (hC.1.1 x hx).1 x0 h y1 hxy.symm).2 (hC.1.2 y hy x hx hxy.symm (by omega) (by omega))
  obtain ⟨g, hg, hfg, hc⟩ := (F60.gamma_pure cs χ f hf).2
  have e : B ≃ g := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hc])
  have him : Finset.univ.image (fun i => (e i : B →₀ ℝ)) = g := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  have ha : FANCHAR.Lists χ fun i => (e i : B →₀ ℝ) := by
    refine ⟨fun i j h => e.injective (Subtype.ext h), ?_⟩
    rw [him]
    exact ⟨hg, fun E hE h => Finset.eq_of_subset_of_card_le h (by rw [hc]; exact (F60.gamma_pure cs χ E hE).1)⟩
  have hsub : C ⊆ MLWEAK.Lfs χ fun i => (e i : B →₀ ℝ) := fun x hx => by
    obtain ⟨k, k0, k1⟩ := VIII11M.win_ex hM χ (st := st) (m := 1) 0 x
    have hL : VIII11M.Lp χ 1 = χ.order + 2 := hp
    rw [hL] at k1
    have hx' := (hC.1.1 x hx).2 k
    have hpl := (hC.1.1 _ hx').1
    refine (MLWEAK.lif_shk cs χ hM hω hst _ k x).1 ?_
    generalize FUSSPL.shk χ st 1 k x = z at *
    have hz : SGINST.rt cs χ z.1 z.2 ∈ g := hfg (Finset.mem_filter.2 ⟨R1.mapsTo ⟨hpl, k0, by omega⟩, z, hx', k0, by omega, rfl⟩)
    refine ⟨hpl, e.symm ⟨_, hz⟩, 0, ?_, ?_⟩
    · have := (R2 z hpl k0 (by omega)).1
      simp only [Equiv.apply_symm_apply, FANCHAR.time]
      rw [zero_mul, add_zero]; exact this.symm
    · simp only [Equiv.apply_symm_apply, FANCHAR.lft]
      rw [zpow_zero, zpow_zero, one_smul, F16.Glue.geometricRepresentation_one_apply, dd_rt]
  exact ⟨_, ha, (hC.2 _ (lif_mcl1 cs χ hM hω hst ha).1 hsub).symm⟩

include hM hω hst in
/-- **For `m = 1` all the data that Section 4 needs**: the two expansions are inverse to each other (Proposition 3.11), and `d_x ∈ 𝒱_s` for `x ∈ X_s` (Lemma 4.6 (1)). -/
theorem lk1_one (ha : Lists χ a) (ha' : Lists χ a') : ∃ θ κ, PRINTCUT.Lk1 χ ω st 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') θ κ := by
  have hL := per_one cs χ
  have hC := lif_mcl1 cs χ hM hω hst ha
  have hD := lif_mcl1 cs χ hM hω hst ha'
  have hl : ML χ ω 1 (MLWEAK.Lfs χ a) (MLWEAK.Lfs χ a') := fun x hx y hy =>
    ⟨fun h1 h2 => n3 cs χ hM hω hx.1 hy.1 (by omega), fun h1 h2 => n3 cs χ hM hω hy.1 hx.1 (by omega)⟩
  obtain ⟨θ, κ, H⟩ := PRINTCUT.lk_ex cs χ hM hω hst le_rfl hC hD hl
  obtain ⟨G, -, hG, -⟩ := pair_ex cs χ hM ha ha'
  obtain ⟨P, hP⟩ := isP_ex cs χ hM ha
  obtain ⟨P', hP'⟩ := isP_ex cs χ hM ha'
  exact ⟨θ, κ, ⟨H, fun w hw => tk_one cs χ hM hω ha ha' hG hP hP' H hw, fun w hw => kt_one cs χ hM hω ha ha' hG hP hP' H hw,
    fun s x hx => xv_one cs χ hM hω hst ha ha' hG hP hP' H s x hx⟩⟩

end PRINTONE
