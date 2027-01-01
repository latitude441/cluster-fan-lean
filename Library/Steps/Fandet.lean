/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sign1fan
public import Library.Base079.Kit
public import Library.Base076.OneSheet
public import Library.Base080.Opt77

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANDET

open F1 F16 F74
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `a` lists a cluster (each label once), with the nodes as index set: every cluster has as many labels as there are nodes. -/
def Lists (χ : Bicolouring cs) (a : B → B →₀ ℝ) : Prop := Function.Injective a ∧ IsCluster χ (Finset.univ.image a)

/-- `G` is the window matrix of the pair of clusters listed by `a` (rows) and `a'` (columns): the root `a' j` is the combination, with the coefficients
`G i j`, of the lifts of the labels `a i` in the window that ends one step after `a' j`. -/
def IsWindow (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) : Prop :=
  ∀ j, a' j = ∑ i, G i j • F79.winLift χ (levIdx χ (a' j) + 1) (a i)

/-- The time difference `E i j` of the printed text. -/
noncomputable def E (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (i j : B) : ℤ := F79.elapsed χ (levIdx χ (a' j) + 1) (a i)

/-- The matrix `(sin(θ E i j) G i j)`. -/
noncomputable def sinM (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (θ : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => Real.sin (θ * (E χ a a' i j : ℝ)) * G i j

/-- The orientation of a listed cluster: the sign of the determinant of its roots in the basis of the simple roots. -/
noncomputable def ori (a : B → B →₀ ℝ) : SignType := SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a)

end Defs

/-- For every finite irreducible Coxeter system and every colouring:
(1) every cluster has a list; (2) every ordered pair of listed clusters has exactly one window matrix; (3) for this matrix `G`: `det G` is not 0; `G i j ≠ 0`
only if `1 ≤ E i j ≤ h + 1`; for `0 < θ < π/(h+1)` the determinant of `(sin(θ E i j) G i j)` is not 0 and has the sign of `det G`; and the sign of `det G` is
the product of the two orientations, which are not 0; (4) there is a pair of clusters for which the determinant of `(sin(θ E i j) G i j)` is
`(-sin((h+1) θ))^n` for every `θ`, so it is 0 at `θ = π/(h+1)`: the interval is the largest possible.

Source: fan paper, Theorem A (parts (3) and (4)); Theorem 3.16 (the sign of det G, in part (3)); Corollary 3.12, the clause det G /= 0; Example 13.1,
the determinant of the case h = 2. Geometry paper, Corollary 2.17, the clause det G /= 0, and Example 2.29.

Hand proof: (1) Each cluster has n labels, so we can list it by the nodes. (2) The lifts of C in the window of a label b of D form a basis of V, so b
has exactly one expansion in them. This gives one matrix G.

(3) Put [0] = 0, [1] = 1, [j+2] = m [j+1] - s [j] for real m and s, and let N(m,s) be the matrix with the entries [E_ab] G_ab. Then N(1,0) = G. The
entries G_ab with E_ab outside 1, ..., h+1 are 0, and for m = 2 cos(theta), s = 1 we have sin(theta) [E] = sin(theta E). So sin(theta)^n det N(2
cos(theta), 1) is the determinant of the sine matrix. Claim: det N(m,s) /= 0 if 0 <= s <= 1 and m > m0 = 2 cos(pi/(h+1)), and also if s = 0 and m /=
0. Let q be in the kernel. Extend q to all lifts of the labels of D, and form for each time the sum of the backward projections of the roots of the
labels of D that are not in C. The equations of the kernel say that this periodic sequence is an eigenvector with the eigenvalue m of s A + B, where A
and B are the two shift operators that remove the coordinates of C and of D. Now give a positive root at each time the cost "height times sine", with
the angle pi/(h+1). The costs of the roots that occur are positive, and one step of the operators multiplies them by m0 at most. So the r-th iterate
grows at most like m0^r times a linear function of r. As m > m0, the sequence is 0. For s = 0 the operator B is nilpotent, so again the sequence is 0.
Hence q is 0 at the labels of D outside C. At a common label of C and D the equation then reads [1] q = 0. So q = 0.

Go from (1,0) to (m,0) and then to (m,1) with m = 2 cos(theta), 0 < theta < pi/(h+1). The determinant is continuous and not 0 on this path, so its
sign does not change. This is the sign law. The equation sign det G = o(C) o(D) is used here as a theorem that is proved in another file of this
library. The printed argument for it: both sides are 1 for D = C, and a flip of D changes both signs. As det G /= 0, both orientations are not 0.

(4) Let b list any cluster D, and let C = R(D). The window of b_j contains the lift -b_j of the label R(b_j) of C, at the elapsed time h+1. So G is
minus the identity matrix with E = h+1 on the diagonal, and the determinant is (-sin((h+1) theta))^n. It is 0 at theta = pi/(h+1).

The formal route differs from the printed one in (3): the printed proof factors the determinant as det G times the characteristic polynomial of an
operator Mo and bounds the eigenvalues of Mo. Here the kernel vector is bounded directly.

Fidelity: Theorem A is the statement (2), (3), (4), for every irreducible W and every colouring; rows and columns are indexed by the nodes, and (4)
gives the determinant at every theta. Theorem 3.16: the orientation is the sign of the determinant of the labels in the basis of simple roots; both
signs are also stated to be not 0. Corollary 3.12: only the claim det G /= 0 is here, the other claims are in the file on transition elements. Example
13.1: only the general theorem is here; for n = 1, h = 2 and two different labels it gives G = (-1), E = 3 and the determinant -sin(3 theta). The
picture of the fan of that example is not in this statement. -/
def UNIT_FANDET : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs,
      (∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∃ a, Lists χ a ∧ Finset.univ.image a = C) ∧
      (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∃! G : Matrix B B ℝ, IsWindow χ a a' G) ∧
      (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
        G.det ≠ 0 ∧ (∀ i j, G i j ≠ 0 → 1 ≤ E χ a a' i j ∧ E χ a a' i j ≤ (χ.order : ℤ) + 1) ∧
        (∀ θ : ℝ, 0 < θ → θ < Real.pi / ((χ.order : ℝ) + 1) →
          (sinM χ a a' G θ).det ≠ 0 ∧ SignType.sign (sinM χ a a' G θ).det = SignType.sign G.det) ∧
        SignType.sign G.det = ori a * ori a' ∧ ori a ≠ 0 ∧ ori a' ≠ 0) ∧
      ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
        (∀ θ : ℝ, (sinM χ a a' G θ).det = (-Real.sin (((χ.order : ℝ) + 1) * θ)) ^ Fintype.card B) ∧
        (sinM χ a a' G (Real.pi / ((χ.order : ℝ) + 1))).det = 0

end FANDET

namespace FANDET

open F1 F16 F74
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem exists_list {D : Finset (B →₀ ℝ)} (hC : IsCluster χ D) : ∃ a, Lists χ a ∧ Finset.univ.image a = D := by
  have hc : D.card = Fintype.card B := ((F76.OneSheet.isCluster_iff cs χ D).mp hC).2
  let e : B ≃ D := (Fintype.equivOfCardEq (by simp [hc]))
  have : Finset.univ.image (fun i => (e i : B →₀ ℝ)) = D := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  exact ⟨fun i => (e i : B →₀ ℝ), ⟨fun i j h => e.injective (Subtype.ext h), by rw [this]; exact hC⟩, this⟩

theorem exists_cluster : ∃ D : Finset (B →₀ ℝ), IsCluster χ D := by
  have h0 : (∅ : Finset (B →₀ ℝ)) ∈ gammaC χ := by simp [gammaC]
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image (gammaC χ) Finset.card ⟨∅, h0⟩
  exact ⟨D, hD, fun D' hD' h => Finset.eq_of_subset_of_card_le h (hmax D' hD')⟩

variable (hM : IsIrreducible M)

/-- the levels as integers -/
noncomputable def lv (χ : Bicolouring cs) : (B →₀ ℝ) → ℤ := fun v => (levIdx χ v : ℤ)

include hM in
theorem pair {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {Gm : Matrix B B ℝ} (hG : IsWindow χ a a' Gm) :
    SGAL.Gal.Pair (SGINST.deck cs χ hM) (lv cs χ) a a' Gm := by
  refine ⟨ha.1, ha'.1, SGINST.base_of_cluster cs χ hM ha.2, SGINST.base_of_cluster cs χ hM ha'.2, fun j => ?_⟩
  conv_lhs => rw [hG j]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold F79.winLift
  by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
  · rw [ite_eq_left h, ite_eq_left (show lv cs χ (a i) ≤ lv cs χ (a' j) + 1 by simp only [lv]; exact_mod_cast h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ lv cs χ (a i) ≤ lv cs χ (a' j) + 1 by simp only [lv]; exact_mod_cast h),
      SGINST.deck_neg_one]

include hM in
theorem window_unique {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G G' : Matrix B B ℝ}
    (hG : IsWindow χ a a' G) (hG' : IsWindow χ a a' G') : G = G' := by
  have hP := pair cs χ hM ha ha' hG
  have hP' := pair cs χ hM ha ha' hG'
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
  ext i j
  have hs : (0 : B →₀ ℝ) = ∑ i, (G i j - G' i j) • (SGINST.deck cs χ hM).f (0 + SGAL.Gal.kap (SGINST.gal cs χ hM) (lv cs χ) (a i) (a' j)) (a i) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hP.lift_exp j 0, ← hP'.lift_exp j 0, sub_self]
  have := SGAL.Gal.coef_zero hC _ (hP.lift_inj j 0)
    (fun i => lv cs χ (a i) + SGAL.Gal.kap (SGINST.gal cs χ hM) (lv cs χ) (a i) (a' j) * ((SGINST.gal cs χ hM).h + 2))
    (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) (lv cs χ (a' j) - (SGINST.gal cs χ hM).h) (fun i' => (hP.time i' j).1)
    (fun i' => by have := (hP.time i' j).2; omega) _ hs (lv cs χ (a' j) - (SGINST.gal cs χ hM).h) (fun _ _ => map_zero _) i (hP.time i j).1
  linarith [this]

include hM in
theorem det_ne_zero {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {Gm : Matrix B B ℝ} (hG : IsWindow χ a a' Gm) : Gm.det ≠ 0 := by
  have hP := pair cs χ hM ha ha' hG
  obtain ⟨v, δ, Δ, hc⟩ := SGINST.clock cs χ hM
  obtain ⟨Φ, hΦ⟩ := SGINST.finite_roots cs χ hM
  have h1 : SGAL.Gal.Nm (SGINST.gal cs χ hM) (lv cs χ) a a' Gm 1 0 = Gm := by
    ext i j
    have hr := SGAL.Gal.Ew_range (G := SGINST.gal cs χ hM) (lv cs χ) (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
    change SGAL.brk 1 0 _ * Gm i j = Gm i j
    by_cases h : SGAL.Gal.Ew (SGINST.gal cs χ hM) (lv cs χ) (a i) (a' j) = 0
    · rw [hP.G_late (by omega) (Or.inl h), mul_zero]
    · rw [SGAL.brk_one_zero _ (by omega), one_mul]
  rw [← h1]
  exact hP.det_ne_zero (SGINST.cov cs χ hM) hc Φ hΦ (Or.inr ⟨rfl, one_ne_zero⟩)

include hM in
theorem elapsed_eq {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {Gm : Matrix B B ℝ} (hG : IsWindow χ a a' Gm) {i j : B} (h0 : Gm i j ≠ 0) :
    E χ a a' i j = SGAL.Gal.Ew (SGINST.gal cs χ hM) (lv cs χ) (a i) (a' j) := by
  have hP := pair cs χ hM ha ha' hG
  have hfar : ¬ lv cs χ (a i) < lv cs χ (a' j) - (SGINST.gal cs χ hM).h := fun h => h0 (hP.G_far h)
  unfold E F79.elapsed SGAL.Gal.Ew SGAL.Gal.kap
  rw [ite_eq_right hfar]
  by_cases h : levIdx χ (a i) ≤ levIdx χ (a' j) + 1
  · rw [ite_eq_left h, ite_eq_left (show lv cs χ (a i) ≤ lv cs χ (a' j) + 1 by simp only [lv]; exact_mod_cast h)]
    simp only [lv]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (show ¬ lv cs χ (a i) ≤ lv cs χ (a' j) + 1 by simp only [lv]; exact_mod_cast h)]
    simp only [lv, SGINST.gal_h]; push_cast; ring

include hM in
theorem range {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {Gm : Matrix B B ℝ} (hG : IsWindow χ a a' Gm) {i j : B} (h0 : Gm i j ≠ 0) :
    1 ≤ E χ a a' i j ∧ E χ a a' i j ≤ (χ.order : ℤ) + 1 := by
  have hP := pair cs χ hM ha ha' hG
  have hr := SGAL.Gal.Ew_range (G := SGINST.gal cs χ hM) (lv cs χ) (hP.a0 i) (hP.a1 i) (hP.b0 j) (hP.b1 j)
  rw [elapsed_eq cs χ hM ha ha' hG h0]
  rw [SGINST.gal_h] at hr
  refine ⟨?_, hr.2⟩
  by_contra h
  exact h0 (hP.G_late (by omega) (Or.inl (by omega)))

include hM in
theorem lev_R {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    levIdx χ b ≤ χ.order + 1 ∧
    ((levIdx χ b < χ.order ∧ levIdx χ (Rphi χ b) = levIdx χ b + 2 ∧
        Rphi χ b = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) b) ∨
      (χ.order ≤ levIdx χ b ∧ levIdx χ (Rphi χ b) = levIdx χ b - χ.order ∧ Rphi χ b = -b)) := by
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) := HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs hM χ
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have htop := F44.top_levels cs χ hL
  obtain ⟨h1, h2⟩ := hSPEC hb
  have h3 : Rphi χ b ∈ lev χ ((levIdx χ b + 2) % (χ.order + 2)) := by
    rw [← hL.2.2 _ h1]; exact ⟨b, h2, rfl⟩
  have h4 := hLEV (by have := Nat.mod_lt (levIdx χ b + 2) (show 0 < χ.order + 2 by omega); omega) h3
  refine ⟨h1, ?_⟩
  have hiff : ((∃ i, χ.colour i = false ∧ b = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ b = -simpleRoot i) ↔ χ.order ≤ levIdx χ b := by
    constructor
    · rintro (h | h)
      · have : b ∈ lev χ χ.order := by rw [htop.1]; exact h
        rw [hLEV (by omega) this]
      · have : b ∈ lev χ (χ.order + 1) := by rw [htop.2]; exact h
        rw [hLEV (by omega) this]; omega
    · intro h
      rcases (show levIdx χ b = χ.order ∨ levIdx χ b = χ.order + 1 by omega) with e | e
      · rw [e, htop.1] at h2; exact Or.inl h2
      · rw [e, htop.2] at h2; exact Or.inr h2
  by_cases h : levIdx χ b < χ.order
  · refine Or.inl ⟨h, by rw [h4, Nat.mod_eq_of_lt (by omega)], ?_⟩
    have hn : ¬ ((∃ i, χ.colour i = false ∧ b = simpleRoot i) ∨ ∃ i, χ.colour i = true ∧ b = -simpleRoot i) := fun h' => absurd (hiff.1 h') (by omega)
    unfold Rphi
    rw [ite_eq_right fun h' => hn (Or.inl h'), ite_eq_right fun h' => hn (Or.inr h')]
  · refine Or.inr ⟨by omega, ?_, ?_⟩
    · rw [h4, show levIdx χ b + 2 = (levIdx χ b - χ.order) + (χ.order + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · unfold Rphi
      rcases hiff.2 (by omega) with h' | h'
      · rw [ite_eq_left h']
      · by_cases h'' : ∃ i, χ.colour i = false ∧ b = simpleRoot i
        · rw [ite_eq_left h'']
        · rw [ite_eq_right h'', ite_eq_left h']

include hM in
/-- the window lift of `R b` in the window of `b` is `-b`, and it is `h + 1` steps before the end of the window -/
theorem lift_R {b : B →₀ ℝ} (hb : b ∈ aPos cs) :
    F79.winLift χ (levIdx χ b + 1) (Rphi χ b) = -b ∧ F79.elapsed χ (levIdx χ b + 1) (Rphi χ b) = (χ.order : ℤ) + 1 := by
  obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ := lev_R cs χ hM hb
  · constructor
    · unfold F79.winLift
      rw [ite_eq_right (by rw [h3]; omega), h4, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · unfold F79.elapsed
      rw [ite_eq_right (by rw [h3]; omega), h3]; push_cast; ring
  · constructor
    · unfold F79.winLift
      rw [ite_eq_left (by rw [h3]; omega), h4]
    · unfold F79.elapsed
      rw [ite_eq_left (by rw [h3]; omega), h3]; push_cast [h2]; ring

include hM in
theorem lists_R {b : B → B →₀ ℝ} (hb : Lists χ b) : Lists χ (fun j => Rphi χ (b j)) := by
  have hbij := F47.Shared.rphi_bijOn cs χ
  have hmem : ∀ j, b j ∈ aPos cs := fun j => by
    have := hb.2.1
    rw [F44.Bridge.mem_gammaC_iff] at this
    exact this.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hinj : Function.Injective fun j => Rphi χ (b j) := fun i j h => hb.1 (hbij.injOn (hmem i) (hmem j) h)
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  have hg := hb.2.1
  rw [F44.Bridge.mem_gammaC_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact hbij.mapsTo (hmem j)
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    have hij : b i ≠ b j := fun h => hxy (by simp only [h])
    exact (F44.Bridge.compat_rphi cs hM χ (hmem i) (hmem j) hij).2 (hg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij)

end

theorem unitProof_FANDET : UNIT_FANDET := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun C hC => exists_list cs χ hC, fun a a' ha ha' => ?_, fun a a' ha ha' G hG => ?_, ?_⟩
  · obtain ⟨G, hG⟩ := F79.Kit.exists_window F80.Opt77.hx77 cs hM χ a a' ha.1 ha.2
    exact ⟨G, hG, fun G' hG' => window_unique cs χ hM ha ha' hG' hG⟩
  · have hd := det_ne_zero cs χ hM ha ha' hG
    have hs := SIGFAN.goSign_all B W M cs hM χ a a' ha.1 ha'.1 ha.2 ha'.2 G hG
    refine ⟨hd, fun i j h => range cs χ hM ha ha' hG h, fun θ h0 h1 => ?_, hs, ?_, ?_⟩
    · have key := SGINST.signAngle cs χ hM h0 h1 a a' ha.1 ha'.1 ha.2 ha'.2 G hG
      have e : sinM χ a a' G θ = Matrix.of fun i j => Real.sin ((F79.elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) * θ) * G i j := by
        unfold sinM E; ext i j; rw [Matrix.of_apply, Matrix.of_apply, mul_comm θ]
      rw [e]
      exact ⟨fun h => hd (by rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at key; exact key), key⟩
    · intro h
      unfold ori at h
      rw [h, zero_mul, sign_eq_zero_iff] at hs; exact hd hs
    · intro h
      unfold ori at h
      rw [h, mul_zero, sign_eq_zero_iff] at hs; exact hd hs
  · obtain ⟨D, hD⟩ := exists_cluster cs χ
    obtain ⟨b, hb, -⟩ := exists_list cs χ hD
    have hmem : ∀ j, b j ∈ aPos cs := fun j => by
      have := hb.2.1
      rw [F44.Bridge.mem_gammaC_iff] at this
      exact this.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [(lift_R cs χ hM (hmem j)).1]; simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hdet : ∀ θ : ℝ, (sinM χ (fun j => Rphi χ (b j)) b (-1) θ).det = (-Real.sin (((χ.order : ℝ) + 1) * θ)) ^ Fintype.card B := by
      intro θ
      have : sinM χ (fun j => Rphi χ (b j)) b (-1) θ = (-Real.sin (((χ.order : ℝ) + 1) * θ)) • (1 : Matrix B B ℝ) := by
        ext i j
        unfold sinM E
        rw [Matrix.of_apply, Matrix.smul_apply, Matrix.neg_apply]
        by_cases hij : i = j
        · subst hij
          rw [(lift_R cs χ hM (hmem i)).2, Matrix.one_apply_eq, mul_comm θ]; push_cast; simp
        · rw [Matrix.one_apply_ne hij]; simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
    refine ⟨_, b, -1, lists_R cs χ hM hb, hb, hW, hdet, ?_⟩
    rw [hdet, mul_div_cancel₀ _ (by positivity), Real.sin_pi, neg_zero]
    have : Nonempty B := hM.1
    exact zero_pow Fintype.card_ne_zero

end FANDET
