/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.Challenge
public import Library.Steps.Fandet
public import Library.Steps.Fussfanab
public import Library.Steps.Fanstartall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem A of the fan paper

=== HAND PROOF
The proof uses `FANDET.unitProof_FANDET`, the proof of `ClusterFan.Theorem_A`. That theorem has the matrix `G` of the coefficients in the window of the times `T - h` to `T + 1`, with one fixed lift of each
label of `D`. The statement here quantifies over all lifts. `win_unique`: for a lift of `b_j` at a time `T` and a label `a_i`, the window has exactly one lift of `a_i`, because the
levels are between 0 and `h + 1` and two lifts differ by `h + 2`; its number is the number of the lift of `b_j` plus a constant `kp` that depends only on the two labels. So `E_ij` depends only on the
labels, and `isGE_of` is the relation of the library for each lift. `window_of`: the coefficients are unique, because the lifts of a cluster in a window are linearly independent. `sin_eq`: where
`G_ij` is not 0, the number `E_ij` is the elapsed time of the library; where it is 0, both products are 0. So the two sine matrices agree, and the clauses on the determinants are those of the library theorem.

=== FIDELITY
`sol_A` proves the whole of `Challenge.Theorem_A`: the numbers `G_ab` and `E_ab` exist and are unique, the determinant of `G` is not 0, the determinant with the sines is not 0 and has the same sign for
`0 < θ < π/(h+1)`, and for each `W` a pair `(C, D)` has the determinant 0 at `π/(h+1)`.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 ClusterFan.Challenge
open HXT41 (levIdx)

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
  (hM : IsIrreducible M)

include hM in
theorem time_eq {b : B →₀ ℝ} (hb : b ∈ aPos cs) (m : ℤ) :
    Challenge.time χ b m = (levIdx χ b : ℤ) + m * ((χ.order : ℤ) + 2) := by
  unfold Challenge.time; rw [FUSSFIX.pos_lev cs χ hM hb]

theorem dlift_eq (b : B →₀ ℝ) (m : ℤ) : dlift χ b m = (SGINST.deck cs χ hM).f m b := rfl

theorem mem_aPos {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (i : B) : a i ∈ aPos cs :=
  FANCHAR.mem_ap cs χ ha i

/-- the lift numbers of the window -/
noncomputable def kp (a b : B → B →₀ ℝ) (i j : B) : ℤ := SGAL.Gal.kap (SGINST.gal cs χ hM) (FANDET.lv cs χ) (a i) (b j)

theorem win_unique {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) {i j : B} {m n : ℤ}
    (h1 : Challenge.time χ (b j) m - χ.order ≤ Challenge.time χ (a i) n) (h2 : Challenge.time χ (a i) n ≤ Challenge.time χ (b j) m + 1) :
    n = m + kp χ hM a b i j := by
  rw [time_eq χ hM (mem_aPos χ ha i), time_eq χ hM (mem_aPos χ hb j)] at h1 h2
  obtain ⟨a0, a1⟩ := FANSTART.lev_bd cs χ hM (mem_aPos χ ha i)
  obtain ⟨b0, b1⟩ := FANSTART.lev_bd cs χ hM (mem_aPos χ hb j)
  unfold kp SGAL.Gal.kap FANDET.lv
  have hh : (SGINST.gal cs χ hM).h = χ.order := rfl
  rw [hh]
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  generalize (levIdx χ (a i) : ℤ) = x at *
  generalize (levIdx χ (b j) : ℤ) = y at *
  generalize (χ.order : ℤ) = h at *
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by ring⟩
  have h1' : y - h ≤ x + d * (h + 2) := by linarith [h1, add_mul m d (h + 2)]
  have h2' : x + d * (h + 2) ≤ y + 1 := by linarith [h2, add_mul m d (h + 2)]
  have hd1 : d ≤ 1 := by by_contra hc; nlinarith
  have hd2 : -1 ≤ d := by by_contra hc; nlinarith
  congr 1
  have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl | rfl <;> split_ifs <;> first | rfl | (exfalso; omega)

theorem win_time {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) (i j : B) (m : ℤ) :
    Challenge.time χ (b j) m - χ.order ≤ Challenge.time χ (a i) (m + kp χ hM a b i j) ∧
      Challenge.time χ (a i) (m + kp χ hM a b i j) ≤ Challenge.time χ (b j) m + 1 := by
  rw [time_eq χ hM (mem_aPos χ ha i), time_eq χ hM (mem_aPos χ hb j)]
  obtain ⟨a0, a1⟩ := FANSTART.lev_bd cs χ hM (mem_aPos χ ha i)
  obtain ⟨b0, b1⟩ := FANSTART.lev_bd cs χ hM (mem_aPos χ hb j)
  unfold kp SGAL.Gal.kap FANDET.lv
  have hh : (SGINST.gal cs χ hM).h = χ.order := rfl
  rw [hh]
  have ho : (0 : ℤ) ≤ χ.order := by positivity
  rw [add_mul]
  split_ifs <;> constructor <;> linarith

/-- the elapsed times for the window with both ends -/
noncomputable def EE (a b : B → B →₀ ℝ) (i j : B) : ℤ :=
  (levIdx χ (b j) : ℤ) + 1 - (levIdx χ (a i) + kp χ hM a b i j * ((χ.order : ℤ) + 2))

theorem isGE_of {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) {G : Matrix B B ℝ}
    (hG : FANDET.IsWindow χ a b G) : IsGE χ a b G (EE χ hM a b) := by
  intro j m n hn
  have hn' : ∀ i, n i = m + kp χ hM a b i j := fun i => win_unique χ hM ha hb (hn i).1 (hn i).2
  refine ⟨?_, fun i => ?_⟩
  · have := (FANDET.pair cs χ hM ha hb hG).lift_exp j m
    simp only [dlift_eq χ hM, hn']
    exact this
  · rw [hn' i, time_eq χ hM (mem_aPos χ ha i), time_eq χ hM (mem_aPos χ hb j)]
    unfold EE; ring

theorem window_of {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) {G : Matrix B B ℝ} {E : B → B → ℤ}
    (h : IsGE χ a b G E) : (∀ G₀, FANDET.IsWindow χ a b G₀ → G = G₀) ∧ E = EE χ hM a b := by
  constructor
  · intro G₀ h₀
    have hP := FANDET.pair cs χ hM ha hb h₀
    have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
    ext i j
    have hs : (0 : B →₀ ℝ) = ∑ i, (G i j - G₀ i j) • (SGINST.deck cs χ hM).f (0 + SGAL.Gal.kap (SGINST.gal cs χ hM) (FANDET.lv cs χ) (a i) (b j)) (a i) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hP.lift_exp j 0]
      have := (h j 0 (fun i => 0 + kp χ hM a b i j) (fun i => win_time χ hM ha hb i j 0)).1
      simp only [dlift_eq χ hM] at this
      rw [this]; exact (sub_self _).symm
    have := SGAL.Gal.coef_zero hC _ (hP.lift_inj j 0)
      (fun i => FANDET.lv cs χ (a i) + SGAL.Gal.kap (SGINST.gal cs χ hM) (FANDET.lv cs χ) (a i) (b j) * ((SGINST.gal cs χ hM).h + 2))
      (fun i' => hP.memA.mpr ⟨i', _, by rw [zero_add], rfl⟩) (FANDET.lv cs χ (b j) - (SGINST.gal cs χ hM).h) (fun i' => (hP.time i' j).1)
      (fun i' => by have := (hP.time i' j).2; omega) _ hs (FANDET.lv cs χ (b j) - (SGINST.gal cs χ hM).h) (fun _ _ => map_zero _) i (hP.time i j).1
    linarith [this]
  · funext i j
    have := (h j 0 (fun i => 0 + kp χ hM a b i j) (fun i => win_time χ hM ha hb i j 0)).2 i
    rw [this, time_eq χ hM (mem_aPos χ ha i), time_eq χ hM (mem_aPos χ hb j)]
    unfold EE; ring

theorem sin_eq {a b : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) {G : Matrix B B ℝ}
    (hG : FANDET.IsWindow χ a b G) (θ : ℝ) :
    (Matrix.of fun i j => Real.sin (θ * EE χ hM a b i j) * G i j) = FANDET.sinM χ a b G θ := by
  ext i j
  unfold FANDET.sinM
  simp only [Matrix.of_apply]
  by_cases h0 : G i j = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [FANDET.elapsed_eq cs χ hM ha hb hG h0]; rfl
end

theorem sol_A : Challenge.Theorem_A := by
  intro B W _ _ _ _ M cs χ hM
  obtain ⟨-, h1, h2, a, b, G, ha, hb, hG, -, hz⟩ := FANDET.unitProof_FANDET B W M cs hM χ
  refine ⟨fun a b ha hb => ?_, a, b, G, EE χ hM a b, ha, hb, isGE_of χ hM ha hb hG, ?_⟩
  · obtain ⟨G, hG, -⟩ := h1 a b ha hb
    obtain ⟨hd, -, hs, -⟩ := h2 a b ha hb G hG
    refine ⟨G, EE χ hM a b, isGE_of χ hM ha hb hG, fun G' E' h => ⟨(window_of χ hM ha hb h).1 G hG, (window_of χ hM ha hb h).2⟩, hd, fun θ h0 hθ => ?_⟩
    rw [sin_eq χ hM ha hb hG]
    exact hs θ h0 hθ
  · rw [sin_eq χ hM ha hb hG]; exact hz

end ClusterFan.MainTheorems
