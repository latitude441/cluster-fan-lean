/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussk
public import Library.Steps.Fandet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FUSSSGN

open F1 F16 F74
open FANCHAR (Lists IsWindow Eab)

/-- The matrix `(G_ab sin((E_ab - 1) θ + (π - hθ)/2))`, with `h` the order of the Coxeter element. -/
noncomputable def shM {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (θ : ℝ) : Matrix B B ℝ :=
  Matrix.of fun i j => G i j * Real.sin (((Eab χ a a' i j : ℝ) - 1) * θ + (Real.pi - χ.order * θ) / 2)

/-- The Fuss matrix `(G_ab sin((m (E_ab - 1) + 1) π/(mh + 2)))`. -/
noncomputable def fussM {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ) (m : ℕ) : Matrix B B ℝ :=
  Matrix.of fun i j => G i j * Real.sin (((m : ℝ) * ((Eab χ a a' i j : ℝ) - 1) + 1) * Real.pi / ((m : ℝ) * χ.order + 2))

/-- For every finite irreducible Coxeter system and every colouring, with `h` the order of the Coxeter element,
and for all lists `a`, `a'` of two clusters `C`, `D` and their window matrix `G`:
(1) `det(G_ab)` is not 0 and its sign is the product of the two orientations; `G_ab ≠ 0` only if `1 ≤ E_ab ≤ h + 1`;
(2) for every real `θ` with `π/(h+2) ≤ θ < π/h`, with `α = (π - hθ)/2`, the determinant of `(G_ab sin((E_ab - 1) θ + α))` is not 0 and has the sign of
`det(G_ab)`;
(3) for every integer `m ≥ 1` the determinant of `(G_ab sin((m (E_ab - 1) + 1) π/(mh + 2)))` is not 0 and has the sign of `det(G_ab)`. so its determinant is 0 at
`θ = π/h`: the right end of the interval in (2) is the best possible. -/
def UNIT_FUSSSGN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a a' : B → B →₀ ℝ, Lists χ a → Lists χ a' → ∀ G : Matrix B B ℝ, IsWindow χ a a' G →
      (G.det ≠ 0 ∧ SignType.sign G.det = FANDET.ori a * FANDET.ori a' ∧ ∀ i j, G i j ≠ 0 → 1 ≤ Eab χ a a' i j ∧ Eab χ a a' i j ≤ (χ.order : ℤ) + 1) ∧
      (∀ θ : ℝ, Real.pi / ((χ.order : ℝ) + 2) ≤ θ → θ < Real.pi / (χ.order : ℝ) →
        (shM χ a a' G θ).det ≠ 0 ∧ SignType.sign (shM χ a a' G θ).det = SignType.sign G.det) ∧
      ∀ m : ℕ, 1 ≤ m → (fussM χ a a' G m).det ≠ 0 ∧ SignType.sign (fussM χ a a' G m).det = SignType.sign G.det) ∧
    ∃ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (∀ θ : ℝ, shM χ a a' G θ = -Real.cos (χ.order * θ / 2) • (1 : Matrix B B ℝ)) ∧ (shM χ a a' G (Real.pi / (χ.order : ℝ))).det = 0

end FUSSSGN

namespace FUSSSGN

open F1 F16 F74
open HXT41 (levIdx)
open FANCHAR

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in

theorem bridge {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) :
    FANDET.IsWindow χ a a' G ∧ ∀ i j, G i j ≠ 0 → FANDET.E χ a a' i j = Eab χ a a' i j := by
  obtain ⟨G0, hG0⟩ := F79.Kit.exists_window F80.Opt77.hx77 cs hM χ a a' ha.1 ha.2
  obtain ⟨_, _, hu⟩ : ∃ G1 : Matrix B B ℝ, IsWindow χ a a' G1 ∧ ∀ G', IsWindow χ a a' G' → G' = G1 := by
    obtain ⟨G1, -, h1, -, h2⟩ := pr cs χ hM ha ha'; exact ⟨G1, h1, h2⟩
  have hP := FANDET.pair cs χ hM ha ha' hG0
  have hw : IsWindow χ a a' G0 := fun j => hP.exp' j
  have e : G = G0 := (hu G hG).trans (hu G0 hw).symm
  subst e
  refine ⟨hG0, fun i j h0 => ?_⟩
  rw [FANDET.elapsed_eq cs χ hM ha ha' hG0 h0]; rfl

/-- the trigonometric identity of the entries -/
theorem entry {θ α : ℝ} (hθ : Real.sin θ ≠ 0) (hα : Real.sin α ≠ 0) (e : ℤ) :
    Real.sin α * ((Polynomial.Chebyshev.S ℝ (e - 1)).eval (2 * Real.cos θ) + Real.sin (θ - α) / Real.sin α * (Polynomial.Chebyshev.S ℝ (e - 2)).eval (2 * Real.cos θ)) =
      Real.sin (((e : ℝ) - 1) * θ + α) := by
  have e1 := Polynomial.Chebyshev.S_two_mul_real_cos θ (e - 1)
  have e2 := Polynomial.Chebyshev.S_two_mul_real_cos θ (e - 2)
  push_cast at e1 e2
  rw [show ((e : ℝ) - 1 + 1) * θ = ((e : ℝ) - 1) * θ + θ by ring, Real.sin_add] at e1
  rw [show ((e : ℝ) - 2 + 1) * θ = ((e : ℝ) - 1) * θ by ring] at e2
  apply mul_right_cancel₀ hθ
  rw [Real.sin_add, Real.sin_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hα]
  linear_combination Real.sin α * e1 + (Real.sin θ * Real.cos α - Real.cos θ * Real.sin α) * e2

include hM in
theorem main {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {G : Matrix B B ℝ} (hG : IsWindow χ a a' G) {θ : ℝ}
    (h0 : Real.pi / ((χ.order : ℝ) + 2) ≤ θ) (h1 : θ < Real.pi / (χ.order : ℝ)) :
    (shM χ a a' G θ).det ≠ 0 ∧ SignType.sign (shM χ a a' G θ).det = SignType.sign G.det := by
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) h0
  have hh : χ.order * θ < Real.pi := by rwa [lt_div_iff₀ (by linarith), mul_comm] at h1
  have hh' : Real.pi ≤ θ * (χ.order + 2) := by rwa [div_le_iff₀ (by linarith)] at h0
  set α := (Real.pi - χ.order * θ) / 2 with hαd
  have hα0 : 0 < α := by rw [hαd]; linarith
  have hαθ : α ≤ θ := by rw [hαd]; linarith
  have hθ2 : θ < Real.pi := by nlinarith
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ2
  set k := Real.sin (θ - α) / Real.sin α with hkd
  have hk : 0 ≤ k := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) sα.le
  obtain ⟨ω, ⟨w0, w1, w2⟩, -⟩ := FUSSK.root_unique h2 hk
  have hf : FUSSK.ff χ.order k θ = Real.sin θ := by
    unfold FUSSK.ff
    rw [show ((χ.order : ℝ) + 1) * θ = Real.pi - (2 * α - θ) by rw [hαd]; ring, show (χ.order : ℝ) * θ = Real.pi - 2 * α by rw [hαd]; ring,
      Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
    have : k * (2 * Real.sin α * Real.cos α) = 2 * Real.sin (θ - α) * Real.cos α := by rw [hkd]; field_simp
    rw [this, Real.sin_sub]; ring
  have hθω : θ < ω := by
    by_contra hn
    rw [not_lt] at hn
    have hl := FUSSK.root_low h2 hk w0 w1 w2
    rcases eq_or_lt_of_le hn with h | h
    · rw [h, hf] at w2; linarith
    · have := FUSSK.ff_anti h2 hk hl h h1
      rw [hf, w2] at this; linarith
  have hw : ω < Real.pi := w1.trans_le (div_le_self hpi.le (by linarith))
  have hx : 2 * Real.cos ω < 2 * Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le hw.le hθω; linarith
  have key := (FUSSK.unitProof_FUSSK B W M cs hM χ).2.2.1 a a' ha ha' G hG k ω (2 * Real.cos θ) hk ⟨w0, w1, w2⟩ hx
  have hmat : shM χ a a' G θ = Real.sin α • FUSSK.brK χ a a' G k (2 * Real.cos θ) := by
    ext i j
    unfold shM FUSSK.brK
    rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, ← mul_assoc, entry sθ.ne' sα.ne', mul_comm]
  have hp : 0 < Real.sin α ^ Fintype.card B := pow_pos sα _
  rw [hmat, Matrix.det_smul]
  exact ⟨mul_ne_zero hp.ne' key.1, by rw [sign_mul, sign_pos hp, one_mul]; exact key.2⟩

end

theorem unitProof_FUSSSGN : UNIT_FUSSSGN := by
  intro B W _ _ M _ _ cs hM χ
  have h2 : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have h2r : (2 : ℝ) ≤ χ.order := by exact_mod_cast h2
  have hpi := Real.pi_pos
  refine ⟨fun a a' ha ha' G hG => ⟨?_, fun θ h0 h1 => main cs χ hM ha ha' hG h0 h1, fun m hm => ?_⟩, ?_⟩
  · obtain ⟨hG', hE⟩ := bridge cs χ hM ha ha' hG
    obtain ⟨e1, e2, -, e3, -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.1 a a' ha ha' G hG'
    exact ⟨e1, e3, fun i j h => by rw [← hE i j h]; exact e2 i j h⟩
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : 0 < (m : ℝ) * χ.order + 2 := by positivity
    have key := main cs χ hM ha ha' hG (θ := m * Real.pi / (m * χ.order + 2))
      (by rw [div_le_div_iff₀ (by linarith) hden]; nlinarith) (by rw [div_lt_div_iff₀ hden (by linarith)]; nlinarith)
    have e : fussM χ a a' G m = shM χ a a' G (m * Real.pi / (m * χ.order + 2)) := by
      ext i j
      unfold fussM shM
      rw [Matrix.of_apply, Matrix.of_apply]
      congr 2
      field_simp; ring
    rw [e]; exact key
  · obtain ⟨D, hD⟩ := exists_cluster cs χ
    obtain ⟨b, hb, -⟩ := exists_list cs χ hD
    have hW : IsWindow χ (fun j => Rphi χ (b j)) b (-1) := by
      intro j
      rw [Finset.sum_eq_single j]
      · rw [(num_R cs χ hM (mem_ap cs χ hb j)).1]; simp
      · intro i _ hij; simp [Matrix.one_apply_ne hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hform : ∀ θ : ℝ, shM χ (fun j => Rphi χ (b j)) b (-1) θ = -Real.cos (χ.order * θ / 2) • (1 : Matrix B B ℝ) := by
      intro θ
      ext i j
      unfold shM Eab
      rw [Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [(num_R cs χ hM (mem_ap cs χ hb i)).2, Matrix.one_apply_eq, ← Real.sin_pi_div_two_sub, show Real.pi / 2 - (χ.order : ℝ) * θ / 2 = Real.pi - (χ.order * θ + (Real.pi - χ.order * θ) / 2) by ring, Real.sin_pi_sub]
        push_cast
        rw [show ((levIdx χ (b i) : ℝ) + 1 - (levIdx χ (b i) - χ.order) - 1) = χ.order by ring]; ring
      · rw [Matrix.one_apply_ne hij]; simp
    refine ⟨_, b, -1, lists_R cs χ hM hb, hb, hW, hform, ?_⟩
    have : Nonempty B := hM.1
    rw [hform, mul_div_cancel₀ _ (by linarith : (χ.order : ℝ) ≠ 0), Real.cos_pi_div_two, neg_zero, zero_smul, Matrix.det_zero]

end FUSSSGN
