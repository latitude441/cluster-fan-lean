/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussi2bend

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! The walls of the Fuss fan of rank two: each facet `c` and each point `x` of `c` have a facet `c'` that contains the other three points, such that each linear form with the value `1`
on `c'` is less than `1` at `x`. -/

namespace FUSSI2P

open FUSSI2

/-- a linear form with the value 1 at four vectors with a determinant that is not 0 -/
theorem form_ex {a b c d : E4} (h : dt a b c d ≠ 0) : ∃ l : E4 →ₗ[ℝ] ℝ, l a = 1 ∧ l b = 1 ∧ l c = 1 ∧ l d = 1 := by
  have lin : IsLinearMap ℝ fun v : E4 => (dt a b c d)⁻¹ * (dt v b c d + dt a v c d + dt a b v d + dt a b c v) :=
    ⟨fun x y => by simp only [dt, Prod.fst_add, Prod.snd_add]; ring, fun r x => by simp only [dt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  refine ⟨lin.mk' _, ?_, ?_, ?_, ?_⟩ <;> rw [IsLinearMap.mk'_apply]
  · rw [show dt a a c d = 0 by unfold dt; ring, show dt a b a d = 0 by unfold dt; ring, show dt a b c a = 0 by unfold dt; ring, add_zero, add_zero, add_zero, inv_mul_cancel₀ h]
  · rw [show dt b b c d = 0 by unfold dt; ring, show dt a b b d = 0 by unfold dt; ring, show dt a b c b = 0 by unfold dt; ring, zero_add, add_zero, add_zero, inv_mul_cancel₀ h]
  · rw [show dt c b c d = 0 by unfold dt; ring, show dt a c c d = 0 by unfold dt; ring, show dt a b c c = 0 by unfold dt; ring, zero_add, zero_add, add_zero, inv_mul_cancel₀ h]
  · rw [show dt d b c d = 0 by unfold dt; ring, show dt a d c d = 0 by unfold dt; ring, show dt a b d d = 0 by unfold dt; ring, zero_add, zero_add, zero_add, inv_mul_cancel₀ h]

/-- three points on one line `j` -/
theorem line {ψ φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) (l : E4 →ₗ[ℝ] ℝ) {T T1 T2 : ℤ} (j : ℤ) (e1 : T1 = T - 1) (e2 : T2 = T + 1) (l0 : l (ry ψ φ T j) = 1) :
    (l (ry ψ φ T1 j) = 1 → l (ry ψ φ T2 j) < 1) ∧ (l (ry ψ φ T2 j) = 1 → l (ry ψ φ T1 j) < 1) := by
  have e : ry ψ φ T1 j + ry ψ φ T2 j = (2 * Real.cos φ) • ry ψ φ T j := by
    subst e1 e2
    unfold ry
    push_cast
    rw [sub_mul, add_mul, one_mul, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have e3 := congrArg l e
  rw [map_add, map_smul, l0, smul_eq_mul, mul_one] at e3
  have : Real.cos φ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
    rwa [Real.cos_zero] at this
  exact ⟨fun h => by linarith, fun h => by linarith⟩

section Wall
variable {P : Type} [LinearOrder P] {ρ : P → E4} {h m : ℕ} {pt : ℤ → ℤ → P}

/-- the wall of `c` opposite to `x` has a strict bend -/
def WB (ρ : P → E4) (F : Finset P → Prop) (c : Finset P) (x : P) : Prop :=
  ∃ c', F c' ∧ c.erase x ⊆ c' ∧ ∀ l : E4 →ₗ[ℝ] ℝ, (∀ a ∈ c', l (ρ a) = 1) → l (ρ x) < 1

theorem er_lo {a b x y z : P} : ({a, b, x, y} : Finset P).erase x ⊆ {a, b, y, z} := fun t ht => by
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto

theorem er_hi {a b x y z : P} : ({a, b, x, y} : Finset P).erase y ⊆ {a, b, z, x} := fun t ht => by
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto

theorem four {a b x y : P} {l : E4 →ₗ[ℝ] ℝ} (hl : ∀ t ∈ ({a, b, x, y} : Finset P), l (ρ t) = 1) : l (ρ a) = 1 ∧ l (ρ b) = 1 ∧ l (ρ x) = 1 ∧ l (ρ y) = 1 :=
  ⟨hl _ (by simp), hl _ (by simp), hl _ (by simp), hl _ (by simp)⟩

variable (H : Lat h m ρ pt) (hh : 3 ≤ h) (hm : 1 ≤ m)

include hh hm in
theorem ph : 0 < Real.pi / ((m : ℝ) * (h : ℝ) + 2) ∧ Real.pi / ((m : ℝ) * (h : ℝ) + 2) < Real.pi := by
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
  exact ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; nlinarith⟩

include H hh hm in
theorem bendP {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) {k : ℤ} (k1 : 1 ≤ k) (k2 : k ≤ (h : ℤ) - 1) {l : E4 →ₗ[ℝ] ℝ} (l1 : l (ρ (pt T j)) = 1) (l2 : l (ρ (pt (T + m) (j + s))) = 1)
    (l3 : l (ρ (gp pt m T j s k)) = 1) (l4 : l (ρ (gp pt m T j s (k + 1))) = 1) : l (ρ (gp pt m T j s (k - 1))) < 1 ∧ l (ρ (gp pt m T j s (k + 2))) < 1 := by
  have hd := ((gon_pos H hh hm hs T j).1 k (by omega) (by omega)).ne'
  unfold gp at *
  rw [H.ray] at l1 l2 l3 l4 ⊢
  rw [H.ray, H.ray, H.ray, H.ray] at hd
  rw [H.ray]
  exact bend hh hm hs T j k1 k2 hd l1 l2 l3 l4

include H hh hm in
theorem gon_lo {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) {k : ℤ} (k0 : 0 ≤ k) (k1 : k ≤ h) :
    WB ρ (Fac pt h m) {pt T j, pt (T + m) (j + s), gp pt m T j s k, gp pt m T j s (k + 1)} (gp pt m T j s k) := by
  obtain ⟨f1, f2⟩ := gon_fac H hs T j hm
  obtain ⟨p1, p2⟩ := gon_pos H hh hm hs T j
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  rcases lt_trichotomy k (h - 1) with hk | hk | hk
  · refine ⟨_, f1 (k + 1) (by omega) (by omega), er_lo, fun l hl => ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := four hl
    have := (bendP H hh hm hs T j (k := k + 1) (by omega) (by omega) l1 l2 l3 l4).1
    rwa [add_sub_cancel_right] at this
  · refine ⟨_, f1 (k + 1) (by omega) (by omega), er_lo, fun l hl => ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := four hl
    have q1 := p1 k k0 k1
    have q2 := p1 (k + 1) (by omega) (by omega)
    obtain ⟨l', m1, m2, m3, m4⟩ := form_ex q1.ne'
    have b := (bendP H hh hm hs T j (k := k) (by omega) (by omega) m1 m2 m3 m4).2
    rw [show k + 2 = k + 1 + 1 by ring] at b
    have e := flip (a := ρ (pt T j)) (b := ρ (pt (T + m) (j + s))) (p := ρ (gp pt m T j s k)) (q := ρ (gp pt m T j s (k + 1))) (r := ρ (gp pt m T j s (k + 1 + 1))) l1 l2 l3 m1 m2 m4
    rw [m3, l4] at e
    nlinarith [mul_pos q1 (sub_pos.2 b)]
  · obtain rfl : k = h := by omega
    refine ⟨_, f2, er_lo, fun l hl => ?_⟩
    obtain ⟨l1, -, -, l4⟩ := four hl
    rw [show gp pt m T j s 0 = pt (T + 1) j by unfold gp; congr 1 <;> ring, H.ray] at l4
    rw [H.ray] at l1
    rw [(gp_h H hs T j).1, H.ray]
    exact (line (ph hh hm).1 (ph hh hm).2 l j (by ring) rfl l1).2 l4

include H hh hm in
theorem gon_hi {s : ℤ} (hs : s = 1 ∨ s = -1) (T j : ℤ) {k : ℤ} (k0 : 0 ≤ k) (k1 : k ≤ h) :
    WB ρ (Fac pt h m) {pt T j, pt (T + m) (j + s), gp pt m T j s k, gp pt m T j s (k + 1)} (gp pt m T j s (k + 1)) := by
  obtain ⟨f1, f2⟩ := gon_fac H hs T j hm
  obtain ⟨p1, p2⟩ := gon_pos H hh hm hs T j
  have h3 : (3 : ℤ) ≤ h := by exact_mod_cast hh
  rcases lt_trichotomy k 1 with hk | hk | hk
  · obtain rfl : k = 0 := by omega
    refine ⟨_, f2, er_hi, fun l hl => ?_⟩
    obtain ⟨-, l2, l3, -⟩ := four hl
    rw [(gp_h H hs T j).2, H.ray] at l3
    rw [H.ray] at l2
    rw [show gp pt m T j s (0 + 1) = pt (T + m + 1) (j + s) by unfold gp; congr 1 <;> ring, H.ray]
    exact (line (ph hh hm).1 (ph hh hm).2 l (j + s) (by ring) rfl l2).1 l3
  · subst hk
    refine ⟨_, f1 0 le_rfl (by omega), er_hi, fun l hl => ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := four hl
    rw [zero_add] at l4
    have q1 := p1 0 le_rfl (by omega)
    have q2 := p1 1 (by omega) (by omega)
    rw [zero_add] at q1
    obtain ⟨l', m1, m2, m3, m4⟩ := form_ex q2.ne'
    have b := (bendP H hh hm hs T j (k := 1) (by omega) (by omega) m1 m2 m3 m4).1
    rw [sub_self] at b
    have e := flip (a := ρ (pt T j)) (b := ρ (pt (T + m) (j + s))) (p := ρ (gp pt m T j s 0)) (q := ρ (gp pt m T j s 1)) (r := ρ (gp pt m T j s (1 + 1))) l1 l2 l4 m1 m2 m3
    rw [l3, m4] at e
    by_contra hc
    nlinarith [mul_pos q2 (sub_pos.2 b), mul_nonneg q1.le (sub_nonneg.2 (not_lt.1 hc))]
  · have f := f1 (k - 1) (by omega) (by omega)
    rw [sub_add_cancel] at f
    refine ⟨_, f, er_hi, fun l hl => ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := four hl
    have := (bendP H hh hm hs T j (k := k - 1) (by omega) (by omega) l1 l2 l3 (by rw [sub_add_cancel]; exact l4)).2
    rwa [show k - 1 + 2 = k + 1 by ring] at this

include H hh hm in
/-- **each wall has a strict bend** -/
theorem wall_all {c : Finset P} (hc : Fac pt h m c) {x : P} (hx : x ∈ c) : WB ρ (Fac pt h m) c x := by
  have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨w1, w2⟩ := ph hh hm
  rcases hc with ⟨T, j, B, b1, b2, rfl⟩ | ⟨T, j, s, i, hs, i1, i2, rfl⟩
  · have hx' := hx
    unfold quad at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    have q1 : ∀ T j : ℤ, (quad pt T j m) = {pt T j, pt (T + m) (j + 1), gp pt m T j 1 0, gp pt m T j 1 (0 + 1)} := fun T j => ((gon_quad H (Or.inl rfl) T j).1 rfl).1.symm
    have q2 : ∀ T j : ℤ, (quad pt (T - 1) j m) = {pt T j, pt (T + m) (j + 1), gp pt m T j 1 h, gp pt m T j 1 (h + 1)} := fun T j => ((gon_quad H (Or.inl rfl) T j).1 rfl).2.1.symm
    have q3 : ∀ T j : ℤ, (quad pt (T + m) (j - 1) (-m)) = {pt T j, pt (T + m) (j + -1), gp pt m T j (-1) 0, gp pt m T j (-1) (0 + 1)} := fun T j => ((gon_quad H (Or.inr rfl) T j).2 rfl).1.symm
    have q4 : ∀ T j : ℤ, (quad pt (T + m - 1) (j - 1) (-m)) = {pt T j, pt (T + m) (j + -1), gp pt m T j (-1) h, gp pt m T j (-1) (h + 1)} := fun T j => ((gon_quad H (Or.inr rfl) T j).2 rfl).2.1.symm
    rcases hx' with rfl | rfl | rfl | rfl
    · rcases eq_or_lt_of_le b1 with rfl | b1
      · have e := q4 (T + 1 - m) (j + 1)
        rw [show T + 1 - m + m - 1 = T by ring, show j + 1 - 1 = j by ring] at e
        have := gon_hi H hh hm (Or.inr rfl) (T + 1 - m) (j + 1) (k := h) (by omega) le_rfl
        rwa [← e, (gp_h H (Or.inr rfl) _ _).2, show T + 1 - m + m + -1 = T by ring, show j + 1 + -1 = j by ring] at this
      · refine ⟨quad pt (T + 1) j (B - 1), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_, fun l hl => ?_⟩
        · unfold quad
          rw [show T + 1 + (B - 1) = T + B by ring]
          intro t ht; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
        · have l1 := hl (pt (T + 1) j) (by simp [quad])
          have l2 := hl (pt (T + 1 + 1) j) (by simp [quad])
          rw [H.ray] at l1 l2 ⊢
          exact (line w1 w2 l j (by ring) rfl l1).2 l2
    · rcases eq_or_lt_of_le b2 with rfl | b2
      · have := gon_lo H hh hm (Or.inl rfl) T j (k := 0) le_rfl (by omega)
        rwa [← q1, show gp pt m T j 1 0 = pt (T + 1) j by unfold gp; congr 1 <;> ring] at this
      · refine ⟨quad pt (T - 1) j (B + 1), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_, fun l hl => ?_⟩
        · unfold quad
          rw [show T - 1 + (B + 1) = T + B by ring, sub_add_cancel]
          intro t ht; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
        · have l1 := hl (pt (T - 1) j) (by simp [quad])
          have l2 := hl (pt T j) (by simp [quad])
          rw [H.ray] at l1 l2 ⊢
          exact (line w1 w2 l j rfl rfl l2).1 l1
    · rcases eq_or_lt_of_le b2 with rfl | b2
      · have e := q2 (T + 1) j
        rw [add_sub_cancel_right] at e
        have := gon_hi H hh hm (Or.inl rfl) (T + 1) j (k := h) (by omega) le_rfl
        rwa [← e, (gp_h H (Or.inl rfl) _ _).2, show T + 1 + m + -1 = T + m by ring] at this
      · refine ⟨quad pt T j (B + 1), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_, fun l hl => ?_⟩
        · unfold quad
          rw [← add_assoc]
          intro t ht; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
        · have l1 := hl (pt (T + (B + 1)) (j + 1)) (by simp [quad])
          have l2 := hl (pt (T + (B + 1) + 1) (j + 1)) (by simp [quad])
          rw [H.ray] at l1 l2 ⊢
          exact (line w1 w2 l (j + 1) (by ring) rfl l1).2 l2
    · rcases eq_or_lt_of_le b1 with rfl | b1
      · have e := q3 (T - m) (j + 1)
        rw [sub_add_cancel, add_sub_cancel_right] at e
        have := gon_lo H hh hm (Or.inr rfl) (T - m) (j + 1) (k := 0) le_rfl (by omega)
        rw [sub_add_cancel, ← e, show gp pt m (T - m) (j + 1) (-1) 0 = pt (T + -m + 1) (j + 1) by unfold gp; congr 1 <;> ring] at this
        exact this
      · refine ⟨quad pt T j (B - 1), Or.inl ⟨_, _, _, by omega, by omega, rfl⟩, ?_, fun l hl => ?_⟩
        · unfold quad
          rw [show T + (B - 1) + 1 = T + B by ring]
          intro t ht; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
        · have l1 := hl (pt (T + (B - 1)) (j + 1)) (by simp [quad])
          have l2 := hl (pt (T + (B - 1) + 1) (j + 1)) (by simp [quad])
          rw [H.ray] at l1 l2 ⊢
          exact (line w1 w2 l (j + 1) (by ring) (by ring) l2).1 l1
  · have hx' := hx
    unfold strip at hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    have e := strip_flip H hs T j i
    have r1 := gon_lo H hh hm hs (T + (m * i + 1)) (j + s * i) (k := h - i) (by omega) (by omega)
    have r2 := gon_hi H hh hm hs (T + (m * i + 1)) (j + s * i) (k := h - i) (by omega) (by omega)
    have e1 : gp pt m (T + (m * i + 1)) (j + s * i) s (h - i) = pt T j := by
      unfold gp
      refine ((H.eq _ _ _ _).2 ?_).symm
      rcases hs with rfl | rfl
      · exact ⟨1, 0, by ring, by ring⟩
      · exact ⟨1, -1, by ring, by ring⟩
    have e2 : gp pt m (T + (m * i + 1)) (j + s * i) s (h - i + 1) = pt (T + m) (j + s) := by
      unfold gp at e1 ⊢
      rw [← shift H e1]; congr 1 <;> ring
    rcases hx' with rfl | rfl | rfl | rfl
    · rw [e]; rw [e1] at r1; rw [← e1]; unfold strip; rw [← e1] at r1; exact r1
    · rw [e]; rw [← e2]; exact r2
    · exact gon_lo H hh hm hs T j (by omega) (by omega)
    · exact gon_hi H hh hm hs T j (by omega) (by omega)

end Wall

end FUSSI2P
