/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clchart
public import Library.Steps.Ftcut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The labels. -/
abbrev Lbl (cs : CoxeterSystem M W) : Type := {v : B →₀ ℝ // v ∈ aPos cs}

/-- The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels. It has the topology of a subspace of the space of all functions on the labels. -/
def TT (χ : Bicolouring cs) : Set (Lbl cs → ℝ) :=
  {φ | (∀ b, 0 ≤ φ b) ∧ ∀ b b' : Lbl cs, φ b ≠ 0 → φ b' ≠ 0 → b ≠ b' → Compat χ b.1 b'.1}

/-- The cone `𝒯_D` of the `φ` in `𝒯` with support in the cluster `D` with the list `d`. -/
def TTD (χ : Bicolouring cs) (d : B → B →₀ ℝ) : Set (Lbl cs → ℝ) := {φ | φ ∈ TT χ ∧ ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1}

/-- `G i b` is the number `G_ab` for the label `a = c i` of the cluster `C` with the list `c` and each label `b`: for each lift of `b` (lift number `m`, time `T`) and the lifts of the labels of `C` with a time in
`[T - h, T + 1]`, the root of the lift of `b` is the sum of `G_ab` times the roots of these lifts. -/
def IsG (χ : Bicolouring cs) (c : B → B →₀ ℝ) (G : B → Lbl cs → ℝ) : Prop :=
  ∀ (b : Lbl cs) (m : ℤ) (n : B → ℤ), (∀ i, time χ b.1 m - χ.order ≤ time χ (c i) (n i) ∧ time χ (c i) (n i) ≤ time χ b.1 m + 1) →
    lft χ m b.1 = ∑ i, G i b • lft χ (n i) (c i)

/-- The map `q_C`: `q_C(φ)_a = ∑_b G_ab φ(b)`, for `a = c i`. -/
noncomputable def qC (G : B → Lbl cs → ℝ) (φ : Lbl cs → ℝ) : B → ℝ := fun i => ∑ b, G i b * φ b

/-- The numbers of the lifts of the label `v` with a time in the open interval from `s` to `t`. -/
def lifts (χ : Bicolouring cs) (v : B →₀ ℝ) (s t : ℤ) : Set ℤ := {n | s < time χ v n ∧ time χ v n < t}

/-- `∑ m_e f_e` over the lifts `e` of the labels of `E` (the labels of the list `c` with an index different from `k`) with a time in the open interval from `s` to `t`. Here `f_e` is the vector of the lift `e`: its root for
`f v = v`, its weight for `f v = xv χ v`. -/
noncomputable def openSum (χ : Bicolouring cs) (c : B → B →₀ ℝ) (k : B) (m : B → ℝ) (f : (B →₀ ℝ) → (B →₀ ℝ)) (s t : ℤ) : B →₀ ℝ :=
  ∑ e ∈ Finset.univ.erase k, m e • ∑ᶠ n ∈ lifts χ (c e) s t, lft χ n (f (c e))

/-- `m_e` and `m'_e` are the numbers of the exchange equations of the flip of `c` to `c'` at the index `k`, for the lift number `p` of `x = c k` and the lift number `q` of `x' = c' k`:
`l_x + l_x' = ∑ m_e l_e` over the lifts of `E` with `t_x < t_e < t_x'`, and `l_x' + l_(σx) = ∑ m'_e l_e` over those with `t_x' < t_e < t_(σx)`; the lift `σx` is the lift number `p + 1` of `x`; a number is 0 for a
label without a lift in the interval (and at the index `k`, which is not an index of `E`). -/
def IsEx (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (k : B) (p q : ℤ) (m m' : B → ℝ) : Prop :=
  m k = 0 ∧ m' k = 0 ∧
  (∀ e, e ≠ k → lifts χ (c e) (time χ (c k) p) (time χ (c' k) q) = ∅ → m e = 0) ∧
  (∀ e, e ≠ k → lifts χ (c e) (time χ (c' k) q) (time χ (c k) (p + 1)) = ∅ → m' e = 0) ∧
  lft χ p (xv χ (c k)) + lft χ q (xv χ (c' k)) = openSum χ c k m (xv χ) (time χ (c k) p) (time χ (c' k) q) ∧
  lft χ q (xv χ (c' k)) + lft χ (p + 1) (xv χ (c k)) = openSum χ c k m' (xv χ) (time χ (c' k) q) (time χ (c k) (p + 1))

end Defs

/-- The clusters are given by lists (one label for each node).

Lemma 10.1. Let `c'` be the flip of `c` at the index `k`, `x = c k`, `x' = c' k`, with lifts such that `t_x < t_x' < t_x + h + 2`. The numbers `m_e`, `m'_e` of the exchange equations exist (and are unique; a label has at most one
lift from `t_x` to `t_(σx)`), `m_e m'_e = 0` for each `e`, and the equations hold also for the roots.

Proposition 10.2. For each cluster the numbers `G_ab` exist and are unique, and with these numbers: (1) for each cluster `C` the map `q_C : 𝒯 → ℝ^C` is a homeomorphism. (2) For `a` in `C` and a cluster `D` the numbers `G_ab`, `b` in `D`, are
all `≥ 0` or all `≤ 0`. (3) For the flip above, `m_e ≥ 0` and `m'_e ≥ 0`; for `φ` in `𝒯` and `u = q_C(φ)`, `q_C'(φ)_x' = -u_x`, and `q_C'(φ)_e` is `u_e + m'_e u_x` if `u_x ≥ 0` and `u_e + m_e u_x` if `u_x ≤ 0`.
(4) Let `φ` be in `𝒯_D` and `s = t_x`. The transition elements `r_s(C, D)` and `r_s(C', D)` exist and are unique. If `u_x > 0`, then `r_s(C', D) = s_(d_x) r_s(C, D)`, where `s_(d_x)` is the element of `W` that acts as the reflection in the
root `d_x` of the lift `x`. If `u_x < 0`, then `r_s(C', D) = r_s(C, D)`. -/
def UNIT_VIII10A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    -- Lemma 10.1
    (∀ (c c' : B → B →₀ ℝ) (k : B), IsFlipAt χ c c' k → ∀ p q : ℤ, time χ (c k) p < time χ (c' k) q → time χ (c' k) q < time χ (c k) p + χ.order + 2 →
      (∃! mm : (B → ℝ) × (B → ℝ), IsEx χ c c' k p q mm.1 mm.2) ∧
      (∀ e, (lifts χ (c e) (time χ (c k) p) (time χ (c k) (p + 1))).Subsingleton) ∧
      ∀ m m' : B → ℝ, IsEx χ c c' k p q m m' →
        (∀ e, m e * m' e = 0) ∧
        lft χ p (c k) + lft χ q (c' k) = openSum χ c k m id (time χ (c k) p) (time χ (c' k) q) ∧
        lft χ q (c' k) + lft χ (p + 1) (c k) = openSum χ c k m' id (time χ (c' k) q) (time χ (c k) (p + 1))) ∧
    -- the numbers `G_ab`
    (∀ c : B → B →₀ ℝ, Lists χ c → ∃! G : B → Lbl cs → ℝ, IsG χ c G) ∧
    -- Proposition 10.2 (1)
    (∀ (c : B → B →₀ ℝ) (G : B → Lbl cs → ℝ), Lists χ c → IsG χ c G → IsHomeomorph fun φ : TT χ => qC G φ.1) ∧
    -- Proposition 10.2 (2)
    (∀ (c d : B → B →₀ ℝ) (G : B → Lbl cs → ℝ), Lists χ c → Lists χ d → IsG χ c G → ∀ i,
      (∀ b : Lbl cs, (∃ j, d j = b.1) → 0 ≤ G i b) ∨ (∀ b : Lbl cs, (∃ j, d j = b.1) → G i b ≤ 0)) ∧
    -- Proposition 10.2 (3) and (4)
    ∀ (c c' : B → B →₀ ℝ) (k : B), IsFlipAt χ c c' k → ∀ p q : ℤ, time χ (c k) p < time χ (c' k) q → time χ (c' k) q < time χ (c k) p + χ.order + 2 →
      ∀ (m m' : B → ℝ) (G G' : B → Lbl cs → ℝ), IsEx χ c c' k p q m m' → IsG χ c G → IsG χ c' G' →
        ((∀ e, 0 ≤ m e ∧ 0 ≤ m' e) ∧
          ∀ φ ∈ TT χ, qC G' φ k = -qC G φ k ∧
            ∀ e, e ≠ k → (0 ≤ qC G φ k → qC G' φ e = qC G φ e + m' e * qC G φ k) ∧ (qC G φ k ≤ 0 → qC G' φ e = qC G φ e + m e * qC G φ k)) ∧
        ∀ d : B → B →₀ ℝ, Lists χ d → (∃! r : W, FTCUT.IsTrans χ c d (time χ (c k) p) r) ∧ (∃! r' : W, FTCUT.IsTrans χ c' d (time χ (c k) p) r') ∧
          ∀ r r' : W, FTCUT.IsTrans χ c d (time χ (c k) p) r → FTCUT.IsTrans χ c' d (time χ (c k) p) r' → ∀ φ ∈ TTD χ d,
            (0 < qC G φ k → ∃ t : W, IsRefl cs t (lft χ p (c k)) ∧ r' = t * r) ∧ (qC G φ k < 0 → r' = r)

end VIII10A

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Lifts
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "γγ" => (χ.prod true * χ.prod false)
local notation "E" => L73W.eul cs χ

theorem lft_add (m n : ℤ) (v : B →₀ ℝ) : lft χ (m + n) v = lft χ m (lft χ n v) := by
  unfold lft
  rw [zpow_add₀ (by norm_num), zpow_add, F16.Glue.geometricRepresentation_mul_apply, map_smul, smul_smul]

/-- the lift as a linear map -/
noncomputable def Lf (m : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ((-1 : ℝ) ^ m) • σ (γγ ^ m)

theorem Lf_apply (m : ℤ) (v : B →₀ ℝ) : Lf cs χ m v = lft χ m v := rfl

theorem lft_one (v : B →₀ ℝ) : lft χ 1 v = -σ γγ v := by unfold lft; simp

include hM in
theorem X_lft (m : ℤ) (v : B →₀ ℝ) : X cs χ (lft χ m v) = lft χ m (xv χ v) := FTCUT.xv_lft cs χ m v hM

theorem time_add (v : B →₀ ℝ) (m n : ℤ) : time χ v (m + n) = time χ v n + m * ((χ.order : ℤ) + 2) := by unfold time; ring

theorem time_succ (v : B →₀ ℝ) (n : ℤ) : time χ v (n + 1) = time χ v n + χ.order + 2 := by unfold time; ring

theorem sgn_sq (m : ℤ) : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
  rw [← mul_zpow]; norm_num

theorem eul_lft (m : ℤ) (u v : B →₀ ℝ) : E (lft χ m u) (lft χ m v) = E u v := by
  unfold lft
  rw [map_smul, map_smul, LinearMap.smul_apply, L73W.eul_cox_zpow, smul_eq_mul, smul_eq_mul, ← mul_assoc, sgn_sq, one_mul]

/-- two lifts of one label with times that differ by less than the period are equal -/
theorem lift_eq {v : B →₀ ℝ} {m n : ℤ} {s : ℤ} (h1 : s ≤ time χ v m) (h2 : time χ v m < s + χ.order + 2) (h3 : s ≤ time χ v n) (h4 : time χ v n < s + χ.order + 2) : m = n := by
  obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) s (by positivity)
  unfold time at h1 h2 h3 h4
  exact (hu m ⟨h1, by linarith⟩).trans (hu n ⟨h3, by linarith⟩).symm

theorem lift_ex (v : B →₀ ℝ) (s : ℤ) : ∃ n, s ≤ time χ v n ∧ time χ v n ≤ s + χ.order + 1 := by
  obtain ⟨u, hu, -⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) s (by positivity)
  exact ⟨u, by unfold time; exact ⟨hu.1, by linarith [hu.2]⟩⟩

include hM in
/-- the Euler form of an earlier lift against a later lift of a compatible label is zero -/
theorem orth {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} (hij : i ≠ j) {n n' : ℤ} (h1 : time χ (a i) n ≤ time χ (a j) n') (h2 : time χ (a j) n' ≤ time χ (a i) n + χ.order + 1) :
    E (lft χ n (a i)) (lft χ n' (a j)) = 0 := by
  obtain ⟨hp, hxl⟩ := HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)
  obtain ⟨hq, hyl⟩ := HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha j)
  have hE := isEnum cs χ ha
  obtain ⟨l, rfl⟩ : ∃ l, n' = n + l := ⟨n' - n, by ring⟩
  rw [lft_add, eul_lft]
  have h3 : time χ (a j) (n + l) = levIdx χ (a j) + l * ((χ.order : ℤ) + 2) + n * ((χ.order : ℤ) + 2) := by unfold time; ring
  have h4 : time χ (a i) n = levIdx χ (a i) + n * ((χ.order : ℤ) + 2) := rfl
  rw [h3, h4] at h1 h2
  have hl0 : -1 < l := by
    by_contra h
    have : l * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have hl1 : l < 2 := by
    by_contra h
    have : 2 * ((χ.order : ℤ) + 2) ≤ l * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · rw [lft_zero]
    exact L73W.eul_compat cs χ hM _ _ _ _ hxl hyl (by omega) hq (fun h => hij (ha.1 h)) (hE.compat hij)
  · rw [lft_one]
    have h5 := L73W.eul_shift cs χ (a i) (a j)
    rw [show σ γγ (a j) = L73W.coxMap cs χ (a j) from rfl, h5]
    exact L73W.eul_compat cs χ hM _ _ _ _ hyl hxl (by omega) hp (fun h => hij (ha.1 h).symm) (hE.compat hij.symm)

include hM in
theorem self {v : B →₀ ℝ} (hv : v ∈ aPos cs) (n : ℤ) : E (lft χ n v) (lft χ n v) = 1 := by
  obtain ⟨hp, hxl⟩ := HXT41.levIdx_spec cs hM χ hv
  rw [eul_lft]
  exact (L73W.eulerFrame cs χ hM).self _ _ (L73W.lev_lifted cs χ hM _ _ hxl hp)

/-- each label is in a cluster -/
theorem lab_list {v : B →₀ ℝ} (hv : v ∈ aPos cs) : ∃ b j, Lists χ b ∧ b j = v := by
  have : ({v} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨by simpa using hv, fun x hx y hy hne => ?_⟩
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  obtain ⟨b, hb, h⟩ := list_of_face cs χ this
  obtain ⟨j, hj⟩ := h v (Finset.mem_singleton_self v)
  exact ⟨b, j, hb, hj⟩

include hM in
/-- the expansion of each lift of a label in the window; the coefficient at the last time of the window is zero -/
theorem expand {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) (n : B → ℤ)
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) :
    lft χ m y = ∑ i, col cs χ a y i • lft χ (n i) (a i) ∧ ∀ i, col cs χ a y i ≠ 0 → time χ (a i) (n i) ≤ time χ y m := by
  obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
  obtain ⟨G, hG⟩ := CLCHART.window cs χ hM ha hb
  have hbj := lev_le cs χ hM hb j
  have hnum : ∀ i, n i = m + num χ (a i) (b j) := fun i => by
    have hai := lev_le cs χ hM ha i
    have h1 : (levIdx χ (b j) : ℤ) - χ.order ≤ time χ (a i) (num χ (a i) (b j)) ∧ time χ (a i) (num χ (a i) (b j)) ≤ levIdx χ (b j) + 1 := by
      unfold time num; split_ifs <;> constructor <;> omega
    have h2 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
    have h3 := time_add cs χ (a i) m (num χ (a i) (b j))
    have h4 := hn i
    exact lift_eq cs χ (s := time χ (b j) m - χ.order) h4.1 (by linarith [h4.2]) (by linarith [h1.1]) (by linarith [h1.2])
  constructor
  · conv_lhs => rw [hG j]
    rw [← Lf_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Lf_apply, ← lft_add, hnum, col_win cs χ hM ha hb hG]
  · intro i hi
    rw [← col_win cs χ hM ha hb hG] at hi
    have h1 := far cs χ hM ha hb hG hi
    have h2 := top cs χ hM ha hb hG hi
    have hai := lev_le cs χ hM ha i
    have h3 := time_add cs χ (a i) m (num χ (a i) (b j))
    have h4 : time χ (a i) (num χ (a i) (b j)) ≤ levIdx χ (b j) := by unfold time num; split_ifs <;> omega
    rw [hnum, h3]
    have h2 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
    linarith

/-- the lift numbers of a list in the window of `T` -/
theorem win_ex (a : B → B →₀ ℝ) (T : ℤ) : ∃ n : B → ℤ, ∀ i, T - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ T + 1 := by
  choose n hn using fun i => lift_ex cs χ (a i) (T - χ.order)
  exact ⟨n, fun i => ⟨(hn i).1, by linarith [(hn i).2]⟩⟩

include hM in
/-- the coefficients of an expansion in a window are the numbers `col` -/
theorem coef_unique {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) (n : B → ℤ)
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) {g : B → ℝ} (h : lft χ m y = ∑ i, g i • lft χ (n i) (a i)) (i : B) : g i = col cs χ a y i := by
  have hli := FTCUT.win_lin cs χ hM ha (time χ y m - χ.order) n fun i => ⟨(hn i).1, by linarith [(hn i).2]⟩
  have h1 := (expand cs χ hM ha hy m n hn).1
  rw [h] at h1
  have h2 : ∑ i, (g i - col cs χ a y i) • lft χ (n i) (a i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 i)

include hM in
theorem isG_iff {a : B → B →₀ ℝ} (ha : Lists χ a) (G : B → Lbl cs → ℝ) : IsG χ a G ↔ G = fun i b => col cs χ a b.1 i := by
  constructor
  · intro h
    funext i b
    obtain ⟨n, hn⟩ := win_ex cs χ a (time χ b.1 0)
    exact coef_unique cs χ hM ha b.2 0 n hn (h b 0 n hn) i
  · rintro rfl b m n hn
    exact (expand cs χ hM ha b.2 m n hn).1

end Lifts
end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Exchange
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "γγ" => (χ.prod true * χ.prod false)
local notation "E" => L73W.eul cs χ

include hM in
/-- the row of the exchanged label changes its sign -/
theorem col_neg {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) : col cs χ a' y k = -col cs χ a y k := by
  obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
  obtain ⟨G, hG⟩ := CLCHART.window cs χ hM hf.1 hb
  obtain ⟨G', hG'⟩ := CLCHART.window cs χ hM hf.2.1 hb
  have := neg_row cs χ hM hf hb hG hG' j
  rwa [col_win cs χ hM hf.1 hb hG, col_win cs χ hM hf.2.1 hb hG'] at this

include hM in
/-- the coefficient of the old label in the expansion of the new label is `-1` -/
theorem col_old {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : col cs χ a (a' k) k = -1 := by
  have h := col_neg cs χ hM hf (mem_ap cs χ hf.2.1 k)
  rw [col_self cs χ hM hf.2.1, ite_eq_left rfl] at h
  linarith

include hM in
/-- the exchange equation with open time range -/
theorem exch {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    ∃ n : B → ℤ, (∀ i, i ≠ k → col cs χ a (a' k) i ≠ 0 → time χ (a k) p < time χ (a i) (n i) ∧ time χ (a i) (n i) < time χ (a' k) q) ∧
      lft χ p (a k) + lft χ q (a' k) = ∑ i ∈ Finset.univ.erase k, col cs χ a (a' k) i • lft χ (n i) (a i) := by
  obtain ⟨n, hn⟩ := win_ex cs χ a (time χ (a' k) q)
  obtain ⟨hx, hT⟩ := expand cs χ hM hf.1 (mem_ap cs χ hf.2.1 k) q n hn
  have hold := col_old cs χ hM hf
  have hTk := hT k (by rw [hold]; norm_num)
  have hnk : n k = p := lift_eq cs χ (s := time χ (a' k) q - χ.order - 1) (by linarith [(hn k).1]) (by linarith) (by linarith) (by linarith)
  have hsplit : ∀ u : B →₀ ℝ, (∑ i, E (col cs χ a (a' k) i • lft χ (n i) (a i)) u) = E (lft χ q (a' k)) u := fun u => by
    rw [hx, map_sum, LinearMap.sum_apply]
  have hsplit' : ∀ u : B →₀ ℝ, (∑ i, E u (col cs χ a (a' k) i • lft χ (n i) (a i))) = E u (lft χ q (a' k)) := fun u => by
    rw [hx, map_sum]
  refine ⟨n, fun i hik hi => ⟨?_, ?_⟩, ?_⟩
  · by_contra hlt
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => i ≠ k ∧ col cs χ a (a' k) i ≠ 0 ∧ time χ (a i) (n i) ≤ time χ (a k) p) (fun i => time χ (a i) (n i))
      ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hik, hi, not_lt.1 hlt⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    obtain ⟨hjk, hj0, hjp⟩ := hj
    have e := hsplit' (lft χ (n j) (a j))
    have hr : E (lft χ (n j) (a j)) (lft χ q (a' k)) = 0 := by
      have := orth cs χ hM hf.2.1 hjk (n := n j) (n' := q) (by rw [hf.2.2.1 j hjk]; linarith) (by rw [hf.2.2.1 j hjk]; linarith [(hn j).1])
      rwa [hf.2.2.1 j hjk] at this
    rw [hr, Finset.sum_eq_single j, map_smul, self cs χ hM (mem_ap cs χ hf.1 j), smul_eq_mul, mul_one] at e
    · exact hj0 e
    · intro l _ hlj
      by_cases hl0 : col cs χ a (a' k) l = 0
      · rw [hl0, zero_smul, map_zero]
      rw [map_smul, orth cs χ hM hf.1 (Ne.symm hlj), smul_zero]
      · by_cases hlk : l = k
        · rw [hlk, hnk]; exact hjp
        · by_contra hc
          have := hmin l ⟨hlk, hl0, by linarith⟩
          linarith
      · linarith [hT l hl0, (hn j).1]
    · simp
  · by_contra hlt
    have hti : time χ (a i) (n i) = time χ (a' k) q := le_antisymm (hT i hi) (not_lt.1 hlt)
    have e := hsplit (lft χ (n i) (a i))
    have hr : E (lft χ q (a' k)) (lft χ (n i) (a i)) = 0 := by
      have := orth cs χ hM hf.2.1 (Ne.symm hik) (n := q) (n' := n i) (by rw [hf.2.2.1 i hik]; linarith) (by rw [hf.2.2.1 i hik]; linarith)
      rwa [hf.2.2.1 i hik] at this
    rw [hr, Finset.sum_eq_single i, map_smul, LinearMap.smul_apply, self cs χ hM (mem_ap cs χ hf.1 i), smul_eq_mul, mul_one] at e
    · exact hi e
    · intro l _ hli
      by_cases hl0 : col cs χ a (a' k) l = 0
      · rw [hl0, zero_smul, map_zero, LinearMap.zero_apply]
      rw [map_smul, LinearMap.smul_apply, orth cs χ hM hf.1 hli, smul_zero]
      · linarith [hT l hl0]
      · linarith [(hn l).1]
    · simp
  · conv_lhs => rw [hx]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hold, hnk]
    module

include hM in
/-- the second exchange equation, moved to the times before the lift `p` -/
theorem exch' {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    ∃ n : B → ℤ, (∀ i, i ≠ k → col cs χ a' (a k) i ≠ 0 → time χ (a' k) (q - 1) < time χ (a i) (n i) ∧ time χ (a i) (n i) < time χ (a k) p) ∧
      lft χ (q - 1) (a' k) + lft χ p (a k) = ∑ i ∈ Finset.univ.erase k, col cs χ a' (a k) i • lft χ (n i) (a i) := by
  have t1 := time_succ cs χ (a k) p
  have t2 := time_succ cs χ (a' k) (q - 1)
  rw [sub_add_cancel] at t2
  obtain ⟨n, hn, h⟩ := exch cs χ hM (flip_symm cs χ hf) (p := q - 1) (q := p) (by linarith) (by linarith)
  refine ⟨n, fun i hi h0 => ?_, h.trans (Finset.sum_congr rfl fun i hi => by rw [hf.2.2.1 i (Finset.ne_of_mem_erase hi)])⟩
  have := hn i hi h0
  rwa [hf.2.2.1 i hi] at this

include hM in
/-- replacement of the old label in an expansion -/
theorem replace {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) {m : ℤ} {n : B → ℤ}
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) {q : ℤ} (hq : time χ y m - χ.order ≤ time χ (a' k) q ∧ time χ (a' k) q ≤ time χ y m + 1)
    {μ : B → ℝ} (h : col cs χ a y k • lft χ (n k) (a k) = -(col cs χ a y k • lft χ q (a' k)) + col cs χ a y k • ∑ i ∈ Finset.univ.erase k, μ i • lft χ (n i) (a i)) {i : B} (hi : i ≠ k) :
    col cs χ a' y i = col cs χ a y i + μ i * col cs χ a y k := by
  have hx := (expand cs χ hM hf.1 hy m n hn).1
  have key := coef_unique cs χ hM hf.2.1 hy m (fun i => if i = k then q else n i) (g := fun i => if i = k then -col cs χ a y k else col cs χ a y i + μ i * col cs χ a y k)
    (fun i => by
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left rfl]; exact hq
      · rw [ite_eq_right hik, hf.2.2.1 i hik]; exact hn i) ?_ i
  · rw [ite_eq_right hi] at key; exact key.symm
  · rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h, ite_eq_left rfl, ite_eq_left rfl, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, neg_smul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.ne_of_mem_erase hi
    rw [ite_eq_right this, ite_eq_right this, hf.2.2.1 i this]
    module

/-- the part of an expansion with times before `s` -/
noncomputable def low (a : B → B →₀ ℝ) (g : B → ℝ) (n : B → ℤ) (s : ℤ) : B →₀ ℝ := ∑ i, g i • (if time χ (a i) (n i) < s then lft χ (n i) (a i) else 0)

include hM in
/-- the rule for the coefficients and for the parts before `t_x` under a flip, for one lift of a label -/
theorem rule {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2)
    {y : B →₀ ℝ} (hy : y ∈ aPos cs) {m : ℤ} (hm1 : time χ (a k) p ≤ time χ y m) (hm2 : time χ y m ≤ time χ (a k) p + χ.order + 1) {n n' : B → ℤ}
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) (hn' : ∀ i, time χ y m - χ.order ≤ time χ (a' i) (n' i) ∧ time χ (a' i) (n' i) ≤ time χ y m + 1) :
    (0 ≤ col cs χ a y k → (∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k) ∧
      low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p) + col cs χ a y k • lft χ p (a k)) ∧
    (col cs χ a y k ≤ 0 → (∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k) ∧
      low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p)) ∧
    (col cs χ a y k ≠ 0 → n k = p) := by
  have hnn : ∀ i, i ≠ k → n' i = n i := fun i hi => by
    have h3 := hn' i
    rw [hf.2.2.1 i hi] at h3
    exact lift_eq cs χ (s := time χ y m - χ.order) h3.1 (by linarith [h3.2]) (hn i).1 (by linarith [(hn i).2])
  have hneg := col_neg cs χ hM hf hy
  have hne : ∀ l l' : ℤ, time χ (a k) l ≠ time χ (a' k) l' := fun l l' h => by
    have := lev_ne cs χ hM hf
    have e1 := lev_le cs χ hM hf.1 k
    have e2 := lev_le cs χ hM hf.2.1 k
    unfold time at h
    have h3 : (l' - l) * ((χ.order : ℤ) + 2) = levIdx χ (a k) - levIdx χ (a' k) := by linarith
    have h4 : l' - l < 1 := by
      by_contra hc
      have : 1 * ((χ.order : ℤ) + 2) ≤ (l' - l) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h5 : -1 < l' - l := by
      by_contra hc
      have : (l' - l) * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h6 : l' - l = 0 := by omega
    rw [h6] at h3; omega
  have hsp : ∀ (g : B → ℝ), low cs χ a' g n' (time χ (a k) p) = g k • (if time χ (a' k) (n' k) < time χ (a k) p then lft χ (n' k) (a' k) else 0) +
      ∑ i ∈ Finset.univ.erase k, g i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) := fun g => by
    unfold low
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hf.2.2.1 i (Finset.ne_of_mem_erase hi), hnn i (Finset.ne_of_mem_erase hi)]
  have hsp' : low cs χ a (col cs χ a y) n (time χ (a k) p) = col cs χ a y k • (if time χ (a k) (n k) < time χ (a k) p then lft χ (n k) (a k) else 0) +
      ∑ i ∈ Finset.univ.erase k, col cs χ a y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) := by
    unfold low
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rcases eq_or_ne (col cs χ a y k) 0 with h0 | h0
  · have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i := fun i hi => by
      have := replace cs χ hM hf hy hn (q := n' k) (hn' k) (μ := 0) (by rw [h0]; simp) hi
      rw [this]; simp
    have hl : low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p) := by
      rw [hsp, hsp', hneg, h0, neg_zero, zero_smul, zero_smul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.ne_of_mem_erase hi)]
    refine ⟨fun _ => ⟨fun i hi => by rw [hc i hi, h0]; ring, by rw [hl, h0]; simp⟩, fun _ => ⟨fun i hi => by rw [hc i hi, h0]; ring, hl⟩, fun h => absurd h0 h⟩
  -- the lift of `x` in the window is the lift `p`
  have hTk := (expand cs χ hM hf.1 hy m n hn).2 k h0
  have hTk' := (expand cs χ hM hf.2.1 hy m n' hn').2 k (by rw [hneg]; exact neg_ne_zero.2 h0)
  have hnk : n k = p := by
    rcases eq_or_lt_of_le hm2 with e | e
    · have h5 := time_succ cs χ (a k) p
      have h4 := lift_eq cs χ (v := a k) (m := n k) (n := p + 1) (s := time χ (a k) p + 1) (by linarith [(hn k).1]) (by linarith) (by linarith) (by linarith)
      rw [h4] at hTk
      exfalso; linarith
    · exact lift_eq cs χ (s := time χ y m - χ.order) (hn k).1 (by linarith) (by linarith) (by linarith)
  have hwk := hn k
  rw [hnk] at hwk
  have hside : (0 < col cs χ a y k ↔ time χ (a' k) (n' k) < time χ (a k) p) := by
    obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
    obtain ⟨G, hG⟩ := CLCHART.window cs χ hM hf.1 hb
    obtain ⟨G', hG'⟩ := CLCHART.window cs χ hM hf.2.1 hb
    have hp := (pivot cs χ hM hf hb hG hG' j (by rwa [col_win cs χ hM hf.1 hb hG])).1
    rw [col_win cs χ hM hf.1 hb hG] at hp
    have e : ∀ (v : B →₀ ℝ) (l : ℤ), levIdx χ v ≤ χ.order + 1 → time χ (b j) m - χ.order ≤ time χ v l → time χ v l ≤ time χ (b j) m + 1 → time χ v (num χ v (b j)) + m * ((χ.order : ℤ) + 2) = time χ v l := by
      intro v l hv h3 h4
      have hbj := lev_le cs χ hM hb j
      have h5 : (levIdx χ (b j) : ℤ) - χ.order ≤ time χ v (num χ v (b j)) ∧ time χ v (num χ v (b j)) ≤ levIdx χ (b j) + 1 := by
        unfold time num; split_ifs <;> constructor <;> omega
      have h6 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
      have h7 := time_add cs χ v m (num χ v (b j))
      rw [← h7, lift_eq cs χ (v := v) (m := m + num χ v (b j)) (n := l) (s := time χ (b j) m - χ.order) (by linarith [h5.1]) (by linarith [h5.2]) h3 (by linarith)]
    have e1 := e (a k) p (lev_le cs χ hM hf.1 k) hwk.1 hwk.2
    have e2 := e (a' k) (n' k) (lev_le cs χ hM hf.2.1 k) (hn' k).1 (hn' k).2
    rw [hp]; constructor <;> intro h <;> linarith
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · -- the new label is later than `t_x`
    have h3 : time χ (a k) p < time χ (a' k) (n' k) := lt_of_le_of_ne (not_lt.1 fun h => absurd (hside.2 h) (not_lt.2 hlt.le)) (hne _ _)
    have hqq : n' k = q := lift_eq cs χ (s := time χ (a k) p) h3.le (by linarith) h1.le (by linarith)
    obtain ⟨ν, hν, hrel⟩ := exch cs χ hM hf h1 h2
    have hq' := hn' k
    rw [hqq] at hq' hTk'
    have hνn : ∀ i, i ≠ k → col cs χ a (a' k) i ≠ 0 → ν i = n i := fun i hi h => by
      have := hν i hi h
      exact lift_eq cs χ (s := time χ y m - χ.order) (by linarith [hwk.1]) (by linarith) (hn i).1 (by linarith [(hn i).2])
    have hrel' : lft χ p (a k) + lft χ q (a' k) = ∑ i ∈ Finset.univ.erase k, col cs χ a (a' k) i • lft χ (n i) (a i) := by
      rw [hrel]; refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : col cs χ a (a' k) i = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hνn i (Finset.ne_of_mem_erase hi) h]
    have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k := fun i hi =>
      replace cs χ hM hf hy hn hq' (by rw [← hrel', hnk]; module) hi
    refine ⟨fun h => absurd h (not_le.2 hlt), fun _ => ⟨hc, ?_⟩, fun _ => hnk⟩
    rw [hsp, hsp', hnk, hqq, ite_eq_right (not_lt.2 h1.le), ite_eq_right (lt_irrefl _), smul_zero, smul_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.ne_of_mem_erase hi
    rw [hc i hik]
    by_cases h : col cs χ a (a' k) i = 0
    · rw [h]; simp
    · rw [ite_eq_right (by rw [← hνn i hik h]; exact not_lt.2 (hν i hik h).1.le), smul_zero, smul_zero]
  · have h3 := hside.1 hgt
    have t2 := time_succ cs χ (a' k) (q - 1)
    rw [sub_add_cancel] at t2
    have hqq : n' k = q - 1 := lift_eq cs χ (s := time χ (a k) p - χ.order - 1) (by linarith [(hn' k).1]) (by linarith) (by linarith) (by linarith)
    obtain ⟨ν, hν, hrel⟩ := exch' cs χ hM hf h1 h2
    have hq' := hn' k
    rw [hqq] at hq' hTk'
    have hνn : ∀ i, i ≠ k → col cs χ a' (a k) i ≠ 0 → ν i = n i := fun i hi h => by
      have := hν i hi h
      exact lift_eq cs χ (s := time χ y m - χ.order) (by linarith [hq'.1]) (by linarith) (hn i).1 (by linarith [(hn i).2])
    have hrel' : lft χ (q - 1) (a' k) + lft χ p (a k) = ∑ i ∈ Finset.univ.erase k, col cs χ a' (a k) i • lft χ (n i) (a i) := by
      rw [hrel]; refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : col cs χ a' (a k) i = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hνn i (Finset.ne_of_mem_erase hi) h]
    have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k := fun i hi =>
      replace cs χ hM hf hy hn hq' (by rw [← hrel', hnk]; module) hi
    refine ⟨fun _ => ⟨hc, ?_⟩, fun h => absurd h (not_le.2 hgt), fun _ => hnk⟩
    have hs : ∑ i ∈ Finset.univ.erase k, col cs χ a' y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) =
        ∑ i ∈ Finset.univ.erase k, col cs χ a y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) + col cs χ a y k • (lft χ (q - 1) (a' k) + lft χ p (a k)) := by
      rw [hrel', Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.ne_of_mem_erase hi
      rw [hc i hik]
      by_cases h : col cs χ a' (a k) i = 0
      · rw [h]; simp
      · rw [ite_eq_left (by rw [← hνn i hik h]; exact (hν i hik h).2)]; module
    rw [hsp, hsp', hs, hnk, hqq, ite_eq_left (by linarith), ite_eq_right (lt_irrefl _), hneg]
    module

end Exchange
end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Trans
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "γγ" => (χ.prod true * χ.prod false)
local notation "E" => L73W.eul cs χ

include hM in
theorem gam_lft (n : ℤ) (v : B →₀ ℝ) : σ γγ (lft χ n (xv χ v)) = lft χ n (xv χ v) - lft χ n v := by
  have h := F48.XApi.xv_spec cs χ (lft χ n v)
  rw [← X_apply cs χ (lft χ n v), X_lft cs χ hM] at h
  rw [← h]; abel

include hM in
/-- the image of a weight under the transition element: the part of the expansion before the cut is taken away -/
theorem trans_low {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {s : ℤ} {r : W} (hr : FTCUT.IsTrans χ a d s r) {j : B} {m : ℤ} (h1 : s ≤ time χ (d j) m) (h2 : time χ (d j) m ≤ s + χ.order + 1)
    {n : B → ℤ} (hn : ∀ i, time χ (d j) m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ (d j) m + 1) :
    σ r (lft χ m (xv χ (d j))) = lft χ m (xv χ (d j)) - low cs χ a (col cs χ a (d j)) n s := by
  have hx := (expand cs χ hM ha (mem_ap cs χ hd j) m n hn).1
  rw [hr j m n (col cs χ a (d j)) h1 h2 hn hx]
  conv_rhs => rw [← X_lft cs χ hM, hx, map_sum]
  unfold low
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, X_lft cs χ hM, ← smul_sub]
  congr 1
  by_cases h : s ≤ time χ (a i) (n i)
  · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), sub_zero]
  · rw [ite_eq_right h, ite_eq_left (not_le.1 h), gam_lft cs χ hM]

include hM in
/-- the pairing of the root of the lift `p` with the image of a weight is the coefficient of the row `k` -/
theorem pair_low {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p : ℤ} {y : B →₀ ℝ} (hy : y ∈ aPos cs) {m : ℤ} (h1 : time χ (a k) p ≤ time χ y m) (h2 : time χ y m ≤ time χ (a k) p + χ.order + 1)
    {n : B → ℤ} (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) (hk : col cs χ a y k ≠ 0 → n k = p) :
    2 * β (lft χ p (a k)) (lft χ m (xv χ y) - low cs χ a (col cs χ a y) n (time χ (a k) p)) = col cs χ a y k := by
  obtain ⟨hx, hT⟩ := expand cs χ hM hf.1 hy m n hn
  have e1 : 2 * β (lft χ p (a k)) (lft χ m (xv χ y)) = ∑ i, col cs χ a y i * E (lft χ p (a k)) (lft χ (n i) (a i)) := by
    rw [← X_lft cs χ hM, X_apply, ← L73W.eul_apply]
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have e2 : 2 * β (lft χ p (a k)) (low cs χ a (col cs χ a y) n (time χ (a k) p)) =
      ∑ i, col cs χ a y i * (if time χ (a i) (n i) < time χ (a k) p then E (lft χ (n i) (a i)) (lft χ p (a k)) + E (lft χ p (a k)) (lft χ (n i) (a i)) else 0) := by
    unfold low
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    split_ifs
    · rw [L73W.eul_sym]; ring
    · rw [map_zero]; ring
  rw [map_sub, mul_sub, e1, e2, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · by_cases h0 : col cs χ a y k = 0
    · rw [h0]; ring
    · rw [hk h0, ite_eq_right (lt_irrefl _), self cs χ hM (mem_ap cs χ hf.1 k)]; ring
  · intro i _ hik
    by_cases h0 : col cs χ a y i = 0
    · rw [h0]; ring
    have h3 := hn i
    have h4 := hT i h0
    split_ifs with h
    · rw [orth cs χ hM hf.1 hik h.le (by linarith)]; ring
    · rw [orth cs χ hM hf.1 (Ne.symm hik) (not_lt.1 h) (by linarith)]; ring
  · simp

include hM in
/-- the root of each lift is the root of a reflection in `W` -/
theorem refl_ex {v : B →₀ ℝ} (hv : v ∈ aPos cs) (p : ℤ) : ∃ t : W, IsRefl cs t (lft χ p v) := by
  obtain ⟨hp, hl⟩ := HXT41.levIdx_spec cs hM χ hv
  have h : ∃ (w : W) (i : B), v = σ w (simpleRoot i) ∨ v = -σ w (simpleRoot i) := by
    obtain ⟨k, j, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ := L73W.lev_lifted cs χ hM _ _ hl hp
    · exact ⟨_, j, Or.inr (by rw [h, map_neg])⟩
    · exact ⟨_, j, Or.inl h⟩
  obtain ⟨w, i, h⟩ := h
  have key : lft χ p v = σ (γγ ^ p * w) (simpleRoot i) ∨ lft χ p v = -σ (γγ ^ p * w) (simpleRoot i) := by
    unfold lft
    rw [mul_ap]
    rcases Int.even_or_odd p with e | e
    · rw [e.neg_one_zpow, one_smul]
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, map_neg])
    · rw [e.neg_one_zpow, neg_one_smul]
      rcases h with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, map_neg, neg_neg])
  rcases key with h | h
  · exact ⟨_, by rw [h]; exact refl_root cs _ i⟩
  · exact ⟨_, isRefl_neg cs (by rw [h, neg_neg]; exact refl_root cs _ i)⟩

include hM in
/-- an element of `W` is given by its values on the weights of the lifts of a cluster in a window -/
theorem lift_ext {d : B → B →₀ ℝ} (hd : Lists χ d) {s : ℤ} {m : B → ℤ} (hm : ∀ j, s ≤ time χ (d j) (m j) ∧ time χ (d j) (m j) ≤ s + χ.order + 1) {g g' : W}
    (h : ∀ j, σ g (lft χ (m j) (xv χ (d j))) = σ g' (lft χ (m j) (xv χ (d j)))) : g = g' := by
  have hli := FTCUT.win_lin cs χ hM hd s m fun i => ⟨(hm i).1, by linarith [(hm i).2]⟩
  have h2 : LinearIndependent ℝ fun j => X cs χ (lft χ (m j) (d j)) :=
    hli.map' (X cs χ) (LinearMap.ker_eq_bot.2 fun u v => X_inj cs χ hM)
  have : Nonempty B := hM.1
  have h3 := h2.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_finsupp_self])
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext_on_range h3 fun j => ?_)
  rw [X_lft cs χ hM]; exact h j

include hM in
/-- the transition elements at the cut `t_x` on the two sides of a flip -/
theorem trans_flip {a a' d : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hd : Lists χ d) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2)
    {r r' : W} (hr : FTCUT.IsTrans χ a d (time χ (a k) p) r) (hr' : FTCUT.IsTrans χ a' d (time χ (a k) p) r') :
    ((∀ j, 0 ≤ col cs χ a (d j) k) → ∃ t : W, IsRefl cs t (lft χ p (a k)) ∧ r' = t * r) ∧ ((∀ j, col cs χ a (d j) k ≤ 0) → r' = r) := by
  choose m hm using fun j => lift_ex cs χ (d j) (time χ (a k) p)
  constructor
  · intro h
    obtain ⟨t, ht⟩ := refl_ex cs χ hM (mem_ap cs χ hf.1 k) p
    refine ⟨t, ht, lift_ext cs χ hM hd hm fun j => ?_⟩
    obtain ⟨n, hn⟩ := win_ex cs χ a (time χ (d j) (m j))
    obtain ⟨n', hn'⟩ := win_ex cs χ a' (time χ (d j) (m j))
    have hR := rule cs χ hM hf h1 h2 (mem_ap cs χ hd j) (hm j).1 (hm j).2 hn hn'
    rw [mul_ap, ht, trans_low cs χ hM hf.1 hd hr (hm j).1 (hm j).2 hn, trans_low cs χ hM hf.2.1 hd hr' (hm j).1 (hm j).2 hn',
      pair_low cs χ hM hf (mem_ap cs χ hd j) (hm j).1 (hm j).2 hn hR.2.2, (hR.1 (h j)).2]
    abel
  · intro h
    refine lift_ext cs χ hM hd hm fun j => ?_
    obtain ⟨n, hn⟩ := win_ex cs χ a (time χ (d j) (m j))
    obtain ⟨n', hn'⟩ := win_ex cs χ a' (time χ (d j) (m j))
    have hR := rule cs χ hM hf h1 h2 (mem_ap cs χ hd j) (hm j).1 (hm j).2 hn hn'
    rw [trans_low cs χ hM hf.1 hd hr (hm j).1 (hm j).2 hn, trans_low cs χ hM hf.2.1 hd hr' (hm j).1 (hm j).2 hn', (hR.2.1 (h j)).2]

include hM in
/-- the coefficients on the two sides of a flip -/
theorem col_flip {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) :
    (0 ≤ col cs χ a y k → ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k) ∧
    (col cs χ a y k ≤ 0 → ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k) := by
  obtain ⟨q, hq⟩ := lift_ex cs χ (a' k) (time χ (a k) 0)
  obtain ⟨m, hm⟩ := lift_ex cs χ y (time χ (a k) 0)
  obtain ⟨n, hn⟩ := win_ex cs χ a (time χ y m)
  obtain ⟨n', hn'⟩ := win_ex cs χ a' (time χ y m)
  have hne : time χ (a k) 0 ≠ time χ (a' k) q := fun h => by
    have h1 := lev_ne cs χ hM hf
    have e1 := lev_le cs χ hM hf.1 k
    have e2 := lev_le cs χ hM hf.2.1 k
    unfold time at h
    have h4 : -1 < q := by
      by_contra hc
      have : q * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h5 : q < 1 := by
      by_contra hc
      have : 1 * ((χ.order : ℤ) + 2) ≤ q * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h6 : q = 0 := by omega
    rw [h6] at h; omega
  have hR := rule cs χ hM hf (lt_of_le_of_ne hq.1 hne) (by linarith [hq.2]) hy hm.1 hm.2 hn hn'
  exact ⟨fun h => (hR.1 h).1, fun h => (hR.2.1 h).1⟩

include hM in
/-- each row has one sign on each cluster -/
theorem row_one {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) (i : B) : (∀ j, 0 ≤ col cs χ a (d j) i) ∨ ∀ j, col cs χ a (d j) i ≤ 0 := by
  obtain ⟨a', hf⟩ := flip_exists cs χ hM ha i
  have h := row_sign cs χ hM hf hd
  rcases ep_cases cs χ (a i) (a' i) with e | e <;> rw [e] at h
  · simpa using h
  · rcases h with h | h
    · exact Or.inr fun j => by have := h j; linarith
    · exact Or.inl fun j => by have := h j; linarith

include hM in
/-- the numbers of the exchange equation are nonnegative -/
theorem ex_nonneg {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {i : B} (hi : i ≠ k) : 0 ≤ col cs χ a (a' k) i := by
  rcases row_one cs χ hM hf.1 hf.2.1 i with h | h
  · exact h k
  · have := h i
    rw [hf.2.2.1 i hi, col_self cs χ hM hf.1, ite_eq_left rfl] at this
    linarith

end Trans

section Exch
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem lifts_sub (v : B →₀ ℝ) {s t : ℤ} (hst : t ≤ s + χ.order + 2) : (lifts χ v s t).Subsingleton := fun n hn n' hn' =>
  lift_eq cs χ (s := s) hn.1.le (by linarith [hn.2]) hn'.1.le (by linarith [hn'.2])

theorem openSum_eq {a : B → B →₀ ℝ} {k : B} {m : B → ℝ} {n : B → ℤ} {s t : ℤ} (hst : t ≤ s + χ.order + 2) (h : ∀ e, e ≠ k → m e ≠ 0 → n e ∈ lifts χ (a e) s t) (f : (B →₀ ℝ) → (B →₀ ℝ)) :
    openSum χ a k m f s t = ∑ e ∈ Finset.univ.erase k, m e • lft χ (n e) (f (a e)) := by
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases h0 : m e = 0
  · rw [h0, zero_smul, zero_smul]
  · have h1 := h e (Finset.ne_of_mem_erase he) h0
    have : lifts χ (a e) s t = {n e} := Set.Subsingleton.eq_singleton_of_mem (lifts_sub cs χ (a e) hst) h1
    rw [this, finsum_mem_singleton]

omit [Finite W] in
theorem openSum_congr {a a' : B → B →₀ ℝ} {k : B} (h : ∀ i, i ≠ k → a' i = a i) (m : B → ℝ) (f : (B →₀ ℝ) → (B →₀ ℝ)) (s t : ℤ) : openSum χ a' k m f s t = openSum χ a k m f s t :=
  Finset.sum_congr rfl fun e he => by rw [h e (Finset.ne_of_mem_erase he)]

/-- the numbers of the exchange equation -/
noncomputable def mu (a a' : B → B →₀ ℝ) (k : B) : B → ℝ := fun i => if i = k then 0 else col cs χ a (a' k) i

include hM in
theorem half {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    ((∀ e, e ≠ k → lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) = ∅ → mu cs χ a a' k e = 0) ∧
      lft χ p (a k) + lft χ q (a' k) = openSum χ a k (mu cs χ a a' k) id (time χ (a k) p) (time χ (a' k) q) ∧
      lft χ p (xv χ (a k)) + lft χ q (xv χ (a' k)) = openSum χ a k (mu cs χ a a' k) (xv χ) (time χ (a k) p) (time χ (a' k) q)) ∧
    ∀ m : B → ℝ, m k = 0 → (∀ e, e ≠ k → lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) = ∅ → m e = 0) →
      lft χ p (xv χ (a k)) + lft χ q (xv χ (a' k)) = openSum χ a k m (xv χ) (time χ (a k) p) (time χ (a' k) q) → m = mu cs χ a a' k := by
  obtain ⟨ν, hν, hrel⟩ := exch cs χ hM hf h1 h2
  have hst : time χ (a' k) q ≤ time χ (a k) p + χ.order + 2 := h2.le
  have hmu : ∀ e, e ≠ k → mu cs χ a a' k e = col cs χ a (a' k) e := fun e he => by unfold mu; rw [ite_eq_right he]
  have hin : ∀ e, e ≠ k → mu cs χ a a' k e ≠ 0 → ν e ∈ lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) := fun e he h => hν e he (by rwa [hmu e he] at h)
  have hid : lft χ p (a k) + lft χ q (a' k) = ∑ i ∈ Finset.univ.erase k, mu cs χ a a' k i • lft χ (ν i) (a i) :=
    hrel.trans (Finset.sum_congr rfl fun i hi => by rw [hmu i (Finset.ne_of_mem_erase hi)])
  have hxv : lft χ p (xv χ (a k)) + lft χ q (xv χ (a' k)) = openSum χ a k (mu cs χ a a' k) (xv χ) (time χ (a k) p) (time χ (a' k) q) := by
    rw [openSum_eq cs χ hst hin, ← X_lft cs χ hM, ← X_lft cs χ hM, ← map_add, hid, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, X_lft cs χ hM]
  have hem : ∀ e, e ≠ k → lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) = ∅ → mu cs χ a a' k e = 0 := fun e he h => by
    by_contra h0
    have := hin e he h0
    rw [h] at this; exact this
  refine ⟨⟨hem, by rw [openSum_eq cs χ hst hin]; exact hid, hxv⟩, fun m hmk hm0 hm => ?_⟩
  choose n hn using fun e => lift_ex cs χ (a e) (time χ (a k) p)
  have hmem : ∀ g : B → ℝ, (∀ e, e ≠ k → lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) = ∅ → g e = 0) → ∀ e, e ≠ k → g e ≠ 0 → n e ∈ lifts χ (a e) (time χ (a k) p) (time χ (a' k) q) := fun g hg e he h => by
    obtain ⟨l, hl⟩ := Set.nonempty_iff_ne_empty.2 fun h' => h (hg e he h')
    rwa [lift_eq cs χ (s := time χ (a k) p) (hn e).1 (by linarith [(hn e).2]) hl.1.le (by linarith [hl.2])]
  have hxv' := hxv
  rw [hm, openSum_eq cs χ hst (hmem m hm0), openSum_eq cs χ hst (hmem _ hem)] at hxv'
  have h0 : ∑ e, (m e - mu cs χ a a' k e) • lft χ (n e) (a e) = 0 := by
    apply X_inj cs χ hM
    rw [map_zero, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hmk, show mu cs χ a a' k k = 0 by unfold mu; rw [ite_eq_left rfl], sub_zero, zero_smul, map_zero, zero_add]
    simp only [sub_smul, map_sub, map_smul, X_lft cs χ hM, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hxv'
  have hli := FTCUT.win_lin cs χ hM hf.1 (time χ (a k) p) n fun i => ⟨(hn i).1, by linarith [(hn i).2]⟩
  exact funext fun e => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 e)

include hM in
/-- the exchange numbers: they exist, they are `mu`, and the equations hold for the roots -/
theorem ex_all {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    IsEx χ a a' k p q (mu cs χ a a' k) (mu cs χ a' a k) ∧ (∀ m m', IsEx χ a a' k p q m m' → m = mu cs χ a a' k ∧ m' = mu cs χ a' a k) ∧
    lft χ p (a k) + lft χ q (a' k) = openSum χ a k (mu cs χ a a' k) id (time χ (a k) p) (time χ (a' k) q) ∧
    lft χ q (a' k) + lft χ (p + 1) (a k) = openSum χ a k (mu cs χ a' a k) id (time χ (a' k) q) (time χ (a k) (p + 1)) := by
  have t1 := time_succ cs χ (a k) p
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := half cs χ hM hf h1 h2
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := half cs χ hM (flip_symm cs χ hf) (p := q) (q := p + 1) (by linarith) (by linarith)
  rw [openSum_congr cs χ hf.2.2.1] at b2 b3
  have hk : ∀ c c' : B → B →₀ ℝ, mu cs χ c c' k k = 0 := fun c c' => by unfold mu; rw [ite_eq_left rfl]
  refine ⟨⟨hk _ _, hk _ _, a1, fun e he h => b1 e he (by rwa [hf.2.2.1 e he]), a3, b3⟩, fun m m' h => ⟨a4 m h.1 h.2.2.1 h.2.2.2.2.1, b4 m' h.2.1 (fun e he h' => h.2.2.2.1 e he (by rwa [hf.2.2.1 e he] at h')) ?_⟩, a2, b2⟩
  rw [openSum_congr cs χ hf.2.2.1]; exact h.2.2.2.2.2

/-- `m_e m'_e = 0` -/
theorem ex_mul {a a' : B → B →₀ ℝ} {k : B} {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) {m m' : B → ℝ} (h : IsEx χ a a' k p q m m') (e : B) :
    m e * m' e = 0 := by
  by_contra h0
  have hm := left_ne_zero_of_mul h0
  have hm' := right_ne_zero_of_mul h0
  have he : e ≠ k := fun he => hm (he ▸ h.1)
  obtain ⟨l, hl⟩ := Set.nonempty_iff_ne_empty.2 fun h' => hm (h.2.2.1 e he h')
  obtain ⟨l', hl'⟩ := Set.nonempty_iff_ne_empty.2 fun h' => hm' (h.2.2.2.1 e he h')
  have t1 := time_succ cs χ (a k) p
  have hl2 := hl'.2
  have hl3 := hl'.1
  have := lift_eq cs χ (s := time χ (a k) p) hl.1.le (by linarith [hl.2]) (by linarith) (by linarith : time χ (a e) l' < _)
  rw [this] at hl
  linarith [hl.2]

end Exch
end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)

section Top
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- a function on the labels as a formal combination of labels -/
noncomputable def ofF (φ : Lbl cs → ℝ) : (B →₀ ℝ) →₀ ℝ := ∑ b : Lbl cs, Finsupp.single b.1 (φ b)

theorem ofF_apply (φ : Lbl cs → ℝ) (b : Lbl cs) : ofF cs φ b.1 = φ b := by
  unfold ofF
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; rw [Finsupp.single_apply, ite_eq_right fun h => hc (Subtype.ext h)]
  · simp

theorem ofF_out (φ : Lbl cs → ℝ) {y : B →₀ ℝ} (hy : y ∉ aPos cs) : ofF cs φ y = 0 := by
  unfold ofF
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [Finsupp.single_apply, ite_eq_right fun h : b.1 = y => hy (h ▸ b.2)]

/-- the numbers `G_ab` -/
noncomputable def GG (a : B → B →₀ ℝ) : B → Lbl cs → ℝ := fun i b => col cs χ a b.1 i

theorem Q_ofF (a : B → B →₀ ℝ) (φ : Lbl cs → ℝ) : Q cs χ a (ofF cs φ) = qC (GG cs χ a) φ := by
  funext i
  unfold Q ofF qC GG
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- a point of `𝒯` has its support in a cluster -/
theorem TT_list {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) : ∃ d, Lists χ d ∧ φ ∈ TTD χ d := by
  classical
  have hf : ((Finset.univ.filter fun b : Lbl cs => φ b ≠ 0).image Subtype.val) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx; exact b.2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
      exact hφ.2 b b' (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb').2 fun h => hne (congrArg _ h)
  obtain ⟨d, hd, h⟩ := list_of_face cs χ hf
  exact ⟨d, hd, hφ, fun b hb => h _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))⟩

theorem TTD_iff {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} : φ ∈ TTD χ d ↔ (∀ b, 0 ≤ φ b) ∧ ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1 := by
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun b b' hb hb' hne => ?_⟩, h.2⟩⟩
  obtain ⟨j, hj⟩ := h.2 b hb
  obtain ⟨j', hj'⟩ := h.2 b' hb'
  rw [← hj, ← hj']
  exact (isEnum cs χ hd).compat fun e => hne (Subtype.ext (by rw [← hj, ← hj', e]))

theorem trop_ofF {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) : Trop cs χ (ofF cs φ) := by
  refine ⟨fun y => ?_, d, hd, fun y hy => ?_⟩
  · by_cases hy : y ∈ aPos cs
    · exact (ofF_apply cs φ ⟨y, hy⟩).symm ▸ hφ.1.1 ⟨y, hy⟩
    · rw [ofF_out cs φ hy]
  · by_cases hy' : y ∈ aPos cs
    · exact hφ.2 ⟨y, hy'⟩ (by rwa [← ofF_apply cs φ ⟨y, hy'⟩])
    · exact absurd (ofF_out cs φ hy') hy

/-- the map `q_C` on the space of all functions on the labels, as a linear map -/
noncomputable def qL (G : B → Lbl cs → ℝ) : (Lbl cs → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun := qC G
  map_add' φ ψ := by funext i; simp only [qC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by funext i; simp only [qC, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

/-- the functions with support in the list `d` -/
def Sd (d : B → B →₀ ℝ) : Submodule ℝ (Lbl cs → ℝ) where
  carrier := {φ | ∀ b : Lbl cs, (¬ ∃ j, d j = b.1) → φ b = 0}
  add_mem' h h' b hb := by rw [Pi.add_apply, h b hb, h' b hb, add_zero]
  zero_mem' b _ := rfl
  smul_mem' r φ h b hb := by rw [Pi.smul_apply, h b hb, smul_zero]

include hM in
theorem qC_inj {a : B → B →₀ ℝ} (ha : Lists χ a) {φ ψ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) (hψ : ψ ∈ TT χ) (h : qC (GG cs χ a) φ = qC (GG cs χ a) ψ) : φ = ψ := by
  obtain ⟨d, hd, h1⟩ := TT_list cs χ hφ
  obtain ⟨d', hd', h2⟩ := TT_list cs χ hψ
  have := (bij cs χ hM ha).1 _ _ (trop_ofF cs χ hd h1) (trop_ofF cs χ hd' h2) (by rw [Q_ofF, Q_ofF, h])
  funext b
  rw [← ofF_apply cs φ, this, ofF_apply]

include hM in
/-- the chart map is injective on the span of each cone -/
theorem qL_inj {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : Function.Injective ((qL cs (GG cs χ a)).comp (Sd cs d).subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun φ h => ?_
  have h0 : qL cs (GG cs χ a) φ.1 = 0 := h
  have hp : (fun b => max (φ.1 b) 0) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => le_max_right _ _, fun b hb => by
    by_contra hc; exact hb (by simp only [φ.2 b hc, max_self])⟩
  have hn : (fun b => max (-φ.1 b) 0) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => le_max_right _ _, fun b hb => by
    by_contra hc; exact hb (by simp only [φ.2 b hc, neg_zero, max_self])⟩
  have hsub : φ.1 = (fun b => max (φ.1 b) 0) - fun b => max (-φ.1 b) 0 := funext fun b => by
    rw [Pi.sub_apply]
    rcases le_total 0 (φ.1 b) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have e : (fun b => max (φ.1 b) 0) = fun b => max (-φ.1 b) 0 := by
    refine qC_inj cs χ hM ha hp.1 hn.1 (sub_eq_zero.1 ?_)
    rw [hsub, map_sub] at h0; exact h0
  refine Subtype.ext ?_
  rw [hsub, e, sub_self]; rfl

theorem TTD_closed {d : B → B →₀ ℝ} (hd : Lists χ d) : IsClosed (TTD χ d) := by
  have : TTD χ d = {φ | ∀ b, 0 ≤ φ b} ∩ (Sd cs d : Set (Lbl cs → ℝ)) := by
    ext φ
    rw [TTD_iff cs χ hd]
    exact and_congr_right fun _ => forall_congr' fun b => ⟨fun h hb => by by_contra hc; exact hb (h hc), fun h hb => by by_contra hc; exact hb (h hc)⟩
  rw [this]
  refine IsClosed.inter ?_ (Submodule.closed_of_finiteDimensional _)
  rw [Set.setOf_forall]
  exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)

theorem lists_fin : {d : B → B →₀ ℝ | Lists χ d}.Finite :=
  (Set.Finite.pi' fun _ : B => (aPos cs).finite_toSet).subset fun d hd i => mem_ap cs χ hd i

include hM in
/-- Proposition 10.2 (1) -/
theorem homeo {a : B → B →₀ ℝ} (ha : Lists χ a) : IsHomeomorph fun φ : TT χ => qC (GG cs χ a) φ.1 := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨(qL cs (GG cs χ a)).continuous_of_finiteDimensional.comp continuous_subtype_val, fun F hF => ?_, fun φ ψ h => Subtype.ext (qC_inj cs χ hM ha φ.2 ψ.2 h), fun t => ?_⟩
  · obtain ⟨F', hF', rfl⟩ := isClosed_induced_iff.1 hF
    have e : (fun φ : TT χ => qC (GG cs χ a) φ.1) '' (Subtype.val ⁻¹' F') = ⋃ d ∈ {d : B → B →₀ ℝ | Lists χ d}, ((qL cs (GG cs χ a)).comp (Sd cs d).subtype) '' (Subtype.val ⁻¹' (F' ∩ TTD χ d)) := by
      ext t
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        obtain ⟨d, hd, h⟩ := TT_list cs χ φ.2
        exact ⟨d, hd, ⟨φ.1, fun b hb => by by_contra hc; exact hb (h.2 b hc)⟩, ⟨hφ, h⟩, rfl⟩
      · rintro ⟨d, -, φ, hφ, rfl⟩
        exact ⟨⟨φ.1, hφ.2.1⟩, hφ.1, rfl⟩
    rw [e]
    refine (lists_fin cs χ).isClosed_biUnion fun d hd => ?_
    exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (qL_inj cs χ hM ha hd))).isClosedMap _ ((hF'.inter (TTD_closed cs χ hd)).preimage continuous_subtype_val)
  · obtain ⟨ψ, hψ, h⟩ := (bij cs χ hM ha).2 t
    obtain ⟨h0, d, hd, hs⟩ := hψ
    have h1 : (fun b : Lbl cs => ψ b.1) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => h0 _, fun b hb => hs _ hb⟩
    refine ⟨⟨_, h1.1⟩, ?_⟩
    rw [← h]
    show qC (GG cs χ a) (fun b : Lbl cs => ψ b.1) = _
    rw [← Q_ofF]
    congr 1
    ext y
    by_cases hy : y ∈ aPos cs
    · exact ofF_apply cs (fun b : Lbl cs => ψ b.1) ⟨y, hy⟩
    · rw [ofF_out cs _ hy]
      by_contra hc
      obtain ⟨j, hj⟩ := hs y (Ne.symm hc)
      exact hy (hj ▸ mem_ap cs χ hd j)

/-- a sum of nonnegative multiples of numbers of one sign that is `≥ 0` has only terms `≥ 0` -/
theorem sgn_term {ι : Type} [Fintype ι] {g φ : ι → ℝ} (h0 : ∀ b, 0 ≤ φ b) (h : (∀ b, φ b ≠ 0 → 0 ≤ g b) ∨ ∀ b, φ b ≠ 0 → g b ≤ 0) (hs : 0 ≤ ∑ b, g b * φ b) (b : ι) (hb : φ b ≠ 0) : 0 ≤ g b := by
  rcases h with h | h
  · exact h b hb
  · have h1 : ∀ c ∈ Finset.univ, g c * φ c ≤ 0 := fun c _ => by
      by_cases hc : φ c = 0
      · rw [hc, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (h c hc) (h0 c)
    have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 (le_antisymm (Finset.sum_nonpos h1) hs) b (Finset.mem_univ b)
    exact ((mul_eq_zero.1 h2).resolve_right hb).ge

include hM in
theorem row_supp {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) (i : B) :
    (∀ b, φ b ≠ 0 → 0 ≤ GG cs χ a i b) ∨ ∀ b, φ b ≠ 0 → GG cs χ a i b ≤ 0 := by
  refine (row_one cs χ hM ha hd i).imp (fun h b hb => ?_) fun h b hb => ?_ <;>
  · obtain ⟨j, hj⟩ := hφ.2 b hb
    have := h j
    rwa [hj] at this

include hM in
/-- Proposition 10.2 (3), the mutation rule -/
theorem mutq {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) :
    qC (GG cs χ a') φ k = -qC (GG cs χ a) φ k ∧ ∀ e, e ≠ k →
      (0 ≤ qC (GG cs χ a) φ k → qC (GG cs χ a') φ e = qC (GG cs χ a) φ e + mu cs χ a' a k e * qC (GG cs χ a) φ k) ∧
      (qC (GG cs χ a) φ k ≤ 0 → qC (GG cs χ a') φ e = qC (GG cs χ a) φ e + mu cs χ a a' k e * qC (GG cs χ a) φ k) := by
  obtain ⟨d, hd, hφd⟩ := TT_list cs χ hφ
  have hrow := row_supp cs χ hM hf.1 hd hφd k
  have hmu : ∀ (c c' : B → B →₀ ℝ) e, e ≠ k → mu cs χ c c' k e = col cs χ c (c' k) e := fun c c' e he => by unfold mu; rw [ite_eq_right he]
  refine ⟨?_, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold qC
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      have := col_neg cs χ hM hf b.2
      unfold GG; rw [this]; ring
  · have h1 := sgn_term hφ.1 hrow h
    unfold qC
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : φ b = 0
    · rw [hb]; ring
    · have := (col_flip cs χ hM hf b.2).1 (h1 b hb) e he
      rw [hmu _ _ e he]; unfold GG; rw [this]; ring
  · have h1 := sgn_term (g := fun b => -GG cs χ a k b) hφ.1 (hrow.symm.imp (fun h b hb => neg_nonneg.2 (h b hb)) fun h b hb => neg_nonpos.2 (h b hb)) (by
      simp only [neg_mul, Finset.sum_neg_distrib]; exact neg_nonneg.2 h)
    unfold qC
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : φ b = 0
    · rw [hb]; ring
    · have := (col_flip cs χ hM hf b.2).2 (neg_nonneg.1 (h1 b hb)) e he
      rw [hmu _ _ e he]; unfold GG; rw [this]; ring

include hM in
theorem isG_GG {a : B → B →₀ ℝ} (ha : Lists χ a) {G : B → Lbl cs → ℝ} : IsG χ a G ↔ G = GG cs χ a := isG_iff cs χ hM ha G

end Top

/-- Source. The geometry paper, Lemma 3.1 (the exchange relations) and Proposition 3.2 (the tropical coordinates), all parts.

Hand proof. Write col_C(y)_a for the coefficient of a in the expansion of a lift of the label y in the lifts of the cluster C in the window [T - h, T + 1], T the time of
this lift. The lifts of C in a window are a basis, and lifts of compatible labels are orthogonal in the order of time, so these numbers exist, are unique,
do not depend on the lift, and G_ab = col_C(b)_a.
Exchange relations. Expand the lift x' of the new label in C. The coefficient of the old label is -1, and the other lifts that occur have times strictly between
t_x and t_x'. This is d_x + d_x' = sum m_e d_e. The same argument for x' and sh x gives the second equation. The map v -> l with (1 - gamma) l_z = d_z is
linear and injective and carries d to l, so both equations hold for l. A label has at most one lift between t_x and t_(sh x), hence m_e = 0 or m'_e = 0. As the
lifts of C in a window are linearly independent, the numbers are unique.
(2) For a flip of C at a, the coefficients of a on the labels of a cluster D have one sign, by the sign theorem for a flip and two clusters. Each a in C has a
flip, so each row has one sign. Then m_e >= 0: the row of e takes the value 1 at e on the cluster C' and so it is >= 0 on all of C'.
(3) Replace x in an expansion by the exchange relation. This gives, for each label b, G'_(x'b) = -G_(xb), and G'_(eb) = G_(eb) + m'_e G_(xb) if G_(xb) >= 0 and
G_(eb) + m_e G_(xb) if G_(xb) <= 0. The support of phi is in one cluster D, and the row of x has one sign on D; so if u_x >= 0 then every term with phi(b) nonzero has
G_(xb) >= 0, and the sum over b gives the first case. The second case is the same.
(1) q_C is linear, hence continuous. It is bijective: this is the bijectivity of the tropical coordinate map of a cluster. On the span of the labels of one cluster D it is injective, because a function there is a
difference of two non-negative functions in the same cone. So q_C maps closed subsets of the cone of D to closed sets. There are finitely many cones, so q_C is a
closed map, and a continuous closed bijection is a homeomorphism.
(4) r_s(C, D) is determined by its values on the weights of the lifts of D in the window from s: it takes away the part of the expansion before s. With s = t_x the
two clusters C and C' differ only in x, and the rule in (3) before the cut shows r_s(C', D) = s_(d_x) r_s(C, D) if the row of x is >= 0 on D and r_s(C', D) = r_s(C, D) if it is
<= 0. The sign of u_x decides which case holds.

Fidelity. Clusters are given as lists indexed by the nodes, and lifts by a number and a time. The numbers m_e, m'_e and the elements r_s are also proved to exist
and to be unique, which the print says in the text. The formal proof of the exchange relations first proves them for d and then for l, as the print does. s_(d_x) is
the element of W that acts as the reflection in d_x. Bijectivity of q_C and the existence of r_s are quoted from other modules (`unitProof_FANTRANS` for the second). -/
theorem unitProof_VIII10A : UNIT_VIII10A := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun c c' k hf p q h1 h2 => ?_, fun c hc => ⟨GG cs χ c, (isG_GG cs χ hM hc).2 rfl, fun G h => (isG_GG cs χ hM hc).1 h⟩, fun c G hc hG => ?_, fun c d G hc hd hG i => ?_,
    fun c c' k hf p q h1 h2 m m' G G' hm hG hG' => ⟨⟨fun e => ?_, fun φ hφ => ?_⟩, fun d hd => ?_⟩⟩
  · obtain ⟨e1, e2, e3, e4⟩ := ex_all cs χ hM hf h1 h2
    refine ⟨⟨(_, _), e1, fun mm h => Prod.ext (e2 _ _ h).1 (e2 _ _ h).2⟩, fun e => lifts_sub cs χ _ (time_succ cs χ (c k) p).le, fun m m' h => ⟨ex_mul cs χ h1 h2 h, ?_⟩⟩
    rw [(e2 _ _ h).1, (e2 _ _ h).2]
    exact ⟨e3, e4⟩
  · rw [(isG_GG cs χ hM hc).1 hG]; exact homeo cs χ hM hc
  · rw [(isG_GG cs χ hM hc).1 hG]
    refine (row_one cs χ hM hc hd i).imp (fun h b hb => ?_) fun h b hb => ?_ <;>
    · obtain ⟨j, hj⟩ := hb
      have := h j
      rwa [hj] at this
  · obtain ⟨-, e2, -, -⟩ := ex_all cs χ hM hf h1 h2
    rw [(e2 _ _ hm).1, (e2 _ _ hm).2]
    unfold mu
    by_cases he : e = k
    · rw [ite_eq_left he, ite_eq_left he]; exact ⟨le_rfl, le_rfl⟩
    · rw [ite_eq_right he, ite_eq_right he]
      exact ⟨ex_nonneg cs χ hM hf he, ex_nonneg cs χ hM (flip_symm cs χ hf) he⟩
  · obtain ⟨-, e2, -, -⟩ := ex_all cs χ hM hf h1 h2
    rw [(e2 _ _ hm).1, (e2 _ _ hm).2, (isG_GG cs χ hM hf.1).1 hG, (isG_GG cs χ hM hf.2.1).1 hG']
    exact mutq cs χ hM hf hφ
  · refine ⟨(FANTRANS.unitProof_FANTRANS B W M cs hM χ c d hf.1 hd _).2.2.2, (FANTRANS.unitProof_FANTRANS B W M cs hM χ c' d hf.2.1 hd _).2.2.2, fun r r' hr hr' φ hφ => ?_⟩
    have ht := trans_flip cs χ hM hf hd h1 h2 hr hr'
    rw [(isG_GG cs χ hM hf.1).1 hG]
    have hsum : qC (GG cs χ c) φ k = ∑ b, GG cs χ c k b * φ b := rfl
    refine ⟨fun hu => ht.1 ?_, fun hu => ht.2 ?_⟩
    · rcases row_one cs χ hM hf.1 hd k with h | h
      · exact h
      · refine absurd hu (not_lt.2 ?_)
        rw [hsum]
        refine Finset.sum_nonpos fun b _ => ?_
        by_cases hb : φ b = 0
        · rw [hb, mul_zero]
        · obtain ⟨j, hj⟩ := hφ.2 b hb
          have := h j
          rw [hj] at this
          exact mul_nonpos_of_nonpos_of_nonneg this (hφ.1.1 b)
    · rcases row_one cs χ hM hf.1 hd k with h | h
      · refine absurd hu (not_lt.2 ?_)
        rw [hsum]
        refine Finset.sum_nonneg fun b _ => ?_
        by_cases hb : φ b = 0
        · rw [hb, mul_zero]
        · obtain ⟨j, hj⟩ := hφ.2 b hb
          have := h j
          rw [hj] at this
          exact mul_nonneg this (hφ.1.1 b)
      · exact h

end VIII10A
