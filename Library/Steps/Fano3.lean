/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanthm2
public import Library.Steps.Fanrowcert
public import Library.Steps.Fanpairs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANO3
section Statement
open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (IsHeight Below O1)
open FANTIGHT (Common CondE)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **The function `f_H` is convex**: `f (z + z') ≤ f z + f z'`. There is only one function `f` with the first two properties. -/
def ConvexAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) : Prop :=
  ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) ∧ Subadd f

/-- if the spectral radius of `N(W)` is less than `2`, then `f_H` is convex for at least one vector `H` of heights (`H > 0`, `H = H*`, `N(W) H < 2 H`). -/
def START (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (N : Matrix B B ℝ) : Prop :=
  spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 → ∃ H : B → ℝ, IsHeight cs ω N H ∧ ConvexAt cs χ ω k H

/-- **The pair sentence at all angles** for the heights `H`: two rays at which one `L` of `Q_H` is tight lie in a common cone of the fan. -/
def AllPairs (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (H : B → ℝ) : Prop :=
  ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, Below cs χ ω H L → ∀ (i j : B) (g g' : W) (n n' : ℤ),
    L (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i → L (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j))) = H j →
      Common cs χ ω k (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) (zL χ n' (F16.CoxeterSystem.geometricRepresentation cs g' (ω j)))

/-- `IsHeight cs ω N H`: `H > 0`, `H = H*`, `N H < 2 H`. -/
def UNIT_FANO3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (N : Matrix B B ℝ) (hN : IsFanMatrix cs χ ω N),

    (∀ H : B → ℝ, IsHeight cs ω N H → CondE χ H) ∧

    (∀ H : B → ℝ, IsHeight cs ω N H → ∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f →
      (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) → Subadd f → StrictlyConvex cs χ ω k f) ∧
    -- (3) one convex height gives a strictly convex function for each vector of heights
    (∀ H0 H1 : B → ℝ, IsHeight cs ω N H0 → IsHeight cs ω N H1 → ConvexAt cs χ ω k H0 →
      ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H1 i) ∧ StrictlyConvex cs χ ω k f) ∧

    (START cs χ ω k N →
      O1 cs χ ω N ∧ (∀ H : B → ℝ, IsHeight cs ω N H → Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H) ∧
      (spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 → ∃ H, ConvexHeight cs χ ω k H)) ∧

    ((START cs χ ω k N ↔ ∀ H : B → ℝ, IsHeight cs ω N H → ConvexHeight cs χ ω k H) ∧
      (START cs χ ω k N ↔ ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
      (START cs χ ω k N ↔ ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
      (START cs χ ω k N ↔ ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
      (START cs χ ω k N ↔ ∀ H : B → ℝ, IsHeight cs ω N H → AllPairs cs χ ω k H))

end Statement
end FANO3

namespace FANO3

section PartX1
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 6. The flip of a label and the signs of a row -/

theorem dl (v w : B →₀ ℝ) (m n : ℤ) : ip M (lft χ m (xv χ v)) (lft χ n w) = (SGINST.gal cs χ hM).B ((SGINST.gal cs χ hM).X (lft χ m v)) (lft χ n w) := by
  rw [lX cs χ hM]; rfl

include hM in
/-- signs of the number `⟨l_v, d_w⟩` by the times -/
theorem dl_pos {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h1 : time χ v m ≤ time χ w n) (h2 : time χ w n < time χ v m + χ.order) :
    0 ≤ ip M (lft χ m (xv χ v)) (lft χ n w) := by
  rw [dl cs χ hM]
  exact (SGINST.gal cs χ hM).wt_pos (mem_Fr cs χ hM hv m) h1 (by rw [SGINST.gal_h]; exact h2) (mem_Fr cs χ hM hw n)

include hM in
theorem dl_neg {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h1 : time χ v m - χ.order - 1 ≤ time χ w n) (h2 : time χ w n < time χ v m) :
    ip M (lft χ m (xv χ v)) (lft χ n w) ≤ 0 := by
  rw [dl cs χ hM]
  exact (SGINST.gal cs χ hM).wt_nonpos (mem_Fr cs χ hM hv m) (by rw [SGINST.gal_h]; exact h1) h2 (mem_Fr cs χ hM hw n)

include hM in
theorem dl_adj {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h : time χ v m = time χ w n + 1) :
    ip M (lft χ m (xv χ v)) (lft χ n w) = 0 := by
  rw [dl cs χ hM]
  exact (SGINST.gal cs χ hM).wt_adj (h ▸ mem_Fr cs χ hM hv m) (mem_Fr cs χ hM hw n)

include hM in
/-- the numbers `⟨l_i, d_j⟩` in one cluster, for a lift `i` at most `h + 1` after `j` -/
theorem cz {b : B → B →₀ ℝ} (hb : Lists χ b) {i j : B} {m n : ℤ} (h1 : time χ (b j) n ≤ time χ (b i) m) (h2 : time χ (b i) m ≤ time χ (b j) n + χ.order + 1) :
    ip M (lft χ m (xv χ (b i))) (lft χ n (b j)) = if i = j then 1 else 0 := by
  have hC := clu cs χ hM hb
  have m1 := mC cs χ hM hb i m
  have m2 := mC cs χ hM hb j n
  rw [dl cs χ hM]
  by_cases hij : i = j
  · subst hij
    obtain rfl : m = n := time_inj cs χ h1 h2 le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)])
    rw [ite_eq_left rfl]; exact (SGINST.gal cs χ hM).wt_self (hC.sub _ m1)
  · rw [ite_eq_right hij]
    rcases h1.eq_or_lt with h | h
    · refine (SGINST.gal cs χ hM).wt_orth (hC.sub _ m1) (h ▸ hC.sub _ m2) fun e => hij ?_
      by_contra hne
      have h3 := (SGINST.gal cs χ hM).wt_self (hC.sub _ m1)
      have b1 := FANFLIP.ap cs χ hM hb i; have b2 := FANFLIP.ap cs χ hM hb j
      have hmn : m = n := by
        unfold time at h
        have hLp : (0 : ℤ) < χ.order + 2 := by positivity
        by_contra hn
        rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
      subst hmn
      exact hij (hb.1 ((SGINST.deck cs χ hM).inj _ e))
    · exact hC.van _ _ _ _ m2 m1 h (by rw [SGINST.gal_h]; linarith)

theorem aplus (v : B →₀ ℝ) (p : ℤ) : lft χ p v = lft χ p (xv χ v) + lft χ (p + 1) (xv χ v) := by
  rw [← sub_gam cs χ p v, lft_gam, sub_neg_eq_add]

variable {b b' : B → B →₀ ℝ} {i0 : B}

include hM in
/-- the expansion of a flip `Y = b' i0` of `X = b i0`, in the lifts of the cluster of `X`: the coefficient of `X` is negative, and the other lifts are strictly between -/
theorem exp1 (hb : Lists χ b) (hb' : Lists χ b') (hE : ∀ e, e ≠ i0 → b e = b' e) (hx : b i0 ≠ b' i0) {p q : ℤ}
    (h1 : time χ (b i0) p ≤ time χ (b' i0) q) (h2 : time χ (b' i0) q < time χ (b i0) p + (χ.order + 2)) :
    (2 ≤ time χ (b' i0) q - time χ (b i0) p ∧ time χ (b' i0) q - time χ (b i0) p ≤ χ.order) ∧
    ∃ (κ : B → ℝ) (N : B → ℤ), κ i0 < 0 ∧ N i0 = p ∧ (∀ e, time χ (b' i0) q - χ.order ≤ time χ (b e) (N e) ∧ time χ (b e) (N e) ≤ time χ (b' i0) q + 1) ∧
      (∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q) ∧
      lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e) := by
  classical
  obtain ⟨⟨k1, k2⟩, m, c, n, hm, -, hc0, hct, hexp⟩ := FANFLIP.expand cs χ hM hb hb' hE hx h1 h2
  choose w hw1 hw2 using fun e => winnum cs χ hM hb (time χ (b' i0) q - χ.order) e
  let κ : B → ℝ := fun e => if e = i0 then m else c e
  let N : B → ℤ := fun e => if e = i0 then p else if c e = 0 then w e else n e
  have k0 : κ i0 = m := ite_eq_left rfl
  have n0 : N i0 = p := ite_eq_left rfl
  have kn : ∀ e, e ≠ i0 → κ e = c e := fun e he => ite_eq_right he
  have nn : ∀ e, e ≠ i0 → c e ≠ 0 → N e = n e := fun e he hc => by show (if e = i0 then p else if c e = 0 then w e else n e) = _; rw [ite_eq_right he, ite_eq_right hc]
  have hsum : lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e) := by
    rw [hexp]
    have : ∀ e, κ e • lft χ (N e) (b e) = (if e = i0 then m • lft χ p (b i0) else 0) + c e • lft χ (n e) (b e) := fun e => by
      by_cases he : e = i0
      · subst he; rw [k0, n0, ite_eq_left rfl, hc0, zero_smul, add_zero]
      · rw [kn e he, ite_eq_right he, zero_add]
        by_cases hc : c e = 0
        · rw [hc, zero_smul, zero_smul]
        · rw [nn e he hc]
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i0, ite_eq_left (Finset.mem_univ _)]
  have win : ∀ e, time χ (b' i0) q - χ.order ≤ time χ (b e) (N e) ∧ time χ (b e) (N e) ≤ time χ (b' i0) q + 1 := fun e => by
    by_cases he : e = i0
    · subst he; rw [n0]; constructor <;> linarith
    · by_cases hc : c e = 0
      · have : N e = w e := by show (if e = i0 then p else if c e = 0 then w e else n e) = _; rw [ite_eq_right he, ite_eq_left hc]
        rw [this]; exact ⟨hw1 e, by linarith [hw2 e]⟩
      · rw [nn e he hc]; have := hct e hc; constructor <;> linarith
  have rng : ∀ e, κ e ≠ 0 → time χ (b i0) p ≤ time χ (b e) (N e) ∧ time χ (b e) (N e) ≤ time χ (b' i0) q := fun e hk => by
    by_cases he : e = i0
    · subst he; rw [n0]; exact ⟨le_rfl, h1⟩
    · rw [kn e he] at hk; rw [nn e he hk]; exact hct e hk
  refine ⟨⟨k1, k2⟩, κ, N, k0 ▸ hm, n0, win, fun e he hk => ⟨lt_of_le_of_ne (rng e hk).1 fun h => hk ?_, lt_of_le_of_ne (rng e hk).2 fun h => hk ?_⟩, hsum⟩
  · have l := xexp cs χ hM hsum
    have z : ip M (lft χ q (xv χ (b' i0))) (lft χ (N e) (b' e)) = 0 := by
      rw [cz cs χ hM hb' (by rw [← hE e he, ← h]; exact h1) (by rw [← hE e he, ← h]; linarith), ite_eq_right (Ne.symm he)]
    rw [← hE e he, l, ip_symm, ip_sum, Finset.sum_eq_single e] at z
    · rw [ip_smul, ip_symm, cz cs χ hM hb le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)]), ite_eq_left rfl, mul_one] at z; exact z
    · intro e' _ hne
      by_cases hk' : κ e' = 0
      · rw [hk', zero_smul]; unfold ip; simp
      · rw [ip_smul, ip_symm, cz cs χ hM hb (by rw [← h]; exact (rng e' hk').1) (by rw [← h]; linarith [(rng e' hk').2]), ite_eq_right hne, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · have z : ip M (lft χ (N e) (xv χ (b' e))) (lft χ q (b' i0)) = 0 := by
      rw [cz cs χ hM hb' (by rw [← hE e he, h]) (by rw [← hE e he, h]; linarith [χ.order.cast_nonneg (α := ℤ)]), ite_eq_right he]
    rw [← hE e he, hsum, ip_sum, Finset.sum_eq_single e] at z
    · rw [ip_smul, cz cs χ hM hb le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)]), ite_eq_left rfl, mul_one] at z; exact z
    · intro e' _ hne
      by_cases hk' : κ e' = 0
      · rw [hk', zero_smul]; unfold ip; simp
      · rw [ip_smul, cz cs χ hM hb (by rw [h]; exact (rng e' hk').2) (by rw [h]; linarith [(rng e' hk').1]), ite_eq_right (Ne.symm hne), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'

include hM in
/-- `⟨d_X, l_Y⟩` is the coefficient of `X` -/
theorem exp1_val (hb : Lists χ b) {p q : ℤ} (h1 : time χ (b i0) p ≤ time χ (b' i0) q) (h3 : time χ (b' i0) q - time χ (b i0) p ≤ χ.order) {κ : B → ℝ} {N : B → ℤ} (n0 : N i0 = p)
    (rng : ∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q)
    (hsum : lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e)) : ip M (lft χ q (xv χ (b' i0))) (lft χ p (b i0)) = κ i0 := by
  rw [xexp cs χ hM hsum, ip_symm, ip_sum, Finset.sum_eq_single i0]
  · rw [ip_smul, ip_symm, n0, cz cs χ hM hb le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)]), ite_eq_left rfl, mul_one]
  · intro e _ he
    by_cases hk : κ e = 0
    · rw [hk, zero_smul]; unfold ip; simp
    · rw [ip_smul, ip_symm, cz cs χ hM hb (rng e he hk).1.le (by linarith [(rng e he hk).2]), ite_eq_right he, mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

variable {a : B → B →₀ ℝ} {G G' : Matrix B B ℝ}

include hM in
/-- **the signs of a row**: `X = b i0` and its flip `Y = b' i0` have the same transition element `r` at the time of `X`; then the numbers
`⟨l_f, r d_X⟩`, `f` a lift of the other cluster, are `≥ 0` at the time of `X`, `0` from there to `t_Y + 1`, and `≤ 0` after -/
theorem sc (ha : Lists χ a) (hb : Lists χ b) (hb' : Lists χ b') (hG : IsWindow χ a b G) (hG' : IsWindow χ a b' G') (hE : ∀ e, e ≠ i0 → b e = b' e) (hx : b i0 ≠ b' i0) {p q : ℤ}
    (h1 : time χ (b i0) p ≤ time χ (b' i0) q) (h2 : time χ (b' i0) q < time χ (b i0) p + (χ.order + 2)) {r : W}
    (hr : IsTrans χ a b G (time χ (b i0) p) r) (hr' : IsTrans χ a b' G' (time χ (b i0) p) r) {i : B} {m : ℤ}
    (k1 : time χ (b i0) p ≤ time χ (a i) m) (k2 : time χ (a i) m ≤ time χ (b i0) p + χ.order + 1) :
    (time χ (a i) m = time χ (b i0) p → 0 ≤ ip M (lft χ m (xv χ (a i))) (ρ r (lft χ p (b i0)))) ∧
    (time χ (b i0) p < time χ (a i) m → time χ (a i) m ≤ time χ (b' i0) q + 1 → ip M (lft χ m (xv χ (a i))) (ρ r (lft χ p (b i0))) = 0) ∧
    (time χ (b' i0) q + 1 < time χ (a i) m → ip M (lft χ m (xv χ (a i))) (ρ r (lft χ p (b i0))) ≤ 0) := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  have hE' : ∀ e, e ≠ i0 → b' e = b e := fun e he => (hE e he).symm
  have ht : time χ (b i0) (p + 1) = time χ (b i0) p + (χ.order + 2) := time_succ cs χ _ _
  obtain ⟨⟨g1, g2⟩, -⟩ := exp1 cs χ hM hb hb' hE hx h1 h2
  obtain ⟨-, κ, N, hk0, n0, win, rng, hsum⟩ := exp1 cs χ hM hb' hb hE' hx.symm (p := q) (q := p + 1) (by rw [ht]; linarith) (by rw [ht]; linarith)
  have hl := xexp cs χ hM hsum
  have wn : ∀ e, κ e ≠ 0 → time χ (b' i0) q ≤ time χ (b' e) (N e) ∧ time χ (b' e) (N e) ≤ time χ (b i0) p + χ.order + 1 := fun e hk => by
    by_cases he : e = i0
    · subst he; rw [n0]; exact ⟨le_rfl, by linarith⟩
    · have := rng e he hk; rw [ht] at this; exact ⟨this.1.le, by linarith [Int.lt_iff_add_one_le.1 this.2]⟩
  set l := lft χ m (xv χ (a i)) with hl0
  set t := time χ (a i) m with ht0
  set R : ℝ := ∑ e, κ e * (if t ≤ time χ (b' e) (N e) + 1 then 0 else ip M l (lft χ (N e) (b' e))) with hR
  have key : ip M l (ρ r (lft χ p (b i0))) = ip M l (if t ≤ time χ (b i0) p + 1 then lft χ p (xv χ (b i0)) else gam χ (lft χ p (xv χ (b i0)))) + ip M l (lft χ (p + 1) (xv χ (b i0))) - R := by
    rw [aplus cs χ (b i0) p, map_add, ip_add, hr i0 p le_rfl (by linarith), FANPAIRS.ip_yG cs χ hM ha hb hG k1 k2 le_rfl (by linarith)]
    have e2 : ip M l (ρ r (lft χ (p + 1) (xv χ (b i0)))) = ip M l (lft χ (p + 1) (xv χ (b i0))) - R := by
      rw [hl, map_sum, ip_sum, ip_sum, hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hk : κ e = 0
      · rw [hk, zero_smul, map_zero]; unfold ip; simp
      · have := wn e hk
        rw [map_smul, ip_smul, ip_smul, hr' e (N e) (by linarith) this.2, FANPAIRS.ip_yG cs χ hM ha hb' hG' k1 k2 (by linarith) this.2, ← mul_sub]
        congr 1
        split_ifs with h
        · rw [sub_zero]
        · rw [← ip_sub, ← sub_gam cs χ (N e) (b' e), sub_sub_cancel]
    rw [e2]; ring
  have R0 : t ≤ time χ (b' i0) q + 1 → R = 0 := fun h => Finset.sum_eq_zero fun e _ => by
    by_cases hk : κ e = 0
    · rw [hk, zero_mul]
    · rw [ite_eq_left (by linarith [(wn e hk).1]), mul_zero]
  have g0 : gam χ (lft χ p (xv χ (b i0))) = -lft χ (p + 1) (xv χ (b i0)) := lft_gam cs χ p _
  have late : time χ (b i0) p + 1 < t → ip M l (ρ r (lft χ p (b i0))) = -R := fun h => by
    rw [key, ite_eq_right (not_le.2 h), g0, ← ip_add, neg_add_cancel]; unfold ip; simp
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [key, R0 (by linarith), ite_eq_left (by linarith), sub_zero, ← ip_add, ← aplus cs χ (b i0) p]
    exact dl_pos cs χ hM (mem_ap cs χ ha i) (mem_ap cs χ hb i0) (by linarith) (by rw [← ht0, h]; have := g1; have := g2; linarith)
  · by_cases h3 : t ≤ time χ (b i0) p + 1
    · rw [key, R0 h', ite_eq_left h3, sub_zero, ← ip_add, ← aplus cs χ (b i0) p]
      exact dl_adj cs χ hM (mem_ap cs χ ha i) (mem_ap cs χ hb i0) (by linarith)
    · rw [late (not_le.1 h3), R0 h', neg_zero]
  · rw [late (by linarith), neg_nonpos]
    have T := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ b' hb' (b i0) (mem_ap cs χ hb i0) (a i) (mem_ap cs χ ha i) (p + 1) m (by rw [ht]; linarith) (by rw [ht]; linarith) N κ win hsum).2.1
    refine T.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
    by_cases h3 : t ≤ time χ (b' e) (N e) + 1
    · rw [ite_eq_left h3, mul_zero]
      split_ifs with h4
      · rw [ip_symm, dl_adj cs χ hM (mem_ap cs χ ha i) (mem_ap cs χ hb' e) (by linarith [Int.lt_iff_add_one_le.1 h4]), mul_zero]
      · rfl
    · rw [ite_eq_right h3, ite_eq_left (by linarith), ip_symm]

/-- the linear map of the space of the lifts with `v ↦ y^σ` -/
noncomputable def Ts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B → B →₀ ℝ) (σ : ℤ) : HH B →ₗ[ℝ] (B →₀ ℝ) :=
  (FANFLIP.stA B).constr ℝ fun p => if σ ≤ time χ (a p.1) p.2 then lft χ p.2 (xv χ (a p.1)) else gam χ (lft χ p.2 (xv χ (a p.1)))

theorem Ts_eB (b : B → B →₀ ℝ) (σ : ℤ) (j : B) (m : ℤ) : Ts cs χ a σ (eB χ a b G (j, m)) = yG χ a b G σ j m := by
  unfold eB yG yv
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  unfold Ts
  rw [← FANFLIP.stA_apply, Module.Basis.constr_basis]

include hM in
/-- if the flip equation holds for the vectors of the lifts, then the transition elements are equal -/
theorem formA (ha : Lists χ a) (hb' : Lists χ b') (hG : IsWindow χ a b G) (hG' : IsWindow χ a b' G') (hE : ∀ e, e ≠ i0 → b e = b' e) {σ p q : ℤ}
    (w1 : σ ≤ time χ (b i0) p) (w2 : time χ (b i0) p ≤ σ + χ.order + 1) (w3 : σ ≤ time χ (b' i0) q) (w4 : time χ (b' i0) q ≤ σ + χ.order + 1) {m : ℝ} {c : B → ℝ} {n : B → ℤ}
    (hc : ∀ e, c e ≠ 0 → σ ≤ time χ (b e) (n e) ∧ time χ (b e) (n e) ≤ σ + χ.order + 1)
    (hl : lft χ q (b' i0) = m • lft χ p (b i0) + ∑ e, c e • lft χ (n e) (b e)) (he : eB χ a b' G' (i0, q) = m • eB χ a b G (i0, p) + ∑ e, c e • eB χ a b G (e, n e))
    {r : W} (hr : IsTrans χ a b G σ r) : IsTrans χ a b' G' σ r := by
  have hcol := FANFLIP.col_eq cs χ hM ha hb' hG hG' hE
  have hl' : lft χ q (xv χ (b' i0)) = m • lft χ p (xv χ (b i0)) + ∑ e, c e • lft χ (n e) (xv χ (b e)) := by
    rw [lX cs χ hM, hl, map_add, map_smul, map_sum, ← lX cs χ hM]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, ← lX cs χ hM]
  intro j k k1 k2
  by_cases hj : j = i0
  · subst hj
    obtain rfl : k = q := time_inj cs χ k1 k2 w3 w4
    have := congrArg (Ts cs χ a σ) he
    rw [Ts_eB, map_add, map_smul, map_sum, Ts_eB, ← hr j p w1 w2] at this
    rw [this, hl', map_add, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, map_smul, Ts_eB]
    by_cases h0 : c e = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [hr e (n e) (hc e h0).1 (hc e h0).2]
  · rw [← hE j hj, hr j k (by rw [hE j hj]; exact k1) (by rw [hE j hj]; exact k2), ← Ts_eB cs χ, ← Ts_eB cs χ,
      FANFLIP.eB_congr cs χ (hE j hj) (fun i => show G i j = G' i j by rw [congrFun (congrFun hcol i) j, Matrix.updateCol_ne hj]) k]

include hM in
/-- **two forms**: the transition elements of the two clusters are equal at the time of `X`, or at the time of `Y` -/
theorem forms (ha : Lists χ a) (hb : Lists χ b) (hb' : Lists χ b') (hG : IsWindow χ a b G) (hG' : IsWindow χ a b' G') (hE : ∀ e, e ≠ i0 → b e = b' e) (hx : b i0 ≠ b' i0) {p q : ℤ}
    (h1 : time χ (b i0) p ≤ time χ (b' i0) q) (h2 : time χ (b' i0) q < time χ (b i0) p + (χ.order + 2)) :
    (∃ r, IsTrans χ a b G (time χ (b i0) p) r ∧ IsTrans χ a b' G' (time χ (b i0) p) r) ∨ ∃ r, IsTrans χ a b' G' (time χ (b' i0) q) r ∧ IsTrans χ a b G (time χ (b' i0) q) r := by
  have ht : time χ (b i0) (p + 1) = time χ (b i0) p + (χ.order + 2) := time_succ cs χ _ _
  have hord := χ.order.cast_nonneg (α := ℤ)
  have hcol := FANFLIP.col_eq cs χ hM ha hb' hG hG' hE
  obtain ⟨⟨g1, g2⟩, m, m', c, c', n, n', -, -, hc0, hc0', hct, hct', l1, l2, H⟩ := FANFLIP.unitProof_FANFLIP B W M cs hM χ b b' i0 hb hb' hE hx p q h1 h2
  rcases H a G G' ha hG hG' with H | H
  · obtain ⟨r, hr⟩ := trans_exists cs χ hM ha hb hG (time χ (b i0) p)
    exact Or.inl ⟨r, hr, formA cs χ hM ha hb' hG hG' hE le_rfl (by linarith) h1 (by linarith) (fun e he => ⟨(hct e he).1, by linarith [(hct e he).2]⟩) l1 H hr⟩
  · obtain ⟨r, hr⟩ := trans_exists cs χ hM ha hb' hG' (time χ (b' i0) q)
    have hne : ∀ e, c' e ≠ 0 → e ≠ i0 := fun e he h => he (h ▸ hc0')
    have cs1 : ∑ e, c' e • lft χ (n' e) (b e) = ∑ e, c' e • lft χ (n' e) (b' e) := Finset.sum_congr rfl fun e _ => by
      by_cases h0 : c' e = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hE e (hne e h0)]
    have cs2 : ∑ e, c' e • eB χ a b G (e, n' e) = ∑ e, c' e • eB χ a b' G' (e, n' e) := Finset.sum_congr rfl fun e _ => by
      by_cases h0 : c' e = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [FANFLIP.eB_congr cs χ (hE e (hne e h0)) (fun i => show G i e = G' i e by rw [congrFun (congrFun hcol i) e, Matrix.updateCol_ne (hne e h0)]) (n' e)]
    rw [cs1] at l2; rw [cs2] at H
    exact Or.inr ⟨r, hr, formA cs χ hM ha hb hG' hG (fun e he => (hE e he).symm) le_rfl (by linarith) (by rw [ht]; linarith) (by rw [ht]; linarith)
      (fun e he => by have := hct' e he; rw [ht, hE e (hne e he)] at this; exact ⟨this.1, by linarith [this.2]⟩) l2 H hr⟩

end PartX1

section PartX2
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 7. The maximal cones and the walls in terms of lifts -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hM hk in
theorem ray_cls {b : B →₀ ℝ} (hb : b ∈ aPos cs) (o : Bool) (m : ℤ) (y : B →₀ ℝ) : xiRay χ k ⟨o, cls b m y⟩ = VIII93U.zL χ (time χ b m + (if o then 1 else 0)) y := by
  have hlt : levIdx χ b ≤ χ.order + 1 := (HXT41.levIdx_spec cs hM χ hb).1
  have h1 : (k b).val = levIdx χ b := by
    rw [HXT41.eq_kDec_of_isDecoration cs hM χ hk _ hb]
    unfold HXT41.kDec
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((time χ b m + (if o then 1 else 0) : ℤ) : ℝ) * VIII93U.ang χ = xiAngle χ k ⟨o, cls b m y⟩ + m * Real.pi := by
    unfold xiAngle VIII93U.ang time cls
    simp only [h1]
    have : (χ.order : ℝ) + 2 ≠ 0 := by positivity
    cases o <;> push_cast <;> field_simp <;> ring
  rw [VIII93U.zL_apply, h2, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  unfold xiRay
  have e : (cls b m y).pt = ((-1 : ℝ) ^ m) • y := rfl
  ext1 <;> simp only [e, smul_smul, mul_comm]

theorem parts {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) : ∃ p1 p2 : Finset (CPFVtx B), p1 ∈ facets (cpf cs χ) ∧ p2 ∈ facets (cpf cs χ) ∧
    (∀ v ∈ p1, ∀ w ∈ p2, mixedAdj cs χ ω k v w) ∧ (∀ w, (⟨false, w⟩ : XiVtx B) ∈ c ↔ w ∈ p1) ∧ ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ p2 := by
  rw [F76.XiBase.facets_xi] at hc
  unfold xiFacets at hc
  obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.1 hc
  classical
  obtain ⟨h1, h2⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hp
  exact ⟨p1, p2, (Finset.mem_product.1 h1).1, (Finset.mem_product.1 h1).2, h2, fun w => by simp, fun w => by simp⟩

include hM in
theorem vset_all {a : B → B →₀ ℝ} (ha : Lists χ a) (g : W) (s σ : ℤ) : ∃ g', vset χ a g s = vset χ a g' σ := by
  have up : ∀ (n : ℕ) (g : W) (s : ℤ), ∃ g', vset χ a g s = vset χ a g' (s + n) := fun n => by
    induction n with
    | zero => exact fun g s => ⟨g, by rw [Nat.cast_zero, add_zero]⟩
    | succ n ih =>
      intro g s
      obtain ⟨g', h⟩ := ih g s
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha (s + n)
      exact ⟨g' * c, by rw [h, vset_step cs χ hM ha hc, Nat.cast_succ, add_assoc]⟩
  have dn : ∀ (n : ℕ) (g : W) (s : ℤ), ∃ g', vset χ a g s = vset χ a g' (s - n) := fun n => by
    induction n with
    | zero => exact fun g s => ⟨g, by rw [Nat.cast_zero, sub_zero]⟩
    | succ n ih =>
      intro g s
      obtain ⟨g', h⟩ := ih g s
      obtain ⟨c, hc⟩ := CR_W cs χ hM ha (s - (n + 1 : ℕ))
      exact ⟨g' * c⁻¹, by rw [h, vset_step cs χ hM ha hc, inv_mul_cancel_right]; congr 1; push_cast; ring⟩
  rcases le_total s σ with h | h
  · obtain ⟨g', h'⟩ := up (σ - s).toNat g s
    exact ⟨g', by rw [h']; congr 1; omega⟩
  · obtain ⟨g', h'⟩ := dn (s - σ).toNat g s
    exact ⟨g', by rw [h']; congr 1; omega⟩

theorem vset_lists {a a' : B → B →₀ ℝ} (h : Finset.univ.image a = Finset.univ.image a') (g : W) (s : ℤ) : vset χ a g s = vset χ a' g s := by
  have key : ∀ {a a' : B → B →₀ ℝ}, Finset.univ.image a = Finset.univ.image a' → vset χ a g s ⊆ vset χ a' g s := by
    rintro a a' h _ ⟨i, m, h1, h2, rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem a (Finset.mem_univ i))
    exact ⟨j, m, by rw [hj]; exact h1, by rw [hj]; exact h2, by rw [hj]⟩
  exact Set.Subset.antisymm (key h) (key h.symm)

include hM in
theorem frame {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) : ∃ a b, Lists χ a ∧ Lists χ b ∧ ∀ σ : ℤ, ∃ gf g : W,
    (∀ w, (⟨false, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ a gf σ) ∧ (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ b g σ) := by
  obtain ⟨p1, p2, h1, h2, -, h4, h5⟩ := parts cs χ hc
  obtain ⟨a, g1, ha, e1⟩ := (facet_iff cs χ hM 0 p1).1 h1
  obtain ⟨b, g2, hb, e2⟩ := (facet_iff cs χ hM 0 p2).1 h2
  refine ⟨a, b, ha, hb, fun σ => ?_⟩
  obtain ⟨gf, e3⟩ := vset_all cs χ hM ha g1 0 σ
  obtain ⟨g, e4⟩ := vset_all cs χ hM hb g2 0 σ
  exact ⟨gf, g, fun w => by rw [h4, ← e3, ← e1, Finset.mem_coe], fun w => by rw [h5, ← e4, ← e2, Finset.mem_coe]⟩

include hM hω hk in
/-- two maximal cones with a common wall that differ in a vertex of the second copy -/
theorem flip {c c' : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) (hc' : c' ∈ facets (Xi cs χ ω k)) (hne : c' ≠ c) {v : XiVtx B} (hv : v ∈ c) (ho : v.half = true)
    (hs : c.erase v ⊆ c') : ∃ a b b' i0, Lists χ a ∧ Lists χ b ∧ Lists χ b' ∧ (∀ e, e ≠ i0 → b e = b' e) ∧ b i0 ≠ b' i0 ∧ b i0 = v.vtx.root ∧
      ∀ σ : ℤ, ∃ gf g g' : W, (∀ w, (⟨false, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ a gf σ) ∧ (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ b g σ) ∧
        (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c' ↔ w ∈ vset χ b' g' σ) ∧ (∀ v ∈ vset χ a gf σ, ∀ v' ∈ vset χ b g σ, mixedAdj cs χ ω k v v') ∧
        ∀ v ∈ vset χ a gf σ, ∀ v' ∈ vset χ b' g' σ, mixedAdj cs χ ω k v v' := by
  classical
  obtain ⟨p1, p2, h1, h2, h3, h4, h5⟩ := parts cs χ hc
  obtain ⟨p1', p2', h1', h2', h3', h4', h5'⟩ := parts cs χ hc'
  have hp : p1 = p1' := (Finset.mem_filter.1 h1).2 p1' (Finset.mem_filter.1 h1').1 fun w hw => (h4' w).1 (hs (Finset.mem_erase.2 ⟨fun h => by rw [← h] at ho; exact absurd ho (by simp), (h4 w).2 hw⟩))
  subst hp
  obtain ⟨a, b, ha, hb, hf⟩ := frame cs χ hM hc
  obtain ⟨a2, b2, ha2, hb2, hf2⟩ := frame cs χ hM hc'
  obtain ⟨gf, g, k1, k2⟩ := hf 0
  obtain ⟨gf2, g2, k3, k4⟩ := hf2 0
  obtain ⟨i0, m0, m1, m2, e0⟩ := (k2 v.vtx).1 (by rw [← ho]; exact hv)
  have hr : b i0 = v.vtx.root := by rw [e0]; rfl
  have hcard : ∀ {x : B → B →₀ ℝ}, Lists χ x → (Finset.univ.image x).card = Fintype.card B := fun hx => Finset.card_image_of_injective _ hx.1
  have hin : ∀ e, e ≠ i0 → b e ∈ Finset.univ.image b2 := fun e he => by
    obtain ⟨m, w1, w2⟩ := winnum cs χ hM hb 0 e
    have h6 : (⟨true, cls (b e) m (ρ g (lft χ m (xv χ (b e))))⟩ : XiVtx B) ∈ c' := hs (Finset.mem_erase.2 ⟨fun h => he (hb.1 (by rw [hr, ← h]; rfl)), (k2 _).2 ⟨e, m, w1, w2, rfl⟩⟩)
    obtain ⟨j, m', -, -, h7⟩ := (k4 _).1 h6
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, (congrArg CPFVtx.root h7).symm⟩
  have hnot : b i0 ∉ Finset.univ.image b2 := fun h => by
    have hsub : Finset.univ.image b ⊆ Finset.univ.image b2 := fun x hx => by
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases he : e = i0
      · rw [he]; exact h
      · exact hin e he
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard hb, hcard hb2])
    obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1
    obtain ⟨r, hr'⟩ := trans_exists cs χ hM ha hb hG 0
    have q1 : g = gf * r := (pairs_iff cs χ hM ha hb hG hω hk 0 r hr' gf g).1 fun x hx y hy => h3 x ((h4 x).1 ((k1 x).2 hx)) y ((h5 y).1 ((k2 y).2 hy))
    have q2 : g2 = gf * r := (pairs_iff cs χ hM ha hb hG hω hk 0 r hr' gf g2).1 fun x hx y hy =>
      h3' x ((h4 x).1 ((k1 x).2 hx)) y ((h5' y).1 ((k4 y).2 (vset_lists cs χ heq g2 0 ▸ hy)))
    refine hne ?_
    ext ⟨o, w⟩
    cases o
    · rw [h4', h4]
    · rw [k4, k2, q2, ← q1, vset_lists cs χ heq]
  obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ Finset.univ.image b2, x ∉ Finset.univ.image b := by
    by_contra hcon
    push Not at hcon
    have := Finset.eq_of_subset_of_card_le (fun x hx => hcon x hx) (by rw [hcard hb, hcard hb2])
    exact hnot (this ▸ Finset.mem_image_of_mem b (Finset.mem_univ i0))
  have hx3 : ∀ e, b e ≠ x := fun e h => hx2 (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ e))
  have hinj : Function.Injective (Function.update b i0 x) := fun e e' h => by
    by_cases he : e = i0 <;> by_cases he' : e' = i0
    · rw [he, he']
    · subst he; rw [Function.update_self, Function.update_of_ne he'] at h; exact absurd h.symm (hx3 e')
    · subst he'; rw [Function.update_self, Function.update_of_ne he] at h; exact absurd h (hx3 e)
    · rw [Function.update_of_ne he, Function.update_of_ne he'] at h; exact hb.1 h
  have him : Finset.univ.image (Function.update b i0 x) = Finset.univ.image b2 := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hcard hb2, Finset.card_image_of_injective _ hinj]; rfl)
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hy
    by_cases he : e = i0
    · rw [he, Function.update_self]; exact hx1
    · rw [Function.update_of_ne he]; exact hin e he
  refine ⟨a, b, Function.update b i0 x, i0, ha, hb, ⟨hinj, by rw [him]; exact hb2.2⟩, fun e he => (Function.update_of_ne he _ _).symm, by rw [Function.update_self]; exact hx3 i0, hr, fun σ => ?_⟩
  obtain ⟨gf, g, k1, k2⟩ := hf σ
  obtain ⟨gf2, g2, k3, k4⟩ := hf2 σ
  refine ⟨gf, g, g2, k1, k2, fun w => by rw [k4, vset_lists cs χ him], fun x hx y hy => h3 x ((h4 x).1 ((k1 x).2 hx)) y ((h5 y).1 ((k2 y).2 hy)), fun x hx y hy => ?_⟩
  exact h3' x ((h4 x).1 ((k1 x).2 hx)) y ((h5' y).1 ((k4 y).2 (vset_lists cs χ him g2 σ ▸ hy)))

end PartX2

section PartX3
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 8. A convex function on the fan and a tight set -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem sub3 {B : Type} (a b : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (a - b) • z = a • z - b • z := sub_smul a b z

theorem add3 {B : Type} (a b : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : (a + b) • z = a • z + b • z := add_smul a b z

include hω hM hk in
/-- each vector has coordinates in the rays of a maximal cone -/
theorem coef {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) (z : (B →₀ ℝ) × (B →₀ ℝ)) : ∃ a : XiVtx B → ℝ, z = ∑ v ∈ c, a v • xiRay χ k v := by
  classical
  have hsp : Submodule.span ℝ (xiRay χ k '' (c : Set (XiVtx B))) = ⊤ := HXT8.span_facet (E := (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)))) (FANTIGHT.fan hω hM hk) c hc
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ (v := xiRay χ k) (s := c) (x := z)).1 (by rw [hsp]; trivial)
  refine ⟨fun v => if h : v ∈ c then c0 ⟨v, h⟩ else 0, ?_⟩
  rw [← hc0, ← Finset.sum_coe_sort c fun v => (if h : v ∈ c then c0 ⟨v, h⟩ else 0) • xiRay χ k v]
  exact Finset.sum_congr rfl fun v _ => by simp

include hω hM hk in
/-- a cone `S` and a vector `w`: a maximal cone contains `S` such that the coordinates of `w` off `S` are not negative -/
theorem cover {S : Finset (XiVtx B)} (hS : S ∈ Xi cs χ ω k) (w : (B →₀ ℝ) × (B →₀ ℝ)) :
    ∃ c ∈ facets (Xi cs χ ω k), S ⊆ c ∧ ∃ α : XiVtx B → ℝ, w = ∑ v ∈ c, α v • xiRay χ k v ∧ ∀ v ∈ c, v ∉ S → 0 ≤ α v := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  let s : (B →₀ ℝ) × (B →₀ ℝ) := ∑ v ∈ S, xiRay χ k v
  let z : ℕ → (B →₀ ℝ) × (B →₀ ℝ) := fun n => w + (n : ℝ) • s
  have hcov : ∀ n, ∃ c : facets (Xi cs χ ω k), z n ∈ coneOf (xiRay χ k) (c : Finset (XiVtx B)) := fun n => by
    obtain ⟨c, hc, h⟩ := hF.2.2.2.2 (z n) trivial
    obtain ⟨c', hc', hs⟩ := HXT8.exists_facet_superset hc
    exact ⟨⟨c', hc'⟩, HXT8.coneOf_mono hs h⟩
  choose c hc using hcov
  obtain ⟨⟨Z', hZ'⟩, hinf⟩ := Finite.exists_infinite_fiber c
  have hinf' : (c ⁻¹' {⟨Z', hZ'⟩}).Infinite := Set.infinite_coe_iff.1 hinf
  have hin : ∀ n ∈ c ⁻¹' {⟨Z', hZ'⟩}, z n ∈ coneOf (xiRay χ k) Z' := fun n hn => by have := hc n; rwa [show c n = ⟨Z', hZ'⟩ from hn] at this
  have hZ'Φ := (Finset.mem_filter.1 hZ').1
  have li := hF.2.2.1 Z' hZ'Φ
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun a : Z' => xiRay χ k (a : XiVtx B)) := by
    have := HXT8.span_facet (E := (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ)))) hF Z' hZ'
    rw [← this]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let b := Module.Basis.mk li sp
  have hb : ∀ v : Z', b v = xiRay χ k v := fun v => Module.Basis.mk_apply li sp v
  have hnn : ∀ (v : Z') (x : (B →₀ ℝ) × (B →₀ ℝ)), x ∈ coneOf (xiRay χ k) Z' → 0 ≤ b.repr x v := by
    rintro v _ ⟨l, hl, rfl⟩
    rw [← Finset.sum_coe_sort Z' (fun a => l a • xiRay χ k a), map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
    · rw [← hb, map_smul, b.repr_self]; simpa using hl v v.2
    · intro w _ hw; rw [← hb, map_smul, b.repr_self]; simp [Finsupp.single_apply, hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs : s ∈ coneOf (xiRay χ k) Z' := by
    have hs' : ∀ v : Z', 0 ≤ b.repr s v := fun v => by
      by_contra hn
      have hn' := not_le.1 hn
      obtain ⟨n, hn1, hn2⟩ := hinf'.exists_gt ⌈(b.repr w v) / (-(b.repr s v))⌉₊
      have h1 := hnn v _ (hin n hn1)
      rw [show z n = w + (n : ℝ) • s from rfl, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have h2 : (b.repr w v) / (-(b.repr s v)) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn2)
      rw [div_lt_iff₀ (by linarith)] at h2
      linarith
    refine ⟨fun v => if hv : v ∈ Z' then b.repr s ⟨v, hv⟩ else 0, fun v hv => by simpa [hv] using hs' ⟨v, hv⟩, ?_⟩
    conv_lhs => rw [← b.sum_repr s]
    rw [← Finset.sum_coe_sort Z']
    exact Finset.sum_congr rfl fun v _ => by simp [hb]
  have e1 : s = ∑ v ∈ S, (1 : ℝ) • xiRay χ k v := Finset.sum_congr rfl fun v _ => (one_smul _ _).symm
  have h1 : s ∈ coneOf (xiRay χ k) S ∩ coneOf (xiRay χ k) Z' := ⟨⟨fun _ => 1, fun _ _ => zero_le_one, e1⟩, hs⟩
  rw [hF.2.2.2.1 S hS Z' hZ'Φ] at h1
  obtain ⟨l, -, hl⟩ := h1
  have hl' : s = ∑ v ∈ S, (if v ∈ Z' then l v else 0) • xiRay χ k v := by
    rw [hl, ← Finset.sum_subset (Finset.inter_subset_left (s₁ := S) (s₂ := Z')) fun v hv hn => by rw [if_neg fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩), zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos (Finset.mem_inter.1 hv).2]
  have hsub : S ⊆ Z' := fun v hv => by
    have := HXT8.coeff_unique (hF.2.2.1 S hS) (x := s) e1 hl' hv
    by_contra hn
    simp only [hn, if_false] at this
    norm_num at this
  obtain ⟨n, hn⟩ := hinf'.nonempty
  obtain ⟨l2, hl2, hz⟩ := hin n hn
  refine ⟨Z', hZ', hsub, fun v => l2 v - if v ∈ S then (n : ℝ) else 0, ?_, fun v hv hvS => by simpa [hvS] using hl2 v hv⟩
  have e2 : ∑ v ∈ Z', (if v ∈ S then (n : ℝ) else 0) • xiRay χ k v = (n : ℝ) • s := by
    show _ = (n : ℝ) • ∑ v ∈ S, xiRay χ k v
    rw [Finset.smul_sum, ← Finset.sum_subset hsub fun v _ hn => by rw [if_neg hn, zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
  show w = ∑ v ∈ Z', (l2 v - if v ∈ S then (n : ℝ) else 0) • xiRay χ k v
  refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => (sub3 (l2 v) _ _).symm)
  rw [Finset.sum_sub_distrib, e2, ← hz]
  exact (add_sub_cancel_right _ _).symm

include hω hM hk in
/-- the linear function of a maximal cone is below a convex function -/
theorem lam_le {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hs : Subadd f) {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k))
    {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : ∀ z ∈ coneOf (xiRay χ k) c, f z = L z) (z : (B →₀ ℝ) × (B →₀ ℝ)) : L z ≤ f z := by
  obtain ⟨a, ha⟩ := coef cs χ hM hω hk hc z
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + ∑ v ∈ c, |a v| := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := Finset.sum_nonneg fun v (_ : v ∈ c) => abs_nonneg (a v); linarith
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = ∑ v ∈ c, t • xiRay χ k v := ⟨_, rfl⟩
  have m0 : z0 ∈ coneOf (xiRay χ k) c := ⟨fun _ => t, fun _ _ => t0.le, hz0⟩
  have m1 : z0 + z ∈ coneOf (xiRay χ k) c := by
    refine ⟨fun v => t + a v, fun v hv => ?_, ?_⟩
    · have h2 := neg_abs_le (a v)
      have h3 : |a v| ≤ ∑ v ∈ c, |a v| := Finset.single_le_sum (f := fun v => |a v|) (fun v _ => abs_nonneg (a v)) hv
      show 0 ≤ t + a v
      rw [ht]; linarith
    · rw [hz0, ha, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm
  have h1 := hs z0 z
  have h2 := hL _ m0
  have h3 := hL _ m1
  rw [map_add] at h3
  linarith

include hω hM hk in
/-- **the flat wall**: the maximal cone `c`
contains `S`, and the coordinates of `y` in `c` are not negative off `S`. Then `f` is linear on the union of `c` and its neighbour `c'` at the wall `c \ {x}`, and this linear form is tight at `y`. -/
theorem flat {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) {L0 : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {S c c' : Finset (XiVtx B)}
    (hc : c ∈ facets (Xi cs χ ω k)) (hc' : c' ∈ facets (Xi cs χ ω k)) (hSc : S ⊆ c) {x y : XiVtx B} (hx : x ∈ S) (hcc : c.erase x ⊆ c')
    (hxy : ({x, y} : Finset (XiVtx B)) ∉ Xi cs χ ω k) (hSy : insert y (S.erase x) ∈ Xi cs χ ω k) (tS : ∀ v ∈ S, L0 (xiRay χ k v) = f (xiRay χ k v))
    (h0 : ∀ z, L0 z ≤ f z) (ty : L0 (xiRay χ k y) = f (xiRay χ k y)) {α : XiVtx B → ℝ} (e : xiRay χ k y = ∑ v ∈ c, α v • xiRay χ k v) (hα : ∀ v ∈ c, v ∉ S → 0 ≤ α v) :
    ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ z, L z ≤ f z) ∧ (∀ v ∈ c, L (xiRay χ k v) = f (xiRay χ k v)) ∧ (∀ v ∈ c', L (xiRay χ k v) = f (xiRay χ k v)) ∧
      L (xiRay χ k y) = f (xiRay χ k y) := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  have cX := (Finset.mem_filter.1 hc).1
  have cX' := (Finset.mem_filter.1 hc').1
  have hyc : y ∉ c := fun h => hxy (hF.1.2 c cX _ (Finset.insert_subset (hSc hx) (Finset.singleton_subset_iff.2 h)))
  have hyS : y ∉ S := fun h => hyc (hSc h)
  have hαx : α x < 0 := by
    by_contra hn
    have hn := not_lt.1 hn
    have hyS' : y ∉ S.erase x := fun h => hyS (Finset.mem_of_mem_erase h)
    obtain ⟨P, hP⟩ : ∃ P, P = ∑ v ∈ insert y (S.erase x), (if v = y then 1 else max (-α v) 0) • xiRay χ k v := ⟨_, rfl⟩
    have e1 : P = ∑ v ∈ c, (α v + if v ∈ S.erase x then max (-α v) 0 else 0) • xiRay χ k v := by
      rw [hP, Finset.sum_insert hyS', if_pos rfl, one_smul, e]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => (add3 (α v) _ _).symm)
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_subset (fun v hv => hSc (Finset.mem_of_mem_erase hv) : S.erase x ⊆ c) fun v _ hn => by rw [if_neg hn, zero_smul]]
      exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv, if_neg fun h : v = y => hyS' (by rw [← h]; exact hv)]
    have h1 : P ∈ coneOf (xiRay χ k) (insert y (S.erase x)) ∩ coneOf (xiRay χ k) c := by
      refine ⟨⟨_, fun v _ => ?_, hP⟩, _, fun v hv => ?_, e1⟩
      · show (0 : ℝ) ≤ if v = y then 1 else max (-α v) 0
        split_ifs
        · exact zero_le_one
        · exact le_max_right _ _
      · show (0 : ℝ) ≤ α v + if v ∈ S.erase x then max (-α v) 0 else 0
        split_ifs with h
        · linarith [le_max_left (-α v) 0]
        · by_cases hvx : v = x
          · rw [hvx]; linarith
          · linarith [hα v hv fun h' => h (Finset.mem_erase.2 ⟨hvx, h'⟩)]
    rw [hF.2.2.2.1 _ hSy c cX] at h1
    obtain ⟨l, -, hl⟩ := h1
    have hl' : P = ∑ v ∈ insert y (S.erase x), (if v ∈ c then l v else 0) • xiRay χ k v := by
      rw [hl, ← Finset.sum_subset (Finset.inter_subset_left (s₁ := insert y (S.erase x)) (s₂ := c)) fun v hv hn => by rw [if_neg fun h => hn (Finset.mem_inter.2 ⟨hv, h⟩), zero_smul]]
      exact Finset.sum_congr rfl fun v hv => by rw [if_pos (Finset.mem_inter.1 hv).2]
    have := HXT8.coeff_unique (hF.2.2.1 _ hSy) (x := P) hP hl' (Finset.mem_insert_self y _)
    simp only [if_true, hyc, if_false] at this
    norm_num at this
  obtain ⟨L, hL⟩ := hf _ ⟨c, cX, rfl⟩
  obtain ⟨L', hL'⟩ := hf _ ⟨c', cX', rfl⟩
  have b1 := lam_le cs χ hM hω hk hs hc hL
  have b2 := lam_le cs χ hM hω hk hs hc' hL'
  have t1 : ∀ v ∈ c, L (xiRay χ k v) = f (xiRay χ k v) := fun v hv => by
    have := cone_pt (ρ := xiRay χ k) hv zero_le_one; rw [one_smul] at this; exact (hL _ this).symm
  have t2 : ∀ v ∈ c', L' (xiRay χ k v) = f (xiRay χ k v) := fun v hv => by
    have := cone_pt (ρ := xiRay χ k) hv zero_le_one; rw [one_smul] at this; exact (hL' _ this).symm
  have t3 : L (xiRay χ k y) = f (xiRay χ k y) := by
    refine le_antisymm (b1 _) (ty ▸ ?_)
    rw [e, map_sum, map_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, t1 v hv]
    by_cases h : v ∈ S
    · rw [tS v h]
    · exact mul_le_mul_of_nonneg_left (h0 _) (hα v hv h)
  have d1 : ∀ v ∈ c, v ≠ x → L' (xiRay χ k v) = L (xiRay χ k v) := fun v hv hn => by rw [t1 v hv, t2 v (hcc (Finset.mem_erase.2 ⟨hn, hv⟩))]
  have d2 : L' (xiRay χ k y) - L (xiRay χ k y) = α x * (L' (xiRay χ k x) - L (xiRay χ k x)) := by
    rw [e, map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    · intro v hv hn; rw [map_smul, map_smul, d1 v hv hn, sub_self]
    · intro h; exact absurd (hSc hx) h
  have d3 : L' (xiRay χ k x) = L (xiRay χ k x) := by
    have q1 := b2 (xiRay χ k x)
    rw [← t1 x (hSc hx)] at q1
    have q2 := b2 (xiRay χ k y)
    rw [← t3] at q2
    by_contra hne
    have : L' (xiRay χ k x) - L (xiRay χ k x) < 0 := sub_neg.2 (lt_of_le_of_ne q1 hne)
    have := mul_pos_of_neg_of_neg hαx this
    linarith
  refine ⟨L, b1, t1, fun v hv => ?_, t3⟩
  obtain ⟨a, ha⟩ := coef cs χ hM hω hk hc (xiRay χ k v)
  rw [← t2 v hv, ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_smul, map_smul]
  by_cases h : u = x
  · rw [h, d3]
  · rw [d1 u hu h]

end PartX3

section PartX4
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 9. The normal form of a wall and its signs -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

noncomputable def ipl (M : CoxeterMatrix B) (ν : B →₀ ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun u := ip M u ν
  map_add' u v := by unfold ip; rw [map_add, LinearMap.add_apply]; ring
  map_smul' r u := by unfold ip; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring

theorem ipl_apply (ν u : B →₀ ℝ) : ipl M ν u = ip M u ν := rfl

/-- the linear form with the values `sin ((n - s) θ) ⟨w, ν⟩` at the vectors `ζ^n w` -/
noncomputable def Lam (M : CoxeterMatrix B) (x : ℝ) (ν : B →₀ ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ :=
  Real.cos x • (ipl M ν ∘ₗ LinearMap.snd ℝ _ _) - Real.sin x • (ipl M ν ∘ₗ LinearMap.fst ℝ _ _)

/-- the linear form with the values `cos ((n - s) θ) ⟨w, ν⟩` at the vectors `ζ^n w` -/
noncomputable def Lac (M : CoxeterMatrix B) (x : ℝ) (ν : B →₀ ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ :=
  Real.cos x • (ipl M ν ∘ₗ LinearMap.fst ℝ _ _) + Real.sin x • (ipl M ν ∘ₗ LinearMap.snd ℝ _ _)

theorem Lam_zL (s n : ℤ) (ν w : B →₀ ℝ) : Lam M (s * VIII93U.ang χ) ν (VIII93U.zL χ n w) = Real.sin (((n - s : ℤ) : ℝ) * VIII93U.ang χ) * ip M w ν := by
  rw [VIII93U.zL_apply]
  unfold Lam
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, map_smul, smul_eq_mul, ipl_apply]
  rw [show ((n - s : ℤ) : ℝ) * VIII93U.ang χ = n * VIII93U.ang χ - s * VIII93U.ang χ by push_cast; ring, Real.sin_sub]; ring

theorem Lac_zL (s n : ℤ) (ν w : B →₀ ℝ) : Lac M (s * VIII93U.ang χ) ν (VIII93U.zL χ n w) = Real.cos (((n - s : ℤ) : ℝ) * VIII93U.ang χ) * ip M w ν := by
  rw [VIII93U.zL_apply]
  unfold Lac
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, map_smul, smul_eq_mul, ipl_apply]
  rw [show ((n - s : ℤ) : ℝ) * VIII93U.ang χ = n * VIII93U.ang χ - s * VIII93U.ang χ by push_cast; ring, Real.cos_sub]; ring

theorem sinp {n : ℤ} (h1 : 1 ≤ n) (h2 : n ≤ χ.order + 1) : 0 < Real.sin ((n : ℝ) * VIII93U.ang χ) := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ χ.order + 1 := by exact_mod_cast h2
  have hL : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  unfold VIII93U.ang
  refine Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) ?_
  rw [mul_div_assoc', div_lt_iff₀ hL, mul_comm]
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

theorem sinn {n : ℤ} (h : n = -1 ∨ (χ.order : ℤ) + 3 ≤ n ∧ n ≤ 2 * χ.order + 3) : Real.sin ((n : ℝ) * VIII93U.ang χ) < 0 := by
  rcases h with rfl | ⟨h1, h2⟩
  · have := sinp cs χ (n := 1) le_rfl (by linarith [χ.order.cast_nonneg (α := ℤ)])
    rw [show ((-1 : ℤ) : ℝ) * VIII93U.ang χ = -(((1 : ℤ) : ℝ) * VIII93U.ang χ) by push_cast; ring, Real.sin_neg]; linarith
  · have := sinp cs χ (n := n - (χ.order + 2)) (by linarith) (by linarith)
    have e : (n : ℝ) * VIII93U.ang χ = ((n - (χ.order + 2) : ℤ) : ℝ) * VIII93U.ang χ + Real.pi := by
      unfold VIII93U.ang
      have : (χ.order : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [e, Real.sin_add_pi]; linarith

/-- two maximal cones with the same vertices in the first copy, and with the vertices of `[b, g]` and of `[b', g]` at the time of `X = b i0` in the second copy; `b'` is the flip of `b` at `X` -/
def Geo (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (c c' : Finset (XiVtx B)) (b b' : B → B →₀ ℝ) (i0 : B) (p q : ℤ) (g : W) : Prop :=
  (c ∈ facets (Xi cs χ ω k) ∧ c' ∈ facets (Xi cs χ ω k)) ∧ (Lists χ b ∧ Lists χ b') ∧ ((∀ e, e ≠ i0 → b e = b' e) ∧ b i0 ≠ b' i0) ∧
    (time χ (b i0) p ≤ time χ (b' i0) q ∧ time χ (b' i0) q < time χ (b i0) p + (χ.order + 2)) ∧
    (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ b g (time χ (b i0) p)) ∧ ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c' ↔ w ∈ vset χ b' g (time χ (b i0) p)

theorem ip_neg1 (m : ℤ) (u ν : B →₀ ℝ) (h : ip M u ν = 0) : ip M (((-1 : ℝ) ^ m) • u) ν = 0 := by rw [← ipl_apply, map_smul, ipl_apply, h, smul_zero]

theorem sgn_aux {s Q : ℝ} {co : ℝ} (h : s ≤ 0 ∧ 0 ≤ Q ∨ 0 ≤ s ∧ Q ≤ 0) (h' : s = 0 → Q = 0) : s * Q ≤ 0 ∧ (s * Q = 0 → co * Q = 0) := by
  refine ⟨?_, fun e => ?_⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    · exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  · rcases mul_eq_zero.1 e with h1 | h1
    · rw [h' h1, mul_zero]
    · rw [h1, mul_zero]

include hω hM hk in
theorem wallform {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) {β : B →₀ ℝ} {p : ℤ} {u : B →₀ ℝ} (hv : (⟨true, cls β p u⟩ : XiVtx B) ∈ c) :
    ∃ c' b b' i0 P Q g ν, ip M u ν = 1 ∧ (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c → w ≠ cls β p u → ip M w.pt ν = 0) ∧ c.erase ⟨true, cls β p u⟩ ⊆ c' ∧ (⟨true, cls β p u⟩ : XiVtx B) ∉ c' ∧
      ((Geo cs χ ω k c c' b b' i0 P Q g ∧ b i0 = β ∧ P = p ∧ ∀ w, (⟨false, w⟩ : XiVtx B) ∈ c →
          Lam M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) ≤ 0 ∧
            (Lam M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) = 0 → Lac M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) = 0)) ∨
        (Geo cs χ ω k c' c b b' i0 P Q g ∧ b' i0 = β ∧ ∀ w, (⟨false, w⟩ : XiVtx B) ∈ c →
          0 ≤ Lam M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) ∧
            (Lam M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) = 0 → Lac M ((time χ β p + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨false, w⟩) = 0))) := by
  classical
  have hord := χ.order.cast_nonneg (α := ℤ)
  obtain ⟨c', ⟨hc', hne, hs⟩, -⟩ := FANEX.closed cs χ hM hω k hk c hc _ hv
  have hvc' : (⟨true, cls β p u⟩ : XiVtx B) ∉ c' := fun h => hne ((Finset.mem_filter.1 hc).2 c' (Finset.mem_filter.1 hc').1 fun x hx => by
    by_cases hxv : x = ⟨true, cls β p u⟩
    · rw [hxv]; exact h
    · exact hs (Finset.mem_erase.2 ⟨hxv, hx⟩)).symm
  obtain ⟨a, b, b', i0, ha, hb, hb', hE, hx, hr, hf⟩ := flip cs χ hM hω hk hc hc' hne hv rfl hs
  change b i0 = β at hr
  subst hr
  obtain ⟨q, w1, w2⟩ := winnum cs χ hM hb' (time χ (b i0) p) i0
  have ht : time χ (b i0) (p + 1) = time χ (b i0) p + (χ.order + 2) := time_succ cs χ _ _
  have w3 : time χ (b' i0) q < time χ (b i0) p + (χ.order + 2) := by linarith
  obtain ⟨G, hG, -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1
  obtain ⟨G', hG', -⟩ := ((unitProof_FANCHAR B W M cs hM χ).1 a b' ha hb').1
  have mv : ∀ x y : W, ∀ u v : B →₀ ℝ, ip M (ρ x u) (ρ (x * y) v) = ip M u (ρ y v) := fun x y u v => by rw [FANFLIP.mul_ap, gfi]
  rcases forms cs χ hM ha hb hb' hG hG' hE hx w1 w3 with ⟨r, r1, r2⟩ | ⟨r, r1, r2⟩
  · obtain ⟨gf, g, g', f1, f2, f3, f4, f5⟩ := hf (time χ (b i0) p)
    have e1 := (pairs_iff cs χ hM ha hb hG hω hk _ r r1 gf g).1 f4
    have e2 := (pairs_iff cs χ hM ha hb' hG' hω hk _ r r2 gf g').1 f5
    obtain rfl : g = g' := e1.trans e2.symm
    have hu : u = ρ g (lft χ p (xv χ (b i0))) := by
      obtain ⟨i, m, m1, m2, e⟩ := (f2 _).1 hv
      obtain ⟨e3, e4⟩ := (cls_iff _ _ _ _ _ _).1 e
      obtain rfl := hb.1 e3
      obtain rfl : p = m := time_inj cs χ le_rfl (by linarith) m1 m2
      rw [sub_self, zpow_zero, one_smul] at e4; exact e4.symm
    refine ⟨c', b, b', i0, p, q, g, ρ g (lft χ p (b i0)), ?_, fun w hw hwn => ?_, hs, hvc', Or.inl ⟨⟨⟨hc, hc'⟩, ⟨hb, hb'⟩, ⟨hE, hx⟩, ⟨w1, w3⟩, f2, f3⟩, rfl, rfl, fun w hw => ?_⟩⟩
    · rw [hu, gfi, cz cs χ hM hb le_rfl (by linarith), ite_eq_left rfl]
    · obtain ⟨i, m, m1, m2, rfl⟩ := (f2 _).1 hw
      by_cases hi : i = i0
      · subst hi
        obtain rfl : p = m := time_inj cs χ le_rfl (by linarith) m1 m2
        exact absurd (by rw [hu]) hwn
      · exact ip_neg1 _ _ _ (by rw [gfi, cz cs χ hM hb m1 m2, ite_eq_right hi])
    · obtain ⟨i, m, m1, m2, rfl⟩ := (f1 _).1 hw
      rw [ray_cls cs χ hM hk (mem_ap cs χ ha i), Lam_zL, Lac_zL, e1, mv]
      obtain ⟨q1, q2, q3⟩ := sc cs χ hM ha hb hb' hG hG' hE hx w1 w3 r1 r2 m1 m2
      obtain ⟨⟨g1, g2⟩, -⟩ := exp1 cs χ hM hb hb' hE hx w1 w3
      simp only [Bool.false_eq_true, if_false, add_zero]
      rcases m1.eq_or_lt with h | h
      · refine sgn_aux (Or.inl ⟨(sinn cs χ (Or.inl (by linarith))).le, q1 h.symm⟩) fun h' => absurd h' (sinn cs χ (Or.inl (by linarith))).ne
      · by_cases h2 : time χ (a i) m ≤ time χ (b' i0) q + 1
        · rw [q2 h h2, mul_zero, mul_zero]; exact ⟨le_rfl, fun _ => rfl⟩
        · have h3 := not_le.1 h2
          have := sinp cs χ (n := time χ (a i) m - (time χ (b i0) p + 1)) (by linarith) (by linarith)
          exact sgn_aux (Or.inr ⟨this.le, q3 h3⟩) fun h' => absurd h' this.ne'
  · obtain ⟨gf, g, g', f1, f2, f3, f4, f5⟩ := hf (time χ (b' i0) q)
    have e1 := (pairs_iff cs χ hM ha hb hG hω hk _ r r2 gf g).1 f4
    have e2 := (pairs_iff cs χ hM ha hb' hG' hω hk _ r r1 gf g').1 f5
    obtain rfl : g = g' := e1.trans e2.symm
    have hE' : ∀ e, e ≠ i0 → b' e = b e := fun e he => (hE e he).symm
    have w1' : time χ (b' i0) q ≤ time χ (b i0) (p + 1) := by rw [ht]; linarith
    have w3' : time χ (b i0) (p + 1) < time χ (b' i0) q + (χ.order + 2) := by
      obtain ⟨⟨g1, g2⟩, -⟩ := exp1 cs χ hM hb hb' hE hx w1 w3
      rw [ht]; linarith
    obtain ⟨⟨g1, g2⟩, κ, N, hκ, n0, -, rng, hsum⟩ := exp1 cs χ hM hb' hb hE' hx.symm w1' w3'
    have hval := exp1_val cs χ hM hb' w1' g2 n0 rng hsum
    have hu : u = -ρ g (lft χ (p + 1) (xv χ (b i0))) ∧ cls (b i0) p u = cls (b i0) (p + 1) (ρ g (lft χ (p + 1) (xv χ (b i0)))) := by
      obtain ⟨i, m, m1, m2, e⟩ := (f2 _).1 hv
      obtain ⟨e3, e4⟩ := (cls_iff _ _ _ _ _ _).1 e
      obtain rfl := hb.1 e3
      obtain rfl : p + 1 = m := time_inj cs χ w1' (by linarith) m1 m2
      rw [add_sub_cancel_left, zpow_one, neg_smul, one_smul] at e4
      exact ⟨by rw [e4, neg_neg], e⟩
    refine ⟨c', b', b, i0, q, p + 1, g, (-κ i0)⁻¹ • ρ g (lft χ q (b' i0)), ?_, fun w hw hwn => ?_, hs, hvc', Or.inr ⟨⟨⟨hc', hc⟩, ⟨hb', hb⟩, ⟨hE', hx.symm⟩, ⟨w1', w3'⟩, f3, f2⟩, rfl, fun w hw => ?_⟩⟩
    · rw [ip_smul, hu.1, ← ipl_apply, map_neg, ipl_apply, gfi, hval]
      exact inv_mul_cancel₀ (neg_pos.2 hκ).ne'
    · obtain ⟨i, m, m1, m2, rfl⟩ := (f2 _).1 hw
      by_cases hi : i = i0
      · subst hi
        obtain rfl : p + 1 = m := time_inj cs χ w1' (by linarith) m1 m2
        exact absurd hu.2.symm hwn
      · refine ip_neg1 _ _ _ ?_
        rw [ip_smul, gfi, hE i hi, cz cs χ hM hb' (by rw [← hE i hi]; exact m1) (by rw [← hE i hi]; exact m2), ite_eq_right hi, mul_zero]
    · obtain ⟨i, m, m1, m2, rfl⟩ := (f1 _).1 hw
      rw [ray_cls cs χ hM hk (mem_ap cs χ ha i), Lam_zL, Lac_zL, ip_smul, e1, mv]
      obtain ⟨q1, q2, q3⟩ := sc cs χ hM ha hb' hb hG' hG hE' hx.symm w1' w3' r1 r2 m1 m2
      have hμ : 0 < (-κ i0)⁻¹ := inv_pos.2 (neg_pos.2 hκ)
      simp only [Bool.false_eq_true, if_false, add_zero]
      rw [ht] at q2 q3 g1 g2
      have flip' : ∀ s Q co : ℝ, (0 < s ∧ 0 ≤ Q ∨ s < 0 ∧ Q ≤ 0) → 0 ≤ s * ((-κ i0)⁻¹ * Q) ∧ (s * ((-κ i0)⁻¹ * Q) = 0 → co * ((-κ i0)⁻¹ * Q) = 0) := fun s Q co h => by
        refine ⟨?_, fun e => ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mul_nonneg h1.le (mul_nonneg hμ.le h2)
          · exact mul_nonneg_of_nonpos_of_nonpos h1.le (mul_nonpos_of_nonneg_of_nonpos hμ.le h2)
        · have hs0 : s ≠ 0 := by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩; exacts [h1.ne', h1.ne]
          rw [(mul_eq_zero.1 e).resolve_left hs0, mul_zero]
      rcases m1.eq_or_lt with h | h
      · exact flip' _ _ _ (Or.inl ⟨sinp cs χ (by linarith) (by linarith), q1 h.symm⟩)
      · by_cases h2 : time χ (a i) m ≤ time χ (b i0) p + (χ.order + 2) + 1
        · rw [q2 h h2, mul_zero, mul_zero, mul_zero]; exact ⟨le_rfl, fun _ => rfl⟩
        · have h3 := not_le.1 h2
          exact flip' _ _ _ (Or.inr ⟨sinn cs χ (Or.inr ⟨by linarith, by linarith⟩), q3 h3⟩)

end PartX4

section PartX5
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 10. The descent -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

theorem ip_neg1' {m : ℤ} {u ν : B →₀ ℝ} (h : ip M (((-1 : ℝ) ^ m) • u) ν = 0) : ip M u ν = 0 := by
  rw [← ipl_apply, map_smul, ipl_apply, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ (by norm_num))

theorem ipl_sum (ν : B →₀ ℝ) (κ : B → ℝ) (v : B → B →₀ ℝ) : ip M (∑ e, κ e • v e) ν = ∑ e, κ e * ip M (v e) ν := by
  rw [← ipl_apply, map_sum]; exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, ipl_apply]

theorem Lam_zero {x : ℝ} {ν : B →₀ ℝ} {o : Bool} {w : CPFVtx B} (h : ip M w.pt ν = 0) : Lam M x ν (xiRay χ k ⟨o, w⟩) = 0 ∧ Lac M x ν (xiRay χ k ⟨o, w⟩) = 0 := by
  unfold Lam Lac xiRay
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, map_smul, smul_eq_mul, ipl_apply, h, mul_zero, sub_self, add_zero, and_self]

include hM in
theorem same {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) {m n : ℤ} (h : time χ v m = time χ w n) : m = n ∧ (v ≠ w → ip M (lft χ (m + 1) (xv χ v)) (lft χ n w) = 0) := by
  have l1 := (HXT41.levIdx_spec cs hM χ hv).1
  have l2 := (HXT41.levIdx_spec cs hM χ hw).1
  have hmn : m = n := by
    unfold time at h
    have hLp : (0 : ℤ) < χ.order + 2 := by positivity
    by_contra hn
    rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
  subst hmn
  refine ⟨rfl, fun hne => ?_⟩
  have m1 := mem_Fr cs χ hM hv m
  have m2 := h ▸ mem_Fr cs χ hM hw m
  have hne' : lft χ m v ≠ lft χ m w := fun e => hne ((SGINST.deck cs χ hM).inj _ e)
  have e1 : ip M (lft χ m v) (lft χ m w) = 0 := (SGINST.gal cs χ hM).orth m1 m2 hne'
  have e2 : ip M (lft χ m (xv χ v)) (lft χ m w) = 0 := by rw [dl cs χ hM]; exact (SGINST.gal cs χ hM).wt_orth m1 m2 hne'
  rw [aplus cs χ v m, ip_symm, ip_add, ip_symm, e2, zero_add, ip_symm] at e1
  exact e1

include hM in
/-- the labels `X` and `Y` are in no common maximal cone -/
theorem geo_ne {b b' : B → B →₀ ℝ} {i0 : B} (hb : Lists χ b) (hb' : Lists χ b') (hE : ∀ e, e ≠ i0 → b e = b' e) (hx : b i0 ≠ b' i0) {c2 : Finset (XiVtx B)} (hc2 : c2 ∈ facets (Xi cs χ ω k))
    {w w' : CPFVtx B} (h1 : (⟨true, w⟩ : XiVtx B) ∈ c2) (h2 : (⟨true, w'⟩ : XiVtx B) ∈ c2) (e1 : w.root = b i0) (e2 : w'.root = b' i0) : False := by
  have hord := χ.order.cast_nonneg (α := ℤ)
  obtain ⟨a0, d, -, hd, hf⟩ := frame cs χ hM hc2
  obtain ⟨g0, g, -, hg⟩ := hf 0
  obtain ⟨i, m, -, -, rfl⟩ := (hg w).1 h1
  obtain ⟨j, n, -, -, rfl⟩ := (hg w').1 h2
  change d i = b i0 at e1
  change d j = b' i0 at e2
  have hij : j ≠ i := fun h => hx (by rw [← e1, ← e2, h])
  obtain ⟨q, w1, w2⟩ := winnum cs χ hM hb' (time χ (b i0) 0) i0
  obtain ⟨⟨g1, g2⟩, κ, N, hκ, n0, -, rng, hsum⟩ := exp1 cs χ hM hb hb' hE hx w1 (by linarith)
  have h3 := exp1_val cs χ hM hb w1 g2 n0 rng hsum
  rw [← e1, ← e2, cz cs χ hM hd (by rw [e1, e2]; exact w1) (by rw [e1, e2]; linarith), ite_eq_right hij] at h3
  linarith

/-- a linear form that is tight at all rays of the maximal cones `c`, `c'` with the wall form `Geo`, and the angle `n` of the two labels -/
def Cand (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) (n : ℤ) : Prop :=
  ∃ (L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ) (c c' : Finset (XiVtx B)) (b b' : B → B →₀ ℝ) (i0 : B) (p q : ℤ) (g : W), (∀ z, L z ≤ f z) ∧ (∀ v ∈ c, L (xiRay χ k v) = f (xiRay χ k v)) ∧
    (∀ v ∈ c', L (xiRay χ k v) = f (xiRay χ k v)) ∧ Geo cs χ ω k c c' b b' i0 p q g ∧ time χ (b' i0) q - time χ (b i0) p = n

/-- in one maximal cone: if the wall form at `z` has one sign on the first copy and the vector `y` is on the wall, then the coordinate of `z` is 0 -/
theorem wall_zero {c : Finset (XiVtx B)} {z : CPFVtx B} (hz : (⟨true, z⟩ : XiVtx B) ∈ c) {ν : B →₀ ℝ} {x : ℝ} (h0 : ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c → w ≠ z → ip M w.pt ν = 0)
    {o : Bool} {y : CPFVtx B} (hy : ip M y.pt ν = 0) {α : XiVtx B → ℝ} (e : xiRay χ k ⟨o, y⟩ = ∑ v ∈ c, α v • xiRay χ k v) (hα : ∀ w, (⟨false, w⟩ : XiVtx B) ∈ c → 0 ≤ α ⟨false, w⟩)
    (z1 : Lam M x ν (xiRay χ k ⟨true, z⟩) = 0) (z2 : Lac M x ν (xiRay χ k ⟨true, z⟩) ≠ 0)
    (hs : (∀ w, (⟨false, w⟩ : XiVtx B) ∈ c → Lam M x ν (xiRay χ k ⟨false, w⟩) ≤ 0 ∧ (Lam M x ν (xiRay χ k ⟨false, w⟩) = 0 → Lac M x ν (xiRay χ k ⟨false, w⟩) = 0)) ∨
      ∀ w, (⟨false, w⟩ : XiVtx B) ∈ c → 0 ≤ Lam M x ν (xiRay χ k ⟨false, w⟩) ∧ (Lam M x ν (xiRay χ k ⟨false, w⟩) = 0 → Lac M x ν (xiRay χ k ⟨false, w⟩) = 0)) : α ⟨true, z⟩ = 0 := by
  classical
  have s1 : ∑ v ∈ c, α v * Lam M x ν (xiRay χ k v) = 0 := by
    rw [← (Lam_zero cs χ (o := o) hy).1, e, map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
  have s2 : ∑ v ∈ c, α v * Lac M x ν (xiRay χ k v) = 0 := by
    rw [← (Lam_zero cs χ (o := o) (x := x) hy).2, e, map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
  have t1 : ∀ v ∈ c, α v * Lam M x ν (xiRay χ k v) = 0 := by
    have tr : ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c → α ⟨true, w⟩ * Lam M x ν (xiRay χ k ⟨true, w⟩) = 0 := fun w hw => by
      by_cases h : w = z
      · rw [h, z1, mul_zero]
      · rw [(Lam_zero cs χ (h0 w hw h)).1, mul_zero]
    rcases hs with hs | hs
    · refine (Finset.sum_eq_zero_iff_of_nonpos fun v hv => ?_).1 s1
      obtain ⟨o', w⟩ := v
      cases o'
      · exact mul_nonpos_of_nonneg_of_nonpos (hα w hv) (hs w hv).1
      · exact (tr w hv).le
    · refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv => ?_).1 s1
      obtain ⟨o', w⟩ := v
      cases o'
      · exact mul_nonneg (hα w hv) (hs w hv).1
      · exact (tr w hv).ge
  rw [Finset.sum_eq_single (⟨true, z⟩ : XiVtx B)] at s2
  · exact (mul_eq_zero.1 s2).resolve_right z2
  · rintro ⟨o', w⟩ hw hne
    cases o'
    · rcases mul_eq_zero.1 (t1 _ hw) with h | h
      · rw [h, zero_mul]
      · rcases hs with hs | hs <;> rw [(hs w hw).2 h, mul_zero]
    · rw [(Lam_zero cs χ (h0 w hw fun h => hne (by rw [h]))).2, mul_zero]
  · intro h; exact absurd hz h

theorem tau_eq {β : B →₀ ℝ} {m T : ℤ} (h1 : T ≤ time χ β m) (h2 : time χ β m ≤ T + χ.order + 1) : ((levIdx χ β : ℤ) - T) % ((χ.order : ℤ) + 2) = time χ β m - T := by
  have e : (levIdx χ β : ℤ) - T = (time χ β m - T) + ((χ.order : ℤ) + 2) * (-m) := by unfold time; ring
  rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]

include hM in
theorem roots_eq {c : Finset (XiVtx B)} {b : B → B →₀ ℝ} (hb : Lists χ b) {g : W} {s : ℤ} (h : ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ b g s) :
    (c.filter fun v => v.half = true).image (fun v => v.vtx.root) = Finset.univ.image b := by
  classical
  ext β
  constructor
  · intro hβ
    obtain ⟨⟨o, w⟩, hv, rfl⟩ := Finset.mem_image.1 hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    change o = true at h2
    subst h2
    obtain ⟨i, m, -, -, rfl⟩ := (h w).1 h1
    exact Finset.mem_image_of_mem b (Finset.mem_univ i)
  · intro hβ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hβ
    obtain ⟨m, w1, w2⟩ := winnum cs χ hM hb s i
    exact Finset.mem_image.2 ⟨⟨true, cls (b i) m (ρ g (lft χ m (xv χ (b i))))⟩, Finset.mem_filter.2 ⟨(h _).2 ⟨i, m, w1, w2, rfl⟩, rfl⟩, rfl⟩

end PartX5

section PartX6
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 11. The descent: the minimal angle -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

/-- the vertex of the lift `N e` of the label `b e` in the second copy -/
noncomputable def vS (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B → B →₀ ℝ) (N : B → ℤ) (g : W) (e : B) : XiVtx B :=
  ⟨true, cls (b e) (N e) (F16.CoxeterSystem.geometricRepresentation cs g (lft χ (N e) (xv χ (b e))))⟩

open Classical in
/-- the vertices of the lifts with a coefficient that is not 0 -/
noncomputable def SS (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : B → B →₀ ℝ) (N : B → ℤ) (κ : B → ℝ) (g : W) : Finset (XiVtx B) :=
  (Finset.univ.filter fun e => κ e ≠ 0).image (vS cs χ b N g)

theorem mem_SS {b : B → B →₀ ℝ} {N : B → ℤ} {κ : B → ℝ} {g : W} {v : XiVtx B} : v ∈ SS cs χ b N κ g ↔ ∃ e, κ e ≠ 0 ∧ vS cs χ b N g e = v := by
  classical
  unfold SS; simp

theorem vS_ne {b : B → B →₀ ℝ} (hb : Lists χ b) {N N' : B → ℤ} {g g' : W} {e e' : B} (h : e ≠ e') : vS cs χ b N g e ≠ vS cs χ b N' g' e' := fun h' => h (hb.1 (congrArg (fun v : XiVtx B => v.vtx.root) h'))

/-- the vector of `Y` is a combination of the vectors of the lifts -/
theorem ip_Y {b b' : B → B →₀ ℝ} {i0 : B} {q : ℤ} {κ : B → ℝ} {N : B → ℤ} (hl : lft χ q (xv χ (b' i0)) = ∑ e, κ e • lft χ (N e) (xv χ (b e))) (g : W) (ν : B →₀ ℝ) :
    ip M (ρ g (lft χ q (xv χ (b' i0)))) ν = ∑ e, κ e * ip M (ρ g (lft χ (N e) (xv χ (b e)))) ν := by
  rw [hl, map_sum, ← ipl_sum]; congr 1; exact Finset.sum_congr rfl fun e _ => map_smul _ _ _

include hω hM hk in
theorem key1 {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) {L0 : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} {c0 c0' : Finset (XiVtx B)} {b b' : B → B →₀ ℝ} {i0 : B} {p q : ℤ} {g : W}
    (hL0 : ∀ z, L0 z ≤ f z) (t0 : ∀ v ∈ c0, L0 (xiRay χ k v) = f (xiRay χ k v)) (t0' : ∀ v ∈ c0', L0 (xiRay χ k v) = f (xiRay χ k v)) (hG : Geo cs χ ω k c0 c0' b b' i0 p q g)
    (hmin : ∀ m, Cand cs χ ω k f m → time χ (b' i0) q - time χ (b i0) p ≤ m) {κ : B → ℝ} {N : B → ℤ} (hκ : κ i0 < 0) (n0 : N i0 = p)
    (rng : ∀ e, e ≠ i0 → κ e ≠ 0 → time χ (b i0) p < time χ (b e) (N e) ∧ time χ (b e) (N e) < time χ (b' i0) q) (hsum : lft χ q (b' i0) = ∑ e, κ e • lft χ (N e) (b e))
    {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) (hSc : SS cs χ b N κ g ⊆ c) {α : XiVtx B → ℝ}
    (e : xiRay χ k ⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩ = ∑ v ∈ c, α v • xiRay χ k v) (hα : ∀ v ∈ c, v ∉ SS cs χ b N κ g → 0 ≤ α v) :
    ∃ c' b1 b1' i1 g1, Geo cs χ ω k c c' b1 b1' i1 p q g1 ∧ b1 i1 = b i0 ∧ b1' i1 = b' i0 := by
  classical
  have hord := χ.order.cast_nonneg (α := ℤ)
  have hG' := hG
  obtain ⟨⟨hc0, hc0'⟩, ⟨hb, hb'⟩, ⟨hE, hx⟩, ⟨h1, h2⟩, f0, f0'⟩ := hG
  obtain ⟨⟨g1, g2⟩, -⟩ := exp1 cs χ hM hb hb' hE hx h1 h2
  have hl := xexp cs χ hM hsum
  subst n0
  have hxS : vS cs χ b N g i0 ∈ SS cs χ b N κ g := (mem_SS cs χ).2 ⟨i0, hκ.ne, rfl⟩
  obtain ⟨c', b1, b1', i1, P, Q, g3, ν, hu, h0, her, hnc', hor⟩ := wallform cs χ hM hω hk hc (hSc hxS)
  have hip : ip M (ρ g (lft χ q (xv χ (b' i0)))) ν = κ i0 := by
    rw [ip_Y cs χ hl, Finset.sum_eq_single i0]
    · rw [hu, mul_one]
    · intro e _ he
      by_cases h : κ e = 0
      · rw [h, zero_mul]
      · rw [ip_neg1' (h0 _ (hSc ((mem_SS cs χ).2 ⟨e, h, rfl⟩)) fun h' => he (hb.1 (congrArg CPFVtx.root h'))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΛ : Lam M ((time χ (b i0) (N i0) + 1 : ℤ) * VIII93U.ang χ) ν (xiRay χ k ⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩) < 0 := by
    rw [ray_cls cs χ hM hk (mem_ap cs χ hb' i0), Lam_zL, hip]
    refine mul_neg_of_pos_of_neg (sinp cs χ ?_ ?_) hκ <;> simp only [if_true] <;> linarith
  rcases hor with ⟨hGeo, hb1, hP, -⟩ | ⟨-, -, hB⟩
  swap
  · exfalso
    refine absurd hΛ (not_lt.2 ?_)
    rw [e, map_sum]
    refine Finset.sum_nonneg fun v hv => ?_
    rw [map_smul, smul_eq_mul]
    obtain ⟨o, w⟩ := v
    cases o
    · refine mul_nonneg (hα _ hv fun h => ?_) (hB w hv).1
      obtain ⟨e', -, h'⟩ := (mem_SS cs χ).1 h
      exact absurd (congrArg XiVtx.half h') (by simp [vS])
    · by_cases hw : w = cls (b i0) (N i0) (ρ g (lft χ (N i0) (xv χ (b i0))))
      · rw [hw, ray_cls cs χ hM hk (mem_ap cs χ hb i0), Lam_zL]; simp
      · rw [(Lam_zero cs χ (h0 w hv hw)).1, mul_zero]
  subst hP
  have hGeo' := hGeo
  obtain ⟨⟨-, hc'⟩, ⟨hb1l, hb1l'⟩, ⟨hE1, hx1⟩, ⟨k1, k2⟩, ft, ft'⟩ := hGeo
  have hSc0 : SS cs χ b N κ g ⊆ c0 := fun v hv => by
    obtain ⟨e, he, rfl⟩ := (mem_SS cs χ).1 hv
    refine (f0 _).2 ⟨e, N e, ?_, ?_, rfl⟩ <;> by_cases h : e = i0
    · rw [h]
    · exact (rng e h he).1.le
    · rw [h]; linarith
    · linarith [(rng e h he).2]
  have hF := FANTIGHT.fan hω hM hk
  have hxy : ({vS cs χ b N g i0, ⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩} : Finset (XiVtx B)) ∉ Xi cs χ ω k := fun h => by
    obtain ⟨c2, hc2, h3⟩ := facet_cover cs χ hF _ h
    exact geo_ne cs χ hM hb hb' hE hx hc2 (h3 (Finset.mem_insert_self _ _)) (h3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) rfl rfl
  have hy0 : (⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩ : XiVtx B) ∈ c0' := (f0' _).2 ⟨i0, q, h1, by linarith, rfl⟩
  have hSy : insert (⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩ : XiVtx B) ((SS cs χ b N κ g).erase (vS cs χ b N g i0)) ∈ Xi cs χ ω k := by
    refine hF.1.2 c0' (Finset.mem_filter.1 hc0').1 _ (Finset.insert_subset hy0 fun v hv => ?_)
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    obtain ⟨e, he, rfl⟩ := (mem_SS cs χ).1 hv2
    have hei : e ≠ i0 := fun h => hv1 (by rw [h])
    refine (f0' _).2 ⟨e, N e, ?_, ?_, ?_⟩
    · rw [← hE e hei]; exact (rng e hei he).1.le
    · rw [← hE e hei]; linarith [(rng e hei he).2]
    · rw [← hE e hei]
  obtain ⟨L, q1, q2, q3, -⟩ := flat cs χ hM hω hk hf hs hc hc' hSc hxS her hxy hSy (fun v hv => t0 v (hSc0 hv)) hL0 (t0' _ hy0) e hα
  have hδ := hmin _ ⟨L, c, c', b1, b1', i1, _, Q, g3, q1, q2, q3, hGeo', rfl⟩
  rw [hb1] at hδ k1 k2
  obtain ⟨⟨d1, d2⟩, -⟩ := exp1 cs χ hM hb1l hb1l' hE1 hx1 (by rw [hb1]; exact k1) (by rw [hb1]; exact k2)
  rw [hb1] at d1 d2
  have ht : time χ (b i0) (N i0 + 1) = time χ (b i0) (N i0) + (χ.order + 2) := time_succ cs χ _ _
  obtain ⟨⟨d3, d4⟩, κ1, N1, hκ1, n1, -, rng1, hsum1⟩ := exp1 cs χ hM hb1l' hb1l (fun e he => (hE1 e he).symm) hx1.symm (p := Q) (q := N i0 + 1) (by rw [hb1, ht]; linarith) (by rw [hb1, ht]; linarith)
  have hval := exp1_val cs χ hM hb1l' (by rw [hb1, ht]; linarith) d4 n1 rng1 hsum1
  rw [hb1] at hval
  have hplus : lft χ (q + 1) (xv χ (b' i0)) = ∑ e, κ e • lft χ (N e + 1) (xv χ (b e)) := by
    rw [add_comm q 1, lft_add, hl, lft_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [← lft_add, add_comm]
  have hpair : ip M (lft χ (q + 1) (xv χ (b' i0))) (lft χ Q (b1' i1)) = κ i0 * κ1 i1 := by
    rw [hplus, ipl_sum, Finset.sum_eq_single i0]
    · rw [hval]
    · intro e _ he
      by_cases h : κ e = 0
      · rw [h, zero_mul]
      · obtain ⟨j, m, -, -, e5⟩ := (ft _).1 (hSc ((mem_SS cs χ).2 ⟨e, h, rfl⟩))
        have e6 : b e = b1 j := congrArg CPFVtx.root e5
        have hj : j ≠ i1 := fun h' => he (hb.1 (by rw [e6, h', hb1]))
        have e7 : b e = b1' j := e6.trans (hE1 j hj)
        have r1 := rng e he h
        have r2 : time χ (b e) (N e + 1) = time χ (b e) (N e) + (χ.order + 2) := time_succ cs χ _ _
        rw [e7] at r1 r2 ⊢
        rw [cz cs χ hM hb1l' (by rw [r2]; linarith) (by rw [r2]; linarith), ite_eq_right hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpos : 0 < κ i0 * κ1 i1 := mul_pos_of_neg_of_neg hκ hκ1
  have ht2 : time χ (b' i0) (q + 1) = time χ (b' i0) q + (χ.order + 2) := time_succ cs χ _ _
  have hteq : time χ (b' i0) q = time χ (b1' i1) Q := by
    by_contra hne
    have hlt : time χ (b' i0) q < time χ (b1' i1) Q := lt_of_le_of_ne (by linarith) hne
    have := dl_neg cs χ hM (mem_ap cs χ hb' i0) (mem_ap cs χ hb1l' i1) (m := q + 1) (n := Q) (by rw [ht2]; linarith [Int.add_one_le_iff.2 hlt]) (by rw [ht2]; linarith)
    linarith
  obtain ⟨hqQ, hne⟩ := same cs χ hM (mem_ap cs χ hb' i0) (mem_ap cs χ hb1l' i1) hteq
  subst hqQ
  refine ⟨c', b1, b1', i1, g3, hGeo', hb1, ?_⟩
  by_contra h
  rw [hne (Ne.symm h)] at hpair
  linarith

end PartX6

section PartX7
open F1 F16 F74 FANCHAR FANTRUNC FANCUTF FANTWO SGAL SGAL.Gal
open FANPAIRS FANPOLY FANREAL
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ## Part 12. No flat wall -/

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

/-- the two lists of labels of a wall form, in the order of `c`, `c2` -/
theorem two_lists {c c2 : Finset (XiVtx B)} {b b' : B → B →₀ ℝ} {i0 : B} {P Q : ℤ} {g : W} {β : B →₀ ℝ}
    (h : (Geo cs χ ω k c c2 b b' i0 P Q g ∧ b i0 = β) ∨ (Geo cs χ ω k c2 c b b' i0 P Q g ∧ b' i0 = β)) :
    ∃ (B1 B2 : B → B →₀ ℝ) (s : ℤ), Lists χ B1 ∧ Lists χ B2 ∧ (∀ e, e ≠ i0 → B1 e = B2 e) ∧ B1 i0 ≠ B2 i0 ∧ B1 i0 = β ∧ c2 ∈ facets (Xi cs χ ω k) ∧
      (∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ B1 g s) ∧ ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c2 ↔ w ∈ vset χ B2 g s := by
  rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, -, h7, h8⟩, h9⟩ | ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, -, h7, h8⟩, h9⟩
  · exact ⟨b, b', _, h3, h4, h5, h6, h9, h2, h7, h8⟩
  · exact ⟨b', b, _, h4, h3, fun e he => (h5 e he).symm, h6.symm, h9, h1, h8, h7⟩

open Classical in
/-- the sum of the times of the labels of the second copy after `T` -/
noncomputable def Th (χ : Bicolouring cs) (T : ℤ) (c : Finset (XiVtx B)) : ℤ :=
  ∑ β ∈ (c.filter fun v => v.half = true).image (fun v => v.vtx.root), (((levIdx χ β : ℤ) - T) % ((χ.order : ℤ) + 2))

include hM in
theorem Th_eq {c : Finset (XiVtx B)} {b : B → B →₀ ℝ} (hb : Lists χ b) {g : W} {s T : ℤ} (h : ∀ w, (⟨true, w⟩ : XiVtx B) ∈ c ↔ w ∈ vset χ b g s) :
    Th cs χ T c = ∑ j, (((levIdx χ (b j) : ℤ) - T) % ((χ.order : ℤ) + 2)) := by
  classical
  have := roots_eq cs χ hM hb h
  unfold Th
  rw [← Finset.sum_image (s := Finset.univ) (g := b) (f := fun β => (((levIdx χ β : ℤ) - T) % ((χ.order : ℤ) + 2))) fun x _ y _ h => hb.1 h, ← this]

set_option maxHeartbeats 1600000 in
include hω hM hk in
/-- **no flat wall**: if a flat wall has an angle at least 3, then there is no flat wall -/
theorem no_cand {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) (h3 : ∀ n, Cand cs χ ω k f n → 3 ≤ n) (n : ℤ) : ¬ Cand cs χ ω k f n := by
  classical
  intro hn
  have hord := χ.order.cast_nonneg (α := ℤ)
  obtain ⟨n0, hC, hmin⟩ := Int.exists_least_of_bdd ⟨3, h3⟩ ⟨n, hn⟩
  have h3' := h3 _ hC
  obtain ⟨L0, c0, c0', b, b', i0, p, q, g, hL0, t0, t0', hG, hnn⟩ := hC
  subst hnn
  have hG' := hG
  obtain ⟨⟨hc0, hc0'⟩, ⟨hb, hb'⟩, ⟨hE, hx⟩, ⟨h1, h2⟩, f0, f0'⟩ := hG
  obtain ⟨⟨g1, g2⟩, κ, N, hκ, nn0, -, rng, hsum⟩ := exp1 cs χ hM hb hb' hE hx h1 h2
  have hl := xexp cs χ hM hsum
  have hSc0 : SS cs χ b N κ g ⊆ c0 := fun v hv => by
    obtain ⟨e, he, rfl⟩ := (mem_SS cs χ).1 hv
    refine (f0 _).2 ⟨e, N e, ?_, ?_, rfl⟩ <;> by_cases h : e = i0
    · rw [h, nn0]
    · exact (rng e h he).1.le
    · rw [h, nn0]; linarith
    · linarith [(rng e h he).2]
  have hF := FANTIGHT.fan hω hM hk
  let y : XiVtx B := ⟨true, cls (b' i0) q (ρ g (lft χ q (xv χ (b' i0))))⟩
  let Good : Finset (XiVtx B) → Prop := fun c => SS cs χ b N κ g ⊆ c ∧ ∃ α : XiVtx B → ℝ, xiRay χ k y = ∑ v ∈ c, α v • xiRay χ k v ∧ ∀ v ∈ c, v ∉ SS cs χ b N κ g → 0 ≤ α v
  obtain ⟨cc, hcc, hgood⟩ := cover cs χ hM hω hk (hF.1.2 c0 (Finset.mem_filter.1 hc0).1 _ hSc0) (xiRay χ k y)
  obtain ⟨c, hcG, hcmin⟩ := Finset.exists_min_image ((facets (Xi cs χ ω k)).filter Good) (Th cs χ (time χ (b' i0) q)) ⟨cc, Finset.mem_filter.2 ⟨hcc, hgood⟩⟩
  obtain ⟨hc, hSc, α, e, hα⟩ := Finset.mem_filter.1 hcG
  have KEY := fun {c : Finset (XiVtx B)} (hc : c ∈ facets (Xi cs χ ω k)) (hSc : SS cs χ b N κ g ⊆ c) {α : XiVtx B → ℝ} e hα =>
    key1 cs χ hM hω hk hf hs hL0 t0 t0' hG' hmin hκ nn0 rng hsum hc hSc (α := α) e hα
  obtain ⟨c', b1, b1', i1, g3, hGeo, hb1, hb1'⟩ := KEY hc hSc e hα
  obtain ⟨-, ⟨hb1l, hb1l'⟩, ⟨hE1, hx1⟩, -, ft, -⟩ := hGeo
  have ht : time χ (b1 i1) (p + 1) = time χ (b i0) p + (χ.order + 2) := by rw [hb1]; exact time_succ cs χ _ _
  obtain ⟨⟨d3, d4⟩, κ1, N1, hκ1, n1, win1, rng1, hsum1⟩ := exp1 cs χ hM hb1l' hb1l (fun e he => (hE1 e he).symm) hx1.symm (p := q) (q := p + 1) (by rw [ht, hb1']; linarith) (by rw [ht, hb1']; linarith)
  rw [ht] at d3 d4 win1 rng1
  rw [hb1'] at d3 d4 rng1
  have claim : ∀ e, e ≠ i1 → κ1 e ≤ 0 := by
    intro e2 he2
    by_contra hpos
    have hpos := not_le.1 hpos
    obtain ⟨r1, r2⟩ := rng1 e2 he2 hpos.ne'
    have e12 := hE1 e2 he2
    rw [← e12] at r1 r2
    -- the vertex `z`
    have hz : (⟨true, cls (b1 e2) (N1 e2) (ρ g3 (lft χ (N1 e2) (xv χ (b1 e2))))⟩ : XiVtx B) ∈ c := (ft _).2 ⟨e2, N1 e2, by rw [hb1]; linarith, by rw [hb1]; linarith, rfl⟩
    have hzS : (⟨true, cls (b1 e2) (N1 e2) (ρ g3 (lft χ (N1 e2) (xv χ (b1 e2))))⟩ : XiVtx B) ∉ SS cs χ b N κ g := fun h => by
      obtain ⟨e', he', h'⟩ := (mem_SS cs χ).1 h
      have e4 : b e' = b1 e2 := congrArg (fun v : XiVtx B => v.vtx.root) h'
      by_cases h5 : e' = i0
      · exact he2 (hb1l.1 (by rw [← e4, h5, hb1]))
      · have r3 := rng e' h5 he'
        have r4 := time_inj cs χ (v := b1 e2) (s := time χ (b i0) p) (m := N e') (m' := N1 e2) (by rw [← e4]; exact r3.1.le) (by rw [← e4]; linarith) (by linarith) (by linarith)
        rw [e4, r4] at r3
        linarith [r3.2]
    obtain ⟨c2, B0, B0', i2, P, Q, g2, ν, hu, h0, her, hnc2, hor⟩ := wallform cs χ hM hω hk hc hz
    -- the coordinate of `z` is 0
    have hipy : ip M (ρ g (lft χ q (xv χ (b' i0)))) ν = 0 := by
      rw [ip_Y cs χ hl]
      refine Finset.sum_eq_zero fun e' _ => ?_
      by_cases h : κ e' = 0
      · rw [h, zero_mul]
      · have hm := (mem_SS cs χ (b := b) (N := N) (κ := κ) (g := g)).2 ⟨e', h, rfl⟩
        rw [ip_neg1' (h0 _ (hSc hm) fun h' => hzS (by rw [← h']; exact hm)), mul_zero]
    have hαz : α ⟨true, cls (b1 e2) (N1 e2) (ρ g3 (lft χ (N1 e2) (xv χ (b1 e2))))⟩ = 0 := by
      refine wall_zero cs χ hz h0 (o := true) (y := y.vtx) (x := (time χ (b1 e2) (N1 e2) + 1 : ℤ) * VIII93U.ang χ) (ip_neg1 _ _ _ hipy) e (fun w hw => hα _ hw fun h => ?_) ?_ ?_ ?_
      · obtain ⟨e', -, h'⟩ := (mem_SS cs χ).1 h
        exact absurd (congrArg XiVtx.half h') (by simp [vS])
      · rw [ray_cls cs χ hM hk (mem_ap cs χ hb1l e2), Lam_zL]; simp
      · rw [ray_cls cs χ hM hk (mem_ap cs χ hb1l e2), Lac_zL, hu]; simp
      · rcases hor with ⟨-, -, -, hA⟩ | ⟨-, -, hB⟩
        · exact Or.inl hA
        · exact Or.inr hB
    obtain ⟨B1, B2, s2, l1, l2, lE, lx, lz, hc2, fc, fc2⟩ := two_lists cs χ (c := c) (c2 := c2) (β := b1 e2) (hor.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
    have hSc2 : SS cs χ b N κ g ⊆ c2 := fun v hv => her (Finset.mem_erase.2 ⟨fun h => hzS (by rw [← h]; exact hv), hSc hv⟩)
    have hsum2 : xiRay χ k y = ∑ v ∈ c2, (if v ∈ c then α v else 0) • xiRay χ k v := by
      rw [e, ← Finset.add_sum_erase _ _ hz, hαz, zero_smul, zero_add]
      refine Eq.trans ?_ (Finset.sum_subset her fun v hv hn => ?_)
      · exact Finset.sum_congr rfl fun v hv => by rw [if_pos (Finset.mem_of_mem_erase hv)]
      · rw [if_neg fun h => hn (Finset.mem_erase.2 ⟨fun h' => hnc2 (by rw [← h']; exact hv), h⟩), zero_smul]
    have hα2 : ∀ v ∈ c2, v ∉ SS cs χ b N κ g → 0 ≤ if v ∈ c then α v else 0 := fun v _ hvS => by
      split_ifs with h
      · exact hα v h hvS
      · exact le_rfl
    have hTh := hcmin c2 (Finset.mem_filter.2 ⟨hc2, hSc2, _, hsum2, hα2⟩)
    rw [Th_eq cs χ hM l1 fc, Th_eq cs χ hM l2 fc2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i2), ← Finset.add_sum_erase _ (fun j => (((levIdx χ (B2 j) : ℤ) - time χ (b' i0) q) % ((χ.order : ℤ) + 2))) (Finset.mem_univ i2),
      Finset.sum_congr rfl fun j hj => by rw [lE j (Finset.ne_of_mem_erase hj)], add_le_add_iff_right] at hTh
    obtain ⟨w, w1, w2⟩ := winnum cs χ hM l2 (time χ (b' i0) q) i2
    rw [tau_eq cs χ w1 w2, lz, tau_eq cs χ (m := N1 e2) (by linarith) (by linarith)] at hTh
    obtain ⟨⟨u1, u2⟩, κ2, N2, hκ2, n2, -, rng2, hsum2'⟩ := exp1 cs χ hM l1 l2 lE lx (p := N1 e2) (q := w) (by rw [lz]; linarith) (by rw [lz]; linarith)
    have hval2 := exp1_val cs χ hM l1 (by rw [lz]; linarith) u2 n2 rng2 hsum2'
    rw [lz] at hval2 u1 u2
    -- the cluster of `Y` and of the new label
    obtain ⟨c2', b3, b3', i3, g4, hGeo3, hb3, hb3'⟩ := KEY hc2 hSc2 hsum2 hα2
    obtain ⟨-, ⟨hb3l, hb3l'⟩, ⟨hE3, hx3⟩, -, ft3, -⟩ := hGeo3
    have img : Finset.univ.image B2 = Finset.univ.image b3 := (roots_eq cs χ hM l2 fc2).symm.trans (roots_eq cs χ hM hb3l ft3)
    have img1 : Finset.univ.image B1 = Finset.univ.image b1 := (roots_eq cs χ hM l1 fc).symm.trans (roots_eq cs χ hM hb1l ft)
    have lab1 : ∀ j, j ≠ e2 → ∃ j', j' ≠ i2 ∧ b1 j = B2 j' := fun j hj => by
      obtain ⟨j', -, h'⟩ := Finset.mem_image.1 (img1 ▸ Finset.mem_image_of_mem b1 (Finset.mem_univ j))
      have hj' : j' ≠ i2 := fun h => hj (hb1l.1 (by rw [← h', h, lz]))
      exact ⟨j', hj', by rw [← h', lE j' hj']⟩
    have lab2 : ∀ j', ∃ j3, B2 j' = b3 j3 := fun j' => by
      obtain ⟨j3, -, h'⟩ := Finset.mem_image.1 (img ▸ Finset.mem_image_of_mem B2 (Finset.mem_univ j'))
      exact ⟨j3, h'.symm⟩
    obtain ⟨jz, hjz⟩ := lab2 i2
    have hjz3 : jz ≠ i3 := fun h => by
      obtain ⟨j', hj', h'⟩ := lab1 i1 (Ne.symm he2)
      exact hj' (l2.1 (by rw [← h', hb1, hjz, h, hb3]))
    have hjz' : B2 i2 = b3' jz := hjz.trans (hE3 jz hjz3)
    have others : ∀ j, j ≠ e2 → ∃ j', j' ≠ jz ∧ b1' j = b3' j' := fun j hj => by
      by_cases hj1 : j = i1
      · exact ⟨i3, Ne.symm hjz3, by rw [hj1, hb1', hb3']⟩
      · obtain ⟨j', hj', h'⟩ := lab1 j hj
        obtain ⟨j3, h''⟩ := lab2 j'
        have hn3 : j3 ≠ i3 := fun h => hj1 (hb1l.1 (by rw [h', h'', h, hb3, hb1]))
        refine ⟨j3, fun h => hj' (l2.1 (by rw [h'', h, hjz])), ?_⟩
        rw [← hE1 j hj1, h', h'', hE3 j3 hn3]
    have lowT : ∀ j, κ1 j ≠ 0 → time χ (b' i0) q ≤ time χ (b1' j) (N1 j) := fun j hj => by
      by_cases hj1 : j = i1
      · rw [hj1, n1, hb1']
      · exact (rng1 j hj1 hj).1.le
    have zer : ∀ j, j ≠ e2 → κ1 j ≠ 0 → time χ (b1' j) (N1 j) ≤ time χ (B2 i2) w → ip M (lft χ (N1 j) (b1' j)) (lft χ w (xv χ (B2 i2))) = 0 := fun j hj hk1 hle => by
      obtain ⟨j', hj', h'⟩ := others j hj
      have := lowT j hk1
      rw [ip_symm]
      rw [h', hjz'] at hle ⊢
      rw [h'] at this
      rw [hjz'] at w2
      rw [cz cs χ hM hb3l' hle (by linarith), ite_eq_right (Ne.symm hj')]
    have hzz : ip M (lft χ (N1 e2) (b1' e2)) (lft χ w (xv χ (B2 i2))) = κ2 i2 := by rw [ip_symm, ← e12, hval2]
    have hneg : κ1 e2 * κ2 i2 < 0 := mul_neg_of_pos_of_neg hpos hκ2
    by_cases hw : time χ (B2 i2) w < time χ (b1 i1) (p + 1)
    · have T := (FANTRUNC.unitProof_FANTRUNC B W M cs hM χ b1' hb1l' (b1 i1) (mem_ap cs χ hb1l i1) (B2 i2) (mem_ap cs χ l2 i2) (p + 1) w (by linarith) (by rw [ht]; linarith) N1 κ1
        (fun i => by rw [ht]; exact win1 i) hsum1).2.1
      rw [Finset.sum_eq_single e2] at T
      · rw [if_pos (by rw [← e12]; linarith), hzz] at T; linarith
      · intro j _ hj
        split_ifs with h
        · by_cases hk1 : κ1 j = 0
          · rw [hk1, zero_mul]
          · rw [zer j hj hk1 h.le, mul_zero]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hw := not_lt.1 hw
      have T : ip M (lft χ (p + 1) (b1 i1)) (lft χ w (xv χ (B2 i2))) = κ1 e2 * κ2 i2 := by
        rw [hsum1, ipl_sum, Finset.sum_eq_single e2]
        · rw [hzz]
        · intro j _ hj
          by_cases hk1 : κ1 j = 0
          · rw [hk1, zero_mul]
          · rw [zer j hj hk1 ?_, mul_zero]
            rw [ht] at hw
            by_cases hj1 : j = i1
            · rw [hj1, n1, hb1']; linarith
            · linarith [(rng1 j hj1 hk1).2]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [ip_symm, show b1 i1 = b3 i3 by rw [hb1, hb3], hjz, cz cs χ hM hb3l (by rw [hb3, ← hb1, ← hjz]; exact hw) (by rw [hb3, ← hjz, ← hb1, ht]; linarith), ite_eq_right hjz3] at T
      linarith
  -- the pairing with the vector of `Y`
  have fin1 : 0 ≤ ip M (lft χ q (xv χ (b' i0))) (lft χ (p + 1) (b1 i1)) := dl_pos cs χ hM (mem_ap cs χ hb' i0) (mem_ap cs χ hb1l i1) (by rw [ht]; linarith) (by rw [ht]; linarith)
  have fin2 : ip M (lft χ q (xv χ (b' i0))) (lft χ (p + 1) (b1 i1)) ≤ κ1 i1 := by
    rw [ip_symm, hsum1, ipl_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
    have a1 : ip M (lft χ (N1 i1) (b1' i1)) (lft χ q (xv χ (b' i0))) = 1 := by
      rw [ip_symm, n1, ← hb1', cz cs χ hM hb1l' le_rfl (by linarith), ite_eq_left rfl]
    rw [a1, mul_one]
    refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj => ?_)
    have hj1 := Finset.ne_of_mem_erase hj
    by_cases hk1 : κ1 j = 0
    · rw [hk1, zero_mul]
    · obtain ⟨r1, r2⟩ := rng1 j hj1 hk1
      refine mul_nonpos_of_nonpos_of_nonneg (claim j hj1) ?_
      rw [ip_symm]
      exact dl_pos cs χ hM (mem_ap cs χ hb' i0) (mem_ap cs χ hb1l' j) r1.le (by linarith)
  linarith

end PartX7

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO Matrix
open FANROWCERT (ray car rr IsRowMatrix IsHeight Below RayOf Excluded O1Pair O1)
open FANTIGHT (Ug Vh vs CondE HBound Common)
open FANTHM2 (Mid ConvexHeight)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartA
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Part 1. The numbers `V_n(2c)`, `U_n(2c)` and the bounds for `V_n(Γ) H`, `U_n(Γ) H` -/

/-- `U_(n-1)(2 cos θ) = sin (n θ) / sin θ` -/
noncomputable def us (θ : ℝ) (n : ℕ) : ℝ := Real.sin ((n : ℝ) * θ) / Real.sin θ

theorem us_zero (θ : ℝ) : us θ 0 = 0 := by unfold us; simp

theorem us_one {θ : ℝ} (h : Real.sin θ ≠ 0) : us θ 1 = 1 := by unfold us; rw [Nat.cast_one, one_mul, div_self h]

theorem vs_us (θ : ℝ) (n : ℕ) : vs θ n = us θ (n + 1) - us θ n := by unfold FANTIGHT.vs us; push_cast; rw [sub_div]

theorem us_rec (θ : ℝ) (n : ℕ) : us θ (n + 2) = 2 * Real.cos θ * us θ (n + 1) - us θ n := by
  have h1 := Real.sin_add (((n : ℝ) + 1) * θ) θ
  have h2 := Real.sin_sub (((n : ℝ) + 1) * θ) θ
  rw [show ((n : ℝ) + 1) * θ + θ = ((n : ℝ) + 2) * θ by ring] at h1
  rw [show ((n : ℝ) + 1) * θ - θ = (n : ℝ) * θ by ring] at h2
  unfold us; push_cast
  rw [h1, h2]; ring

theorem us_inv {θ : ℝ} (h : Real.sin θ ≠ 0) (n : ℕ) : us θ (n + 1) ^ 2 + us θ n ^ 2 - 2 * Real.cos θ * us θ n * us θ (n + 1) = 1 := by
  induction n with
  | zero => rw [us_zero, zero_add, us_one h]; ring
  | succ n ih => rw [us_rec]; linear_combination ih

/-- the first part of (0.2) -/
theorem id_A {θ : ℝ} (h : Real.sin θ ≠ 0) (q : ℕ) : vs θ q * vs θ q + 2 * (1 - Real.cos θ) * us θ (q + 1) * us θ q = 1 := by
  rw [vs_us]; linear_combination us_inv h q

/-- the second part of (0.2) -/
theorem id_B {θ : ℝ} (h : Real.sin θ ≠ 0) (p : ℕ) : vs θ (p + 2) * vs θ p + 2 * (1 - Real.cos θ) * us θ (p + 2) * us θ (p + 1) = 2 * Real.cos θ - 1 := by
  have h1 := us_rec θ (p + 1)
  have h2 := us_rec θ p
  rw [vs_us, vs_us, show p + 2 + 1 = p + 1 + 2 from rfl, h1, show p + 1 + 1 = p + 2 from rfl, h2]
  linear_combination (2 * Real.cos θ - 1) * us_inv h p

include hω hM in
theorem us_nn {n : ℕ} (hn : n ≤ χ.order + 2) : 0 ≤ us (ang χ) n := div_nonneg (FANTIGHT.sin_nn (χ := χ) hn) (FANTIGHT.sin_ang (χ := χ) hω hM).le

include hω hM in
theorem vs_nn {n : ℕ} (hn : 2 * n + 1 ≤ χ.order + 2) : 0 ≤ vs (ang χ) n := by
  have s0 := FANTIGHT.sin_ang (χ := χ) hω hM
  have ha := ang_pos χ
  have hL := ang_mul χ
  refine div_nonneg (sub_nonneg.2 ?_) s0.le
  have e : Real.sin (((n : ℝ) + 1) * ang χ) - Real.sin ((n : ℝ) * ang χ) = 2 * Real.sin (ang χ / 2) * Real.cos (((2 * n + 1 : ℝ) * ang χ) / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> ring_nf
  have hn' : (2 * n + 1 : ℝ) ≤ χ.order + 2 := by exact_mod_cast hn
  have h1 : (2 * n + 1 : ℝ) * ang χ ≤ Real.pi := by rw [← hL]; exact mul_le_mul_of_nonneg_right hn' ha.le
  have h2 : 0 ≤ (2 * n + 1 : ℝ) * ang χ := by positivity
  have h3 : ang χ ≤ Real.pi := by nlinarith [show (0 : ℝ) ≤ χ.order from Nat.cast_nonneg _]
  have a1 : 0 ≤ Real.sin (ang χ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have a2 : 0 ≤ Real.cos (((2 * n + 1 : ℝ) * ang χ) / 2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have : 0 ≤ Real.sin (((n : ℝ) + 1) * ang χ) - Real.sin ((n : ℝ) * ang χ) := by rw [e]; positivity
  linarith

/-- the closed form of (E): `Γ H ≤ 2 cos θ H` -/
def CondE' {cs : CoxeterSystem M W} (χ : Bicolouring cs) (H : B → ℝ) : Prop := ∀ i, (FANPERRON.Gam M *ᵥ H) i ≤ 2 * Real.cos (ang χ) * H i

include hω hM in
theorem V_le {H : B → ℝ} (hE : CondE' χ H) {n : ℕ} (hn : 2 * n ≤ χ.order + 3) (hn' : n ≤ χ.order) (l : B) : Vh M H n l ≤ vs (ang χ) n * H l := by
  have s0 := FANTIGHT.sin_ang (χ := χ) hω hM
  have hd := congrFun (FANTIGHT.Vh_diff (M := M) s0.ne' H n) l
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hd
  have : 0 ≤ ∑ a ∈ Finset.range n, (vs (ang χ) a • (Ug M (n - 1 - a) *ᵥ ((2 * Real.cos (ang χ)) • H - FANPERRON.Gam M *ᵥ H))) l := by
    refine Finset.sum_nonneg fun a ha => ?_
    have h1 := Finset.mem_range.1 ha
    rw [Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg (vs_nn hω hM (by omega)) (Finset.sum_nonneg fun j _ => mul_nonneg (FANTIGHT.Ug_nonneg hω hM χ (by omega) l j) ?_)
    exact sub_nonneg.2 (hE j)
  linarith

include hω hM in
theorem U_le {H : B → ℝ} (hE : CondE' χ H) {n : ℕ} (hn : 2 * n ≤ χ.order + 3) (hn' : n ≤ χ.order) (l : B) : (Ug M n *ᵥ H) l ≤ us (ang χ) (n + 1) * H l := by
  have s0 := FANTIGHT.sin_ang (χ := χ) hω hM
  induction n with
  | zero => rw [FANTIGHT.Ug_zero, Matrix.one_mulVec, zero_add, us_one s0.ne', one_mul]
  | succ n ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := V_le hω hM hE hn hn' l
    have h3 : Vh M H (n + 1) l = (Ug M (n + 1) *ᵥ H) l - (Ug M n *ᵥ H) l := rfl
    rw [vs_us] at h2
    linarith

theorem Gam_symm (i j : B) : FANPERRON.Gam M i j = FANPERRON.Gam M j i := by
  rw [FANTIGHT.Gam_app, FANTIGHT.Gam_app, F16.Glue.geometricForm_comm (M := M) (simpleRoot i)]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem Ug_symm (n : ℕ) : (Ug M n).transpose = Ug M n := by
  have g : (FANPERRON.Gam M).transpose = FANPERRON.Gam M := by ext i j; exact Gam_symm j i
  induction n using Nat.twoStepInduction with
  | zero => rw [FANTIGHT.Ug_zero, Matrix.transpose_one]
  | one => rw [FANTIGHT.Ug_one, g]
  | more n h1 h2 => rw [FANTIGHT.Ug_rec, Matrix.transpose_sub, Matrix.transpose_mul, h1, h2, g, FANTIGHT.Ug_comm]

theorem Ug_sym (n : ℕ) (i j : B) : Ug M n i j = Ug M n j i := by
  conv_lhs => rw [← Ug_symm (M := M) n]
  rfl

/-! ## Part 2. The linear function of a node `i` (the proof of Lemma 1) -/

/-- the root `sum_j H_j a_j` of the frame `t` -/
noncomputable def pv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (H : B → ℝ) (t : ℕ) : B →₀ ℝ := ∑ j, H j • rt cs χ (t, j)

/-- the function `λ` with `μ_t = F_t ν`, `μ_(t-1) = F_t s_i ν`, moved by `ζ^t` to the phase 0 -/
noncomputable def lam (cs : CoxeterSystem M W) (χ : Bicolouring cs) (H : B → ℝ) (t : ℕ) (i : B) (κ : ℝ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.coprod (F16.CoxeterMatrix.geometricForm M (pv cs χ H t))
    (F16.CoxeterMatrix.geometricForm M (((Real.cos (ang χ) - 1) / Real.sin (ang χ)) • pv cs χ H t + (κ / Real.sin (ang χ)) • rt cs χ (t, i)))

theorem lam_apply (H : B → ℝ) (t : ℕ) (i : B) (κ : ℝ) (n : ℤ) (v : B →₀ ℝ) : lam cs χ H t i κ (zL χ n v) =
    Real.cos (n * ang χ) * ⟪pv cs χ H t, v⟫ + Real.sin (n * ang χ) * ((Real.cos (ang χ) - 1) / Real.sin (ang χ) * ⟪pv cs χ H t, v⟫ + κ / Real.sin (ang χ) * ⟪rt cs χ (t, i), v⟫) := by
  unfold lam
  rw [zL_apply, LinearMap.coprod_apply]
  simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

include hω hM in
/-- (1.1) for the later phases -/
theorem lam_pos (H : B → ℝ) (t : ℕ) (i : B) (κ : ℝ) (m : ℕ) (v : B →₀ ℝ) : lam cs χ H t i κ (zL χ (m : ℤ) v) =
    vs (ang χ) m * ⟪pv cs χ H t, v⟫ + us (ang χ) m * κ * ⟪rt cs χ (t, i), v⟫ := by
  have s0 := (FANTIGHT.sin_ang (χ := χ) hω hM).ne'
  rw [lam_apply]
  unfold FANTIGHT.vs us
  have h1 := Real.sin_add ((m : ℝ) * ang χ) (ang χ)
  rw [show (m : ℝ) * ang χ + ang χ = ((m : ℝ) + 1) * ang χ by ring] at h1
  rw [h1]; push_cast; field_simp; ring

include hω hM in
/-- (1.1) for the earlier phases -/
theorem lam_neg (H : B → ℝ) (t : ℕ) (i : B) (κ : ℝ) (q : ℕ) (v : B →₀ ℝ) : lam cs χ H t i κ (zL χ (-((q : ℤ) + 1)) v) =
    vs (ang χ) q * ⟪pv cs χ H t, v⟫ - us (ang χ) (q + 1) * κ * ⟪rt cs χ (t, i), v⟫ := by
  have s0 := (FANTIGHT.sin_ang (χ := χ) hω hM).ne'
  rw [lam_apply]
  unfold FANTIGHT.vs us
  have h1 := Real.sin_sub (((q : ℝ) + 1) * ang χ) (ang χ)
  rw [show ((q : ℝ) + 1) * ang χ - ang χ = (q : ℝ) * ang χ by ring] at h1
  rw [h1]; push_cast
  rw [show (-((q : ℝ) + 1)) * ang χ = -(((q : ℝ) + 1) * ang χ) by ring, Real.cos_neg, Real.sin_neg]
  field_simp; ring

include hω in
/-- (1.2) for the earlier places, one entry -/
theorem ent_early {T q : ℕ} (hq : 1 ≤ q) {l : B} (hl : bit χ l = T % 2) (j : B) : ⟪rt cs χ (T + q, j), lv cs χ ω (T, l)⟫ = Ug M q l j - Ug M (q - 1) l j := by
  have hb := bit_le χ j
  rw [Ug_sym q l j, Ug_sym (q - 1) l j, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω q T l j hl, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (q - 1) T l j hl]
  by_cases h : bit χ j = (T + q) % 2
  · rw [if_pos h, if_neg (by omega), sub_zero]
  · rw [if_neg h, if_pos (by omega), zero_sub]
    have h1 := rt_flip cs χ hω (T + (q - 1)) (j := j) (by omega)
    rw [show T + (q - 1) + 1 = T + q by omega] at h1
    rw [h1, map_neg, LinearMap.neg_apply]

include hω in
/-- (1.2) for the later places, one entry -/
theorem ent_late {t p : ℕ} (ht : 1 ≤ t) {l : B} (hl : bit χ l = (t + p + 1) % 2) (j : B) :
    ⟪rt cs χ (t, j), lv cs χ ω (t + p + 1, l)⟫ = Ug M p l j - (if p = 0 then 0 else Ug M (p - 1) l j) := by
  have hb := bit_le χ j
  by_cases h : bit χ j = t % 2
  · rw [antisym cs χ hω (p := t) (q := t + p + 1) h hl]
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      have e : lv cs χ ω (t + 2, j) = lv cs χ ω (t + 0 + 1, j) := FANTIGHT.lv_next hω (q := t + 1) (by omega)
      rw [e, pr_same cs χ hω, if_pos rfl, FANTIGHT.Ug_zero, Matrix.one_apply, sub_zero]
      have : l ≠ j := by rintro rfl; omega
      rw [if_neg this, neg_zero]
    · rw [if_neg (by omega), FANTIGHT.Ug_place (cs := cs) (χ := χ) hω p t j l h, if_neg (by omega), zero_sub,
        FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (p - 1) (t + 2) j l (by omega), if_pos (by omega), show t + 2 + (p - 1) = t + p + 1 by omega]
  · have h1 := rt_flip cs χ hω (t - 1) (j := j) (by omega)
    rw [show t - 1 + 1 = t by omega] at h1
    rw [h1, map_neg, LinearMap.neg_apply, antisym cs χ hω (p := t - 1) (q := t + p + 1) (by omega) hl, neg_neg, show t - 1 + 2 = t + 1 by omega,
      FANTIGHT.Ug_place (cs := cs) (χ := χ) hω p (t + 1) j l (by omega), if_pos (by omega), show t + 1 + p = t + p + 1 by omega]
    split_ifs with h0
    · rw [sub_zero]
    · rw [FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (p - 1) (t + 1) j l (by omega), if_neg (by omega), sub_zero]

theorem pv_form (H : B → ℝ) (t : ℕ) (v : B →₀ ℝ) : ⟪pv cs χ H t, v⟫ = ∑ j, H j * ⟪rt cs χ (t, j), v⟫ := by
  unfold pv; simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

include hω in
theorem pv_early (H : B → ℝ) {T q : ℕ} {l : B} (hl : bit χ l = T % 2) : ⟪pv cs χ H (T + (q + 1)), lv cs χ ω (T, l)⟫ = Vh M H (q + 1) l := by
  rw [pv_form, Finset.sum_congr rfl fun j _ => by rw [ent_early hω (Nat.succ_pos q) hl j]]
  show _ = ∑ j, Ug M (q + 1) l j * H j - ∑ j, Ug M q l j * H j
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_one]; ring

include hω in
theorem pv_late (H : B → ℝ) {t p : ℕ} (ht : 1 ≤ t) {l : B} (hl : bit χ l = (t + p + 1) % 2) : ⟪pv cs χ H t, lv cs χ ω (t + p + 1, l)⟫ = Vh M H p l := by
  rw [pv_form, Finset.sum_congr rfl fun j _ => by rw [ent_late hω ht hl j]]
  cases p with
  | zero =>
    simp only [if_true, sub_zero, FANTIGHT.Ug_zero, Matrix.one_apply]
    show _ = H l
    simp
  | succ p =>
    show _ = ∑ j, Ug M (p + 1) l j * H j - ∑ j, Ug M p l j * H j
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [if_neg (Nat.succ_ne_zero p), Nat.succ_sub_one]; ring

include hω in
theorem pv_same (H : B → ℝ) (t : ℕ) (j : B) : ⟪pv cs χ H t, lv cs χ ω (t, j)⟫ = H j := by
  rw [pv_form, Finset.sum_congr rfl fun l _ => by rw [pr_same cs χ hω]]
  simp

theorem zL_congr {a b : ℤ} (h : a = b) (v : B →₀ ℝ) : zL χ a v = zL χ b v := by rw [h]

theorem ray_eq (x : ℕ × B) {k n : ℤ} (h : (x.1 : ℤ) + k = n) : ray cs χ ω x k = zL χ n (lv cs χ ω x) := by subst h; rfl

/-- the heights are equal at `i` and `i*` -/
def Star (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (H : B → ℝ) : Prop := ∀ (i i' : B) (g : W), ω i' = -F16.CoxeterSystem.geometricRepresentation cs g (ω i) → H i' = H i

theorem Ug_ent_le {H : B → ℝ} (H0 : ∀ j, 0 ≤ H j) {n : ℕ} (hn : ∀ l j, 0 ≤ Ug M n l j) (l i : B) : Ug M n l i * H i ≤ (Ug M n *ᵥ H) l :=
  Finset.single_le_sum (f := fun j => Ug M n l j * H j) (fun j _ => mul_nonneg (hn l j) (H0 j)) (Finset.mem_univ i)

include hω hM in
/-- the claim (c) in the proof of Lemma 1: `λ` is at most `H_l` at the ray of the carrier over the place `(T, l)` -/
theorem lam_carrier {H : B → ℝ} (H0 : ∀ j, 0 ≤ H j) (hst : Star cs ω H) (hE : CondE' χ H) {i : B} (hi : (FANPERRON.Gam M *ᵥ H) i = 2 * Real.cos (ang χ) * H i)
    {T q : ℕ} (hq : 1 ≤ q) (hq' : q + 1 ≤ χ.order) (hbi : bit χ i ≠ (T + q) % 2) {l : B} (hl : bit χ l = T % 2) :
    lam cs χ H (T + q) i (2 * H i - (FANPERRON.Gam M *ᵥ H) i) (zL χ (-((q : ℤ) + 1)) (lv cs χ ω (T, l))) ≤ H l := by
  have s0 := FANTIGHT.sin_ang (χ := χ) hω hM
  have c1 := Real.cos_le_one (ang χ)
  have hbi' := bit_le χ i
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * H i - (FANPERRON.Gam M *ᵥ H) i := ⟨_, rfl⟩
  have hκ' : κ = 2 * (1 - Real.cos (ang χ)) * H i := by rw [hκ, hi]; ring
  rw [← hκ]
  by_cases hc : 2 * q + 1 ≤ χ.order + 2
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have a1 := pv_early (cs := cs) (χ := χ) hω H (q := r) hl
    have a2 := ent_early (cs := cs) (χ := χ) hω (q := r + 1) (Nat.succ_pos r) hl i
    have a3 : Ug M (r + 1) l i = 0 := by rw [Ug_sym, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (r + 1) T l i hl, if_neg hbi]
    rw [lam_neg hω hM, a1, a2, a3, Nat.succ_sub_one]
    have b1 := mul_le_mul_of_nonneg_left (V_le hω hM hE (n := r + 1) (by omega) (by omega) l) (vs_nn hω hM (χ := χ) (n := r + 1) hc)
    have b2 := (Ug_ent_le H0 (FANTIGHT.Ug_nonneg hω hM χ (n := r) (by omega)) l i).trans (U_le hω hM hE (n := r) (by omega) (by omega) l)
    have b3 : 0 ≤ us (ang χ) (r + 1 + 1) * (2 * (1 - Real.cos (ang χ))) := mul_nonneg (us_nn hω hM (by omega)) (by linarith)
    have b4 := mul_le_mul_of_nonneg_left b2 b3
    have b5 := congrArg (· * H l) (id_A s0.ne' (r + 1))
    simp only [one_mul] at b5
    rw [hκ']
    nlinarith
  · obtain ⟨p, hp⟩ : ∃ p, q + p + 1 = χ.order := ⟨χ.order - q - 1, by omega⟩
    obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
    have h1 := hs1 (st l)
    have h2 := st_st hω hs1 hs2 l
    have h3 := bit_le χ (st l)
    have h4 := bit_le χ l
    rw [h2] at h1
    have e1 := hs2 (st l) T (by omega)
    rw [h2] at e1
    have e2 : H (st l) = H l := by
      refine hst l (st l) ((xw cs χ (T + χ.order))⁻¹ * xw cs χ T) ?_
      unfold lv at e1
      have e1 : ϱ (xw cs χ (T + χ.order)) (ω (st l)) = -ϱ (xw cs χ T) (ω l) := e1
      rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← e1, F16.Glue.geometricRepresentation_inv_apply_apply]
    have e3 : lv cs χ ω (T, l) = -lv cs χ ω (T + q + p + 1, st l) := by rw [show T + q + p + 1 = T + χ.order by omega, e1, neg_neg]
    have e4 : zL χ (-((q : ℤ) + 1)) (lv cs χ ω (T, l)) = zL χ ((p + 2 : ℕ) : ℤ) (lv cs χ ω (T + q + p + 1, st l)) := by
      rw [e3, ← FANROWCERT.zL_add_L]; exact zL_congr (by push_cast; omega) _
    have a1 := pv_late (cs := cs) (χ := χ) hω H (t := T + q) (p := p) (by omega) (l := st l) (by omega)
    have a2 := ent_late (cs := cs) (χ := χ) hω (t := T + q) (p := p) (by omega) (l := st l) (by omega) i
    have a3 : (if p = 0 then 0 else Ug M (p - 1) (st l) i) = 0 := by
      split_ifs with h0
      · rfl
      · rw [Ug_sym, FANTIGHT.Ug_place (cs := cs) (χ := χ) hω (p - 1) (T + q + p + 1) (st l) i (by omega), if_neg (by omega)]
    rw [e4, lam_pos hω hM, a1, a2, a3, sub_zero, ← e2]
    have b1 := mul_le_mul_of_nonneg_left (V_le hω hM hE (n := p) (by omega) (by omega) (st l)) (vs_nn hω hM (χ := χ) (n := p + 2) (by omega))
    have b2 := (Ug_ent_le H0 (FANTIGHT.Ug_nonneg hω hM χ (n := p) (by omega)) (st l) i).trans (U_le hω hM hE (n := p) (by omega) (by omega) (st l))
    have b3 : 0 ≤ us (ang χ) (p + 2) * (2 * (1 - Real.cos (ang χ))) := mul_nonneg (us_nn hω hM (by omega)) (by linarith)
    have b4 := mul_le_mul_of_nonneg_left b2 b3
    have b5 := congrArg (· * H (st l)) (id_B s0.ne' p)
    have b6 := mul_nonneg (sub_nonneg.2 c1) (H0 (st l))
    rw [hκ']
    nlinarith

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hω hM hN in
/-- then `(N H)_i ≥ 2 H_i` -/
theorem lemma_one {H : B → ℝ} (H0 : ∀ j, 0 ≤ H j) (hst : Star cs ω H) (hE : CondE' χ H) {i : B} (hi : (FANPERRON.Gam M *ᵥ H) i = 2 * Real.cos (ang χ) * H i) :
    2 * H i ≤ (N *ᵥ H) i := by
  have s0 := FANTIGHT.sin_ang (χ := χ) hω hM
  obtain ⟨P, hP⟩ := FANROWCERT.rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have hb := bit_le χ i
  set κ := 2 * H i - (FANPERRON.Gam M *ᵥ H) i with hκ
  have R := FANROWCERT.slack_row hω hM hP hN h3 h1 (-((s : ℤ) + 1)) H (lam cs χ H (s + 1) i κ)
  have r1 : ray cs χ ω (s, i) (-((s : ℤ) + 1)) = zL χ (-(((0 : ℕ) : ℤ) + 1)) (lv cs χ ω (s, i)) := ray_eq _ (by push_cast; ring)
  have r2 : ray cs χ ω (s + 2, i) (-((s : ℤ) + 1)) = zL χ ((1 : ℕ) : ℤ) (lv cs χ ω (s + 2, i)) := ray_eq _ (by push_cast; ring)
  have r3 : ∀ j, ray cs χ ω (s + 1, j) (-((s : ℤ) + 1)) = zL χ ((0 : ℕ) : ℤ) (lv cs χ ω (s + 1, j)) := fun j => ray_eq _ (by push_cast; ring)
  have v0 : vs (ang χ) 0 = 1 := by rw [vs_us, us_zero, zero_add, us_one s0.ne', sub_zero]
  have v1 : vs (ang χ) 1 = 2 * Real.cos (ang χ) - 1 := by rw [vs_us, us_rec, zero_add, us_one s0.ne', us_zero]; ring
  -- the left side
  have a1 : lam cs χ H (s + 1) i κ (ray cs χ ω (s, i) (-((s : ℤ) + 1))) = H i := by
    have b1 := pv_early (cs := cs) (χ := χ) hω H (q := 0) h1
    have b2 := ent_early (cs := cs) (χ := χ) hω (q := 1) le_rfl h1 i
    have b3 : Vh M H (0 + 1) i = (FANPERRON.Gam M *ᵥ H) i - H i := by
      show (Ug M 1 *ᵥ H) i - (Ug M 0 *ᵥ H) i = _
      rw [FANTIGHT.Ug_one, FANTIGHT.Ug_zero, Matrix.one_mulVec]
    rw [r1, lam_neg hω hM, b1, b2, b3, v0, zero_add, us_one s0.ne', FANTIGHT.Ug_one, Nat.sub_self, FANTIGHT.Ug_zero, Matrix.one_apply_eq, FANTIGHT.Gam_app, if_pos rfl, hκ]
    ring
  have a2 : lam cs χ H (s + 1) i κ (ray cs χ ω (s + 2, i) (-((s : ℤ) + 1))) = H i := by
    have e : lv cs χ ω (s + 2, i) = lv cs χ ω (s + 1, i) := FANTIGHT.lv_next hω (q := s + 1) (by omega)
    rw [r2, lam_pos hω hM, e, pv_same hω, pr_same cs χ hω, if_pos rfl, v1, us_one s0.ne', hκ, hi]
    ring
  have a3 : ∀ j, lam cs χ H (s + 1) i κ (ray cs χ ω (s + 1, j) (-((s : ℤ) + 1))) = H j := fun j => by
    rw [r3, lam_pos hω hM, pv_same hω, v0, us_zero]; ring
  have a4 : 0 ≤ ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x * (H x.2 - lam cs χ H (s + 1) i κ (ray cs χ ω x (-((s : ℤ) + 1) - 1))) := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg (FANROWCERT.rr_pos hω hM h3 h1 x hx).le (sub_nonneg.2 ?_)
    obtain ⟨c1, c2⟩ := (FANROWCERT.rowfacts hω hM hP h3 h1).1 x hx
    have c3 := (FANROWCERT.car_spec hω hM h3 h1).1.plc x hx
    obtain ⟨q, hq⟩ : ∃ q, x.1 + q = s + 1 := ⟨s + 1 - x.1, by omega⟩
    have c4 := lam_carrier hω hM H0 hst hE hi (T := x.1) (q := q) (by omega) (by omega) (by omega) c3
    rw [hq] at c4
    have c5 : ray cs χ ω x (-((s : ℤ) + 1) - 1) = zL χ (-((q : ℤ) + 1)) (lv cs χ ω (x.1, x.2)) := ray_eq _ (by omega)
    rw [c5]; exact c4
  rw [a1, a2, Finset.sum_congr rfl fun j _ => by rw [a3 j, sub_self, mul_zero]] at R
  simp only [Finset.sum_const_zero] at R
  linarith

include hω hM in
/-- the permutation `i ↦ i*` -/
theorem star_perm (χ : Bicolouring cs) :
    ∃ st : B → B, (∀ i, st (st i) = i) ∧ (∀ i j, FANPERRON.Gam M (st i) (st j) = FANPERRON.Gam M i j) ∧ ∀ h : B → ℝ, Star cs ω h ↔ ∀ i, h (st i) = h i := by
  obtain ⟨st, h1, h2, -, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  have hop : ∀ i, F9.opp cs Set.univ i = st i := fun i => by
    have a1 := F9.longest_simpleRoot cs i
    have a3 : (-simpleRoot (F9.opp cs Set.univ i) : B →₀ ℝ) = -simpleRoot (st i) := a1.symm.trans (h1 i)
    exact root_inj (neg_injective a3)
  have a2 : ∀ i, ϱ (longest cs Set.univ) (ω i) = -ω (st i) := fun i => (HXT71.longest_omega cs hω i).trans (congrArg (fun x => -ω x) (hop i))
  refine ⟨st, h2, fun i j => ?_, fun h => ⟨fun hh i => ?_, fun hh i i' g e => ?_⟩⟩
  · rw [FANTIGHT.Gam_app, FANTIGHT.Gam_app]
    have e : (st i = st j) = (i = j) := propext ⟨fun e => by rw [← h2 i, e, h2], fun e => by rw [e]⟩
    have e' : ⟪simpleRoot (st i), simpleRoot (st j)⟫ = ⟪simpleRoot i, simpleRoot j⟫ := by
      rw [← F16.Glue.geometricForm_geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) (simpleRoot j), h1, h1]; simp
    simp only [e, e']
  · exact hh i (st i) (longest cs Set.univ) (by rw [a2, neg_neg])
  · have a1 : ω i = -ϱ (longest cs Set.univ)⁻¹ (ω (st i)) := by
      have a3 := congrArg (ϱ (longest cs Set.univ)⁻¹) (a2 i)
      rw [map_neg] at a3
      rw [← a3]; exact (F16.Glue.geometricRepresentation_inv_apply_apply cs _ _).symm
    have a4 : ϱ (g * (longest cs Set.univ)⁻¹) (ω (st i)) = ω i' := by rw [e, a1, map_neg, neg_neg, F16.Glue.geometricRepresentation_mul_apply]
    have a5 : ω (st i) = ω i' := by
      rw [← a4]
      refine (FANTIGHT.dom_eq hω ?_).symm
      rw [a4]
      intro l; show 0 ≤ ⟪simpleRoot l, ω i'⟫; rw [hω i' l]; split_ifs <;> norm_num
    rw [← wt_inj hω a5, hh]

include hω hM in
/-- the operator `2c - Γ` has a solution for each right side, and the solution is `≥ 0` if the right side is; both keep the symmetry `*` -/
theorem solve (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : B → ℝ) : ∃ z : B → ℝ, (∀ i, 2 * Real.cos (ang χ) * z i - (FANPERRON.Gam M *ᵥ z) i = u i) ∧ ((∀ i, 0 ≤ u i) → ∀ i, 0 ≤ z i) ∧
    (∀ z' : B → ℝ, (∀ i, 2 * Real.cos (ang χ) * z' i - (FANPERRON.Gam M *ᵥ z') i = u i) → z' = z) ∧ (Star cs ω u → Star cs ω z) := by
  obtain ⟨v, v0, -, vE⟩ := FANTIGHT.exists_E (cs := cs) hω hM χ
  have G0 : ∀ i j, 0 ≤ FANPERRON.Gam M i j := fun i j => by
    have := FANTIGHT.Ug_nonneg hω hM χ (n := 1) (ord_two cs χ hω hM) i j
    rwa [FANTIGHT.Ug_one] at this
  -- the minimum principle
  have mp : ∀ z : B → ℝ, (∀ i, 0 ≤ 2 * Real.cos (ang χ) * z i - (FANPERRON.Gam M *ᵥ z) i) → ∀ i, 0 ≤ z i := fun z hz => by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => z i / v i) ⟨hM.1.some, Finset.mem_univ _⟩
    set m := z i0 / v i0 with hm
    have h1 : ∀ j, m * v j ≤ z j := fun j => (le_div_iff₀ (v0 j)).1 (hi0 j (Finset.mem_univ j))
    have h2 : z i0 = m * v i0 := by rw [hm, div_mul_cancel₀ _ (v0 i0).ne']
    have m0 : 0 ≤ m := by
      by_contra hn
      have h3 : m * (FANPERRON.Gam M *ᵥ v) i0 ≤ (FANPERRON.Gam M *ᵥ z) i0 := by
        show m * ∑ j, FANPERRON.Gam M i0 j * v j ≤ ∑ j, FANPERRON.Gam M i0 j * z j
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by have := mul_le_mul_of_nonneg_left (h1 j) (G0 i0 j); linarith
      have h4 := hz i0
      have h5 := vE i0
      rw [h2] at h4
      nlinarith
    exact fun i => (mul_nonneg m0 (v0 i).le).trans (h1 i)
  let A : (B → ℝ) →ₗ[ℝ] (B → ℝ) := (2 * Real.cos (ang χ)) • LinearMap.id - (FANPERRON.Gam M).mulVecLin
  have hA : ∀ z i, A z i = 2 * Real.cos (ang χ) * z i - (FANPERRON.Gam M *ᵥ z) i := fun z i => rfl
  have inj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun z hz => by
    funext i
    have h1 := mp z (fun i => by rw [← hA, hz]; exact le_rfl) i
    have h2 := mp (-z) (fun i => by rw [← hA, map_neg, hz]; simp) i
    have h3 : 0 ≤ -z i := h2
    show z i = 0; linarith
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 inj) u
  have uniq : ∀ z' : B → ℝ, (∀ i, 2 * Real.cos (ang χ) * z' i - (FANPERRON.Gam M *ᵥ z') i = u i) → z' = z := fun z' hz' => inj (by rw [hz]; funext i; rw [hA]; exact hz' i)
  refine ⟨z, fun i => by rw [← hA, hz], fun hu => mp z fun i => by rw [← hA, hz]; exact hu i, uniq, fun hs => ?_⟩
  obtain ⟨st, h1, h2, h3⟩ := star_perm hω hM χ
  rw [h3] at hs ⊢
  have e := uniq (fun i => z (st i)) fun i => by
    have e1 : (FANPERRON.Gam M *ᵥ fun i => z (st i)) i = (FANPERRON.Gam M *ᵥ z) (st i) := by
      show ∑ j, FANPERRON.Gam M i j * z (st j) = ∑ j, FANPERRON.Gam M (st i) j * z j
      refine Fintype.sum_bijective st (Function.Involutive.bijective h1) _ _ fun j => by rw [h2]
    rw [e1, ← hs i, ← hz, hA]
  exact fun i => congrFun e i

include hω hM hN in
theorem N_nn (i j : B) : 0 ≤ N i j := by
  obtain ⟨P, hP⟩ := FANROWCERT.rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  rw [FANROWCERT.N_eq hω hM hP hN h3 h1 j]
  exact add_nonneg ((FANROWCERT.rowfacts hω hM hP h3 h1).2 j).2.2.1 (Finset.sum_nonneg fun x hx => (FANROWCERT.rr_pos hω hM h3 h1 x (Finset.mem_filter.1 hx).1).le)

include hω hM hN in
/-- then `Γ H < 2 cos θ H` -/
theorem o3 {H : B → ℝ} (Hp : ∀ i, 0 < H i) (hst : Star cs ω H) (hH : ∀ i, (N *ᵥ H) i < 2 * H i) : CondE χ H := by
  have N0 := N_nn hω hM hN
  set e : B → ℝ := fun i => 2 * Real.cos (ang χ) * H i - (FANPERRON.Gam M *ᵥ H) i with he
  obtain ⟨st, k1, k2, k3⟩ := star_perm hω hM χ
  have es : ∀ i, e (st i) = e i := fun i => by
    have h1 := (k3 H).1 hst
    have h2 : (FANPERRON.Gam M *ᵥ H) (st i) = (FANPERRON.Gam M *ᵥ H) i := by
      show ∑ j, FANPERRON.Gam M (st i) j * H j = ∑ j, FANPERRON.Gam M i j * H j
      exact (Fintype.sum_bijective st (Function.Involutive.bijective k1) _ _ fun j => by rw [k2, h1]).symm
    simp only [he, h1, h2]
  obtain ⟨Gp, p1, p2, p3, p4⟩ := solve hω hM cs χ fun i => max (e i) 0
  obtain ⟨Gm, m1, m2, m3, m4⟩ := solve hω hM cs χ fun i => max (-e i) 0
  have p0 := p2 fun i => le_max_right _ _
  have m0 := m2 fun i => le_max_right _ _
  have ps := p4 ((k3 _).2 fun i => by simp only [es])
  have ms := m4 ((k3 _).2 fun i => by simp only [es])
  -- `H = Gp - Gm`
  obtain ⟨z, -, -, z3, -⟩ := solve hω hM cs χ e
  have hz : H = Gp - Gm := (z3 H fun i => rfl).trans (z3 (Gp - Gm) fun i => by
    have h1 := p1 i; have h2 := m1 i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    rcases le_total 0 (e i) with h | h
    · rw [max_eq_left h] at h1; rw [max_eq_right (by linarith)] at h2; linarith
    · rw [max_eq_right h] at h1; rw [max_eq_left (by linarith)] at h2; linarith).symm
  -- all `e_i` are `≥ 0`
  have e0 : ∀ i, 0 ≤ e i := by
    by_contra hn
    push Not at hn
    obtain ⟨i1, hi1⟩ := hn
    have key : ∀ i, 2 * Gm i ≤ (N *ᵥ Gm) i := fun i => by
      rcases le_or_gt 0 (e i) with h | h
      · refine lemma_one hω hM hN m0 ms (fun j => ?_) ?_
        · have := m1 j; have := le_max_right (-e j) 0; linarith
        · have := m1 i; rw [max_eq_right (by linarith)] at this; linarith
      · have h1 : 2 * Gp i ≤ (N *ᵥ Gp) i := by
          refine lemma_one hω hM hN p0 ps (fun j => ?_) ?_
          · have := p1 j; have := le_max_right (e j) 0; linarith
          · have := p1 i; rw [max_eq_right h.le] at this; linarith
        have h2 := hH i
        rw [hz, Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply] at h2
        linarith
    obtain ⟨i2, hi2⟩ : ∃ i, 0 < Gm i := by
      by_contra hn
      push Not at hn
      have h1 : Gm = 0 := funext fun i => le_antisymm (hn i) (m0 i)
      have h2 := m1 i1
      rw [h1, Matrix.mulVec_zero, max_eq_left (by linarith)] at h2
      simp at h2; linarith
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < Gm i) (fun i => H i / Gm i) ⟨i2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi2⟩⟩
    have hi' := (Finset.mem_filter.1 hi).2
    set r := H i / Gm i with hr
    have r0 : 0 < r := div_pos (Hp i) hi'
    have h1 : ∀ j, r * Gm j ≤ H j := fun j => by
      rcases eq_or_lt_of_le (m0 j) with h | h
      · rw [← h, mul_zero]; exact (Hp j).le
      · exact (le_div_iff₀ h).1 (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    have h2 : H i = r * Gm i := by rw [hr, div_mul_cancel₀ _ hi'.ne']
    have h3 : r * (N *ᵥ Gm) i ≤ (N *ᵥ H) i := by
      show r * ∑ j, N i j * Gm j ≤ ∑ j, N i j * H j
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by have := mul_le_mul_of_nonneg_left (h1 j) (N0 i j); linarith
    have h4 := mul_le_mul_of_nonneg_left (key i) r0.le
    have h5 := hH i
    rw [h2] at h5
    linarith
  intro i
  rcases eq_or_lt_of_le (e0 i) with h | h
  · exact absurd (lemma_one hω hM hN (fun j => (Hp j).le) hst (fun j => by have := e0 j; simp only [he] at this; linarith) (i := i) (by simp only [he] at h; linarith)) (not_le.2 (hH i))
  · simp only [he] at h; linarith

end PartA

section PartCV
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## The convexity sentence as one name (for the proofs only; it is `conv` of part 13) -/

/-- **The convexity sentence** (for the heights): if `f_H` is convex and `H > 0`, `H = H*`, `N(W) H < 2 H`, then `f_H` is strictly convex. -/
def CONV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (N : Matrix B B ℝ) : Prop :=
  ∀ H : B → ℝ, IsHeight cs ω N H → ∀ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f →
    (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (F16.CoxeterSystem.geometricRepresentation cs g (ω i))) = H i) → Subadd f → StrictlyConvex cs χ ω k f

end PartCV

section PartKBC
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-- a nonnegative matrix with a spectral radius less than `2` has a vector `H > 0` with `N H < 2 H`; `H` is a finite sum of the powers of `N` on the vector `1` -/
theorem ht_of_rho {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ N i j) (hρ : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) :
    ∃ n : ℕ, (∀ i, 0 < ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) i) ∧
      ∀ i, (N *ᵥ fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) j) i < 2 * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => 1) i := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  set A : Matrix ι ι ℂ := N.map (algebraMap ℝ ℂ) with hA
  have nn : ∀ (k : ℕ) (i : ι), 0 ≤ (N ^ k *ᵥ fun _ => (1 : ℝ)) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]; exact zero_le_one
    | succ k ih => intro i; rw [pow_succ' N k, ← Matrix.mulVec_mulVec]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (ih j)
  have Ak : ∀ (k : ℕ) (a : ι), (A ^ k *ᵥ fun _ => (1 : ℂ)) a = (((N ^ k *ᵥ fun _ => (1 : ℝ)) a : ℝ) : ℂ) := by
    intro k a
    have h1 : A ^ k = (N ^ k).map (algebraMap ℝ ℂ) := (Matrix.map_pow N (algebraMap ℝ ℂ) k).symm
    rw [h1]
    simp [Matrix.mulVec, dotProduct]
  have hρ' : spectralRadius ℂ A < ((2 : NNReal) : ENNReal) := by exact_mod_cast hρ
  have ev1 := (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_lt_const hρ'
  obtain ⟨n, h3, h5⟩ := (ev1.and (Filter.eventually_ge_atTop 1)).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  have h6 := ENNReal.rpow_lt_rpow h3 hn
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast] at h6
  have h7 : ‖A ^ n‖ < (2 : ℝ) ^ n := by exact_mod_cast h6
  have h8 : ∀ i, (1 / 2 : ℝ) ^ n * (N ^ n *ᵥ fun _ => (1 : ℝ)) i < 1 := fun i => by
    have : Nonempty ι := ⟨i⟩
    have q1 : ‖(A ^ n *ᵥ fun _ => (1 : ℂ)) i‖ ≤ ‖A ^ n‖ * ‖(fun _ : ι => (1 : ℂ))‖ := (norm_le_pi_norm _ i).trans (Matrix.linfty_opNorm_mulVec _ _)
    rw [Ak, Complex.norm_real, pi_norm_const, norm_one, mul_one] at q1
    have q2 := ((le_abs_self _).trans q1).trans_lt h7
    have q3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    calc (1 / 2 : ℝ) ^ n * (N ^ n *ᵥ fun _ => (1 : ℝ)) i < (1 / 2 : ℝ) ^ n * 2 ^ n := mul_lt_mul_of_pos_left q2 q3
      _ = 1 := by rw [← mul_pow]; norm_num
  refine ⟨n, fun i => ?_, fun i => ?_⟩
  · refine Finset.sum_pos' (fun k _ => mul_nonneg (by positivity) (nn k i)) ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    rw [pow_zero, pow_zero, Matrix.one_mulVec]; norm_num
  · have e1 : (N *ᵥ fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j) i = 2 * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * (N ^ (k + 1) *ᵥ fun _ => (1 : ℝ)) i := by
      show ∑ j, N i j * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j = _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ' N k, ← Matrix.mulVec_mulVec]
      show _ = 2 * ((1 / 2 : ℝ) ^ (k + 1) * ∑ j, N i j * (N ^ k *ᵥ fun _ => (1 : ℝ)) j)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    have e2 := Finset.sum_range_succ' (fun k => (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) i) n
    rw [Finset.sum_range_succ] at e2
    have e3 : (1 / 2 : ℝ) ^ 0 * (N ^ 0 *ᵥ fun _ => (1 : ℝ)) i = 1 := by rw [pow_zero, pow_zero, Matrix.one_mulVec, one_mul]
    rw [e3] at e2
    rw [e1]
    have := h8 i
    linarith

section Cri
variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {st : B → B} (hs1 : ∀ j, (bit χ j + bit χ (st j) + χ.order) % 2 = 0)
  (hs2 : ∀ j q, bit χ j = (q + χ.order) % 2 → lv cs χ ω (q + χ.order, j) = -lv cs χ ω (q, st j))

include hω hM hN hs1 hs2 in
/-- `N(W)` keeps the vectors that are invariant under `i ↦ i*` -/
theorem N_star {y : B → ℝ} (hy : ∀ i, y (st i) = y i) (i : B) : (N *ᵥ y) (st i) = (N *ᵥ y) i := by
  classical
  obtain ⟨P, hP⟩ := FANROWCERT.rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨s, hi, hs', hs⟩ := FANRHO.first cs χ hM i
  have h1 := hs1 i
  have b1 := bit_le χ i
  have b3 := bit_le χ (st i)
  have hi' : bit χ (st i) = (s + χ.order) % 2 := by omega
  have C := (FANROWCERT.car_spec hω hM hs hi).1
  obtain ⟨e1, e2⟩ := (FANROWCERT.car_spec hω hM (i := st i) (s := s + χ.order) (by omega) hi').2 _ _ (FANROWCERT.tw_carrier hω hs1 hs2 hi C)
  rw [FANROWCERT.N_mul hω hM hP hN (s := s + χ.order) (by omega) hi', FANROWCERT.N_mul hω hM hP hN hs hi, ← e1]
  have hinv : Function.Involutive st := fun j => FANRHO.st_st hω hs1 hs2 j
  congr 1
  · rw [← Equiv.sum_comp (hinv.toPerm st)]
    refine Finset.sum_congr rfl fun j _ => ?_
    show P (st i) (st j) * y (st j) = _
    rw [FANROWCERT.P_star hω hM hP hs1 hs2, hy]
  · rw [Finset.sum_image (FANROWCERT.tw_inj hω hs1 hs2).injOn]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h3 : y (FANROWCERT.tw χ st x).2 = y x.2 := hy x.2
    rw [h3]
    congr 1
    unfold rr
    rw [← e2 _ (Finset.mem_image_of_mem _ hx), FANROWCERT.tw_ta]
    show Real.sin (ang χ) * (car cs χ ω (s + 1) i).2 (x.1 + χ.order - χ.order, st (st x.2)) / _ = _
    rw [Nat.add_sub_cancel, FANRHO.st_st hω hs1 hs2]

include hω hs1 hs2 in
/-- a vector that is invariant under `i ↦ i*` has the invariance in the definition of the heights -/
theorem inv_of_star {y : B → ℝ} (hy : ∀ i, y (st i) = y i) (i i' : B) (g : W) (h : ω i' = -ϱ g (ω i)) : y i' = y i := by
  obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have h2 : ϱ (xw cs χ (q + χ.order)) (ω i) = -ϱ (xw cs χ q) (ω (st i)) := hs2 i q hq
  have h3 : ω i = -ϱ ((xw cs χ (q + χ.order))⁻¹ * xw cs χ q) (ω (st i)) := by
    rw [F16.Glue.geometricRepresentation_mul_apply, ← map_neg, ← h2, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h4 : ω i' = ϱ (g * ((xw cs χ (q + χ.order))⁻¹ * xw cs χ q)) (ω (st i)) := by
    rw [h]
    conv_lhs => rw [h3]
    rw [map_neg, neg_neg, ← F16.Glue.geometricRepresentation_mul_apply]
  have h5 : ω (st i) = ω i' := by
    rw [h4]
    refine (FANTIGHT.dom_eq hω ?_).symm
    rw [← h4]
    intro l; show 0 ≤ ⟪simpleRoot l, ω i'⟫; rw [hω i' l]; split_ifs <;> norm_num
  rw [← wt_inj (M := M) hω h5, hy]
end Cri

include hω hM in
/-- **heights exist if the spectral radius of `N(W)` is less than `2`** (every `W`) -/
theorem height_ex {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) (hρ : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2) : ∃ H, IsHeight cs ω N H := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨n, h1, h2⟩ := ht_of_rho ((unitProof_FANRHO B W M cs hM χ ω hω).2.2 N hN).2.1 hρ
  have hp : ∀ (k : ℕ) (i : B), (N ^ k *ᵥ fun _ => (1 : ℝ)) (st i) = (N ^ k *ᵥ fun _ => (1 : ℝ)) i := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih => intro i; rw [pow_succ' N k, ← Matrix.mulVec_mulVec]; exact N_star hω hM hN hs1 hs2 ih i
  exact ⟨_, h1, fun i i' g h => inv_of_star hω hs1 hs2 (y := fun j => ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k * (N ^ k *ᵥ fun _ => (1 : ℝ)) j) (fun i => Finset.sum_congr rfl fun k _ => by rw [hp]) i i' g h, h2⟩

/-! ## Part 4. From one convex height to all heights -/

/-- finitely many affine functions on `[0, 1]` that are positive at `0`: if at each time "all are `≥ 0`" gives "all are `> 0`", then all are `≥ 0` at `1` -/
theorem affine_step {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ S, 0 < a i)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ i ∈ S, 0 ≤ (1 - t) * a i + t * b i) → ∀ i ∈ S, 0 < (1 - t) * a i + t * b i) : ∀ i ∈ S, 0 ≤ b i := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨i1, h1, h2⟩ := hn
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (S.filter fun i => b i < 0) (fun i => a i / (a i - b i)) ⟨i1, Finset.mem_filter.2 ⟨h1, h2⟩⟩
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  have ai := ha i hi1
  have d0 : 0 < a i - b i := by linarith
  set t := a i / (a i - b i) with ht
  have t0 : 0 ≤ t := div_nonneg ai.le d0.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one d0]; linarith
  have e : t * (a i - b i) = a i := div_mul_cancel₀ _ d0.ne'
  have key := h t t0 t1 fun j hj => by
    rcases le_or_gt 0 (b j) with hb | hb
    · have := ha j hj
      have k1 := mul_nonneg (sub_nonneg.2 t1) this.le
      have k2 := mul_nonneg t0 hb
      linarith
    · have k1 := hmin j (Finset.mem_filter.2 ⟨hj, hb⟩)
      have k2 : 0 < a j - b j := by have := ha j hj; linarith
      have k3 := (le_div_iff₀ k2).1 k1
      linarith
  have := key i hi1
  linarith

include hω hM in
/-- heights exist only if the spectral radius of `N(W)` is less than 2 -/
theorem rho_of_height {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N) {H : B → ℝ} (hH : IsHeight cs ω N H) : spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 := by
  classical
  have p0 := N_nn hω hM hN
  have : Nonempty B := hM.1
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset B) (fun i => (∑ j, N i j * H j) / H i) Finset.univ_nonempty
  set c := (∑ j, N m j * H j) / H m with hc
  have c2 : c < 2 := by rw [hc, div_lt_iff₀ (hH.1 m)]; exact hH.2.2 m
  have c0 : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (p0 m j) (hH.1 j).le) (hH.1 m).le
  refine lt_of_le_of_lt (rho_le p0 hH.1 c0 fun i => (div_le_iff₀ (hH.1 i)).1 (hm i (Finset.mem_univ i))) ?_
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 c2

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k)

include hω hM hk in
/-- the value of a function with the heights `H` at a ray of the fan -/
theorem ray_val {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) {H : B → ℝ} (hv : ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i)
    {v : XiVtx B} {n : ℤ} {g : W} {i : B} (e : (2 : ℝ) • xiRay χ k v = zL χ n (ϱ g (ω i))) : f (xiRay χ k v) = H i / 2 := by
  have h1 := FANTHM2.f_smul (cs := cs) (χ := χ) (ω := ω) hf (fun z => (FANTIGHT.fan hω hM hk).2.2.2.2 z trivial) (t := 1 / 2) (by norm_num) ((2 : ℝ) • xiRay χ k v)
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, e, hv] at h1
  rw [h1]; ring

include hω hM hk in
/-- there is only one function with the heights `H` -/
theorem f_uniq {f f' : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hf' : LinearOnCones cs χ ω k f') {H : B → ℝ}
    (hv : ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i) (hv' : ∀ (n : ℤ) (g : W) (i : B), f' (zL χ n (ϱ g (ω i))) = H i) : f = f' :=
  (FANTIGHT.heights hω hM hk fun v => f' (xiRay χ k v)).unique ⟨hf, fun v h => by
    obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk h
    rw [ray_val hω hM hk hf hv e, ray_val hω hM hk hf' hv' e]⟩ ⟨hf', fun _ _ => rfl⟩

include hω hM hk in
/-- the function with invariant heights `H` exists -/
theorem f_ex {H : B → ℝ} (hst : ∀ (i i' : B) (g : W), ω i' = -ϱ g (ω i) → H i' = H i) :
    ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i := by
  obtain ⟨f, ⟨f1, f2⟩, -⟩ := FANTIGHT.heights hω hM hk (FANTHM2.hgt cs χ ω k H)
  refine ⟨f, f1, fun n g i => ?_⟩
  obtain ⟨v, hv, e⟩ := FANTIGHT.ray_bwd hω hM hk n g i
  rw [← e, FANTHM2.f_smul (cs := cs) (χ := χ) (ω := ω) f1 (fun z => (FANTIGHT.fan hω hM hk).2.2.2.2 z trivial) zero_le_two, f2 v hv, FANTHM2.hgt_eq hω hst ⟨n, g, e⟩]
  ring

include hω hM hk in
/-- a function that is linear on the cones is convex if each linear function of a maximal cone is below it at the rays -/
theorem sub_of_le {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f)
    (h : ∀ c ∈ facets (Xi cs χ ω k), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ z ∈ coneOf (xiRay χ k) c, f z = L z) ∧ ∀ v, {v} ∈ Xi cs χ ω k → L (xiRay χ k v) ≤ f (xiRay χ k v)) : Subadd f := by
  have hF := FANTIGHT.fan hω hM hk
  intro z z'
  obtain ⟨c0, hc0, hz⟩ := hF.2.2.2.2 (z + z') trivial
  obtain ⟨c, hc, hcc⟩ := FANPOLY.facet_cover cs χ hF c0 hc0
  obtain ⟨L, h1, h2⟩ := h c hc
  rw [h1 _ (FANREAL.cone_mono (ρ := xiRay χ k) hcc hz), map_add]
  exact add_le_add (FANTIGHT.below_le hω hM hk hf h2 z) (FANTIGHT.below_le hω hM hk hf h2 z')

variable {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include hω hM hk hN in
/-- a strictly convex function with the heights `H`: the pair sentence and the polytope -/
theorem polytope {H : B → ℝ} (hH : IsHeight cs ω N H) {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f)
    (hv : ∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H i) (hs : StrictlyConvex cs χ ω k f) : Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H := by
  have hE := o3 hω hM hN hH.1 hH.2.1 hH.2.2
  have A : AllPairs cs χ ω k H := by
    intro L hL i j g g' n n' t1 t2
    have hb : FANTIGHT.Below cs χ ω k f L := fun v hv' => by
      obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv'
      have h1 := hL n g i
      rw [ray_val hω hM hk hf hv e]
      rw [← e, map_smul, smul_eq_mul] at h1
      linarith
    refine hs.2 _ _ (le_antisymm (hs.1 _ _) ?_)
    rw [hv, hv, ← t1, ← t2, ← map_add]
    exact FANTIGHT.below_le hω hM hk hf hb _
  have hm : Mid cs χ ω k H := fun L hL i j g g' n d _ _ t1 t2 => A L hL i j g g' n _ t1 t2
  exact ⟨hm, A, FANTHM2.assemble hω hM hk hN hH hE hm⟩

include hω hM hk hN in
/-- **the Corollary of Theorem 3 ("K or none")**: with the convexity sentence, one convex height gives a strictly convex function for each vector of heights -/
theorem all_of_one (hC : CONV cs χ ω k N) {H0 H1 : B → ℝ} (h0 : IsHeight cs ω N H0) (h1 : IsHeight cs ω N H1) (hc : ConvexAt cs χ ω k H0) :
    ∃ f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ, LinearOnCones cs χ ω k f ∧ (∀ (n : ℤ) (g : W) (i : B), f (zL χ n (ϱ g (ω i))) = H1 i) ∧ StrictlyConvex cs χ ω k f := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  obtain ⟨f0, l0, v0, s0⟩ := hc
  obtain ⟨f1, l1, v1⟩ := f_ex hω hM hk h1.2.1
  have L0 : ∀ c : Finset (XiVtx B), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, c ∈ facets (Xi cs χ ω k) → ∀ z ∈ coneOf (xiRay χ k) c, f0 z = L z := fun c => by
    by_cases h : c ∈ facets (Xi cs χ ω k)
    · obtain ⟨L, hL⟩ := l0 _ ⟨c, (Finset.mem_filter.1 h).1, rfl⟩; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have L1 : ∀ c : Finset (XiVtx B), ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, c ∈ facets (Xi cs χ ω k) → ∀ z ∈ coneOf (xiRay χ k) c, f1 z = L z := fun c => by
    by_cases h : c ∈ facets (Xi cs χ ω k)
    · obtain ⟨L, hL⟩ := l1 _ ⟨c, (Finset.mem_filter.1 h).1, rfl⟩; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose P0 hP0 using L0
  choose P1 hP1 using L1
  let S : Finset (Finset (XiVtx B) × XiVtx B) := (facets (Xi cs χ ω k) ×ˢ (Xi cs χ ω k).biUnion id).filter fun p => {p.2} ∈ Xi cs χ ω k ∧ p.2 ∉ p.1
  have memS : ∀ c v, (c, v) ∈ S ↔ c ∈ facets (Xi cs χ ω k) ∧ {v} ∈ Xi cs χ ω k ∧ v ∉ c := fun c v => by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, {v}, h.2.1, Finset.mem_singleton_self v⟩, h.2⟩⟩
  -- the segment
  have hin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsHeight cs ω N fun i => (1 - t) * H0 i + t * H1 i := fun t t0 t1 => by
    have t1' : 0 ≤ 1 - t := by linarith
    have conv : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun {a b} ha hb => by
      rcases t0.eq_or_lt with h | h
      · rw [← h]; linarith
      · have := mul_pos h hb; have := mul_nonneg t1' ha.le; linarith
    refine ⟨fun i => conv (h0.1 i) (h1.1 i), fun i i' g e => by show (1 - t) * H0 i' + t * H1 i' = _; rw [h0.2.1 i i' g e, h1.2.1 i i' g e], fun i => ?_⟩
    have e : (fun i => (1 - t) * H0 i + t * H1 i) = (1 - t) • H0 + t • H1 := rfl
    rw [e, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    show (1 - t) * (N *ᵥ H0) i + t * (N *ᵥ H1) i < 2 * ((1 - t) * H0 i + t * H1 i)
    have := conv (sub_pos.2 (h0.2.2 i)) (sub_pos.2 (h1.2.2 i))
    linarith
  have hl : ∀ t : ℝ, LinearOnCones cs χ ω k fun z => (1 - t) * f0 z + t * f1 z := fun t K hK => by
    obtain ⟨A, hA⟩ := l0 K hK
    obtain ⟨A', hA'⟩ := l1 K hK
    exact ⟨(1 - t) • A + t • A', fun z hz => by simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA z hz, hA' z hz]⟩
  have hP : ∀ (t : ℝ), ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, (1 - t) * f0 z + t * f1 z = ((1 - t) • P0 c + t • P1 c) z := fun t c hc z hz => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hP0 c hc z hz, hP1 c hc z hz]
  have step : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ p ∈ S, 0 ≤ (1 - t) * (f0 (xiRay χ k p.2) - P0 p.1 (xiRay χ k p.2)) + t * (f1 (xiRay χ k p.2) - P1 p.1 (xiRay χ k p.2))) →
      StrictlyConvex cs χ ω k fun z => (1 - t) * f0 z + t * f1 z := fun t t0 t1 h => by
    refine hC _ (hin t t0 t1) _ (hl t) (fun n g i => by simp only [v0, v1]) (sub_of_le hω hM hk (hl t) fun c hc => ⟨(1 - t) • P0 c + t • P1 c, hP t c hc, fun v hv => ?_⟩)
    by_cases hvc : v ∈ c
    · have := FANPOLY.cone_pt (ρ := xiRay χ k) hvc zero_le_one
      rw [one_smul] at this
      exact (hP t c hc _ this).ge
    · have := h (c, v) ((memS c v).2 ⟨hc, hv, hvc⟩)
      simp only at this
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
  have strict : ∀ t : ℝ, (StrictlyConvex cs χ ω k fun z => (1 - t) * f0 z + t * f1 z) → ∀ p ∈ S, 0 < (1 - t) * (f0 (xiRay χ k p.2) - P0 p.1 (xiRay χ k p.2)) + t * (f1 (xiRay χ k p.2) - P1 p.1 (xiRay χ k p.2)) := fun t hs p hp => by
    obtain ⟨c, v⟩ := p
    obtain ⟨hc, hv, hvc⟩ := (memS c v).1 hp
    obtain ⟨a1, a2⟩ := FANTIGHT.facet_le hω hM hk hs hc (hP t c hc) (xiRay χ k v)
    have a3 := lt_of_le_of_ne a1 fun e => hvc (FANTIGHT.ray_mem hω hM hk hv (Finset.mem_filter.1 hc).1 (a2 e))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at a3
    show 0 < (1 - t) * (f0 (xiRay χ k v) - P0 c (xiRay χ k v)) + t * (f1 (xiRay χ k v) - P1 c (xiRay χ k v))
    linarith
  have z0 : StrictlyConvex cs χ ω k f0 := hC H0 h0 f0 l0 v0 s0
  have z0' : StrictlyConvex cs χ ω k fun z => (1 - (0 : ℝ)) * f0 z + 0 * f1 z := by
    have : (fun z => (1 - (0 : ℝ)) * f0 z + 0 * f1 z) = f0 := by funext z; ring
    rw [this]; exact z0
  have fin := affine_step S (fun p => f0 (xiRay χ k p.2) - P0 p.1 (xiRay χ k p.2)) (fun p => f1 (xiRay χ k p.2) - P1 p.1 (xiRay χ k p.2))
    (fun p hp => by have := strict 0 z0' p hp; linarith) fun t t0 t1 h => strict t (step t t0 t1 h)
  have z1 := step 1 zero_le_one le_rfl fun p hp => by have := fin p hp; linarith
  have : (fun z => (1 - (1 : ℝ)) * f0 z + 1 * f1 z) = f1 := by funext z; ring
  rw [this] at z1
  exact ⟨f1, l1, v1, z1⟩

include hω hM hk hN in
/-- a strictly convex function on the fan (not only an invariant one) gives a vector of heights that is convex -/
theorem height_of_strict {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : StrictlyConvex cs χ ω k f) : ∃ H : B → ℝ, IsHeight cs ω N H ∧ ConvexAt cs χ ω k H := by
  classical
  obtain ⟨hF, hF'⟩ := FANTIGHT.strict_avg hω hM hk hf hs
  set F := avg cs χ f
  have hv : ∀ (n : ℤ) (g : W) (i : B), F (zL χ n (ϱ g (ω i))) = VIII93U.ht F ω i := fun n g i => F_ht cs χ hF n g i
  refine ⟨VIII93U.ht F ω, ⟨FANTIGHT.ht_pos hω hM hk hF hF', fun i i' g e => ?_, fun i => ?_⟩, F, hF.pl, hv, hF.sub⟩
  · have h1 := hv 0 1 i'
    have h2 := hv (0 + (χ.order + 2)) g i
    rw [FANROWCERT.zL_add_L] at h2
    rw [F16.Glue.geometricRepresentation_one_apply, e] at h1
    rw [← h1, h2]
  · obtain ⟨s, s1, s2, s3⟩ := first cs χ hM i
    obtain ⟨X, b, C, he⟩ := hN i (s + 1) (by omega) (by omega)
    show ∑ j, N i j * VIII93U.ht F ω j < _
    simp only [he]
    rw [FANTIGHT.row_val hω hM hk hF C s1 s2 s3]
    have h1 := hF.sub (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i)))
    have e1 : F (zL χ (s + 2 : ℕ) (lv cs χ ω (s, i))) = VIII93U.ht F ω i := F_ht cs χ hF _ _ _
    have e2 : F (zL χ (s + 4 : ℕ) (lv cs χ ω (s + 2, i))) = VIII93U.ht F ω i := F_ht cs χ hF _ _ _
    rw [e1, e2] at h1
    refine lt_of_le_of_ne (h1.trans (by linarith)) fun h => FANTIGHT.not_common hω hM hk s1 (hF' _ _ ?_)
    rw [h, e1, e2]; ring

include hω hM hk in
/-- two places at a distance from `1` to `h` with labels that are not compatible: the two rays are in no common cone -/
theorem place_not_common {p q : ℕ} {i j : B} (hi : bit χ i = p % 2) (hj : bit χ j = q % 2) (hpq : p < q) (hq : q ≤ p + χ.order) (h : ⟪rt cs χ (p, i), lv cs χ ω (q, j)⟫ ≠ 0) :
    ¬ Common cs χ ω k (zL χ (p : ℤ) (lv cs χ ω (p, i))) (zL χ (q : ℤ) (lv cs χ ω (q, j))) := by
  intro hc
  have hbi := bit_le χ i
  obtain ⟨m, e, he, rfl⟩ : ∃ m e, e ≤ 1 ∧ p = 2 * m + e := ⟨p / 2, p % 2, by omega, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * m + r := ⟨q - 2 * m, by omega⟩
  have mv : ∀ (r : ℕ) (j : B), lv cs χ ω (2 * m + r, j) = ϱ ((χ.prod true * χ.prod false) ^ m) (lv cs χ ω (r, j)) := fun r j => by
    unfold lv; rw [xw_pow, F16.Glue.geometricRepresentation_mul_apply]
  have mv' : ∀ (r : ℕ) (j : B), rt cs χ (2 * m + r, j) = ϱ ((χ.prod true * χ.prod false) ^ m) (rt cs χ (r, j)) := fun r j => by
    unfold rt; rw [xw_pow, F16.Glue.geometricRepresentation_mul_apply]
  rw [mv, mv', F16.Glue.geometricForm_geometricRepresentation] at h
  have hc' := FANTIGHT.common_move hω hM hk hc (1 - 2 * m) ((χ.prod true * χ.prod false) ^ m)⁻¹
  rw [mv, mv, F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    show ((2 * m + e : ℕ) : ℤ) + (1 - 2 * m) = ((e + 1 : ℕ) : ℤ) by push_cast; ring, show ((2 * m + r : ℕ) : ℤ) + (1 - 2 * m) = ((r + 1 : ℕ) : ℤ) by push_cast; ring] at hc'
  have pe : bit χ i = e % 2 := by omega
  have pr : bit χ j = r % 2 := by omega
  obtain ⟨w1, r1⟩ := FANTIGHT.place_ray hω hM hk (q := e) (i := i) (by omega) pe
  obtain ⟨w2, r2⟩ := FANTIGHT.place_ray hω hM hk (q := r) (i := j) (by omega) pr
  rw [r1, r2] at hc'
  obtain ⟨_, ⟨c, hcX, rfl⟩, k1, k2⟩ := hc'
  have k1' := FANTIGHT.ray_mem hω hM hk w1 hcX (by have := FANTIGHT.cone_scale (t := 1 / 2) (by norm_num) k1; rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this)
  have k2' := FANTIGHT.ray_mem hω hM hk w2 hcX (by have := FANTIGHT.cone_scale (t := 1 / 2) (by norm_num) k2; rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this)
  have l1 : lab cs χ (e / 2) i = rt cs χ (e, i) := rt_lab cs χ hω pe
  have l2 : lab cs χ (r / 2) j = rt cs χ (r, j) := rt_lab cs χ hω pr
  have hne : rt cs χ (e, i) ≠ rt cs χ (r, j) := fun h => by
    have := rt_inj hω hM (cs := cs) (χ := χ) (x := (e, i)) (y := (r, j)) (by simp only; omega) (by simp only; omega) pe pr h
    have := congrArg Prod.fst this
    simp only at this; omega
  have hcc := FANTIGHT.compat_of_mem hω hM hk hcX k1' k2' rfl rfl (by simp only [l1, l2]; exact hne)
  simp only [l1, l2] at hcc
  rw [compat_pl hω hM (cs := cs) (χ := χ) (x := (e, i)) (y := (r, j)) (by simp only; omega) (by simp only; omega) pe pr] at hcc
  exact h hcc

include hω hM hk in

theorem o1_of_mid (h : ∀ H, IsHeight cs ω N H → Mid cs χ ω k H) : O1 cs χ ω N := by
  rintro ⟨p, i⟩ ⟨q, j⟩ d ⟨h1, h2, h3, h4, h5, h6⟩ H hH L hL i' j' r1 r2 ⟨t1, t2⟩
  simp only at h1 h2 h3 h6
  have e1 : ray cs χ ω (p, i) 0 = zL χ (p : ℤ) (ϱ (xw cs χ p) (ω i)) := ray_eq _ (by simp)
  have e2 : ray cs χ ω (q, j) 0 = zL χ ((p : ℤ) + d) (ϱ (xw cs χ q) (ω j)) := ray_eq _ (by simp only; rw [h3]; push_cast; ring)
  rw [FANROWCERT.height_eq hω hH.2.1 r1 ⟨_, _, e1⟩, e1] at t1
  rw [FANROWCERT.height_eq hω hH.2.1 r2 ⟨_, _, e2⟩, e2] at t2
  have c := h H hH L hL i j _ _ _ d h4 h5 t1 t2
  refine place_not_common hω hM hk h1 h2 (by omega) (by omega) h6 ?_
  rw [h3, Nat.cast_add]
  rw [h3] at c
  exact c

include hω hM hk hN in
/-- **the reductions**: -/
theorem of_start (hC : CONV cs χ ω k N) (hS : START cs χ ω k N) : O1 cs χ ω N ∧ (∀ H : B → ℝ, IsHeight cs ω N H → Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H) ∧
    (spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2 → ∃ H, ConvexHeight cs χ ω k H) := by
  have main : ∀ H : B → ℝ, IsHeight cs ω N H → Mid cs χ ω k H ∧ AllPairs cs χ ω k H ∧ ConvexHeight cs χ ω k H := fun H hH => by
    obtain ⟨H0, h0, c0⟩ := hS (rho_of_height hω hM hN hH)
    obtain ⟨f, f1, f2, f3⟩ := all_of_one hω hM hk hN hC h0 hH c0
    exact polytope hω hM hk hN hH f1 f2 f3
  refine ⟨o1_of_mid hω hM hk fun H hH => (main H hH).1, main, fun h => ?_⟩
  obtain ⟨H, hH⟩ := height_ex hω hM hN h
  exact ⟨H, (main H hH).2.2⟩

include hω hM hk hN in
/-- **Theorem 4 of the source**: -/
theorem equivs (hC : CONV cs χ ω k N) :
    (START cs χ ω k N ↔ ∀ H : B → ℝ, IsHeight cs ω N H → ConvexHeight cs χ ω k H) ∧
    (START cs χ ω k N ↔ ((∃ P, IsNormalFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
    (START cs χ ω k N ↔ ((∃ P, IsFaceFanOf cs χ ω k P) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
    (START cs χ ω k N ↔ ((∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) ↔ spectralRadius ℂ (N.map (algebraMap ℝ ℂ)) < 2)) ∧
    (START cs χ ω k N ↔ ∀ H : B → ℝ, IsHeight cs ω N H → AllPairs cs χ ω k H) := by
  have back := (FANTIGHT.unitProof_FANTIGHT B W M cs hM χ ω hω k hk).2.2.1 N hN
  have S := of_start hω hM hk hN hC
  have st : (∃ f, LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f) → ∃ H : B → ℝ, IsHeight cs ω N H ∧ ConvexAt cs χ ω k H := fun ⟨f, f1, f2⟩ => height_of_strict hω hM hk hN f1 f2
  refine ⟨⟨fun h H hH => ((S h).2.1 H hH).2.2, fun h hr => ?_⟩, ⟨fun h => ⟨fun a => back (Or.inl a), fun a => ?_⟩, fun h hr => ?_⟩, ⟨fun h => ⟨fun a => back (Or.inr (Or.inl a)), fun a => ?_⟩, fun h hr => ?_⟩,
    ⟨fun h => ⟨fun a => back (Or.inr (Or.inr a)), fun a => ?_⟩, fun h hr => st (h.2 hr)⟩, ⟨fun h H hH => ((S h).2.1 H hH).2.1, fun h hr => ?_⟩⟩
  · obtain ⟨H, hH⟩ := height_ex hω hM hN hr
    obtain ⟨f, f1, f2, f3, -⟩ := h H hH
    exact ⟨H, hH, f, f1, f2, f3.1⟩
  · obtain ⟨H, f, f1, f2, f3, f4, -⟩ := (S h).2.2 a; exact ⟨_, f4⟩
  · exact st (FANTIGHT.strict_of_normal hω hM hk (h.2 hr).choose_spec)
  · obtain ⟨H, f, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := (S h).2.2 a; exact ⟨_, f9⟩
  · exact st (FANTIGHT.strict_of_face hω hM hk (h.2 hr).choose_spec)
  · obtain ⟨H, f, f1, f2, f3, -⟩ := (S h).2.2 a; exact ⟨f, f1, f3⟩
  · obtain ⟨H, hH⟩ := height_ex hω hM hN hr
    have hE := o3 hω hM hN hH.1 hH.2.1 hH.2.2
    obtain ⟨f, f1, f2, f3, -⟩ := FANTHM2.assemble hω hM hk hN hH hE fun L hL i j g g' n d _ _ t1 t2 => h H hH L hL i j g g' n _ t1 t2
    exact ⟨H, hH, f, f1, f2, f3.1⟩

end PartKBC

section PartX8
open FANPAIRS (vset cls)
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Part 13. The convexity lemma -/

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) {N : Matrix B B ℝ} (hN : IsFanMatrix cs χ ω N)

include χ hω hM in
/-- each fundamental weight has an opposite fundamental weight -/
theorem opp (i : B) : ∃ (i' : B) (g0 : W), ω i' = -ϱ g0 (ω i) := by
  obtain ⟨st, hs1, hs2⟩ := star_ex cs χ hω hM
  obtain ⟨q, hq⟩ : ∃ q, bit χ i = (q + χ.order) % 2 := ⟨bit χ i + χ.order, by have := bit_le χ i; omega⟩
  have h3 := hs2 i q hq
  refine ⟨st i, (xw cs χ q)⁻¹ * xw cs χ (q + χ.order), ?_⟩
  unfold lv at h3
  rw [F16.Glue.geometricRepresentation_mul_apply, h3, map_neg, F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]

include hω hM in
/-- the weight vector of a lift is half of a vector of an orbit of a fundamental weight -/
theorem orb {b : B →₀ ℝ} (hb : b ∈ aPos cs) (m : ℤ) (g : W) : ∃ (g' : W) (i : B), (2 : ℝ) • ϱ g (FANCHAR.lft χ m (xv χ b)) = ϱ g' (ω i) := by
  obtain ⟨⟨t, i⟩, ht, hi, hr⟩ := rt_surj cs χ hω hM hb
  have hi' : bit χ i = t % 2 := hi
  have hl : lab cs χ (t / 2) i = b := by rw [← hr]; exact rt_lab cs χ hω hi'
  have h6 : 2 * (t / 2) + bit χ i ≤ χ.order + 1 := by have : t ≤ χ.order + 1 := ht; omega
  have e1 : xv χ b = (1 / 2 : ℝ) • ϱ (xw cs χ t) (ω i) := by rw [← hl, lab_xv cs χ hM hω _ _ h6, wt_xw cs χ hi']
  have e2 : (2 : ℝ) • ϱ g (FANCHAR.lft χ m (xv χ b)) = ((-1 : ℝ) ^ m) • ϱ (g * (χ.prod true * χ.prod false) ^ m * xw cs χ t) (ω i) := by
    unfold FANCHAR.lft
    rw [e1, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
    simp only [map_smul, smul_smul]
    congr 1; ring
  rw [e2]
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, one_smul]; exact ⟨_, _, rfl⟩
  · obtain ⟨i', g0, h0⟩ := opp hω hM (cs := cs) (χ := χ) i
    rw [h.neg_one_zpow, neg_smul, one_smul]
    refine ⟨g * (χ.prod true * χ.prod false) ^ m * xw cs χ t * g0⁻¹, i', ?_⟩
    rw [h0, map_neg, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]

include hω hM hk in
/-- two vertices of the second copy in a common cone are also in a common cone in the first copy -/
theorem halves {w w' : CPFVtx B} (h : ({⟨true, w⟩, ⟨true, w'⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k) : ({⟨false, w⟩, ⟨false, w'⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
  classical
  have hF := FANTIGHT.fan hω hM hk
  obtain ⟨c, hc, hcc⟩ := FANPOLY.facet_cover cs χ hF _ h
  obtain ⟨p1, p2, -, h2, -, -, h5⟩ := parts cs χ hc
  obtain ⟨C, hC, u, e⟩ := (F74.Act.mem_facets_cpf_iff cs χ p2).1 h2
  obtain ⟨r, hr⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk C C hC hC
  have hf := (F79.Facets.mem_facets_xi_iff cs χ ω k _).2 ⟨C, C, hC, hC, u, r, hr, rfl⟩
  refine hF.1.2 _ (Finset.mem_filter.1 hf).1 _ ?_
  have key : ∀ x : CPFVtx B, (⟨true, x⟩ : XiVtx B) ∈ c → (⟨false, x⟩ : XiVtx B) ∈ C.image (fun a => (⟨false, ⟨a, ϱ u (xv χ a)⟩⟩ : XiVtx B)) := fun x hx => by
    have := (h5 x).1 hx
    rw [e] at this
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 this
    exact Finset.mem_image_of_mem _ ha
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Finset.mem_union_left _ (key _ (hcc (by simp)))
  · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_union_left _ (key _ (hcc (by simp)))

theorem cls0 (w : CPFVtx B) : w = FANPAIRS.cls w.root 0 w.pt := by unfold FANPAIRS.cls; rw [zpow_zero, one_smul]

include hω hM hk in
/-- a tight pair that is not in a common cone gives a flat wall -/
theorem start {f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ} (hf : LinearOnCones cs χ ω k f) (hs : Subadd f) (hno : ∀ n, ¬ Cand cs χ ω k f n) {L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ} (hL : ∀ z, L z ≤ f z)
    {w : CPFVtx B} {v' : XiVtx B} (hv : ({⟨true, w⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k) (hv' : {v'} ∈ Xi cs χ ω k) (t : L (xiRay χ k ⟨true, w⟩) = f (xiRay χ k ⟨true, w⟩)) (t' : L (xiRay χ k v') = f (xiRay χ k v')) :
    ({⟨true, w⟩, v'} : Finset (XiVtx B)) ∈ Xi cs χ ω k := by
  classical
  by_contra hnc
  obtain ⟨c, hc, hSc, α, e, hα⟩ := cover cs χ hM hω hk hv (xiRay χ k v')
  have hvc := hSc (Finset.mem_singleton_self _)
  obtain ⟨c', b, b', i0, P, Q, g, ν, -, -, her, -, hor⟩ := wallform cs χ hM hω hk hc (β := w.root) (p := 0) (u := w.pt) (by rw [← cls0]; exact hvc)
  rw [← cls0] at her
  have hc' : c' ∈ facets (Xi cs χ ω k) := by
    rcases hor with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.1.2
    · exact h.1.1
  obtain ⟨L', q1, q2, q3, -⟩ := flat cs χ hM hω hk hf hs hc hc' hSc (Finset.mem_singleton_self _) her hnc (by simpa using hv') (fun v hv => by rw [Finset.mem_singleton.1 hv]; exact t) hL t' e hα
  rcases hor with ⟨h, -⟩ | ⟨h, -⟩
  · exact hno _ ⟨L', c, c', b, b', i0, P, Q, g, q1, q2, q3, h, rfl⟩
  · exact hno _ ⟨L', c', c, b, b', i0, P, Q, g, q1, q3, q2, h, rfl⟩

include hω hM hk hN in
/-- heights `H > 0`, `H = H*`, `N(W) H < 2 H`: if the function `f_H` is convex, then it is strictly convex on the fan -/
theorem conv : CONV cs χ ω k N := by
  classical
  intro H hH f hf hv hs
  obtain ⟨Hp, hst, hNH⟩ := hH
  have hE := o3 hω hM hN Hp hst hNH
  have hF := FANTIGHT.fan hω hM hk
  have HB : ∀ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ z, L z ≤ f z) → HBound cs χ ω H L := fun L h n g i => (h _).trans_eq (hv n g i)
  have h3 : ∀ n, Cand cs χ ω k f n → 3 ≤ n := by
    rintro _ ⟨L, c, c', b, b', i0, p, q, g, hL, t, t', ⟨⟨hc, hc'⟩, ⟨hb, hb'⟩, ⟨hE1, hx⟩, ⟨h1, h2⟩, f0, f0'⟩, rfl⟩
    obtain ⟨⟨g1, g2⟩, -⟩ := exp1 cs χ hM hb hb' hE1 hx h1 h2
    by_contra hlt
    have hd : FANCHAR.time χ (b' i0) q = FANCHAR.time χ (b i0) p + 2 := by have := not_le.1 hlt; linarith
    have hord := χ.order.cast_nonneg (α := ℤ)
    have hxc := (f0 (FANPAIRS.cls (b i0) p (ϱ g (FANCHAR.lft χ p (xv χ (b i0)))))).2 ⟨i0, p, le_rfl, by linarith, rfl⟩
    have hyc := (f0' (FANPAIRS.cls (b' i0) q (ϱ g (FANCHAR.lft χ q (xv χ (b' i0)))))).2 ⟨i0, q, h1, by linarith, rfl⟩
    obtain ⟨u1, i, e1⟩ := orb hω hM (cs := cs) (χ := χ) (FANCHAR.mem_ap cs χ hb i0) p g
    obtain ⟨u2, j, e2⟩ := orb hω hM (cs := cs) (χ := χ) (FANCHAR.mem_ap cs χ hb' i0) q g
    have r1 := ray_cls cs χ hM hk (FANCHAR.mem_ap cs χ hb i0) true p (ϱ g (FANCHAR.lft χ p (xv χ (b i0))))
    have r2 := ray_cls cs χ hM hk (FANCHAR.mem_ap cs χ hb' i0) true q (ϱ g (FANCHAR.lft χ q (xv χ (b' i0))))
    have s1 : (2 : ℝ) • xiRay χ k ⟨true, FANPAIRS.cls (b i0) p (ϱ g (FANCHAR.lft χ p (xv χ (b i0))))⟩ = zL χ (FANCHAR.time χ (b i0) p + 1) (ϱ u1 (ω i)) := by
      rw [r1, ← map_smul, e1]; simp
    have s2 : (2 : ℝ) • xiRay χ k ⟨true, FANPAIRS.cls (b' i0) q (ϱ g (FANCHAR.lft χ q (xv χ (b' i0))))⟩ = zL χ (FANCHAR.time χ (b i0) p + 1 + (2 : ℕ)) (ϱ u2 (ω j)) := by
      rw [r2, ← map_smul, e2, hd]; exact zL_congr (by simp; ring) _
    have a1 : L (zL χ (FANCHAR.time χ (b i0) p + 1) (ϱ u1 (ω i))) = H i := by
      rw [← s1, map_smul, t _ hxc, ray_val hω hM hk hf hv s1, smul_eq_mul]; ring
    have a2 : L (zL χ (FANCHAR.time χ (b i0) p + 1 + (2 : ℕ)) (ϱ u2 (ω j))) = H j := by
      rw [← s2, map_smul, t' _ hyc, ray_val hω hM hk hf hv s2, smul_eq_mul]; ring
    obtain ⟨_, ⟨c2, hc2, rfl⟩, m1, m2⟩ := FANTIGHT.near' hω hM hk Hp hst hE (HB L hL) (d := 2) (Or.inl le_rfl) (fun _ => ⟨N, hN, hNH⟩) _ a1 a2
    rw [← s1] at m1
    rw [← s2] at m2
    have half : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), (2 : ℝ) • z ∈ coneOf (xiRay χ k) c2 → z ∈ coneOf (xiRay χ k) c2 := fun z hz => by
      have := FANTIGHT.cone_scale (t := 1 / 2) (by norm_num) hz
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    have n1 := FANTIGHT.ray_mem hω hM hk (hF.1.2 c (Finset.mem_filter.1 hc).1 _ (Finset.singleton_subset_iff.2 hxc)) hc2 (half _ m1)
    have n2 := FANTIGHT.ray_mem hω hM hk (hF.1.2 c' (Finset.mem_filter.1 hc').1 _ (Finset.singleton_subset_iff.2 hyc)) hc2 (half _ m2)
    obtain ⟨c3, hc3, h4⟩ := FANPOLY.facet_cover cs χ hF _ hc2
    exact geo_ne cs χ hM hb hb' hE1 hx hc3 (h4 n1) (h4 n2) rfl rfl
  have hno := no_cand cs χ hM hω hk hf hs h3
  refine FANTIGHT.strict_of_pair hω hM hk hf (fun v h => ?_) fun L hL v v' h h' t t' => ?_
  · obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk h
    rw [ray_val hω hM hk hf hv e]; exact half_pos (Hp i)
  · have hL' := FANTIGHT.below_le hω hM hk hf hL
    obtain ⟨o, w⟩ := v
    obtain ⟨o', w'⟩ := v'
    cases o with
    | true => exact start hω hM hk hf hs hno hL' h h' t t'
    | false =>
      cases o' with
      | true => rw [Finset.pair_comm]; exact start hω hM hk hf hs hno hL' h' h t' t
      | false =>
        refine halves hω hM hk ?_
        have hz : ∀ x : CPFVtx B, ({⟨false, x⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k → ({⟨true, x⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k := fun x hx => by
          have := Xi_zeta cs hM χ hω k hk hx
          rwa [Finset.image_singleton] at this
        have hB : FANTIGHT.Below cs χ ω k f (L ∘ₗ zwL cs χ (-1) 1) := fun v hv0 => by
          obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hv0
          have h1 := (HB L hL').move (-1) 1 n g i
          rw [← e, map_smul, smul_eq_mul] at h1
          rw [ray_val hω hM hk hf hv e]; linarith
        have ht : ∀ x : CPFVtx B, ({⟨false, x⟩} : Finset (XiVtx B)) ∈ Xi cs χ ω k → L (xiRay χ k ⟨false, x⟩) = f (xiRay χ k ⟨false, x⟩) →
            (L ∘ₗ zwL cs χ (-1) 1) (xiRay χ k ⟨true, x⟩) = f (xiRay χ k ⟨true, x⟩) := fun x hx tx => by
          obtain ⟨n, g, i, e⟩ := FANTIGHT.ray_fwd hω hM hk hx
          have e1 : zmul χ (xiRay χ k ⟨false, x⟩) = zpw χ 1 (xiRay χ k ⟨false, x⟩) := by unfold zmul zpw; simp
          have e2 : (2 : ℝ) • xiRay χ k ⟨true, x⟩ = zL χ (1 + n) (ϱ g (ω i)) := by
            have h1 := FANTIGHT.Rm_zL (cs := cs) (χ := χ) 1 n 1 (ϱ g (ω i))
            rw [F16.Glue.geometricRepresentation_one_apply] at h1
            rw [ray_true, e1, ← h1, ← e, map_smul]
            congr 1
            show _ = zpw χ 1 (wmul cs 1 _)
            congr 1
            unfold wmul
            rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
          rw [ray_val hω hM hk hf hv e2]
          have h2 := FANTIGHT.Rm_zL (cs := cs) (χ := χ) (-1) (1 + n) 1 (ϱ g (ω i))
          rw [F16.Glue.geometricRepresentation_one_apply, zL_congr (show -1 + (1 + n) = n by ring), ← e2, ← e, map_smul] at h2
          have h3 := congrArg L h2
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, tx, ray_val hω hM hk hf hv e] at h3
          rw [LinearMap.comp_apply]; linarith
        exact start hω hM hk hf hs hno (FANTIGHT.below_le hω hM hk hf hB) (hz w h) (hz w' h') (ht w h t) (ht w' h' t')

end PartX8

theorem unitProof_FANO3 : UNIT_FANO3 := fun B W _ _ _ _ M cs hM χ ω hω k hk N hN =>
  have hC := conv hω hM hk hN
  ⟨fun H hH => o3 hω hM hN hH.1 hH.2.1 hH.2.2, fun H hH f hf hv hs => hC H hH f hf hv hs,
    fun H0 H1 h0 h1 hc => all_of_one hω hM hk hN hC h0 h1 hc, fun hS => of_start hω hM hk hN hC hS, equivs hω hM hk hN hC⟩

end FANO3
