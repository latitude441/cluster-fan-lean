/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanchar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANTRUNC

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The form with `⟨α, α⟩ = 2` for the roots. -/
noncomputable def ip (M : CoxeterMatrix B) (u v : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M u v

/-- `C_p`: the product of the reflections in the roots of the lifts of the cluster listed by `a` at the time `p` (these roots are pairwise orthogonal). A label
`a i` has a lift at the time `p` if and only if `h + 2` divides `p` minus its level, and the quotient is the number of the lift. -/
noncomputable def CR (χ : Bicolouring cs) (a : B → B →₀ ℝ) (p : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - ∑ i, if ((χ.order : ℤ) + 2) ∣ p - levIdx χ (a i) then
    ip M (lft χ ((p - levIdx χ (a i)) / ((χ.order : ℤ) + 2)) (a i)) v • lft χ ((p - levIdx χ (a i)) / ((χ.order : ℤ) + 2)) (a i) else 0

/-- `C_{s-k} ⋯ C_{s-2} C_{s-1} v`, a product of `k` factors. -/
noncomputable def walk (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : ℕ → (B →₀ ℝ)
  | 0 => v
  | k + 1 => CR χ a (s - (k + 1)) (walk χ a s v k)

end Defs

/-- Let `a` list a cluster `C`. Let `b` and `y` be labels with the lifts `n` and `m` at the times `T` and `s`, with
`-1 ≤ T - s ≤ h - 1`. Let `N i` be the number of the lift of `a i` with its time in `[T - h, T + 1]`, and let `d_b = ∑ g_i d_{a_i}` over these lifts. Then
the part `P` of the sum `∑ g_i ⟨d_{a_i}, l_y⟩` over the lifts with a time `≥ s`, and the part `Q` over the lifts with a time `< s`, are not negative, and
`P + Q = ⟨d_b, l_y⟩`. If `Q = 0`, then there is `w` in `W` with `w l_b = l_b` and `w C_{T-h} ⋯ C_{s-1} l_y = l_y`.

Source. Proposition 3.4 of "Cluster parking functions and the doubled cluster fan" and Proposition 2.23 of "Convex polytopes and cluster stability spaces from doubled cluster fans" (truncation).

Hand proof. Let `d_b = sum_a G_ab d_a` over the lifts of the cluster in the window from `T-h` to `T+1`, and let `y` be the place at the time `s`.
(1) The coefficient of a lift at the time `T+1` is zero, because the matrix is triangular and such a lift has the product zero with the neighbours in time. The sum `P + Q = <d_b, l_y>` is the product of the expansion with `l_y`.
(2) The sum `Q`. Apply to the vectors, one time after the other, the products of the reflections of the cluster at the times `T-h, ..., s-1`. This changes `l_a` to `l_a - d_a` for the lifts with `t_a < s` and gives
`Q = <l_y, l_b> - <l_y, l'_b>`, where `l'_b` is the image of `l_b`. The vector `l'_b` is reached from `l_b` by a chain of steps; each step subtracts a nonnegative multiple of a root at a time in the next `h` times. All these roots have a
nonnegative product with `l_y`. So `Q >= 0`.
(3) The sum `P` is treated in the same way with the times `s, ..., T` and a chain that starts at `l_y`. So `P >= 0`.
(4) Let `Q = 0`. Then each step of the chain in (2) is trivial or has a root orthogonal to `l_y`. The reflections in the roots of the second kind fix `l_y`, and their product takes `l_b` to `l'_b`. The inverse of this product,
multiplied by the product of the reflections of the cluster, is the element `g`: it fixes `l_b` and takes the moved vector of `y` to `l_y`.

Fidelity. The same statement with the same range `-1 <= T - s <= h-1`. The cluster is given as a list of labels with a lift of each label in the window. The proof has another form than the printed one: the paper writes `P` and `Q` as
differences of products with fundamental weights and uses the subword property of the Bruhat order; the formal proof follows the chain of the reflections directly. -/
def UNIT_FANTRUNC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ a : B → B →₀ ℝ, Lists χ a → ∀ b ∈ aPos cs, ∀ y ∈ aPos cs, ∀ n m : ℤ,
      -1 ≤ time χ b n - time χ y m → time χ b n - time χ y m ≤ χ.order - 1 →
      ∀ (N : B → ℤ) (g : B → ℝ), (∀ i, time χ b n - χ.order ≤ time χ (a i) (N i) ∧ time χ (a i) (N i) ≤ time χ b n + 1) →
        lft χ n b = ∑ i, g i • lft χ (N i) (a i) →
        0 ≤ (∑ i, if time χ y m ≤ time χ (a i) (N i) then g i * ip M (lft χ (N i) (a i)) (lft χ m (xv χ y)) else 0) ∧
        0 ≤ (∑ i, if time χ (a i) (N i) < time χ y m then g i * ip M (lft χ (N i) (a i)) (lft χ m (xv χ y)) else 0) ∧
        (∑ i, if time χ y m ≤ time χ (a i) (N i) then g i * ip M (lft χ (N i) (a i)) (lft χ m (xv χ y)) else 0) +
            (∑ i, if time χ (a i) (N i) < time χ y m then g i * ip M (lft χ (N i) (a i)) (lft χ m (xv χ y)) else 0) = ip M (lft χ n b) (lft χ m (xv χ y)) ∧
        ((∑ i, if time χ (a i) (N i) < time χ y m then g i * ip M (lft χ (N i) (a i)) (lft χ m (xv χ y)) else 0) = 0 →
          ∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w (lft χ n (xv χ b)) = lft χ n (xv χ b) ∧
            F16.CoxeterSystem.geometricRepresentation cs w (walk χ a (time χ y m) (lft χ m (xv χ y)) (time χ y m - time χ b n + χ.order).toNat) = lft χ m (xv χ y))

end FANTRUNC

namespace FANTRUNC

open F1 F16 F74 FANCHAR SGAL SGAL.Gal
open HXT41 (levIdx)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Chain
variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V}

theorem Ch.append {t : ℤ} {Y X Z : V} (h : G.Ch t Y X) (h' : G.Ch t X Z) : G.Ch t Y Z := by
  induction h with
  | refl X => exact h'
  | step Y X β s h1 h2 h3 h4 _ ih => exact Ch.step _ _ β s h1 h2 h3 h4 (ih h')

/-- the chain of the negative vectors in the opposite order -/
theorem Ch.neg {t : ℤ} {Y X : V} (h : G.Ch t Y X) : G.Ch t (-X) (-Y) := by
  induction h with
  | refl X => exact Ch.refl _
  | step Y X β s h1 h2 h3 h4 _ ih =>
    refine Ch.append ih (Ch.step _ _ β s h1 h2 h3 ?_ ?_)
    · rw [map_neg, map_sub, map_smul, G.norm h1, smul_eq_mul]; linarith
    · have : -(Y - G.B β Y • β) - G.B β (-(Y - G.B β Y • β)) • β = -Y := by
        rw [map_neg, map_sub, map_smul, G.norm h1, smul_eq_mul]; module
      rw [this]; exact Ch.refl _

/-- the walk of the weight vector of a place forwards from its own time goes up -/
theorem chain_up {C : ℤ → Finset V} (hC : Clu G C) (s : ℤ) {e : V} (he : e ∈ G.Fr s) : ∀ n : ℕ, n ≤ G.h → G.Ch (s + n) (G.X e) (G.run C s n (G.X e)) := by
  intro n
  induction n with
  | zero => intro _; exact Ch.refl _
  | succ n ih =>
    intro hn
    push_cast
    rw [← add_assoc, run_succ]
    have h := Ch.forward (Ch.neg (ih (by omega))) (fun α hα => by
      rw [map_neg, G.symm, neg_nonpos]; exact G.wt_pos he (by omega) (by omega) hα) _ (hC.sub (s + n))
    have h' := Ch.neg h
    rwa [neg_neg, map_neg, neg_neg] at h'

/-- equality at the two ends of a chain -/
theorem Ch.equal {t : ℤ} {Y X : V} (hc : G.Ch t Y X) (S : Set (V →ₗ[ℝ] V)) (h1 : LinearMap.id ∈ S) (hm : ∀ f ∈ S, ∀ g ∈ S, f ∘ₗ g ∈ S)
    (hr : ∀ s, ∀ β ∈ G.Fr s, G.rf {β} ∈ S) (l : V) (hσ : ∀ s p, t ≤ s → s < t + G.h → p ∈ G.Fr s → 0 ≤ G.B l p) (he : G.B l Y = G.B l X) :
    ∃ w ∈ S, w l = l ∧ w X = Y := by
  induction hc with
  | refl X => exact ⟨_, h1, rfl, rfl⟩
  | step Y X β s hβ k1 k2 k3 hc ih =>
    have e1 := Ch.le hc (G.B l) hσ
    have e2 : G.B l (Y - G.B β Y • β) = G.B l Y - G.B β Y * G.B l β := by rw [map_sub, map_smul, smul_eq_mul]
    have k4 := hσ s β k1 k2 hβ
    have k5 : G.B β Y * G.B l β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k3 k4
    have k6 : G.B β Y * G.B l β = 0 := by linarith
    obtain ⟨w, hwS, hw1, hw2⟩ := ih (by linarith)
    rcases mul_eq_zero.1 k6 with h | h
    · exact ⟨w, hwS, hw1, by rw [hw2, h, zero_smul, sub_zero]⟩
    · refine ⟨G.rf {β} ∘ₗ w, hm _ (hr s β hβ) _ hwS, ?_, ?_⟩
      · rw [LinearMap.comp_apply, hw1, rf_apply, Finset.sum_singleton, G.symm, h, zero_smul, sub_zero]
      · rw [LinearMap.comp_apply, hw2, rf_apply, Finset.sum_singleton]
        exact refl_refl hβ Y

theorem run_left (C : ℤ → Finset V) (s0 : ℤ) (n : ℕ) (v : V) : G.run C s0 (n + 1) v = G.run C (s0 + 1) n (G.rf (C s0) v) := by
  induction n with
  | zero => rw [run_succ, run_zero, run_zero]; simp
  | succ n ih => rw [run_succ, ih, run_succ]; congr 2; push_cast; ring_nf

end Chain

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the maps of the elements of `W` -/
noncomputable def SW (cs : CoxeterSystem M W) : Set ((B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := Set.range (F16.CoxeterSystem.geometricRepresentation cs)

theorem SW_mul : ∀ f ∈ SW cs, ∀ g ∈ SW cs, f ∘ₗ g ∈ SW cs := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩

theorem SW_one : LinearMap.id ∈ SW cs := ⟨1, map_one _⟩

theorem SW_refl (s : ℤ) (β : B →₀ ℝ) (hβ : β ∈ (SGINST.gal cs χ hM).Fr s) : (SGINST.gal cs χ hM).rf ({β} : Finset (B →₀ ℝ)) ∈ SW cs := by
  obtain ⟨i, -, rfl⟩ := (SGINST.mem_Frm cs χ).mp hβ
  refine ⟨HXT190.gT χ s * cs.simple i * (HXT190.gT χ s)⁻¹, LinearMap.ext fun v => ?_⟩
  rw [rf_apply, Finset.sum_singleton, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  congr 2
  change _ = 2 * F16.CoxeterMatrix.geometricForm M (SGINST.rt cs χ s i) v
  unfold SGINST.rt
  conv_rhs => rw [← F16.Glue.geometricRepresentation_one_apply cs v, ← mul_inv_cancel (HXT190.gT χ s), F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricForm_geometricRepresentation]

theorem SW_rf (s : ℤ) (T : Finset (B →₀ ℝ)) (hT : T ⊆ (SGINST.gal cs χ hM).Fr s) : (SGINST.gal cs χ hM).rf T ∈ SW cs := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : (SGINST.gal cs χ hM).rf ∅ = LinearMap.id := LinearMap.ext fun v => by rw [rf_apply]; simp
    rw [this]; exact SW_one cs
  | insert a T haT ih =>
    have h1 := hT (Finset.mem_insert_self _ _)
    have h2 : T ⊆ (SGINST.gal cs χ hM).Fr s := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have : (SGINST.gal cs χ hM).rf (insert a T) = (SGINST.gal cs χ hM).rf T ∘ₗ (SGINST.gal cs χ hM).rf ({a} : Finset (B →₀ ℝ)) := LinearMap.ext fun v => by
      have e : (SGINST.gal cs χ hM).rf ({a} : Finset (B →₀ ℝ)) v = v - (SGINST.gal cs χ hM).B a v • a := by rw [rf_apply, Finset.sum_singleton]
      rw [LinearMap.comp_apply, e, rf_refl_of_notMem h2 h1 haT]
    rw [this]; exact SW_mul cs _ (ih h2) _ (SW_refl cs χ hM s a h1)

theorem SW_run {C : ℤ → Finset (B →₀ ℝ)} (hC : Clu (SGINST.gal cs χ hM) C) (s0 : ℤ) (n : ℕ) : (SGINST.gal cs χ hM).run C s0 n ∈ SW cs := by
  induction n with
  | zero => exact SW_one cs
  | succ n ih => exact SW_mul cs _ (SW_rf cs χ hM _ _ (hC.sub _)) _ ih

theorem X_lft (m : ℤ) (v : B →₀ ℝ) : xv χ (lft χ m v) = lft χ m (xv χ v) := by
  rw [F47.OptApi.xv_eq_iff']
  conv_rhs => rw [← F47.OptApi.xv_sub' cs χ v]
  unfold lft
  rw [map_smul, map_sub, smul_sub, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← zpow_one_add, ← zpow_add_one, add_comm]

include hM in
theorem mem_Fr {v : B →₀ ℝ} (hv : v ∈ aPos cs) (m : ℤ) : lft χ m v ∈ (SGINST.gal cs χ hM).Fr (time χ v m) := by
  obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ hv
  have h0 : v ∈ (SGINST.gal cs χ hM).Fr (levIdx χ v) := by
    change v ∈ SGINST.Frm cs χ (levIdx χ v)
    rw [SGINST.mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h1]
    exact h2
  exact (SGINST.deck cs χ hM).mem_Fr h0 m

theorem CR_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (p : ℤ) (v : B →₀ ℝ) :
    CR χ a p v = (SGINST.gal cs χ hM).rf (CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) p) v := by
  classical
  rw [rf_apply]
  have e1 : ∀ F : (B →₀ ℝ) → (B →₀ ℝ), ∑ x ∈ CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) p, F x =
      ∑ i, if (levIdx χ (a i) : ℤ) = p % ((χ.order : ℤ) + 2) then F (lft χ (p / ((χ.order : ℤ) + 2)) (a i)) else 0 := by
    intro F
    unfold CL
    refine (@Finset.sum_image _ _ _ _ (_) (_) _ _ (fun x _ y _ h => (SGINST.deck cs χ hM).inj _ h)).trans ?_
    rw [Finset.sum_filter]
    exact @Finset.sum_image _ _ _ _ (_) (_) _ _ ha.1.injOn
  rw [e1]
  unfold CR
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hb := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1
  have e0 := Int.mul_ediv_add_emod p ((χ.order : ℤ) + 2)
  by_cases hc : (levIdx χ (a i) : ℤ) = p % ((χ.order : ℤ) + 2)
  · have hd : p - levIdx χ (a i) = (p / ((χ.order : ℤ) + 2)) * ((χ.order : ℤ) + 2) := by rw [hc]; linarith [mul_comm ((χ.order : ℤ) + 2) (p / ((χ.order : ℤ) + 2))]
    rw [ite_eq_left (by rw [hd]; exact Dvd.intro_left _ rfl), hd, Int.mul_ediv_cancel _ hLp.ne']
    exact (ite_eq_left hc).symm
  · rw [ite_eq_right]
    · exact (ite_eq_right hc).symm
    · rintro ⟨k, hk⟩
      exact hc ((Int.ediv_emod_unique hLp).mpr ⟨by linarith, by positivity, by omega⟩ : p / ((χ.order : ℤ) + 2) = k ∧ p % ((χ.order : ℤ) + 2) = levIdx χ (a i)).2.symm

theorem run_walk {a : B → B →₀ ℝ} (ha : Lists χ a) (hC : Clu (SGINST.gal cs χ hM) (CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)))) (s : ℤ) (v : B →₀ ℝ) (k : ℕ) :
    (SGINST.gal cs χ hM).run (CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ))) (s - k) k (walk χ a s v k) = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_left]
    change (SGINST.gal cs χ hM).run _ _ k ((SGINST.gal cs χ hM).rf _ (CR χ a (s - (k + 1)) (walk χ a s v k))) = v
    rw [CR_eq cs χ hM ha]
    push_cast
    rw [rf_invol (hC.sub _), show s - ((k : ℤ) + 1) + 1 = s - k by ring]
    exact ih

end

theorem unitProof_FANTRUNC : UNIT_FANTRUNC := by
  intro B W _ _ M _ _ cs hM χ a ha b hb y hy n m h1 h2 N g hN hg
  obtain ⟨Γ, hP, -⟩ := pr cs χ hM ha ha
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

end FANTRUNC
