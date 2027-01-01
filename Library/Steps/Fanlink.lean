/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sign1gal
public import Library.Base079.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANLINK

open F1 F16 F74
open HXT41 (levIdx)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The lift number `m` of a vector `v`: `(-γ)^m v`, with the Coxeter element `γ` of the bipartite sequence. -/
noncomputable def lft (χ : Bicolouring cs) (m : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m) v

/-- The time of the lift number `m` of the label `a`: the level of `a` plus `m (h + 2)`. -/
noncomputable def time (χ : Bicolouring cs) (a : B →₀ ℝ) (m : ℤ) : ℤ := (levIdx χ a : ℤ) + m * ((χ.order : ℤ) + 2)

end Defs

/-- For every finite irreducible Coxeter system, every colouring, the fundamental weights `ω` and the decoration `k` of the doubled fan:
let `a`, `b` be labels (almost positive roots) with the weight vectors `l_a`, `l_b` (`xv`), and let `v = (a, y)`, `v' = (b, y')` be vertices of `CPF(W)`.
Choose lifts `m` of `a` and `n` of `b` with times that satisfy `-1 ≤ t_b - t_a ≤ h + 1`. Then the pair `(v, v')` is linked in the sense of the definition of
the doubled fan (`y` and `y'` are positive multiples of `g ω_i` and `g u ω_j`, with the alternating product `u` of `max(|p' + 1 - p| - 2, 0)` factors) if and
only if one element `g` of `W` maps the weight vectors of the two lifts to the vectors `(-1)^m y` and `(-1)^n y'`, the points over the two lifts.
Such lifts exist for each pair of labels, and the lift number `m` can be prescribed. -/
def UNIT_FANLINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k →
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
        (∀ m : ℤ, ∃ n : ℤ, -1 ≤ time χ b n - time χ a m ∧ time χ b n - time χ a m ≤ χ.order + 1) ∧
        ∀ y y' : B →₀ ℝ, (∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)) →
          (∃ g : W, y' = F16.CoxeterSystem.geometricRepresentation cs g (xv χ b)) →
          ∀ m n : ℤ, -1 ≤ time χ b n - time χ a m → time χ b n - time χ a m ≤ χ.order + 1 →
            (mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, y'⟩ ↔
              ∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g (lft χ m (xv χ a)) = ((-1 : ℝ) ^ m) • y ∧
                F16.CoxeterSystem.geometricRepresentation cs g (lft χ n (xv χ b)) = ((-1 : ℝ) ^ n) • y')

end FANLINK

namespace FANLINK

open F1 F16 F74
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

theorem grp1 {W : Type} [Group W] (t f : W) (hf : f * f = 1) (q : ℕ) : (t * f) ^ q * f * ((t * f) ^ q)⁻¹ * (t * f) * ((t * f) ^ q * f) = (t * f) ^ q * f * t := by
  have h : (t * f) * (t * f) ^ q = (t * f) ^ q * (t * f) := by rw [← pow_succ', pow_succ]
  calc _ = (t * f) ^ q * f * ((t * f) ^ q)⁻¹ * ((t * f) * (t * f) ^ q) * f := by simp only [mul_assoc]
    _ = (t * f) ^ q * f * t * (f * f) := by rw [h]; group
    _ = _ := by rw [hf, mul_one]

theorem grp2 {W : Type} [Group W] (t f : W) (ht : t * t = 1) (q : ℕ) : (t * f) ^ q * t * ((t * f) ^ q)⁻¹ * (t * f) * (t * f) ^ q = (t * f) ^ q * f := by
  have h : (t * f) * (t * f) ^ q = (t * f) ^ q * (t * f) := by rw [← pow_succ', pow_succ]
  calc _ = (t * f) ^ q * t * ((t * f) ^ q)⁻¹ * ((t * f) * (t * f) ^ q) := by simp only [mul_assoc]
    _ = (t * f) ^ q * (t * t) * f := by rw [h]; group
    _ = _ := by rw [ht, mul_one]

theorem grp3 {W : Type} [Group W] (g t : W) (ht : t * t = 1) : g * t * g⁻¹ * (g * t) = g := by
  calc _ = g * (t * t) := by group
    _ = _ := by rw [ht, mul_one]

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "γ" => (χ.prod true * χ.prod false)

theorem mul_ap (g g' : W) (v : B →₀ ℝ) : ϱ (g * g') v = ϱ g (ϱ g' v) := by rw [map_mul]; rfl

theorem sq (e : Bool) : χ.prod e * χ.prod e = 1 := by
  exact F44.Bridge.prod_mul_self cs χ e

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem fixw {e : Bool} {i : B} (hi : χ.colour i ≠ e) : ϱ (χ.prod e) (ω i) = ω i := F44.Orth.prod_weight_ne cs χ hω hi

include hM hω in
/-- at neighbouring levels the two places of the second label give the same condition -/
theorem swap1 {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : levIdx χ a = levIdx χ b + 1) :
    ∃ g : W, ϱ g (xv χ a) = xv χ a ∧ ϱ g (ϱ γ (xv χ b)) = xv χ b := by
  obtain ⟨ha1, ha2⟩ := F79.Base.spec cs hM χ ha
  obtain ⟨hb1, hb2⟩ := F79.Base.spec cs hM χ hb
  rcases Nat.even_or_odd' (levIdx χ b) with ⟨q, hq | hq⟩
  · rw [hq] at hb1 hb2; rw [h, hq] at ha1 ha2
    obtain ⟨i, hi, -, hxb⟩ := HXT42.lev_even cs hM χ hω hb1 hb2
    obtain ⟨j, hj, -, hxa⟩ := HXT42.lev_odd cs hM χ hω ha1 ha2
    refine ⟨γ ^ q * χ.prod false * (γ ^ q)⁻¹, ?_, ?_⟩
    · rw [hxa, map_smul, ← mul_ap, inv_mul_cancel_right, mul_ap, fixw cs χ hω (by rw [hj]; decide)]
    · rw [hxb, map_smul, map_smul, ← mul_ap, ← mul_ap]
      rw [grp1 _ _ (sq cs χ false), mul_ap, fixw cs χ hω (by rw [hi]; decide)]
  · rw [hq] at hb1 hb2; rw [h, hq] at ha1 ha2
    obtain ⟨j, hj, -, hxb⟩ := HXT42.lev_odd cs hM χ hω hb1 hb2
    obtain ⟨i, hi, -, hxa⟩ := HXT42.lev_even cs hM χ hω (m := q + 1) (by omega) (by rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring]; exact ha2)
    have e : γ ^ (q + 1) * χ.prod false = γ ^ q * χ.prod true := by
      rw [pow_succ, mul_assoc, mul_assoc, sq, mul_one]
    refine ⟨γ ^ q * χ.prod true * (γ ^ q)⁻¹, ?_, ?_⟩
    · rw [hxa, map_smul, ← mul_ap, e, grp3 _ _ (sq cs χ true), mul_ap, fixw cs χ hω (by rw [hi]; decide)]
    · rw [hxb, map_smul, map_smul, ← mul_ap, ← mul_ap]
      rw [grp2 _ _ (sq cs χ true), mul_ap, fixw cs χ hω (by rw [hj]; decide)]

include hM hω in
/-- the same at the two ends of the window -/
theorem swap2 {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : levIdx χ a = 0) (h' : levIdx χ b = χ.order + 1) :
    ∃ g : W, ϱ g (xv χ a) = xv χ a ∧ ϱ g (xv χ b) = ϱ γ⁻¹ (xv χ b) := by
  obtain ⟨ha1, ha2⟩ := F79.Base.spec cs hM χ ha
  obtain ⟨hb1, hb2⟩ := F79.Base.spec cs hM χ hb
  rw [h] at ha1 ha2; rw [h'] at hb2
  obtain ⟨i, hi, -, hxa⟩ := HXT42.lev_even cs hM χ hω (m := 0) (by omega) ha2
  rw [(F44.top_levels cs χ (F44.OptApi.levelsL1_at cs hM χ)).2] at hb2
  obtain ⟨j, hj, rfl⟩ := hb2
  have h1 : simpleRoot j ∈ lev χ (2 * 0 + 1) := by simp only [lev]; exact ⟨simpleRoot j, ⟨j, hj, rfl⟩, rfl⟩
  obtain ⟨j', hj', e1, e2⟩ := HXT42.lev_odd cs hM χ hω (m := 0) (by omega) h1
  have hjj : j' = j := by
    rw [pow_zero, map_one, Module.End.one_apply] at e1
    exact (Finsupp.single_left_injective one_ne_zero e1).symm
  subst hjj
  have hxb : xv χ (-simpleRoot j') = -((1 / 2 : ℝ) • ω j') := by
    rw [F47.OptApi.xv_neg, e2, pow_zero, map_one, Module.End.one_apply]
  have hinv : γ⁻¹ = χ.prod false * χ.prod true := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (sq cs χ true), inv_eq_of_mul_eq_one_left (sq cs χ false)]
  refine ⟨χ.prod false * χ.prod true * χ.prod false, ?_, ?_⟩
  · rw [hxa, pow_zero, one_mul, map_smul, ← mul_ap, mul_assoc, sq, mul_one, mul_ap, fixw cs χ hω (by rw [hi]; decide)]
  · rw [hxb, map_neg, map_neg, map_smul, map_smul, mul_ap, fixw cs χ hω (by rw [hj']; decide), hinv]

end

/-- Source. The fan paper, Lemma 5.2 (with Remark 5.3) and the geometry paper, Lemma 2.10; a step towards Theorem B, where the pairs of facets of the two copies are described by one element g.

Hand proof. The formal relation (mixedAdj) has an equivalent form, proved earlier in this library, with the level p of the label a and the level p' of the label b in [0,
h+1]: there is u in W with u l_a = y and u z = y', where z = gamma l_b if p' + 2 <= p and z = l_b otherwise. We use this form. Multiply the element g of the claim by
gamma^m on the right. Then the condition of the claim becomes: there is u with u l_a = y and u gamma^j l_b = y', where j = n - m. (The signs (-1)^m and (-1)^n cancel.)
Since -1 <= p' - p + j (h+2) <= h + 1 and both levels lie in [0, h+1], j is -1, 0 or 1. For j = 0 the inequality gives p' >= p - 1, so z = l_b and the conditions are the
same. For j = 1 and p' + 2 <= p, z = gamma l_b and they are the same again. For j = 1 and p' + 2 > p, the inequality gives p = p' + 1. For j = -1 it gives p = 0 and p' =
h + 1. In these two cases there is an element q of W with q l_a = l_a that maps one of the two candidates for the second vector to the other one: a conjugate of c_0 or
c_1 by a power of gamma, because l_a is the image of a weight that this factor fixes; for j = -1 it is c_0 c_1 c_0. Replacing u by u q^(-1) or u q changes one condition
into the other. The lifts exist: for a given m take n = m if p <= p' + 1 and n = m + 1 otherwise.

Fidelity. A vertex is a label with a point, so the printed [x; y] is the label of x with the point (-1)^m y; this is the reason for the signs. The printed "y = g l_x and
y' = g l_b" is the right side of the equivalence. The formal relation mixedAdj on the left side is not the printed Definition 1.1: it says that one g in W carries y and
y' to positive multiples of omega_i and of u omega_j, where u is the alternating product of max(|p'+1-p|-2, 0) factors c_0, c_1. This theorem gives the equivalence of the
two. The existence of the lifts is an extra clause. The labels are the almost positive roots beta(x) = c_0 d_x of the print, so gamma is here c_1 c_0 = c_0 (c_0 c_1) c_0.
The clause of Theorem B on the maximal cones is not stated here; it follows with the other parts of Theorem B. -/
theorem unitProof_FANLINK : UNIT_FANLINK := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk a ha b hb
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have ha1 := (F79.Base.spec cs hM χ ha).1
  have hb1 := (F79.Base.spec cs hM χ hb).1
  constructor
  · intro m
    by_cases h : (levIdx χ a : ℤ) ≤ levIdx χ b + 1
    · exact ⟨m, by unfold time; omega, by unfold time; omega⟩
    · exact ⟨m + 1, by unfold time; rw [add_mul]; omega, by unfold time; rw [add_mul]; omega⟩
  · rintro y y' ⟨g, rfl⟩ ⟨g', rfl⟩ m n h1 h2
    rw [F79.Base.mixIff cs hM χ ω hω k hk ha hb]
    set c := χ.prod true * χ.prod false with hc
    have hsg : ∀ (m : ℤ) (x z : B →₀ ℝ) (u : W), F16.CoxeterSystem.geometricRepresentation cs u (lft χ m x) = ((-1 : ℝ) ^ m) • z ↔
        F16.CoxeterSystem.geometricRepresentation cs (u * c ^ m) x = z := by
      intro m x z u
      unfold lft
      rw [map_smul, ← mul_ap]
      exact (smul_right_injective _ (zpow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0))).eq_iff
    simp only [hsg]
    -- move the first lift to the base
    have hbase : (∃ u : W, F16.CoxeterSystem.geometricRepresentation cs (u * c ^ m) (xv χ a) = F16.CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          F16.CoxeterSystem.geometricRepresentation cs (u * c ^ n) (xv χ b) = F16.CoxeterSystem.geometricRepresentation cs g' (xv χ b)) ↔
        ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = F16.CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          F16.CoxeterSystem.geometricRepresentation cs (u * c ^ (n - m)) (xv χ b) = F16.CoxeterSystem.geometricRepresentation cs g' (xv χ b) := by
      constructor
      · rintro ⟨u, hu, hu'⟩
        exact ⟨u * c ^ m, hu, by rw [mul_assoc, ← zpow_add, add_sub_cancel]; exact hu'⟩
      · rintro ⟨u, hu, hu'⟩
        refine ⟨u * (c ^ m)⁻¹, by rw [inv_mul_cancel_right]; exact hu, ?_⟩
        rw [mul_assoc, ← zpow_neg, ← zpow_add, show -m + n = n - m by ring]; exact hu'
    rw [hbase]
    -- a change by an element that fixes the first vector
    have hch : ∀ z z' : B →₀ ℝ, (∃ q : W, F16.CoxeterSystem.geometricRepresentation cs q (xv χ a) = xv χ a ∧ F16.CoxeterSystem.geometricRepresentation cs q z = z') →
        ((∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = F16.CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
            F16.CoxeterSystem.geometricRepresentation cs u z = F16.CoxeterSystem.geometricRepresentation cs g' (xv χ b)) ↔
          ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = F16.CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
            F16.CoxeterSystem.geometricRepresentation cs u z' = F16.CoxeterSystem.geometricRepresentation cs g' (xv χ b)) := by
      rintro z z' ⟨q, hq, rfl⟩
      have hq' : F16.CoxeterSystem.geometricRepresentation cs q⁻¹ (xv χ a) = xv χ a := by
        conv_lhs => rw [← hq, ← mul_ap, inv_mul_cancel, map_one, Module.End.one_apply]
      constructor
      · rintro ⟨u, hu, hu'⟩
        exact ⟨u * q⁻¹, by rw [mul_ap, hq', hu], by rw [← mul_ap, inv_mul_cancel_right]; exact hu'⟩
      · rintro ⟨u, hu, hu'⟩
        exact ⟨u * q, by rw [mul_ap, hq, hu], by rw [mul_ap]; exact hu'⟩
    simp only [mul_ap cs _ (c ^ (n - m))]
    apply hch
    -- the possible differences of the lift numbers
    obtain ⟨j, hj⟩ : ∃ j, n - m = j := ⟨_, rfl⟩
    have hd : time χ b n - time χ a m = (levIdx χ b : ℤ) - levIdx χ a + j * ((χ.order : ℤ) + 2) := by unfold time; rw [← hj]; ring
    rw [hd] at h1 h2
    rw [hj]
    have hone : F16.CoxeterSystem.geometricRepresentation cs 1 = 1 := map_one _
    have hj1 : j < 2 := by by_contra h; nlinarith
    have hj2 : -2 < j := by by_contra h; nlinarith
    obtain rfl | rfl | rfl : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    · have e1 : levIdx χ a = 0 := by omega
      have e2 : levIdx χ b = χ.order + 1 := by omega
      rw [ite_eq_right (by omega), pow_zero, zpow_neg_one, hone, Module.End.one_apply]
      exact swap2 cs χ hM hω ha hb e1 e2
    · rw [ite_eq_right (by omega), pow_zero, zpow_zero]
      exact ⟨1, by rw [hone]; rfl, by rw [hone]; rfl⟩
    · rw [zpow_one]
      by_cases h : levIdx χ b + 2 ≤ levIdx χ a
      · rw [ite_eq_left h, pow_one]
        exact ⟨1, by rw [hone]; rfl, by rw [hone]; rfl⟩
      · rw [ite_eq_right h, pow_zero, hone, Module.End.one_apply]
        obtain ⟨q, hq, hq'⟩ := swap1 cs χ hM hω ha hb (by omega)
        refine ⟨q⁻¹, ?_, ?_⟩
        · conv_lhs => rw [← hq, ← mul_ap, inv_mul_cancel, map_one, Module.End.one_apply]
        · conv_lhs => rw [← hq', ← mul_ap, inv_mul_cancel, map_one, Module.End.one_apply]

end FANLINK
