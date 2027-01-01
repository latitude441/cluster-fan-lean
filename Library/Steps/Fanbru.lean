/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fancone
public import Library.Steps.Fancutf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANBRU

open F1 F16 F74 FANCHAR FANTRUNC FANPLACE FANCONE

/-- The Bruhat order: `u ≤ v` if there is a chain from `u` to `v` in which each step multiplies by a reflection of `W` from the left and makes the length
larger. -/
def Br {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen fun u v => ∃ t, cs.IsReflection t ∧ v = t * u ∧ cs.length u < cs.length v

/-- Lemma 3.3: for `u ≤ v` in the Bruhat order, `⟨ω_i, v ω_j⟩ ≤ ⟨ω_i, u ω_j⟩`; if equality holds, then `g ω_i = ω_i` and `g v ω_j = u ω_j` for some `g` in `W`.

Source. Lemma 3.3 of the paper on the doubled cluster fan.

Hand proof. By the definition of the Bruhat order it is enough to treat one step and then to go along a chain. Let v =
t u with t = s_beta, beta a positive root, and let v be longer than u. Then u^-1 beta is positive, since otherwise t u
would be shorter than u. The reflection formula gives <omega_i, u omega_j> - <omega_i, v omega_j> = <u^-1 beta,
omega_j> <omega_i, beta> up to a positive factor. Both factors are coefficients of positive roots, so the difference
is >= 0. If it is 0, one factor is 0. If the coefficient of u^-1 beta at j is 0, then v omega_j = u omega_j, and the
element g of the previous step serves again. If the coefficient of beta at i is 0, then s_beta fixes omega_i, and g
s_beta serves. Along a chain the inequalities add up, and equality at the ends forces equality at each step, so the
second claim follows by induction.

Fidelity. Same statement, for any finite Coxeter system, irreducible or not. The formal weights are normalised with a
factor 1/2, which does not change the signs. The Bruhat order is the reflexive and transitive closure of the left
multiplications by reflections that increase the length.
-/
def BRUHAT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (u v : W) (i j : B), Br cs u v →
      FANPLACE.ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs v ((1 / 2 : ℝ) • ω j)) ≤
          FANPLACE.ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs u ((1 / 2 : ℝ) • ω j)) ∧
        (FANPLACE.ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs v ((1 / 2 : ℝ) • ω j)) =
            FANPLACE.ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs u ((1 / 2 : ℝ) • ω j)) →
          ∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g ((1 / 2 : ℝ) • ω i) = (1 / 2 : ℝ) • ω i ∧
            F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs v ((1 / 2 : ℝ) • ω j)) =
              F16.CoxeterSystem.geometricRepresentation cs u ((1 / 2 : ℝ) • ω j))

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

open Classical in
/-- `c^C_s`: the product of the (commuting) simple reflections `s_i` over the nodes `i ∈ I_s` for which the place `(s, i)` is not a lift of a label of `C`. -/
noncomputable def cC (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) : W :=
  (Finset.univ.filter fun i => Pl χ (s, i) ∧ ¬ Lif χ a (s, i)).noncommProd cs.simple fun i hi j hj _ =>
    χ.comm i j ((Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2.1.trans (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2.1.symm)

/-- `c^C_s c^C_{s+1} ⋯ c^C_{s+n-1}`, a product of `n` factors. -/
noncomputable def cW (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) : ℕ → W
  | 0 => 1
  | n + 1 => cC χ a s * cW χ a (s + 1) n

open Classical in
/-- `C_s v`: the product of the reflections in the (pairwise orthogonal) roots `d_a` of the lifts `a` of `C` at the time `s`. -/
noncomputable def Cs (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - ∑ i, if Lif χ a (s, i) then FANPLACE.ip M (dd χ (s, i)) v • dd χ (s, i) else 0

end Defs

/-- Formula (3.1): `C_s F_{s+1} = F_s c^C_s`; and the last claim of Lemma 3.2: for a place `b = (T, j)` and the expansion `d_b = ∑ g_x d_x` over a set `Z` of
lifts of `C` in the window `[T - h, T + 1]`, and for `T - h - 1 ≤ s ≤ T + 1`, the vector `y^s_C(b) = l_b - ∑_{t_x < s} g_x d_x` is `F_s c^C_s c^C_{s+1} ⋯ c^C_T ω_j`.

Source. The last claim of Lemma 3.2 of the paper on the doubled cluster fan.

Hand proof. Let F_s be the partial product of the factors of the Coxeter element from time s, and let C_s be the
product of the reflections of the labels of C at time s. First, C_s F_(s+1) = F_s c_s, where c_s is the product of the
simple reflections of the nodes i at time s for which (s, i) is not a lift of a label of C. Indeed the reflection in
d_(s,i) is F_s s_i F_s^-1, and F_(s+1) is F_s times all simple reflections at time s, so the reflections of the labels
of C cancel. Now let y_s be l_b minus the terms g_x d_x with t_x < s, and go down from s = T + 1. The coefficient at
time T + 1 is 0, so y_(T+1) = l_b - d_b = gamma l_b = F_(T+1) omega_j. In the step from s + 1 to s the product C_s of
reflections puts back the terms at time s: C_s y_(s+1) = y_s. With the first formula, y_s = F_s c_s c_(s+1) ... c_T
omega_j, which is the claim.

Fidelity. Only the last claim of the lemma, with the formula C_s F_(s+1) = F_s c_s. The expansion runs over the
explicit set of lifts of labels of C with times from T - h to T + 1. The two cut formulas of the lemma are other
theorems.
-/
def SUBWORD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ a : B → B →₀ ℝ, Lists χ a →
      (∀ (s : ℤ) (v : B →₀ ℝ), Cs χ a s (F16.CoxeterSystem.geometricRepresentation cs (Fs χ (s + 1)) v) =
        F16.CoxeterSystem.geometricRepresentation cs (Fs χ s * cC χ a s) v) ∧
      ∀ (b : ℤ × B) (Z : Finset (ℤ × B)) (g : ℤ × B → ℝ), Pl χ b → (∀ x ∈ Z, Lif χ a x ∧ b.1 - χ.order ≤ x.1 ∧ x.1 ≤ b.1 + 1) → dd χ b = ∑ x ∈ Z, g x • dd χ x →
        ∀ (s : ℤ) (n : ℕ), b.1 - χ.order - 1 ≤ s → s + n = b.1 + 1 →
          ll χ ω b - ∑ x ∈ Z.filter (fun x => x.1 < s), g x • dd χ x = F16.CoxeterSystem.geometricRepresentation cs (Fs χ s * cW χ a s n) ((1 / 2 : ℝ) • ω b.2)

def UNIT_FANBRU : Prop := BRUHAT ∧ SUBWORD

end FANBRU

namespace FANBRU

open F1 F16 F74 FANCHAR FANPLACE FANCONE SGINST
open HXT41 (levIdx)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Bru
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- A positive root that `u⁻¹` makes negative gives a shorter element. -/
theorem shorter : ∀ (n : ℕ) (u w : W) (i : B), cs.length u ≤ n → ρ w (simpleRoot i) ∈ positiveRoots cs → ¬ IsNonneg (ρ u⁻¹ (ρ w (simpleRoot i))) →
    cs.length (w * cs.simple i * w⁻¹ * u) < cs.length u := by
  intro n
  induction n with
  | zero =>
    intro u w i hu hp hn
    have : u = 1 := cs.length_eq_zero_iff.1 (by omega)
    subst this
    rw [inv_one, F16.Glue.geometricRepresentation_one_apply] at hn
    exact absurd hp.2 hn
  | succ n ih =>
    intro u w i hu hp hn
    have hne : u ≠ 1 := by
      rintro rfl
      rw [inv_one, F16.Glue.geometricRepresentation_one_apply] at hn
      exact hn hp.2
    obtain ⟨j, hj⟩ := cs.exists_leftDescent_of_ne_one hne
    have hj' : cs.length (cs.simple j * u) < cs.length u := hj
    by_cases e : ρ w (simpleRoot i) = simpleRoot j
    · have h1 := F16.Glue.conj_eq_of_root_eq cs (w := w) (w' := 1) (i := i) (j := j) (by rw [F16.Glue.geometricRepresentation_one_apply]; exact e)
      rw [h1]; simpa using hj'
    · have h1 := F73.RootApi.simple_apply_mem_positiveRoots cs hp j e
      rw [← F16.Glue.geometricRepresentation_mul_apply] at h1
      have h2 := ih (cs.simple j * u) (cs.simple j * w) i (by omega) h1 (by
        rw [mul_inv_rev, cs.inv_simple, ← F16.Glue.geometricRepresentation_mul_apply]
        rw [show u⁻¹ * cs.simple j * (cs.simple j * w) = u⁻¹ * w by
          rw [mul_assoc, ← mul_assoc (cs.simple j), cs.simple_mul_simple_self, one_mul], F16.Glue.geometricRepresentation_mul_apply]
        exact hn)
      have e2 : w * cs.simple i * w⁻¹ * u = cs.simple j * (cs.simple j * w * cs.simple i * (cs.simple j * w)⁻¹ * (cs.simple j * u)) := by
        rw [mul_inv_rev, cs.inv_simple]
        simp only [mul_assoc]
        rw [← mul_assoc (cs.simple j) (cs.simple j), cs.simple_mul_simple_self, one_mul, ← mul_assoc (cs.simple j) (cs.simple j) u, cs.simple_mul_simple_self, one_mul]
      rw [e2]
      have h3 := cs.length_mul_le (cs.simple j) (cs.simple j * w * cs.simple i * (cs.simple j * w)⁻¹ * (cs.simple j * u))
      rw [cs.length_simple] at h3
      omega

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω in
theorem pair_coord (b : B →₀ ℝ) (j : B) : ip M b ((1 / 2 : ℝ) • ω j) = b j := by
  unfold ip
  rw [map_smul, smul_eq_mul]
  have : F16.CoxeterMatrix.geometricForm M b (ω j) = b j := by
    conv_lhs => rw [← Finsupp.sum_single b]
    rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
    have e : ∀ x ∈ b.support, F16.CoxeterMatrix.geometricForm M (Finsupp.single x (b x)) (ω j) = if x = j then b x else 0 := fun x _ => by
      rw [show (Finsupp.single x (b x) : B →₀ ℝ) = b x • simpleRoot x by simp [simpleRoot], map_smul, LinearMap.smul_apply, hω, smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  rw [this]; ring

theorem bruhat : BRUHAT := by
  intro B W _ _ M _ _ cs ω hω u v i j h
  induction h with
  | refl => exact ⟨le_rfl, fun _ => ⟨1, F16.Glue.geometricRepresentation_one_apply cs _, F16.Glue.geometricRepresentation_one_apply cs _⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨t, ht, rfl, hlen⟩ := hxy
    obtain ⟨b, hb, rfl⟩ := F73.RootApi.exists_rootRefl_of_isReflection cs ht
    have hbr : b ∈ roots cs := hb.1
    have hpos : IsNonneg (F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b) := by
      by_contra hn
      obtain ⟨w, k, hw, htw⟩ := F73.RootApi.rootRefl_spec cs hbr
      rw [htw] at hlen
      have := shorter cs _ x w k le_rfl (hw ▸ hb) (by rw [hw]; exact hn)
      omega
    have h1 : ip M b (F16.CoxeterSystem.geometricRepresentation cs x ((1 / 2 : ℝ) • ω j)) = F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b j := by
      rw [← pair_coord (M := M) hω, ← ip_rep cs x (F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b), ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
        F16.Glue.geometricRepresentation_one_apply]
    have h2 : F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs b * x) ((1 / 2 : ℝ) • ω j) =
        F16.CoxeterSystem.geometricRepresentation cs x ((1 / 2 : ℝ) • ω j) - ip M b (F16.CoxeterSystem.geometricRepresentation cs x ((1 / 2 : ℝ) • ω j)) • b := by
      rw [F16.Glue.geometricRepresentation_mul_apply, F73.RootApi.rootRefl_apply cs hbr]; rfl
    have h3 : ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs (F16.rootRefl cs b * x) ((1 / 2 : ℝ) • ω j)) =
        ip M ((1 / 2 : ℝ) • ω i) (F16.CoxeterSystem.geometricRepresentation cs x ((1 / 2 : ℝ) • ω j)) - F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b j * b i := by
      rw [h2, ip_symm, ip_sub, ip_smul, ip_symm, pair_coord (M := M) hω, h1]
    have p1 := hpos j
    have p2 := hb.2 i
    have p3 := mul_nonneg p1 p2
    refine ⟨by rw [h3]; linarith [ih.1], fun he => ?_⟩
    rw [h3] at he
    have z : F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b j * b i = 0 := by linarith [ih.1]
    obtain ⟨g, g1, g2⟩ := ih.2 (by linarith)
    rcases mul_eq_zero.1 z with z | z
    · exact ⟨g, g1, by rw [h2, h1, z, zero_smul, sub_zero]; exact g2⟩
    · refine ⟨g * F16.rootRefl cs b, ?_, ?_⟩
      · rw [F16.Glue.geometricRepresentation_mul_apply, F73.RootApi.rootRefl_apply cs hbr]
        have : 2 * F16.CoxeterMatrix.geometricForm M b ((1 / 2 : ℝ) • ω i) = 0 := (pair_coord (M := M) hω b i).trans z
        rw [this, zero_smul, sub_zero, g1]
      · rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, ← mul_assoc _ _ x, (F73.RootApi.isReflection_rootRefl cs hbr).mul_self, one_mul,
          F16.Glue.geometricRepresentation_mul_apply]
        exact g2
end Bru

section Sub
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The action of a product of commuting simple reflections. -/
theorem np (b : Bool) : ∀ (S : Finset B) (hc : (S : Set B).Pairwise (Function.onFun Commute cs.simple)), (∀ i ∈ S, χ.colour i = b) → ∀ v : B →₀ ℝ,
    ρ (S.noncommProd cs.simple hc) v = v - ∑ i ∈ S, ip M (simpleRoot i) v • simpleRoot i := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro hc _ v; simp
  | insert i S hi ih =>
    intro hc hS v
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi, F16.Glue.geometricRepresentation_mul_apply, ih _ (fun j hj => hS j (Finset.mem_insert_of_mem hj)),
      F16.Glue.geometricRepresentation_simple_apply, Finset.sum_insert hi]
    have : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (v - ∑ j ∈ S, ip M (simpleRoot j) v • simpleRoot j) = ip M (simpleRoot i) v := by
      rw [map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      · rfl
      · intro j hj
        rw [map_smul, SGINST.form_same cs χ (by rintro rfl; exact hi hj) (by rw [hS i (Finset.mem_insert_self _ _), hS j (Finset.mem_insert_of_mem hj)]), smul_zero]
    rw [this]; abel

theorem Cs_F {a : B → B →₀ ℝ} (s : ℤ) (v : B →₀ ℝ) : Cs χ a s (ρ (Fs χ (s + 1)) v) = ρ (Fs χ s * cC χ a s) v := by
  classical
  have hC : ρ (cC χ a s) v = v - ∑ i ∈ Finset.univ.filter (fun i => Pl χ (s, i) ∧ ¬ Lif χ a (s, i)), ip M (simpleRoot i) v • simpleRoot i :=
    np cs χ (decide (s % 2 = 1)) _ _ (fun i hi => (Finset.mem_filter.1 hi).2.1) v
  have hp : ρ (χ.prod (decide (s % 2 = 1))) v = v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = decide (s % 2 = 1)), ip M (simpleRoot i) v • simpleRoot i :=
    np cs χ (decide (s % 2 = 1)) _ _ (fun i hi => (Finset.mem_filter.1 hi).2) v
  rw [F16.Glue.geometricRepresentation_mul_apply, hC, Fs_succ, F16.Glue.geometricRepresentation_mul_apply, hp]
  set w := v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = decide (s % 2 = 1)), ip M (simpleRoot i) v • simpleRoot i with hw
  have h1 : ∀ i, χ.colour i = decide (s % 2 = 1) → ip M (simpleRoot i) w = -ip M (simpleRoot i) v := by
    intro i hi
    rw [ip_symm, hw, ip_sub, ip_sum, Finset.sum_eq_single i]
    · rw [ip_smul, ip_symm v, show ip M (simpleRoot i) (simpleRoot i) = 2 by unfold ip; rw [F48.RootApi.geometricForm_root_self cs ⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩]; norm_num]; ring
    · intro j hj hne
      rw [ip_smul]; unfold ip
      rw [SGINST.form_same cs χ hne ((Finset.mem_filter.1 hj).2.trans hi.symm)]; ring
    · intro h; exact absurd (show i ∈ Finset.univ.filter (fun i => χ.colour i = decide (s % 2 = 1)) from Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h
  have h2 : Cs χ a s (ρ (Fs χ s) w) = ρ (Fs χ s) (w + ∑ i, if Lif χ a (s, i) then ip M (simpleRoot i) v • simpleRoot i else 0) := by
    unfold Cs
    rw [map_add, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : Lif χ a (s, i)
    · rw [ite_eq_left h, ite_eq_left h, map_smul]
      have : ip M (dd χ (s, i)) (ρ (Fs χ s) w) = ip M (simpleRoot i) w := ip_rep cs (Fs χ s) _ _
      rw [this, h1 i h.1, neg_smul, neg_neg]; rfl
    · rw [ite_eq_right h, ite_eq_right h, map_zero, neg_zero]
  rw [h2]
  congr 1
  rw [hw, sub_add, sub_right_inj, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Lif χ a (s, i)
  · rw [ite_eq_left (show χ.colour i = decide (s % 2 = 1) from h.1), ite_eq_left h, sub_self, ite_eq_right (fun h' => h'.2 h)]
  · by_cases h' : χ.colour i = decide (s % 2 = 1)
    · rw [ite_eq_left h', ite_eq_right h, sub_zero, ite_eq_left ⟨h', h⟩]
    · rw [ite_eq_right h', ite_eq_right h, sub_zero, ite_eq_right (fun k => h' k.1)]

include hM hω in
theorem van {a : B → B →₀ ℝ} (ha : Lists χ a) {x y : ℤ × B} (hx : Lif χ a x) (hy : Lif χ a y) (h1 : y.1 < x.1) (h2 : x.1 < y.1 + (χ.order + 2)) : ip M (dd χ y) (ll χ ω x) = 0 := by
  rw [ipdl cs χ hM hω hx.1]
  exact (clu cs χ hM ha).van _ _ _ _ ((mem_lif cs χ hM ha y).1 hy).2 ((mem_lif cs χ hM ha x).1 hx).2 h1 (by rw [SGINST.gal_h]; exact h2)

theorem Cs_fix {a : B → B →₀ ℝ} {s : ℤ} {v : B →₀ ℝ} (h : ∀ i, Lif χ a (s, i) → ip M (dd χ (s, i)) v = 0) : Cs χ a s v = v := by
  unfold Cs
  rw [Finset.sum_eq_zero, sub_zero]
  intro i _
  split_ifs with hi
  · rw [h i hi, zero_smul]
  · rfl

theorem Cs_sum {a : B → B →₀ ℝ} (s : ℤ) (Z : Finset (ℤ × B)) (g : ℤ × B → ℝ) (f : ℤ × B → B →₀ ℝ) :
    Cs χ a s (∑ x ∈ Z, g x • f x) = ∑ x ∈ Z, g x • Cs χ a s (f x) := by
  classical
  let L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - ∑ i, if Lif χ a (s, i) then ((2 : ℝ) • F16.CoxeterMatrix.geometricForm M (dd χ (s, i))).smulRight (dd χ (s, i)) else 0
  have hL : ∀ v, Cs χ a s v = L v := fun v => by
    unfold Cs
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [ip]
  simp only [hL, map_sum, map_smul]

include hM hω in
theorem l_lin {b : ℤ × B} {Z : Finset (ℤ × B)} {g : ℤ × B → ℝ} (hb : Pl χ b) (hZ : ∀ x ∈ Z, Pl χ x) (h : dd χ b = ∑ x ∈ Z, g x • dd χ x) :
    ll χ ω b = ∑ x ∈ Z, g x • ll χ ω x := by
  have e : ∀ x, Pl χ x → ll χ ω x = ρ (χ.prod false) ((gal cs χ hM).X (ρ (χ.prod false) (dd χ x))) := fun x hx => by
    rw [ll_xv cs χ hω hx, dd_rt, c0c0]; rfl
  rw [e b hb, h]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun x hx => by rw [e x (hZ x hx)]

theorem subword : SUBWORD := by
  intro B W _ _ M _ _ cs hM χ ω hω a ha
  classical
  refine ⟨Cs_F cs χ, fun b Z g hb hZ hd => ?_⟩
  have hFam : Fam χ ω (b.1 - χ.order) Z := ⟨fun x hx => ⟨(hZ x hx).1.1, (hZ x hx).2.1, by have := (hZ x hx).2.2; omega⟩, fun x hx y hy hne hle => by
    rcases hle.eq_or_lt with h | h
    · rw [n1e cs χ hM hω (hZ y hy).1.1 (hZ x hx).1.1 h, ite_eq_right (Ne.symm hne)]
    · exact van cs χ hM hω ha (hZ x hx).1 (hZ y hy).1 h (by have := (hZ x hx).2.2; have := (hZ y hy).2.1; omega)⟩
  have g0 : ∀ x ∈ Z, x.1 = b.1 + 1 → g x = 0 := fun x hx h => by
    rw [tri1 cs χ hM hω hFam g hd hx (fun z hz hlt => by have := (hZ z hz).2.2; omega), n3 cs χ hM hω hb (hZ x hx).1.1 (Or.inl (by omega))]
  let t : ℤ → ℤ × B → B →₀ ℝ := fun s x => if x.1 < s then ll χ ω (x.1 + 2, x.2) else ll χ ω x
  have hY : ∀ s, ll χ ω b - ∑ x ∈ Z.filter (fun x => x.1 < s), g x • dd χ x = ∑ x ∈ Z, g x • t s x := fun s => by
    rw [l_lin cs χ hM hω hb (fun x hx => (hZ x hx).1.1) hd, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [t]
    split_ifs with h
    · rw [ll_2, n4a cs χ hM hω (hZ x hx).1.1]; module
    · rw [sub_zero]
  intro s n
  induction n generalizing s with
  | zero =>
    intro h1 h2
    have hs : s = b.1 + 1 := by push_cast at h2; omega
    have e : ∑ x ∈ Z.filter (fun x => x.1 < s), g x • dd χ x = dd χ b := by
      rw [hd]
      refine Finset.sum_filter_of_ne fun x hx hne => ?_
      by_contra hlt
      exact hne (by rw [g0 x hx (by have := (hZ x hx).2.2; omega), zero_smul])
    rw [e, hs]
    have e2 : F16.CoxeterSystem.geometricRepresentation cs (Fs χ (b.1 + 1) * cW χ a (b.1 + 1) 0) ((1 / 2 : ℝ) • ω b.2) = ll χ ω (b.1 + 2, b.2) := by
      unfold cW; rw [mul_one]
      have := Fw cs χ hω (s := b.1 + 1) (j := b.2) (by rw [show b.1 + 1 + 1 = b.1 + 2 by ring]; exact pl_2 cs χ hb)
      rw [this]; congr 2; ring
    rw [e2, ll_2, n4a cs χ hM hω hb]; abel
  | succ n ih =>
    intro h1 h2
    push_cast at h2
    have h3 := ih (s + 1) (by omega) (by omega)
    rw [hY] at h3 ⊢
    have h4 := congrArg (Cs χ a s) h3
    rw [Cs_sum, F16.Glue.geometricRepresentation_mul_apply, Cs_F, ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc] at h4
    refine Eq.trans ?_ h4
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hl, w1, w2⟩ := hZ x hx
    simp only [t]
    rcases lt_trichotomy x.1 s with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), Cs_fix cs χ fun i hi => ?_]
      rw [n4b cs χ hM hω hi.1 hl.1, van cs χ hM hω ha hi hl h (by simp only; omega), neg_zero]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      unfold Cs
      rw [Finset.sum_eq_single x.2]
      · rw [show (s, x.2) = x from Prod.ext h.symm rfl, ite_eq_left hl, n4b cs χ hM hω hl.1 hl.1, n1e cs χ hM hω hl.1 hl.1 rfl, ite_eq_left rfl, ll_2, n4a cs χ hM hω hl.1]
        module
      · intro i _ hne
        split_ifs with hi
        · rw [n4b cs χ hM hω hi.1 hl.1, n1e cs χ hM hω hl.1 hi.1 h, ite_eq_right (fun h' => hne (by rw [h'])), neg_zero, zero_smul]
        · rfl
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hT : x.1 = b.1 + 1
      · rw [g0 x hx hT, zero_smul, zero_smul]
      · rw [Cs_fix cs χ fun i hi => van cs χ hM hω ha hl hi h (by simp only; omega)]
end Sub

theorem unitProof_FANBRU : UNIT_FANBRU := ⟨bruhat, subword⟩

end FANBRU
