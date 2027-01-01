/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Clchart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CLCHART

open F1 F16 F74 CLJUMP CLSTAB
open FANCHAR (Lists IsWindow)

section Mono
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the region of the pairs `(x, y)` with `y` in the maximal cone of the cluster `a` (in the coordinates of the first seed) -/
def Region (a : B → B →₀ ℝ) : Set ((B → ℝ) × (B → ℝ)) :=
  {z | ∃ (y : B → ℝ) (H : Matrix B B ℝ), (∀ i, 0 ≤ y i) ∧ IsWindow χ (fun i => -simpleRoot i) a H ∧ z.2 = fun i => ∑ j, H i j * y j}

/-- `s` is the sheet of the cluster `a`: it sends the pair with the coefficients `x` on `b` and `y` on `a` to the point of the chamber `(a, b)` with the mark 1. -/
def IsSheet (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a : B → B →₀ ℝ) (s : (B → ℝ) × (B → ℝ) → VC cs) : Prop :=
  ∀ (b : B → B →₀ ℝ) (r : W) (y x : B → ℝ) (G H : Matrix B B ℝ), Lists χ b → IsTrans χ a b r → (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ x j) →
    IsWindow χ (fun i => -simpleRoot i) b G → IsWindow χ (fun i => -simpleRoot i) a H →
    s (fun i => ∑ j, G i j * x j, fun i => ∑ j, H i j * y j) = toVC cs (pt cs χ k a b r y x)

end Mono

/-- the regular `W`-cover of the cluster stability space by its sheets and jumps.
(1) Over the region of each cluster `a` there is a sheet; each sheet is continuous there and is a section of `p`; each point over the region is a translate of the point of the sheet.
(2) For a flip of `a` to `a'` at `k`, with `t` the reflection in the dual root `R_k` and `ε` the sign of (time of `a' k`) - (time of `a k`): over a point `(x, y)` of the common wall let `q_k` be the coordinate of
`x` at `k` in the seed `a`. If `ε q_k > 0`, the sheet of `a` is `t` times the sheet of `a'`; if `ε q_k < 0`, the two sheets agree. So a small loop round the locus `x_k = y_k = 0` changes the sheet by `t`.
(3) At the first seed (the negative simple roots) the reflection in `R_i` is the conjugate of the simple reflection `s_i` by the white product, the same conjugation for all `i`. -/
def UNIT_CLMONO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)), IsDecoration cs χ k →
    ∀ p : VC cs → (B → ℝ) × (B → ℝ), IsForget cs χ k p →
    (∀ a : B → B →₀ ℝ, Lists χ a → (∃ s, IsSheet cs χ k a s) ∧ ∀ s, IsSheet cs χ k a s →
      ContinuousOn s (Region cs χ a) ∧ (∀ z ∈ Region cs χ a, p (s z) = z) ∧ ∀ e, p e ∈ Region cs χ a → ∃ g : W, e = g • s (p e)) ∧
    (∀ (a a' : B → B →₀ ℝ) (m : B), IsFlipAt χ a a' m → ∀ (R : B → B →₀ ℝ) (t : W), IsDual χ a R → IsRefl cs t (R m) → ∀ s s', IsSheet cs χ k a s → IsSheet cs χ k a' s' →
      ∀ z ∈ Region cs χ a ∩ Region cs χ a', ∀ (b : B → B →₀ ℝ) (x : B → ℝ) (G K : Matrix B B ℝ), Lists χ b → (∀ j, 0 ≤ x j) → IsWindow χ (fun i => -simpleRoot i) b G → IsWindow χ a b K →
        z.1 = (fun i => ∑ j, G i j * x j) →
        (0 < ep χ (a m) (a' m) * ∑ j, K m j * x j → s z = t • s' z) ∧ (ep χ (a m) (a' m) * ∑ j, K m j * x j < 0 → s z = s' z)) ∧
    ∀ (R : B → B →₀ ℝ), IsDual χ (fun i => -simpleRoot i) R → ∀ i, IsRefl cs (χ.prod false * cs.simple i * (χ.prod false)⁻¹) (R i)

end CLCHART

namespace CLCHART
open F1 F16 F74 CLJUMP CLSTAB
open HXT41 (levIdx)
open FANCHAR (Lists lft time num IsWindow mem_ap)
attribute [local instance] XiVtx.linearOrder

section MonoProof
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M

theorem act_one (v : (B →₀ ℝ) × (B →₀ ℝ)) : CLSTAB.act cs 1 v = v := by unfold CLSTAB.act; rw [LinearMap.prodMap_apply, map_one]; rfl

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))}

theorem vec_inj {a : B → B →₀ ℝ} (ha : Function.Injective a) {y y' : B → ℝ} (h : vec a y = vec a y') : y = y' := funext fun j => by
  rw [← vec_apply ha y j, h, vec_apply ha]

include hM in
/-- on one sheet the point depends on the combination of labels only -/
theorem pt_same {a b b' : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r r' : W} (hr : IsTrans χ a b r) (hb' : Lists χ b') (hr' : IsTrans χ a b' r') {y x x' : B → ℝ} (h2 : vec b x = vec b' x') :
    pt cs χ k a b r y x = pt cs χ k a b' r' y x' := by
  rw [← act_one cs (pt cs χ k a b r y x), ← act_one cs (pt cs χ k a b' r' y x'), pt_vec, pt_vec, ← h2, one_mul, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have he := Finsupp.mem_support_iff.1 he
  obtain ⟨j, rfl⟩ : ∃ j, b j = e := by by_contra hc; push Not at hc; exact he (vec_out x hc)
  obtain ⟨j', hj'⟩ : ∃ j', b' j' = b j := by by_contra hc; push Not at hc; rw [h2] at he; exact he (vec_out x' hc)
  simp only
  rw [trans_col cs χ hM ha hb hr j]
  conv_rhs => rw [← hj', trans_col cs χ hM ha hb' hr' j', hj']

include hM in
theorem mem_region {a : B → B →₀ ℝ} (ha : Lists χ a) (z : (B → ℝ) × (B → ℝ)) : z ∈ Region cs χ a ↔ ∃ y : B → ℝ, (∀ i, 0 ≤ y i) ∧ z.2 = Q cs χ O (vec a y) := by
  constructor
  · rintro ⟨y, H, hy, hH, h⟩; exact ⟨y, hy, by rw [h, ← win_Q cs χ hM (lists_O cs χ) ha hH]⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨H, hH⟩ := window cs χ hM (lists_O cs χ) ha
    exact ⟨y, H, hy, hH, by rw [h, ← win_Q cs χ hM (lists_O cs χ) ha hH]⟩

include hM in
/-- a sheet in the terms of the combinations of labels -/
theorem sheet_iff {a : B → B →₀ ℝ} (ha : Lists χ a) (s : (B → ℝ) × (B → ℝ) → VC cs) : IsSheet cs χ k a s ↔
    ∀ (b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ b → IsTrans χ a b r → (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ x j) → s (Q cs χ O (vec b x), Q cs χ O (vec a y)) = toVC cs (pt cs χ k a b r y x) := by
  constructor
  · intro h b r y x hb hr hy hx
    obtain ⟨G, hG⟩ := window cs χ hM (lists_O cs χ) hb
    obtain ⟨H, hH⟩ := window cs χ hM (lists_O cs χ) ha
    rw [← h b r y x G H hb hr hy hx hG hH, ← win_Q cs χ hM (lists_O cs χ) hb hG, ← win_Q cs χ hM (lists_O cs χ) ha hH]
  · intro h b r y x G H hb hr hy hx hG hH
    rw [← h b r y x hb hr hy hx, ← win_Q cs χ hM (lists_O cs χ) hb hG, ← win_Q cs χ hM (lists_O cs χ) ha hH]

include hM in
theorem Q_inj {φ ψ : (B →₀ ℝ) →₀ ℝ} (hφ : Trop cs χ φ) (hψ : Trop cs χ ψ) (h : Q cs χ O φ = Q cs χ O ψ) : φ = ψ := (bij cs χ hM (lists_O cs χ)).1 _ _ hφ hψ h

include hM in
theorem sheet_exists {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ s, IsSheet cs χ k a s := by
  classical
  let C : (B → ℝ) × (B → ℝ) → VC cs → Prop := fun z e => ∃ (b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ b ∧ IsTrans χ a b r ∧ (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ x j) ∧
    z = (Q cs χ O (vec b x), Q cs χ O (vec a y)) ∧ e = toVC cs (pt cs χ k a b r y x)
  refine ⟨fun z => if h : ∃ e, C z e then h.choose else 0, (sheet_iff cs χ hM ha _).2 fun b r y x hb hr hy hx => ?_⟩
  have h : ∃ e, C (Q cs χ O (vec b x), Q cs χ O (vec a y)) e := ⟨_, b, r, y, x, hb, hr, hy, hx, rfl, rfl⟩
  simp only [h, dite_true]
  obtain ⟨b', r', y', x', hb', hr', hy', hx', h1, h2⟩ := h.choose_spec
  rw [h2]
  have e1 := vec_inj ha.1 (Q_inj cs χ hM (trop_vec cs χ ha hy) (trop_vec cs χ ha hy') (congrArg Prod.snd h1))
  have e2 := Q_inj cs χ hM (trop_vec cs χ hb hx) (trop_vec cs χ hb' hx') (congrArg Prod.fst h1)
  rw [e1, pt_same cs χ hM ha hb hr hb' hr' e2]

include hM in
/-- each point of the region has a chamber on the sheet -/
theorem region_pt {a : B → B →₀ ℝ} (ha : Lists χ a) {z : (B → ℝ) × (B → ℝ)} (hz : z ∈ Region cs χ a) : ∃ (b : B → B →₀ ℝ) (r : W) (y x : B → ℝ), Lists χ b ∧ IsTrans χ a b r ∧ (∀ i, 0 ≤ y i) ∧
    (∀ j, 0 ≤ x j) ∧ z = (Q cs χ O (vec b x), Q cs χ O (vec a y)) := by
  obtain ⟨y, hy, h⟩ := (mem_region cs χ hM ha z).1 hz
  obtain ⟨φ, hφ, h1⟩ := (bij cs χ hM (lists_O cs χ)).2 z.1
  obtain ⟨h3, b, hb, h4⟩ := hφ
  obtain ⟨r, hr, -⟩ := trans_exists cs χ hM ha hb
  exact ⟨b, r, y, fun j => φ (b j), hb, hr, hy, fun j => h3 _, Prod.ext (by rw [← h1, ← eq_vec hb.1 h4]) h⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

include hM in
theorem sheet_cont {a : B → B →₀ ℝ} (ha : Lists χ a) {s : (B → ℝ) × (B → ℝ) → VC cs} (hs : IsSheet cs χ k a s) : ContinuousOn s (Region cs χ a) := by
  rw [sheet_iff cs χ hM ha] at hs
  let I : Type := {b : B → aPos cs // Lists χ fun i => (b i : B →₀ ℝ)}
  have : Finite I := inferInstanceAs (Finite {b : B → aPos cs // _})
  have hT : ∀ q : I, ∃ (r : W) (P : ((B → ℝ) × (B → ℝ)) ≃ₗ[ℝ] ((B → ℝ) × (B → ℝ))), IsTrans χ a (fun i => (q.1 i : B →₀ ℝ)) r ∧ ∀ z, P z = cfL cs χ a (fun i => (q.1 i : B →₀ ℝ)) z := fun q => by
    obtain ⟨r, hr, -⟩ := trans_exists cs χ hM ha q.2
    exact ⟨r, LinearMap.linearEquivOfInjective _ (cfL_inj cs χ hM ha q.2) rfl, hr, fun z => rfl⟩
  choose r P hr hP using hT
  have hPc' : ∀ q, Continuous (P q).symm := fun q => (P q).symm.toLinearMap.continuous_of_finiteDimensional
  have hreg : Region cs χ a = ⋃ q, (P q).symm ⁻¹' orth (B := B) := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨b, r', y, x, hb, -, hy, hx, h⟩ := region_pt cs χ hM ha hz
      obtain ⟨q, hq⟩ : ∃ q : I, (fun i => (q.1 i : B →₀ ℝ)) = b := ⟨⟨fun i => ⟨b i, mem_ap cs χ hb i⟩, hb⟩, rfl⟩
      refine ⟨q, ?_⟩
      have : (P q).symm z = (y, x) := (LinearEquiv.symm_apply_eq _).2 (by rw [hP, cfL_eq, hq, h])
      rw [Set.mem_preimage, this]; exact ⟨hy, hx⟩
    · rintro ⟨q, hq⟩
      refine (mem_region cs χ hM ha z).2 ⟨((P q).symm z).1, hq.1, ?_⟩
      have := hP q ((P q).symm z)
      rw [LinearEquiv.apply_symm_apply, cfL_eq] at this
      exact congrArg Prod.snd this
  rw [hreg]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun q => orth_closed.preimage (hPc' q)) fun q => ?_
  have hc : Continuous fun z => ptL cs χ k a (fun i => (q.1 i : B →₀ ℝ)) (r q) 1 ((P q).symm z) := (ptL cs χ k a (fun i => (q.1 i : B →₀ ℝ)) (r q) 1).continuous_of_finiteDimensional.comp (hPc' q)
  refine hc.continuousOn.congr fun z hz => ?_
  have h1 := hs _ (r q) ((P q).symm z).1 ((P q).symm z).2 q.2 (hr q) hz.1 hz.2
  have h2 := hP q ((P q).symm z)
  rw [LinearEquiv.apply_symm_apply, cfL_eq] at h2
  rw [← h2] at h1
  rw [h1]
  show _ = toVC cs (CLSTAB.act cs 1 _)
  rw [act_one]

include hM in
/-- the jump between the sheets of two clusters that differ by a flip -/
theorem sheet_jump {a a' R : B → B →₀ ℝ} {m : B} (hf : IsFlipAt χ a a' m) {t : W} (hR : IsDual χ a R) (ht : IsRefl cs t (R m)) {s s' : (B → ℝ) × (B → ℝ) → VC cs} (hs : IsSheet cs χ k a s)
    (hs' : IsSheet cs χ k a' s') {z : (B → ℝ) × (B → ℝ)} (hz : z ∈ Region cs χ a) (hz' : z ∈ Region cs χ a') {b : B → B →₀ ℝ} (hb : Lists χ b) {x : B → ℝ} (hx : ∀ j, 0 ≤ x j) (h1 : z.1 = Q cs χ O (vec b x)) :
    (0 < ep χ (a m) (a' m) * Q cs χ a (vec b x) m → s z = t • s' z) ∧ (ep χ (a m) (a' m) * Q cs χ a (vec b x) m < 0 → s z = s' z) := by
  rw [sheet_iff cs χ hM hf.1] at hs
  rw [sheet_iff cs χ hM hf.2.1] at hs'
  obtain ⟨y, hy, h2⟩ := (mem_region cs χ hM hf.1 z).1 hz
  obtain ⟨y', hy', h2'⟩ := (mem_region cs χ hM hf.2.1 z).1 hz'
  have hv := Q_inj cs χ hM (trop_vec cs χ hf.1 hy) (trop_vec cs χ hf.2.1 hy') (h2.symm.trans h2')
  have hym : y m = 0 := by
    rw [← vec_apply hf.1.1 y m, hv]
    refine vec_out y' fun j hj => ?_
    by_cases hjm : j = m
    · subst hjm; exact hf.2.2.2 hj
    · rw [hf.2.2.1 j hjm] at hj; exact hjm (hf.1.1 hj)
  obtain ⟨r, hr, -⟩ := trans_exists cs χ hM hf.1 hb
  obtain ⟨r', hr', -⟩ := trans_exists cs χ hM hf.2.1 hb
  have e : s z = toVC cs (pt cs χ k a b r y x) := by rw [← hs b r y x hb hr hy hx, ← h1, ← h2]
  have e' : s' z = toVC cs (pt cs χ k a' b r' y' x) := by rw [← hs' b r' y' x hb hr' hy' hx, ← h1, ← h2']
  have hQ : Q cs χ a (vec b x) m = ∑ j, x j * col cs χ a (b j) m := Q_vec cs χ a b x m
  rw [e, e', smul_toVC]
  have hfix : ∀ i, y i ≠ 0 → σ t (xv χ (a i)) = xv χ (a i) := fun i hi => refl_fix cs χ hR (i := m) (fun h => hi (by rw [← h]; exact hym)) ht
  rcases jump cs χ hM hf hb hR hr hr' with ⟨j1, j2⟩ | ⟨j1, j2⟩
  · refine ⟨fun _ => ?_, fun hneg => absurd hneg (not_lt.2 ?_)⟩
    · have hrt : r = t * r' := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => by rw [mul_ap, j2, ht])
      congr 1
      rw [← act_one cs (pt cs χ k a b r y x), pt_vec, pt_vec, ← hv, one_mul, ← hrt]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      have he := Finsupp.mem_support_iff.1 he
      obtain ⟨j, rfl⟩ : ∃ j, a j = e := by by_contra hc; push Not at hc; exact he (vec_out y hc)
      rw [vec_apply hf.1.1] at he
      simp only; rw [hfix j he, map_one]; rfl
    · rw [hQ, Finset.mul_sum]
      exact Finset.sum_nonneg fun j _ => by have := mul_nonneg (hx j) (j1 j); linarith
  · refine ⟨fun hpos => absurd hpos (not_lt.2 ?_), fun _ => ?_⟩
    · rw [hQ, Finset.mul_sum]
      exact Finset.sum_nonpos fun j _ => by have := mul_nonneg (hx j) (j1 j); linarith
    · congr 1
      rw [← act_one cs (pt cs χ k a b r y x), ← act_one cs (pt cs χ k a' b r' y' x), pt_vec, pt_vec, ← hv, j2]

include hω in
/-- the dual roots at the first seed -/
theorem dual_first {R : B → B →₀ ℝ} (hM : IsIrreducible M) (hR : IsDual χ (O (B := B)) R) (i : B) : IsRefl cs (χ.prod false * cs.simple i * (χ.prod false)⁻¹) (R i) := by
  have hx : ∀ j, xv χ (O j) = (if χ.colour j = false then (1 / 2 : ℝ) else -(1 / 2)) • σ (χ.prod false) (ω j) := fun j => by
    unfold O
    cases h : χ.colour j with
    | false =>
      rw [ite_eq_left rfl]
      exact F20.VecApi.xv_negSimple_white' cs (t20 cs χ) ω hω j h
    | true =>
      have h1 : σ (χ.prod false) (ω j) = ω j := F20.VecApi.prod_omega_other cs (t20 cs χ) ω hω j false (by show χ.colour j ≠ false; rw [h]; decide)
      rw [h1]
      rw [ite_eq_right (by decide), neg_smul]
      exact F20.VecApi.xv_negSimple_black' cs (t20 cs χ) ω hω j h
  have hR' : IsDual χ (O (B := B)) fun i => (if χ.colour i = false then (1 : ℝ) else -1) • σ (χ.prod false) (simpleRoot i) := fun i j => by
    rw [hx j, map_smul]
    show 2 * (_ • β ((if χ.colour i = false then (1 : ℝ) else -1) • σ (χ.prod false) (simpleRoot i)) (σ (χ.prod false) (ω j))) = _
    rw [map_smul, LinearMap.smul_apply, form_inv, hω j i]
    by_cases hij : i = j
    · subst hij
      cases χ.colour i <;> norm_num
    · rw [ite_eq_right hij, smul_zero, smul_zero, mul_zero]
  rw [dual_unique cs χ (lists_O cs χ) hR hR']
  have h := refl_root cs (χ.prod false) i
  simp only
  split_ifs
  · rwa [one_smul]
  · rw [neg_one_smul]; exact isRefl_neg cs (by rwa [neg_neg])

end MonoProof

theorem unitProof_CLMONO : UNIT_CLMONO := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk p hp
  refine ⟨fun a ha => ⟨sheet_exists cs χ hM ha, fun s hs => ⟨sheet_cont cs χ hM ha hs, ?_⟩⟩, fun a a' m hf R t hR ht s s' hs hs' z hz b x G K hb hx hG hK h1 => ?_, fun R hR i => dual_first cs χ hω hM hR i⟩
  · have h1 : ∀ z ∈ Region cs χ a, p (s z) = z := fun z hz => by
      obtain ⟨b, r, y, x, hb, hr, hy, hx, h⟩ := region_pt cs χ hM ha hz
      rw [h, (sheet_iff cs χ hM ha s).1 hs b r y x hb hr hy hx, ← act_one cs (pt cs χ k a b r y x)]
      exact forget_eq cs χ hM hp ha hb hr hy hx
    refine ⟨h1, fun e he => ?_⟩
    obtain ⟨g, hg⟩ := (fibres cs χ hM hω hk hp e (s (p e))).1 (h1 _ he).symm
    exact ⟨g, hg.symm⟩
  · have h2 : ∑ j, K m j * x j = Q cs χ a (vec b x) m := congrFun (win_Q cs χ hM hf.1 hb hK x) m
    rw [h2]
    exact sheet_jump cs χ hM hf hR ht hs hs' hz.1 hz.2 hb hx (by rw [h1, ← win_Q cs χ hM (lists_O cs χ) hb hG])

end CLCHART
