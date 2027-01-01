/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The cut spaces and the cones for all `m ≥ 1`

Source: "Cluster parking functions and the doubled cluster fan", Lemma 4.6, Proposition 4.7 and Lemma 4.8, with the sentence "The proofs of the parts (3) of the
lemma and of the proposition do not use m ≥ 2. So these parts hold for m = 1 too". The file `Viii11c` of this library has these statements for `m ≥ 2`. The
proofs here are the same proofs for `m ≥ 1`. They use only `h + 2 ≤ L`, and two facts (structure `Lk1`) that are proved for `m = 1` in the file `PrintOne` and
for `m ≥ 2` below: the two expansions `G` and `K` are inverse to each other, and part (1) of Lemma 4.6.
-/

namespace PRINTCUT

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 1 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "SH" => FUSSPL.shk χ st m
local notation "HK" => hk cs χ st
local notation "LL" => per χ m
local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

include hM in
theorem per_ge1 (hm : 1 ≤ m) : (χ.order : ℤ) + 2 ≤ per χ m := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have h2 := h2 cs χ hM
  unfold per; nlinarith

include hM hω hst hm in
theorem expn (hC : MCl χ ω st m C) (t : ℤ) (v : B →₀ ℝ) : ∃ w ∈ As C (fun u => t ≤ u ∧ u ≤ t + LL - 1), Rh χ w = v := by
  classical
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  choose f hf hf' using of_list cs χ hM hz
  choose k k1 k2 using fun i => shk_win (st := st) (m := m) cs χ t (f i)
  let g : B → ℤ × B := fun i => SH (k i) (f i)
  have hg : ∀ i, g i ∈ Of cs χ hM m z := fun i => (hC.1.1 _ (hf i)).2 _
  have hgi : Function.Injective g := fun i j h => by
    refine hz.inj ?_
    have h1 : f j = SH (-k j + k i) (f i) := by rw [← shk_shk cs χ hst]; change _ = SH _ (g i); rw [h]; change _ = SH _ (SH _ _); rw [shk_shk cs χ hst, neg_add_cancel, shk_zero]
    have h2 := congrArg (pr cs χ) h1
    rw [pr_shk cs χ hM hω hst, hf', hf'] at h2
    exact (FUSSP1.same_lbl cs χ m (hz.lbl i) (hz.lbl j) h2).2.symm
  have hli : LinearIndependent ℝ fun i => dd χ (g i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let w : (ℤ × B) →₀ ℝ := ∑ i, Finsupp.single (g i) (c i)
    have hw : w ∈ As (Of cs χ hM m z) fun u => t ≤ u ∧ u ≤ t + LL - 1 :=
      Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℝ _ ⟨hg i, k1 i, by have := k2 i; change (SH _ _).1 ≤ _; omega⟩
    have h0 : w = 0 := win_inj cs χ hM hω hC.1 hw (Submodule.zero_mem _) (by rw [map_zero, map_sum, ← hc]; exact Finset.sum_congr rfl fun i _ => Rh_single cs χ _ _)
    have h1 : w (g i) = c i := by
      change (∑ i, Finsupp.single (g i) (c i)) (g i) = c i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; exact Finsupp.single_eq_of_ne (fun h => hj (hgi h.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h1, h0]; rfl
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show v ∈ Submodule.span ℝ (Set.range fun i => dd χ (g i)) by rw [hsp]; trivial)
  refine ⟨∑ i, Finsupp.single (g i) (c i), Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℝ _ ⟨hg i, k1 i, by have := k2 i; change (SH _ _).1 ≤ _; omega⟩, ?_⟩
  rw [map_sum, ← hc]; exact Finset.sum_congr rfl fun i _ => Rh_single cs χ _ _

include hM hω hst hm in
theorem lk_ex (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : ∃ θ κ, Lk χ ω st m C D θ κ := by
  choose f hf hf' using fun b : ℤ × B => expn cs χ hM hω hst hm hC (b.1 - (LL - 1)) (dd χ b)
  choose g hg hg' using fun a : ℤ × B => expn cs χ hM hω hst hm hD a.1 (dd χ a)
  refine ⟨Finsupp.linearCombination ℝ f, Finsupp.linearCombination ℝ g, hC, hD, hl, fun b => ?_, fun a => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    refine ⟨(Finsupp.mem_supported ℝ _).2 fun x hx => ?_, hf' b⟩
    obtain ⟨p1, p2, p3⟩ := mem_As.1 (hf b) x (Finsupp.mem_support_iff.1 hx)
    exact ⟨p1, by omega, by omega⟩
  · rw [Finsupp.linearCombination_single, one_smul]; exact ⟨hg a, hg' a⟩

/-- a pair of `m`-clusters with the two maps `θ` (`b~ ↦ ∑ G_ab a~`) and `κ` (`a~ ↦ ∑ K_ba b~`), that are inverse to each other (Proposition 3.11), and with
part (1) of Lemma 4.6 -/
structure Lk1 {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ)
    (C D : Set (ℤ × B)) (θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)) : Prop extends Lk χ ω st m C D θ κ where
  tk0 : ∀ w ∈ As C (fun _ => True), θ (κ w) = w
  kt0 : ∀ w ∈ As D (fun _ => True), κ (θ w) = w
  xv : ∀ (s : ℤ) (x : ℤ × B), Xm χ ω m C D s x → dd χ x ∈ VV χ m C D s

include hM hω hm in
theorem Lk1.tk (H : Lk1 χ ω st m C D θ κ) {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) : θ (κ w) = w := H.tk0 w (As_mono (fun _ _ => trivial) hw)

include hM hω hm in
theorem Lk1.kt (H : Lk1 χ ω st m C D θ κ) {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As D I) : κ (θ w) = w := H.kt0 w (As_mono (fun _ _ => trivial) hw)

include hM hω hm in
theorem Lk1.cut (H : Lk1 χ ω st m C D θ κ) {s : ℤ} {w : (ℤ × B) →₀ ℝ} : w ∈ Cut χ m C D s ↔ w ∈ As C (fun t => s - hh ≤ t ∧ t < s) ∧ ∃ u ∈ As D (fun t => s ≤ t ∧ t < s + hh), θ u = w := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := (H.bs cs χ hM hω).1 h2
    have e := H.kt cs χ hM hω hm hu
    have h3 := H.km cs χ hM hω (J := fun t => t < s + hh) (fun u t h1 h2 h3 => by omega) h1
    rw [e] at h3
    have h4 := H.tm cs χ hM hω (J := fun t => s - hh ≤ t) (fun u t h1 h2 h3 => by omega) hu
    exact ⟨mem_As.2 fun x hx => ⟨(mem_As.1 h1 x hx).1, (mem_As.1 h4 x hx).2, (mem_As.1 h1 x hx).2⟩, u,
      mem_As.2 fun x hx => ⟨(mem_As.1 hu x hx).1, (mem_As.1 hu x hx).2, (mem_As.1 h3 x hx).2⟩, rfl⟩
  · rintro ⟨h1, u, hu, rfl⟩
    exact ⟨As_mono (fun t h => h.2) h1, (H.bs cs χ hM hω).2 ⟨u, As_mono (fun t h => h.1) hu, rfl⟩⟩

include hM hω hst hm in
/-- a place that has the product 0 with all other lifts in a window is a lift -/
theorem max_in (hC : MCl χ ω st m C) {x : ℤ × B} (hx : Pl χ x) (h : ∀ a ∈ C, x ≠ a → x.1 ≤ a.1 → a.1 ≤ x.1 + LL - 1 → ip M (dd χ x) (ll χ ω a) = 0) : x ∈ C := by
  by_contra hn
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  exact dd_ne cs χ hM hω hx (of_span cs χ hM hω hst hz x.1 _ fun a ha h1 h2 => h a ha (fun e => hn (e ▸ ha)) h1 (by omega))

include hM hω hst hm in
/-- Lemma 11.11 (1) -/
theorem X1 {s : ℤ} {x : ℤ × B} (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) (hx : Xm χ ω m C D s x) :
    (∀ a ∈ C, a.1 = s - hh - 1 → ip M (dd χ x) (ll χ ω (a.1 + 2, a.2)) = 0) ∧ ∀ b ∈ D, b.1 = s + hh ∨ b.1 = s + hh + 1 → ip M (dd χ x) (ll χ ω b) = 0 := by
  have ho := ho cs χ hM
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  refine ⟨fun a ha h => ?_, fun b hb h => ?_⟩
  · exact le_antisymm (np1 cs χ hM hω hst p1 (hC.1 a ha).1 (by omega) (by omega)) (x2 a ha (by omega) (by omega))
  · exact le_antisymm (n2 cs χ hM hω p1 (hD.1 b hb).1 (by omega) (by omega)) (x4 b hb (by omega) (by omega))

include hM hω hst hm in
/-- Lemma 11.11 (3) -/
theorem X3 {s : ℤ} {x : ℤ × B} (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hx : Xm χ ω m C D s x) :
    (x.1 = s → x ∈ D ∧ upm χ ω D s (dd χ x) = 0) ∧ (x.1 = s + hh - 1 → HK (-1) x ∈ C ∧ dnm χ ω C s (dd χ x) = 0) := by
  have ho := ho cs χ hM
  have hL := per_ge1 cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  constructor
  · intro h
    have hxD : x ∈ D := by
      refine max_in cs χ hM hω hst hm hD p1 fun b hb hne h1 h2 => ?_
      have pb := (hD.1.1 b hb).1
      by_cases c0 : b.1 = s
      · rw [n1e cs χ hM hω p1 pb (by omega), ite_eq_right hne]
      · by_cases c1 : b.1 ≤ s + hh + 1
        · exact le_antisymm (n2 cs χ hM hω p1 pb (by omega) (by omega)) (x4 b hb (by omega) c1)
        · exact x3 b hb (by omega) (by omega)
    exact ⟨hxD, by rw [← h]; exact upm_lift cs χ hM hω hD.1 hxD⟩
  · intro h
    obtain ⟨b1, b2⟩ := hb_all cs χ hM hω hst x
    have e1 : (HK (-1) x).1 = s - 1 := by rw [hk_neg]; dsimp only; omega
    have hyC : HK (-1) x ∈ C := by
      refine max_in cs χ hM hω hst hm hC (b1 p1) fun a ha hne h1 h2 => ?_
      have pa := (hC.1.1 a ha).1
      rw [e1] at h1 h2
      by_cases c0 : a.1 = s - 1
      · rw [n1e cs χ hM hω (b1 p1) pa (by omega), ite_eq_right hne]
      · rw [b2, ip_neg, neg_eq_zero]
        by_cases c1 : a.1 ≤ s + LL - hh - 2
        · exact x1 a ha (by omega) c1
        · have ha' := (hC.1.1 a ha).2 (-1)
          have e2 : (SH (-1) a).1 = a.1 - LL := by rw [shk_fst]; ring
          have e3 : a = SH 1 (SH (-1) a) := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
          rw [e3, L_zz cs χ hM hω hst]
          exact le_antisymm (np1 cs χ hM hω hst p1 (hC.1.1 _ ha').1 (by omega) (by omega)) (x2 _ ha' (by omega) (by omega))
    refine ⟨hyC, ?_⟩
    have := dnm_lift cs χ hM hω hC.1 hyC
    rw [e1, sub_add_cancel, b2] at this
    rw [← neg_neg (dd χ x), ← neg_one_smul ℝ (-dd χ x), dnm_smul, this, smul_zero]

include hM hω hst hm in
/-- Proposition 11.12 (1) -/
theorem up_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) (hs : s + 1 ≤ x.1) :
    (∀ j, (s, j) ∈ D → 0 ≤ ip M (dd χ x) (ll χ ω (s + 2, j))) ∧ Nonneg χ ω (s + 1) (upm χ ω D s (dd χ x)) ∧
    ∀ Z e, Can χ ω s (upm χ ω D s (dd χ x)) Z e → Fam χ ω s Z ∧ ∀ z ∈ Z, Xm χ ω m C D (s + 1) z ∧ ∀ b ∈ D, b.1 = s → ip M (dd χ z) (ll χ ω (b.1 + 2, b.2)) = 0 := by
  classical
  have ho := h2 cs χ hM
  have hL := per_ge1 cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  have hxx := hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  have pD : ∀ x ∈ D, Pl χ x := fun x hx => (hD.1.1 x hx).1
  have mb : ∀ j, (s, j) ∈ D → 0 ≤ ip M (dd χ x) (ll χ ω (s + 2, j)) := fun j hj =>
    nn1 cs χ hM hω p1 (pl2 cs χ (pD _ hj)) (by dsimp only; omega) (by dsimp only; omega)
  have wx : x ∈ Win χ s := (mem_Win cs χ).2 ⟨p1, p2, p3⟩
  have wf : ∀ j, (s, j) ∈ D → (s, j) ∈ Win χ s := fun j hj => (mem_Win cs χ).2 ⟨pD _ hj, le_rfl, by dsimp only; omega⟩
  have hv : upm χ ω D s (dd χ x) = dd χ x + ∑ j, if (s, j) ∈ D then ip M (dd χ x) (ll χ ω (s + 2, j)) • dd χ (s, j) else 0 := by unfold upm; congr!
  set v := upm χ ω D s (dd χ x) with hvd
  have co := fun {y} (hy : Pl χ y) => upm_co cs χ hω hM pD s (dd χ x) hy
  have nv0 : Nonneg χ ω s v := nn_x cs χ hM hω wx wf mb hv
  have nv1 : Nonneg χ ω (s + 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).1 h]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · obtain ⟨w, hw, hw1, rfl⟩ := wsh cs χ s hy (by omega)
      rw [(co hw).2 hw1]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact nn1 cs χ hM hω p1 hy (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨mb, nv1, fun Z e hZ => ?_⟩
  obtain ⟨c1, c2⟩ := ((canon B W M cs hM χ ω hω s v).2 Z e hZ.1 hZ.2.1 hZ.2.2 nv0).2 nv1
  refine ⟨c2, fun z hz => ?_⟩
  have pz := (hZ.1.1 z hz).1
  obtain ⟨z1, z2⟩ := c1 z hz
  have g1 : ∀ b ∈ D, b.1 = s → ip M (dd χ z) (ll χ ω (b.1 + 2, b.2)) = 0 := fun b hb hbs => by
    refine can_zero cs χ hZ ?_ (fun z' hz' => ?_) z hz
    · rw [(co (pD b hb)).2 hbs, ite_eq_left hb, sub_self]
    · obtain ⟨u1, u2⟩ := c1 z' hz'
      exact nn1 cs χ hM hω (hZ.1.1 z' hz').1 (pl2 cs χ (pD _ hb)) (by dsimp only; omega) (by dsimp only; omega)
  have pc := fun {y} (hy : Pl χ y) => pcs cs χ hM hω hst wx wf mb hv hZ hy
  refine ⟨⟨⟨pz, z1, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b' hb' h1 h2 => ?_, fun b' hb' h1 h2 => ?_⟩, g1⟩
  · refine (pc (hC.1.1 a ha).1).2 ?_ (fun j hj => (hl a ha _ hj).2 (by dsimp only; omega) (by dsimp only; omega)) z hz
    by_cases h : a.1 ≤ s + LL - hh - 2
    · exact x1 a ha (by omega) h
    · have ha' := (hC.1.1 a ha).2 (-1)
      have e2 : (SH (-1) a).1 = a.1 - LL := by rw [shk_fst]; ring
      have e3 : a = SH 1 (SH (-1) a) := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
      rw [e3, L_zz cs χ hM hω hst]
      exact y1 _ ha' (by omega)
  · have pa := (hC.1.1 a ha).1
    by_cases h : a.1 = s
    · exact nn1 cs χ hM hω pz (pl2 cs χ pa) (by dsimp only; omega) (by dsimp only; omega)
    · refine (pc (pl2 cs χ pa)).1 (x2 a ha (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [n4b cs χ hM hω (pD _ hj) pa]
      exact neg_nonneg.2 (n2 cs χ hM hω pa (pD _ hj) (by dsimp only; omega) (by dsimp only; omega))
  · by_cases h : b'.1 ≤ s + LL - 1
    · exact (pc (pD b' hb')).2 (x3 b' hb' (by omega) h) (fun j hj => hD.1.2 b' hb' _ hj (fun e => by rw [e] at h1; dsimp only at h1; omega) (by dsimp only; omega) (by dsimp only; omega)) z hz
    · have hb2 := (hD.1.1 b' hb').2 (-1)
      have e2 : (SH (-1) b').1 = b'.1 - LL := by rw [shk_fst]; ring
      have e3 : b' = SH 1 (SH (-1) b') := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
      rw [e3, L_zz cs χ hM hω hst]
      exact g1 _ hb2 (by omega)
  · by_cases h0 : b'.1 ≤ s + LL - 1
    · refine (pc (pD b' hb')).1 ?_ (fun j hj => (hD.1.2 b' hb' _ hj (fun e => by rw [e] at h1; dsimp only at h1; omega) (by dsimp only; omega) (by dsimp only; omega)).ge) z hz
      by_cases h : b'.1 ≤ s + hh + 1
      · exact x4 b' hb' (by omega) h
      · exact (x3 b' hb' (by omega) (by omega)).ge
    · -- the printed case `t_b' = s + L`, which is in this range only for `m = 1`
      have hb2 := (hD.1.1 b' hb').2 (-1)
      have e2 : (SH (-1) b').1 = b'.1 - LL := by rw [shk_fst]; ring
      have e3 : b' = SH 1 (SH (-1) b') := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
      rw [e3]
      exact ((L_zz cs χ hM hω hst _ _).2 (g1 _ hb2 (by omega))).ge

include hM hω hst hm in
/-- Proposition 11.12 (2) -/
theorem dn_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) (hs : x.1 ≤ s + hh - 2) :
    (∀ j, (s - 1, j) ∈ C → 0 ≤ ip M (dd χ x) (ll χ ω (s - 1, j))) ∧ Nonneg χ ω (s - 1) (dnm χ ω C s (dd χ x)) ∧
    ∀ Z e, Can χ ω s (dnm χ ω C s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s - 1) z := by
  classical
  have ho := h2 cs χ hM
  have hL := per_ge1 cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  have pC : ∀ x ∈ C, Pl χ x := fun x hx => (hC.1.1 x hx).1
  have pD : ∀ x ∈ D, Pl χ x := fun x hx => (hD.1.1 x hx).1
  have ma : ∀ j, (s - 1, j) ∈ C → 0 ≤ ip M (dd χ x) (ll χ ω (s - 1, j)) := fun j hj =>
    n1 cs χ hM hω p1 (pC _ hj) (by dsimp only; omega) (by dsimp only; omega)
  have wx : x ∈ Win χ s := (mem_Win cs χ).2 ⟨p1, p2, p3⟩
  have ft : ∀ j, (HK 1 (s - 1, j)).1 = s + hh - 1 := fun j => by rw [hk_one]; dsimp only; ring
  have wf : ∀ j, (s - 1, j) ∈ C → HK 1 (s - 1, j) ∈ Win χ s := fun j hj =>
    (mem_Win cs χ).2 ⟨(hf_all cs χ hM hω hst _).1 (pC _ hj), by rw [ft]; omega, by rw [ft]⟩
  have hv : dnm χ ω C s (dd χ x) = dd χ x + ∑ j, if (s - 1, j) ∈ C then ip M (dd χ x) (ll χ ω (s - 1, j)) • dd χ (HK 1 (s - 1, j)) else 0 := by
    unfold dnm; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hf_all cs χ hM hω hst _).2]
    split_ifs
    · rw [smul_neg]
    · rw [neg_zero]
  set v := dnm χ ω C s (dd χ x) with hvd
  have co := fun {y} (hy : Pl χ y) => dnm_co cs χ hω hM pC s (dd χ x) hy
  have nv0 : Nonneg χ ω s v := nn_x cs χ hM hω wx wf ma hv
  have nv1 : Nonneg χ ω (s - 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).2 h]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · rw [(co hy).1 (by omega)]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
  refine ⟨ma, nv1, fun Z e hZ z hz => ?_⟩
  have c1 : ∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + hh - 2 := by
    obtain ⟨⟨Z', e', q1, q2, q3⟩, q4⟩ := canon B W M cs hM χ ω hω (s - 1) v
    obtain ⟨q5, q6⟩ := (q4 Z' e' q1 q2 q3 nv1).2 (by rw [sub_add_cancel]; exact nv0)
    obtain ⟨rfl, -⟩ := unique B W M cs hM χ ω hω s v Z Z' e e' hZ ⟨q6, q2, q3⟩
    intro z hz; have := q5 z hz; omega
  have pz := (hZ.1.1 z hz).1
  obtain ⟨z1, z2⟩ := c1 z hz
  have pc := fun {y} (hy : Pl χ y) => pcs cs χ hM hω hst wx wf ma hv hZ hy
  have en : ∀ j u, ip M (dd χ (HK 1 (s - 1, j))) u = -ip M (dd χ (s - 1, j)) u := fun j u => by rw [(hf_all cs χ hM hω hst _).2, ip_neg]
  refine ⟨⟨pz, by omega, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b hb h1 h2 => ?_, fun b hb h1 h2 => ?_⟩
  · by_cases h : a.1 = s - 1
    · refine can_zero cs χ hZ ?_ (fun z' hz' => ?_) z hz
      · rw [(co (pC a ha)).2 h, ite_eq_left ha, sub_self]
      · obtain ⟨u1, u2⟩ := c1 z' hz'
        exact n1 cs χ hM hω (hZ.1.1 z' hz').1 (pC _ ha) (by omega) (by omega)
    · refine (pc (pC a ha)).2 (x1 a ha (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [en, hC.1.2 a ha _ hj (fun e => h (by rw [e])) (by dsimp only; omega) (by dsimp only; omega), neg_zero]
  · refine (pc (pl2 cs χ (pC a ha))).1 ?_ (fun j hj => ?_) z hz
    · by_cases h : s - hh - 1 ≤ a.1
      · exact x2 a ha h (by omega)
      · refine ge_of_eq ((L_zz (m := m) cs χ hM hω hst x a).1 (x1 _ ((hC.1.1 a ha).2 1) ?_ ?_)) <;> rw [shk_fst] <;> omega
    · rw [en, n4b cs χ hM hω (pC _ hj) (pC _ ha), neg_neg, hC.1.2 _ hj a ha (fun e => by rw [← e] at h2; dsimp only at h2; omega) (by dsimp only; omega) (by dsimp only; omega)]
  · refine (pc (pD b hb)).2 ?_ (fun j hj => ?_) z hz
    · by_cases h : b.1 = s + hh + 1
      · exact y2 b hb (Or.inr h)
      · exact x3 b hb (by omega) (by omega)
    · rw [en, (hl _ hj b hb).1 (by dsimp only; omega) (by dsimp only; omega), neg_zero]
  · by_cases h : b.1 ≤ s
    · exact n1 cs χ hM hω pz (pD b hb) (by omega) (by omega)
    · refine (pc (pD b hb)).1 (x4 b hb (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [en]
      exact neg_nonneg.2 (n2 cs χ hM hω (pC _ hj) (pD b hb) (by dsimp only; omega) (by dsimp only; omega))

include hM hω hst hm in
theorem K_up_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : Km χ ω m C D (s + 1) (upm χ ω D s (dd χ x)) := by
  by_cases h : x.1 = s
  · rw [((X3 cs χ hM hω hst hm hC hD hx).1 h).2]; exact Km_zero cs χ _
  · obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (upm χ ω D s (dd χ x))
    have := ((up_x cs χ hM hω hst hm hC hD hl hx (by have := hx.1.2.1; omega)).2.2 Z e hZ).2
    rw [hZ.2.2]
    exact Km_sum cs χ _ _ fun z hz => Km_smul cs χ (Km_root cs χ (this z hz).1) (hZ.2.1 z hz).le

include hM hω hst hm in
theorem K_dn_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : Km χ ω m C D (s - 1) (dnm χ ω C s (dd χ x)) := by
  by_cases h : x.1 = s + hh - 1
  · rw [((X3 cs χ hM hω hst hm hC hD hx).2 h).2]; exact Km_zero cs χ _
  · obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (dnm χ ω C s (dd χ x))
    have := (dn_x cs χ hM hω hst hm hC hD hl hx (by have := hx.1.2.2; omega)).2.2 Z e hZ
    rw [hZ.2.2]
    exact Km_sum cs χ _ _ fun z hz => Km_smul cs χ (Km_root cs χ (this z hz)) (hZ.2.1 z hz).le

include hM hω hst hm in
/-- Proposition 11.12, the last claim -/
theorem K_all (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {v : B →₀ ℝ} (hv : Km χ ω m C D s v) :
    Km χ ω m C D (s + 1) (upm χ ω D s v) ∧ Km χ ω m C D (s - 1) (dnm χ ω C s v) :=
  ⟨Km_map cs χ (upL cs χ ω D s) (fun x hx => K_up_x cs χ hM hω hst hm hC hD hl hx) hv,
    Km_map cs χ (dnL cs χ ω C s) (fun x hx => K_dn_x cs χ hM hω hst hm hC hD hl hx) hv⟩

include hM hω hm in
theorem prj_uniq (H : Lk1 χ ω st m C D θ κ) {r : ℤ} {w u u' : (ℤ × B) →₀ ℝ} (h : Prj χ m C D r w u) (h' : Prj χ m C D r w u') : u = u' := by
  rw [← sub_eq_zero]
  have h1 := Submodule.sub_mem _ h.1 h'.1
  have h2 := Submodule.sub_mem _ h'.2 h.2
  rw [sub_sub_sub_cancel_left] at h2
  obtain ⟨β, hβ, α, hα, e⟩ := Submodule.mem_sup.1 h2
  obtain ⟨b, hb, rfl⟩ := (H.bs cs χ hM hω).1 hβ
  have a0 : α = 0 := by
    refine As_int (C := C) (J := fun t => r ≤ t) (I := fun t => t < r) ?_ hα (fun t h h' => by omega)
    rw [← eq_sub_iff_add_eq'] at e; rw [e]
    exact Submodule.sub_mem _ h1.1 (H.tm cs χ hM hω (fun u t h1 h2 h3 => by omega) hb)
  rw [a0, add_zero] at e
  obtain ⟨b', hb', e'⟩ := (H.bs cs χ hM hω).1 h1.2
  have : b = b' := by rw [← H.kt cs χ hM hω hm hb, ← H.kt cs χ hM hω hm hb', e', e]
  have b0 : b = 0 := As_int hb (this ▸ hb') (fun t h h' => by omega)
  rw [← e, b0, map_zero]

include hM hω hst hm in
/-- The operators: the projections of the cut spaces are `upm` and `dnm`. -/
theorem ops (H : Lk1 χ ω st m C D θ κ) {s : ℤ} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ Cut χ m C D s) :
    (∃ u, Prj χ m C D (s + 1) w u ∧ Rh χ u = upm χ ω D s (Rh χ w)) ∧ ∃ u, Prj χ m C D (s - 1) w u ∧ Rh χ u = dnm χ ω C s (Rh χ w) := by
  have ho := h2 cs χ hM
  have hL := per_ge1 cs χ hM hm
  obtain ⟨h1, b, hb, e⟩ := (H.cut cs χ hM hω hm).1 hw
  constructor
  · have hf := filt_eq b s hb
    have hn := filt_ne b s hb
    have ew : w - θ (b - b.filter fun x => x.1 = s) = θ (b.filter fun x => x.1 = s) := by rw [map_sub, e]; abel
    refine ⟨θ (b - b.filter fun x => x.1 = s), ⟨⟨?_, (H.bs cs χ hM hω).2 ⟨_, As_mono (fun t h => by omega) hn, rfl⟩⟩, ?_⟩, ?_⟩
    · rw [show θ (b - b.filter fun x => x.1 = s) = w - θ (b.filter fun x => x.1 = s) by rw [map_sub, e]]
      exact Submodule.sub_mem _ (As_mono (fun t h => by omega) h1) (H.tm cs χ hM hω (fun u t h1 h2 h3 => by omega) hf)
    · rw [ew]; exact Submodule.mem_sup_left ((H.bs cs χ hM hω).2 ⟨_, As_mono (fun t h => by omega) hf, rfl⟩)
    · rw [H.Rt cs χ, ← e, H.Rt cs χ, upm_Rh cs χ hM hω H.mD.1 (As_mono (fun t h => ⟨h.1, by omega⟩) hb)]
  · have hf := filt_eq w (s - 1) h1
    have hn := filt_ne w (s - 1) h1
    refine ⟨w - w.filter fun x => x.1 = s - 1, ⟨⟨As_mono (fun t h => by omega) hn, ?_⟩, ?_⟩, ?_⟩
    · refine Submodule.sub_mem _ ((H.bs cs χ hM hω).2 ⟨b, As_mono (fun t h => by omega) hb, e⟩) ((H.bs cs χ hM hω).2 ⟨κ (w.filter fun x => x.1 = s - 1), ?_, H.tk cs χ hM hω hm hf⟩)
      exact H.km cs χ hM hω (fun u t h1 h2 h3 => by omega) hf
    · rw [sub_sub_cancel]; exact Submodule.mem_sup_right (As_mono (fun t h => by omega) hf)
    · rw [dnm_Rh cs χ hM hω H.mC.1 (As_mono (fun t h => ⟨by omega, by omega⟩) h1)]

include hM hω hst hm in
/-- the start of the induction in Lemma 11.13 -/
theorem seed_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {b : ℤ × B} (hb : b ∈ D) (hbC : b ∉ C) : Xm χ ω m C D b.1 b := by
  have ho := h2 cs χ hM
  have hL := per_ge1 cs χ hM hm
  have pb := (hD.1.1 b hb).1
  have cp : ∀ b' ∈ D, b.1 ≤ b'.1 → b'.1 ≤ b.1 + LL - 1 → b ≠ b' → ip M (dd χ b) (ll χ ω b') = 0 := fun b' hb' h1 h2 hne =>
    hD.1.2 b' hb' b hb hne.symm (by omega) (by omega)
  refine ⟨⟨pb, le_rfl, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b' hb' h1 h2 => ?_, fun b' hb' h1 h2 => ?_⟩
  · have pa := (hC.1.1 a ha).1
    by_cases h : a.1 = b.1
    · rw [n1e cs χ hM hω pb pa h.symm, ite_eq_right (fun e : b = a => hbC (e ▸ ha))]
    · exact (hl a ha b hb).2 (by omega) (by omega)
  · have pa := (hC.1.1 a ha).1
    rw [n4b cs χ hM hω pb pa]
    exact neg_nonneg.2 (n2 cs χ hM hω pa pb (by omega) (by omega))
  · exact cp b' hb' (by omega) h2 (fun e => by rw [e] at h1; omega)
  · by_cases h : b = b'
    · rw [← h, n1e cs χ hM hω pb pb rfl, ite_eq_left rfl]; exact zero_le_one
    · exact (cp b' hb' h1 (by omega) h).ge

include hM hω hst hm in
/-- Lemma 11.13 -/
theorem span_x (H : Lk1 χ ω st m C D θ κ) (s : ℤ) : Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) = VV χ m C D s := by
  have ho := h2 cs χ hM
  have hL := per_ge1 cs χ hM hm
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact H.xv _ _ hx
  have dnS : ∀ (s : ℤ) (v : B →₀ ℝ), v ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) → dnm χ ω C s v ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x}) := by
    intro s v hv
    have : Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ≤ (Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x})).comap (dnL cs χ ω C s) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, c1, c2, c3⟩ := K_dn_x cs χ hM hω hst hm H.mC H.mD H.l hx
      change dnm χ ω C s (dd χ x) ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x})
      rw [c3]; unfold Rh; rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, c2 y hy, rfl⟩)
    exact this hv
  have run : ∀ b ∈ D, ∀ n : ℕ, ∃ w ∈ As C (fun t => t < b.1 - n), Rh χ w ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (b.1 - n) x}) ∧
      θ (Finsupp.single b 1) - w ∈ As C fun t => b.1 - n ≤ t := by
    intro b hb n
    have ht := H.tm cs χ hM hω (I := fun t => t = b.1) (J := fun t => b.1 - hh ≤ t ∧ t ≤ b.1) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) (sg_mem (I := fun t => t = b.1) hb rfl 1)
    suffices h : ∃ w ∈ As C (fun t => b.1 - hh ≤ t ∧ t < b.1 - n), Rh χ w ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (b.1 - n) x}) ∧
        θ (Finsupp.single b 1) - w ∈ As C fun t => b.1 - n ≤ t by
      obtain ⟨w, a1, a2, a3⟩ := h; exact ⟨w, As_mono (fun t h => h.2) a1, a2, a3⟩
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      by_cases hbC : b ∈ C
      · refine ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
        have : θ (Finsupp.single b 1) = Finsupp.single b 1 := by
          refine win_inj cs χ hM hω H.mC.1 (t := b.1 - hh) (As_mono (fun t h => ⟨h.1, by omega⟩) ht) (sg_mem hbC ⟨by omega, by omega⟩ 1) (H.Rt cs χ _)
        rw [this, sub_zero]; exact sg_mem (I := fun t => b.1 ≤ t) hbC le_rfl 1
      · refine ⟨θ (Finsupp.single b 1), ?_, ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
        · refine mem_As.2 fun x hx => ?_
          obtain ⟨p1, p2, p3⟩ := mem_As.1 ht x hx
          refine ⟨p1, p2, lt_of_le_of_ne p3 fun e => hx ?_⟩
          have := late cs χ hM hω H.mC.1 (t := b.1 - hh) (As_mono (fun t h => ⟨h.1, by omega⟩) ht) p1 p2 (by omega) (fun y hy => by rw [e]; exact (mem_As.1 ht y hy).2.2)
          rw [← this, H.Rt cs χ, Rh_single, one_smul, n1e cs χ hM hω (H.mD.1.1 b hb).1 (H.mC.1.1 x p1).1 e.symm, ite_eq_right (fun e' : b = x => hbC (e' ▸ p1))]
        · rw [H.Rt cs χ, Rh_single, one_smul]; exact Submodule.subset_span ⟨b, seed_x cs χ hM hω hst hm H.mC H.mD H.l hb hbC, rfl⟩
    | succ n ih =>
      obtain ⟨w, a1, a2, a3⟩ := ih
      have hn := filt_ne w (b.1 - n - 1) a1
      have hf := filt_eq w (b.1 - n - 1) a1
      have e1 : b.1 - ((n + 1 : ℕ) : ℤ) = b.1 - n - 1 := by push_cast; ring
      rw [e1]
      refine ⟨_, As_mono (fun t h => ⟨h.1.1, by omega⟩) hn, ?_, ?_⟩
      · rw [← dnm_Rh cs χ hM hω H.mC.1 (As_mono (fun t h => ⟨by omega, by omega⟩) a1)]
        exact dnS _ _ a2
      · rw [sub_sub_eq_add_sub, add_sub_right_comm]
        exact Submodule.add_mem _ (As_mono (fun t h => by omega) a3) (As_mono (fun t h => by omega) hf)
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (H.bs cs χ hM hω).1 h2
  have key : ∃ w' ∈ As C (fun t => t < s), Rh χ w' ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ∧ θ u - w' ∈ As C fun t => s ≤ t := by
    have g : ∀ b : ℤ × B, ∃ w' ∈ As C (fun t => t < s), Rh χ w' ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ∧ (u b ≠ 0 → θ (Finsupp.single b 1) - w' ∈ As C fun t => s ≤ t) := by
      intro b
      by_cases hb : u b = 0
      · exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _, fun h => absurd hb h⟩
      · obtain ⟨p1, p2⟩ := mem_As.1 hu b hb
        have e : b.1 - ((b.1 - s).toNat : ℤ) = s := by omega
        obtain ⟨w', q1, q2, q3⟩ := run b p1 (b.1 - s).toNat
        rw [e] at q1 q2 q3
        exact ⟨w', q1, q2, fun _ => q3⟩
    choose f f1 f2 f3 using g
    refine ⟨Finsupp.linearCombination ℝ f u, ?_, ?_, ?_⟩
    · rw [Finsupp.linearCombination_apply]; exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (f1 b)
    · rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; exact Submodule.sum_mem _ fun b _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (f2 b)
    · have : (θ - Finsupp.linearCombination ℝ f) u ∈ As C fun t => s ≤ t := lin_mem fun b hb => by
        rw [LinearMap.sub_apply, Finsupp.linearCombination_single, one_smul]; exact f3 b hb
      exact this
  obtain ⟨w', q1, q2, q3⟩ := key
  have : θ u - w' = 0 := As_int (Submodule.sub_mem _ h1 q1) q3 (fun t h h' => by omega)
  rw [sub_eq_zero.1 this]; exact q2

include hM hω hst in
/-- for `m ≥ 2` the structure `Lk1` is a consequence of `Lk` -/
theorem lk1_two (hm2 : 2 ≤ m) (H : Lk χ ω st m C D θ κ) : Lk1 χ ω st m C D θ κ :=
  { H with
    tk0 := fun w hw => H.tk cs χ hM hω hm2 hw
    kt0 := fun w hw => H.kt cs χ hM hω hm2 hw
    xv := fun s x hx => X2 cs χ hM hω hst hm2 H hx }

end PRINTCUT
