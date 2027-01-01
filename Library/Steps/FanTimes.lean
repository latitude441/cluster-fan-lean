/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii11c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! The two time bounds for the canonical decompositions of `Up d_x` and `Dn d_x`, for every `m ≥ 1`. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FANTIMES

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {s : ℤ} {v : B →₀ ℝ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ}

include hM hω in
/-- the canonical decomposition of a vector that is `≥ 0` in the frames `s - n, ..., s` is the same in all these frames -/
theorem can_down (hZ : Can χ ω s v Z e) : ∀ n : ℕ, (∀ r, s - n ≤ r → r ≤ s → Nonneg χ ω r v) → Can χ ω (s - n) v Z e := by
  intro n
  induction n with
  | zero => intro _; simpa using hZ
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    have h1 := ih fun r h2 h3 => hn r (by omega) h3
    obtain ⟨⟨Z', e', q1, q2, q3⟩, q4⟩ := canon B W M cs hM χ ω hω (s - n - 1) v
    obtain ⟨-, q6⟩ := (q4 Z' e' q1 q2 q3 (hn _ (by omega) (by omega))).2 (by rw [sub_add_cancel]; exact hn _ (by omega) (by omega))
    obtain ⟨rfl, -⟩ := unique B W M cs hM χ ω hω (s - n) v Z Z' e e' h1 ⟨q6, q2, q3⟩
    rw [show s - ((n : ℤ) + 1) = s - n - 1 by ring]
    exact ⟨q1, h1.2.1, h1.2.2⟩

include hM hω in
/-- the same for the frames `s, ..., s + n` -/
theorem can_up (hZ : Can χ ω s v Z e) : ∀ n : ℕ, (∀ r, s ≤ r → r ≤ s + n → Nonneg χ ω r v) → Can χ ω (s + n) v Z e := by
  intro n
  induction n with
  | zero => intro _; simpa using hZ
  | succ n ih =>
    intro hn
    push_cast at hn ⊢
    have h1 := ih fun r h2 h3 => hn r h2 (by omega)
    have q := (((canon B W M cs hM χ ω hω (s + n) v).2 Z e h1.1 h1.2.1 h1.2.2 (hn _ (by omega) (by omega))).2
      (hn _ (by omega) (by omega))).2
    refine ⟨?_, h1.2.1, h1.2.2⟩
    rwa [show s + ((n : ℤ) + 1) - 1 = s + n by ring]

include hM hω in
theorem can_win (hZ : Can χ ω s v Z e) (hn : Nonneg χ ω s v) : ∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + hh - 1 :=
  ((canon B W M cs hM χ ω hω s v).2 Z e hZ.1 hZ.2.1 hZ.2.2 hn).1

include hM hω in
/-- the time bounds for `Up d_x` -/
theorem up_t (pD : ∀ y ∈ D, Pl χ y) {x : ℤ × B} (p1 : Pl χ x) (p2 : s + 1 ≤ x.1) (p3 : x.1 ≤ s + hh - 1)
    (hZ : Can χ ω s (upm χ ω D s (dd χ x)) Z e) : ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ x.1 := by
  classical
  have ho := h2 cs χ hM
  have mb : ∀ j, (s, j) ∈ D → 0 ≤ ip M (dd χ x) (ll χ ω (s + 2, j)) := fun j hj =>
    nn1 cs χ hM hω p1 (pl2 cs χ (pD _ hj)) (by dsimp only; omega) (by dsimp only; omega)
  have hv : upm χ ω D s (dd χ x) = dd χ x + ∑ j, if (s, j) ∈ D then ip M (dd χ x) (ll χ ω (s + 2, j)) • dd χ (s, j) else 0 := by unfold upm; congr!
  have co := fun {y} (hy : Pl χ y) => upm_co cs χ hω hM pD s (dd χ x) hy
  set v := upm χ ω D s (dd χ x) with hvd
  have nv : ∀ r, x.1 - hh + 1 ≤ r → r ≤ s → Nonneg χ ω r v := fun r h1 h3 =>
    nn_x cs χ hM hω ((mem_Win cs χ).2 ⟨p1, by omega, by omega⟩) (fun j hj => (mem_Win cs χ).2 ⟨pD _ hj, h3, by dsimp only; omega⟩) mb hv
  have nv1 : Nonneg χ ω (s + 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).1 h]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · obtain ⟨w, hw, hw1, rfl⟩ := wsh cs χ s hy (by omega)
      rw [(co hw).2 hw1]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact nn1 cs χ hM hω p1 hy (by dsimp only; omega) (by dsimp only; omega)
  have low := (((canon B W M cs hM χ ω hω s v).2 Z e hZ.1 hZ.2.1 hZ.2.2 (nv s (by omega) le_rfl)).2 nv1).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s - n = x.1 - hh + 1 := ⟨(s - (x.1 - hh + 1)).toNat, by omega⟩
  have hi := can_win cs χ hM hω (can_down cs χ hM hω hZ n fun r h1 h3 => nv r (by omega) h3) (nv _ (by omega) (by omega))
  exact fun z hz => ⟨(low z hz).1, by have := (hi z hz).2; omega⟩

include hM hω in
/-- the time bounds for `Dn d_x` -/
theorem dn_t (pC : ∀ y ∈ C, Pl χ y) {x : ℤ × B} (p1 : Pl χ x) (p2 : s ≤ x.1) (p3 : x.1 ≤ s + hh - 2)
    (hZ : Can χ ω s (dnm χ ω C s (dd χ x)) Z e) : ∀ z ∈ Z, x.1 ≤ z.1 ∧ z.1 ≤ s + hh - 2 := by
  classical
  obtain ⟨st, hst⟩ := ex_st cs
  have ho := h2 cs χ hM
  have ma : ∀ j, (s - 1, j) ∈ C → 0 ≤ ip M (dd χ x) (ll χ ω (s - 1, j)) := fun j hj =>
    n1 cs χ hM hω p1 (pC _ hj) (by dsimp only; omega) (by dsimp only; omega)
  have ft : ∀ j, (hk cs χ st 1 (s - 1, j)).1 = s + hh - 1 := fun j => by rw [hk_one]; dsimp only; ring
  have hv : dnm χ ω C s (dd χ x) = dd χ x + ∑ j, if (s - 1, j) ∈ C then ip M (dd χ x) (ll χ ω (s - 1, j)) • dd χ (hk cs χ st 1 (s - 1, j)) else 0 := by
    unfold dnm; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hf_all cs χ hM hω hst _).2]
    split_ifs
    · rw [smul_neg]
    · rw [neg_zero]
  have co := fun {y} (hy : Pl χ y) => dnm_co cs χ hω hM pC s (dd χ x) hy
  set v := dnm χ ω C s (dd χ x) with hvd
  have nv : ∀ r, s ≤ r → r ≤ x.1 → Nonneg χ ω r v := fun r h1 h3 =>
    nn_x cs χ hM hω ((mem_Win cs χ).2 ⟨p1, by omega, by omega⟩)
      (fun j hj => (mem_Win cs χ).2 ⟨(hf_all cs χ hM hω hst _).1 (pC _ hj), by rw [ft]; omega, by rw [ft]; omega⟩) ma hv
  have nv1 : Nonneg χ ω (s - 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).2 h]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · rw [(co hy).1 (by omega)]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
  have a1 : Can χ ω (s - 1) v Z e := by
    have := can_down cs χ hM hω hZ 1 fun r h1 h3 => by
      push_cast at h1
      rcases eq_or_lt_of_le h3 with rfl | h4
      · exact nv r le_rfl p2
      · rwa [show r = s - 1 by omega]
    simpa using this
  have hi := can_win cs χ hM hω a1 nv1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s + n = x.1 := ⟨(x.1 - s).toNat, by omega⟩
  have lo := can_win cs χ hM hω (can_up cs χ hM hω hZ n fun r h1 h3 => nv r h1 (by omega)) (nv _ (by omega) (by omega))
  exact fun z hz => ⟨by have := (lo z hz).1; omega, by have := (hi z hz).2; omega⟩

include hM hω in
/-- condition (1) of Lemma 11.6 gives the second product condition, by one shift -/
theorem ml_of {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ}
    (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (h1 : ∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0) :
    ML χ ω m C D := fun a ha b hb => by
  refine ⟨h1 a ha b hb, fun h2 h3 => ?_⟩
  have := h1 a ha _ ((hD.1.1 b hb).2 1) (by rw [shk_fst]; omega) (by rw [shk_fst]; omega)
  exact (e4z cs χ hM hω hst (hC.1.1 a ha).1 (hD.1.1 b hb).1).1 this

end

/-- **The two time bounds of Propositions 4.8 and 11.12**, for all `m ≥ 1`.

(i) If `x ∈ X_s` and `t_x > s`, each place `z` of the canonical decomposition of `Up d_x` has `s + 1 ≤ t_z ≤ t_x`.
(ii) If `x ∈ X_s` and `t_x < s + h - 1`, each place `z` of the canonical decomposition of `Dn d_x` has `t_x ≤ t_z ≤ s + h - 2`.

Clause (A) has a weaker hypothesis: `x` is any place of the window `[s, s + h - 1]`, and `C`, `D` are any sets of places. Clause (B) is `m = 1`: `C`, `D` are the lifts of two clusters. Clause (C) is `m ≥ 2`:
`C`, `D` are m-clusters with condition (1) of Lemma 11.6, and the places `z` are also in `X_(s+1)` or `X_(s-1)`.

Hand proof. (i) `v = Up d_x = d_x + Σ ⟨d_x, l_(b+)⟩ d_b`, over the places `b` of `D` at the time `s`. The coefficients are `≥ 0`, because `-1 ≤ t_x - (s + 2) ≤ h - 1`. So `v` is a combination `≥ 0` of roots at times in `[s, t_x]`.
A root at the time `t` is `≥ 0` in each frame `r` with `r ≤ t ≤ r + h - 1`. So `v ≥ 0` in the frames `r` with `t_x - h + 1 ≤ r ≤ s`. In the frame `s + 1` the coordinates of `v` are those of `d_x`, or 0 at the places `b+`, so `v ≥ 0` there too.
By Lemma 4.1 (2) the canonical decomposition is the same in two consecutive frames in which `v ≥ 0`. So it is the same in all the frames `t_x - h + 1, ..., s + 1`. By Lemma 4.1 (1) in the first frame, `t_z ≤ (t_x - h + 1) + h - 1 = t_x`; in the last frame, `t_z ≥ s + 1`.
(ii) `v = Dn d_x = d_x + Σ ⟨d_x, l_a⟩ d_(a[1])`, over the places `a` of `C` at the time `s - 1`; `a[1]` has the time `s + h - 1` and `d_(a[1]) = -d_a`. The coefficients are `≥ 0`, because `1 ≤ t_x - (s - 1) ≤ h - 1`. So `v ≥ 0` in the frames `s, ..., t_x`, and also in the
frame `s - 1`, by the coordinates of `v`. The decomposition is the same in all these frames; the last one gives `t_z ≥ t_x`, and the first one gives `t_z ≤ s + h - 2`.

Fidelity. `Can χ ω s v Z e`: `v = Σ_(z ∈ Z) e_z d_z` with `e_z > 0` is a canonical decomposition of `v` in the window `[s - 1, s + h]` of the frame `s`; it exists and is unique (Lemma 4.1). `upm`, `dnm` (and `upV`, `dnV` for `m = 1`) are the maps `Up` and `Dn` on the vectors of `V`:
`v + Σ ⟨v, l_(b+)⟩ d_b` and `v - Σ ⟨v, l_a⟩ d_a`. `Xm` is Definition 11.10, `Xs` is Definition 4.5, `MCl` is an m-cluster given by all its lifts, `Lif χ a` is the set of the lifts of the cluster listed by `a`. `ω_i/2` is the printed weight; `ip` has `⟨α, α⟩ = 2`. In clause (C) no linked pair of facets
is assumed. -/
def UNIT_TIMES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω →
      -- (A) any place of the window, any sets of places
      (∀ C D : Set (ℤ × B), (∀ y ∈ C, Pl χ y) → (∀ y ∈ D, Pl χ y) → ∀ (s : ℤ) (x : ℤ × B), Pl χ x → s ≤ x.1 → x.1 ≤ s + χ.order - 1 →
        (s < x.1 → ∀ Z e, Can χ ω s (upm χ ω D s (dd χ x)) Z e → ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
        (x.1 < s + χ.order - 1 → ∀ Z e, Can χ ω s (dnm χ ω C s (dd χ x)) Z e → ∀ z ∈ Z, x.1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 2)) ∧
      -- (B) `m = 1`: Proposition 4.8
      (∀ a a' : B → B →₀ ℝ, FANCHAR.Lists χ a → FANCHAR.Lists χ a' → ∀ (s : ℤ) (x : ℤ × B), Xs χ ω a a' s x →
        (s < x.1 → ∀ Z e, Can χ ω s (upV χ ω a' s (dd χ x)) Z e → ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
        (x.1 < s + χ.order - 1 → ∀ Z e, Can χ ω s (dnV χ ω a s (dd χ x)) Z e → ∀ z ∈ Z, x.1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 2)) ∧
      -- (C) `m ≥ 2`: Proposition 11.12, for two m-clusters with condition (1)
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) → ∀ m : ℕ, 2 ≤ m →
        ∀ C D : Set (ℤ × B), MCl χ ω st m C → MCl χ ω st m D →
          (∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0) → ∀ (s : ℤ) (x : ℤ × B), Xm χ ω m C D s x →
        (s < x.1 → ∀ Z e, Can χ ω s (upm χ ω D s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s + 1) z ∧ s + 1 ≤ z.1 ∧ z.1 ≤ x.1) ∧
        (x.1 < s + χ.order - 1 → ∀ Z e, Can χ ω s (dnm χ ω C s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s - 1) z ∧ x.1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 2)

/-- The final theorem for `UNIT_TIMES`; the hand proof and the fidelity statement are at the definition. -/
theorem unitProof_TIMES : UNIT_TIMES := by
  intro B W _ _ M _ _ cs hM χ ω hω
  refine ⟨fun C D pC pD s x p1 p2 p3 => ⟨fun h Z e hZ => up_t cs χ hM hω pD p1 (by omega) p3 hZ, fun h Z e hZ => dn_t cs χ hM hω pC p1 p2 (by omega) hZ⟩,
    fun a a' _ _ s x hx => ⟨fun h Z e hZ => ?_, fun h Z e hZ => ?_⟩, fun st hst m hm C D hC hD h1 s x hx => ⟨fun h Z e hZ z hz => ?_, fun h Z e hZ z hz => ?_⟩⟩
  · exact up_t (D := {y | Lif χ a' y}) cs χ hM hω (fun y hy => hy.1) hx.1 (by omega) hx.2.2.1 hZ
  · exact dn_t (C := {y | Lif χ a y}) cs χ hM hω (fun y hy => hy.1) hx.1 hx.2.1 (by omega) hZ
  · exact ⟨((up_x cs χ hM hω hst hm hC hD (ml_of cs χ hM hω hst hC hD h1) hx (by omega)).2.2 Z e hZ).2 z hz |>.1,
      up_t cs χ hM hω (fun y hy => (hD.1.1 y hy).1) hx.1.1 (by omega) hx.1.2.2 hZ z hz⟩
  · exact ⟨(dn_x cs χ hM hω hst hm hC hD (ml_of cs χ hM hω hst hC hD h1) hx (by omega)).2.2 Z e hZ z hz,
      dn_t cs χ hM hω (fun y hy => (hC.1.1 y hy).1) hx.1.1 hx.1.2.1 (by omega) hZ z hz⟩

end FANTIMES
