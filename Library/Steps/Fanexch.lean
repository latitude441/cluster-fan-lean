/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Kxbase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-!
# The exchange relation for all `m ≥ 1`, with the bijection of the complements

SOURCE: the paper, the one lemma that takes the place of Lemma 3.12, Lemma 10.1 and Lemma 11.20. Let `m ≥ 1`, let `N` be `n - 1` pairwise compatible `m`-labels, and let `b` be a complement of `N`
at the time `T`. There is a complement `b_1` at a time `T_1` with `T + 2 ≤ T_1 ≤ T + h` and `d_b + d_(b_1) = ∑ c_e d_e` with `c_e ≥ 0`, over the lifts `e` of `N` with `T < t_e < T_1`; and `⟨b | b_1⟩ = -1`.
No other complement has a time in `[T, T_1]`. The map `b ↦ b_1` is a bijection of the set of the complements.

The hand proof and the statement of fidelity are in the doc comment of the main theorem at the end of this file.
-/

namespace FANEXCH

open F1 F16 FUSSPL VIII11M FIVEFLIPS

/-- The exchange lemma for one coloured group and one `m`: `N` is the set of all lifts of `n - 1` pairwise compatible `m`-labels, `f b` is the next complement `b_1`, and `g e` is `c_e`. -/
def EXCH {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ N : Set (ℤ × B), IsPC χ st m N → {x ∈ N | 0 ≤ x.1 ∧ x.1 < Lp χ m}.ncard + 1 = Fintype.card B →
    ∃ f : ℤ × B → ℤ × B,
      (∀ b, VIII11C.Cpl χ (VIII11J.om M) st m N b →
        (∃ g : (ℤ × B) →₀ ℝ, IsNext χ st m N b (f b) 1 g ∧ (dv χ b + dv χ (f b) = g.sum fun e c => c • dv χ e) ∧ ∀ e, 0 ≤ g e) ∧
        ∀ q, VIII11C.Cpl χ (VIII11J.om M) st m N q → b.1 ≤ q.1 → q.1 ≤ (f b).1 → q = b ∨ q = f b) ∧
      Set.BijOn f {b | VIII11C.Cpl χ (VIII11J.om M) st m N b} {b | VIII11C.Cpl χ (VIII11J.om M) st m N b}

/-- The exchange lemma for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 1`. -/
def UNIT_FANEXCH : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → EXCH cs χ st m

/-- `(N + b) - b = N` if `b` is not in `N` -/
theorem rem_add {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {N : Set (ℤ × B)} (hN : IsPC χ st m N) {b : ℤ × B} (hb : b ∉ N) :
    Rem χ st m (Add χ st m N b) b = N := by
  ext x
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'
  · refine fun h => ⟨Or.inl h, fun h' => hb ?_⟩
    obtain ⟨k, e⟩ := SL_symm hM χ hst h'
    rw [e]; exact hN.sh x h k

/-- a complement of `n - 1` pairwise compatible `m`-labels is not one of them, `m ≥ 1`: an `m`-cluster has `n` labels -/
theorem nin1 {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {N : Set (ℤ × B)} (hN : IsPC χ st m N)
    (hn : {x ∈ N | 0 ≤ x.1 ∧ x.1 < Lp χ m}.ncard + 1 = Fintype.card B) {b : ℤ × B} (hb : VIII11C.Cpl χ (VIII11J.om M) st m N b) : b ∉ N := by
  intro h
  have hst' : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  have h1 := hb.2
  rw [show (N ∪ Set.range fun k : ℤ => FUSSPL.shk χ st m k b) = N from Set.union_eq_left.2 (by rintro _ ⟨k, rfl⟩; exact hN.sh b h k)] at h1
  obtain ⟨z, hz, h2⟩ := VIII11C.mcl_lst cs χ hM (VIII11J.om_fw (cs := cs)) hst' hm h1
  have h3 := VIII11C.of_card cs χ hM hz
  rw [← h2] at h3
  change {x ∈ N | 0 ≤ x.1 ∧ x.1 < Lp χ m}.ncard = _ at h3
  omega

/-- HAND PROOF. All parts for one complement `b` are the theorem `K1.FIVEFLIPS.unitProof_FIVEFLIPS1` (all `m ≥ 1`), applied to the `m`-cluster `C = N + b`. Its set `C - b` is `N`: a lift of `b` in `N` would give `b ∈ N`,
but then `N = N + b` would be an `m`-cluster with `n - 1` labels, and an `m`-cluster has `n` labels (`nin1`). That theorem also gives a complement `b_0` whose next complement is `b`.
Let `f(b) = b_1`.
One to one: let `f(b) = f(b')` with `t_b ≤ t_(b')`. Then `t_b ≤ t_(b') < T_1`, so `b'` is `b` or `b_1 = f(b')`. The second is not possible, because `t_(b') + 2 ≤ t_(f(b'))`. So `b' = b`.
Onto: let `q` be a complement and `b_0` a complement whose next complement is `q`. Compare `q` and `f(b_0)`. Both are next complements of `b_0`, and the one with the smaller time is in the interval of the other one. It is not `b_0`,
because its time is at least `t_(b_0) + 2`. So `q = f(b_0)`. QED

FIDELITY. A place is a pair `(t, i)` with `i` of the colour of `t`; a set of `m`-labels is the set of all its lifts (`IsPC`), and `n - 1` labels is: `n - 1` places in the window `[0, L - 1]`, `L = mh + 2`, as in the clause `MNEXT`.
`Cpl N b`: `b` is a place and `N + b` is an `m`-cluster. `IsNext N b b_1 1 g`: both are complements, `T + 2 ≤ T_1 ≤ T + h`, the support of `g` is in `N` and in the open interval, the relation with the constant `1`, and `⟨b | b_1⟩ = -1/1`.
`dv x` is `d_x`. For `m = 1` the shift is `sh`, and an `m`-cluster is a cluster. `st` is `i ↦ i*`; it exists and is unique. No hypothesis is added, and no published theorem is assumed.
If `N` has no complement, the claim says nothing; the paper supposes that there is one. -/
theorem unitProof_FANEXCH : UNIT_FANEXCH := by
  intro B W _ _ _ _ M cs hM χ m hm
  obtain ⟨h0, h1⟩ := K1.FIVEFLIPS.unitProof_FIVEFLIPS1 cs hM χ m hm
  refine ⟨h0, fun st hst N hN hn => ?_⟩
  have key : ∀ b, VIII11C.Cpl χ (VIII11J.om M) st m N b →
      (∃ b₁ c g, IsNext χ st m N b b₁ c g) ∧ (∃ b₀ c g, IsNext χ st m N b₀ b c g) ∧
      ∀ b₁ c g, IsNext χ st m N b b₁ c g →
        (∀ q, VIII11C.Cpl χ (VIII11J.om M) st m N q → b.1 ≤ q.1 → q.1 ≤ b₁.1 → q = b ∨ q = b₁) ∧ (c = 1 ∧ dv χ b + dv χ b₁ = g.sum fun e r => r • dv χ e) ∧ ∀ e, 0 ≤ g e := fun b hb => by
    have hbN : b ∉ N := nin1 hM χ hm hst hN hn hb
    have h2 := h1 st hst (Add χ st m N b) ((FIVEFLIPS.cpl_iff hM χ hm hst N b).1 hb).2 b (FIVEFLIPS.mem_add χ b)
    rwa [rem_add hM χ hst hN hbN] at h2
  have ex : ∀ b, ∃ b₁, VIII11C.Cpl χ (VIII11J.om M) st m N b → ∃ g, IsNext χ st m N b b₁ 1 g := fun b => by
    by_cases hb : VIII11C.Cpl χ (VIII11J.om M) st m N b
    · obtain ⟨⟨b₁, c, g, h2⟩, -, h3⟩ := key b hb
      obtain ⟨-, ⟨rfl, -⟩, -⟩ := h3 b₁ c g h2
      exact ⟨b₁, fun _ => ⟨g, h2⟩⟩
    · exact ⟨b, fun h => absurd h hb⟩
  choose f hf using ex
  have gap : ∀ b, VIII11C.Cpl χ (VIII11J.om M) st m N b → ∀ q, VIII11C.Cpl χ (VIII11J.om M) st m N q → b.1 ≤ q.1 → q.1 ≤ (f b).1 → q = b ∨ q = f b := fun b hb => by
    obtain ⟨g, hg⟩ := hf b hb
    exact ((key b hb).2.2 _ _ _ hg).1
  have lo : ∀ b, VIII11C.Cpl χ (VIII11J.om M) st m N b → b.1 + 2 ≤ (f b).1 := fun b hb => (hf b hb).choose_spec.lo
  have inj : ∀ b b', VIII11C.Cpl χ (VIII11J.om M) st m N b → VIII11C.Cpl χ (VIII11J.om M) st m N b' → f b = f b' → b.1 ≤ b'.1 → b = b' := fun b b' hb hb' e hle => by
    have h2 := lo b' hb'
    rcases gap b hb b' hb' hle (by rw [e]; omega) with h | h
    · exact h.symm
    · rw [e] at h; have := congrArg Prod.fst h; omega
  refine ⟨f, fun b hb => ⟨?_, gap b hb⟩, fun b hb => (hf b hb).choose_spec.cpl₁, fun b hb b' hb' e => ?_, fun q hq => ?_⟩
  · obtain ⟨g, hg⟩ := hf b hb
    obtain ⟨-, ⟨-, h3⟩, h4⟩ := (key b hb).2.2 _ _ _ hg
    exact ⟨g, hg, h3, h4⟩
  · rcases le_total b.1 b'.1 with h | h
    · exact inj b b' hb hb' e h
    · exact (inj b' b hb' hb e.symm h).symm
  · obtain ⟨-, ⟨b₀, c, g, h2⟩, -⟩ := key q hq
    refine ⟨b₀, h2.cpl, ?_⟩
    have h3 := lo b₀ h2.cpl
    have h4 := h2.lo
    rcases le_total (f b₀).1 q.1 with h | h
    · rcases ((key b₀ h2.cpl).2.2 _ _ _ h2).1 (f b₀) (hf b₀ h2.cpl).choose_spec.cpl₁ (by omega) h with h5 | h5
      · have := congrArg Prod.fst h5; omega
      · exact h5
    · rcases gap b₀ h2.cpl q hq (by omega) h with h5 | h5
      · have := congrArg Prod.fst h5; omega
      · exact h5.symm

end FANEXCH
