/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrest
public import Library.Steps.Fanpairs
public import Library.Steps.Ftcut
public import Library.Steps.Fanpoly
public import Library.Steps.Fanperm
public import Library.Steps.Ftacy
public import Library.Steps.W2
public import Library.Base009.Main
public import Library.Steps.Fancount
public import Library.Steps.Rotcm
public import Library.Steps.Fanind
public import Library.Steps.Fussray
public import Library.Steps.Fusspl
public import Library.Steps.Jv134
public import Library.Base056.Rot
public import Library.Base056.Conj
public import Library.Steps.Ftdih
public import Library.Steps.Fanexb
public import Library.Steps.Fussfanab
public import Library.Steps.Fanplace
public import Library.Steps.Fanweight
public import Library.Steps.Fantwo
public import Library.StepsL3s.L3split
public import Library.Steps.Fansphere
public import Library.Steps.Cpfs
public import Library.Steps.P5c511s
public import Library.StepsL3s.Shend
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Homotopy.Contractible
public import Library.Steps.P6i3
public import Library.Steps.E1
public import Library.Base024.Main
public import Library.Base048.EdgeAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REM8

section P7

open F1 F16 F74 FANPLACE FANCHAR
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

/-- the shift `sh(t, i) = (t + h + 2, i*)` of the places, and its inverse -/
noncomputable def sh {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : ℤ × B :=
  (x.1 + χ.order + 2, st x.2)

/-- `x'` is a lift of the label of `x`: it is `sh^m x` for an integer `m` (`n` steps up from one of the two to the other). -/
def SameLabel {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (x x' : ℤ × B) : Prop :=
  ∃ n : ℕ, (sh χ st)^[n] x = x' ∨ (sh χ st)^[n] x' = x

/-- **Section 1 and the text after Definition 2.3.** (1) The shift is a permutation of the places, and each window `[s, s + h + 1]` of `h + 2` consecutive times contains exactly one
lift of each label. Let `x`, `y` be places. (2) The shift multiplies `d` and `l` by `-γ`, so a change of both lifts does not change `⟨d_y, l_x⟩`. (3) If `1 ≤ t_x - t_y`, then
`⟨d_x, l_{sh y}⟩ = -⟨d_x, l_{y⁺}⟩ = ⟨d_y, l_x⟩`. (4) For different places at one time both numbers `⟨d_y, l_x⟩`, `⟨d_x, l_y⟩` are 0. (5) If `t_x - t_y` is `1` or `h + 1`, then
`⟨d_y, l_x⟩ = 0`: the two labels are compatible. (6) For all lifts of different labels with `0 ≤ t_x - t_y ≤ h + 1` we have `⟨d_y, l_x⟩ ≤ 0`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The shift changes the time by h+2 and is a permutation of the places. So in a window of h+2 consecutive
times there is exactly one place of each orbit: divide the time difference by h+2 with remainder. The shift multiplies
both vectors d and l by one orthogonal map up to sign, so it keeps the inner products. The other claims are the rules
for the inner products of the vectors d_y and l_x, which the library proves for all places: for equal times they are 0
or 1, for a time difference of 1 or h+1 they are 0, and for a difference from 1 to h they have the sign that is
stated.

Fidelity: Either colouring, and all places. "Compatible" is written as an inner product that is 0. -/
def LABELS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      Set.BijOn (sh χ st) {x | Pl χ x} {x | Pl χ x} ∧
      (∀ x, Pl χ x → ∀ s : ℤ, ∃! x', Pl χ x' ∧ SameLabel χ st x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + χ.order + 1) ∧
      ∀ x y, Pl χ x → Pl χ y →
        ip M (dd χ (sh χ st y)) (ll χ ω (sh χ st x)) = ip M (dd χ y) (ll χ ω x) ∧
        ip M (dd χ x) (ll χ ω (sh χ st y)) = -ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) ∧ -ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = ip M (dd χ y) (ll χ ω x) ∧
        (x.1 = y.1 → x ≠ y → ip M (dd χ y) (ll χ ω x) = 0 ∧ ip M (dd χ x) (ll χ ω y) = 0) ∧
        (x.1 - y.1 = 1 ∨ x.1 - y.1 = χ.order + 1 → ip M (dd χ y) (ll χ ω x) = 0) ∧
        (x ≠ y → 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order + 1 → ip M (dd χ y) (ll χ ω x) ≤ 0)

/-- **Section 2.3.** `a`, `a'` list the clusters `C`, `D`, and `G` is the matrix of the numbers `G_ab`. (1) For every lift `p` of the label `b = a' j`, at the time `T`, and every label `a i`
of `C` there is exactly one lift of `a i` with a time in `[T - h, T + 1]`; the root of the lift of `b` is the combination, with the same numbers `G i j`, of the roots of these lifts; and
`T + 1 - t_a = E i j`. So `G_ab` and `E_ab` depend only on the two labels. (2) If `b` is a label of `C`, then `G_ab = δ_ab` and `E_bb = 1`. (3) For a pair of lifts at the times
`t_a` and `T` the conditions `T - h ≤ t_a ≤ T + 1` and `t_a - 1 ≤ T ≤ t_a + h` are equivalent.

Source: a step for Question 13.5 of the paper "Cluster parking functions and the doubled cluster fan": the numbers
G_ab and E_ab depend only on the pair of labels.

Hand proof: The lifts of one label have the times t + k(h+2). The window [T-h, T+1] has h+2 consecutive times, so it
contains exactly one lift of each label. The roots of the lifts of the labels of C in this window form a basis of V.
So the root of the lift of b has exactly one expression in them. A common shift of all lifts by h+2 multiplies all
roots by one linear map, so the coefficients do not depend on the lift of b, and neither does the number T+1-t_a.

If b is itself a label of C, the window contains the given lift of b. Then the expression is d_b = d_b, so the
coefficients are 1 and 0, and E_bb = T+1-T = 1. The last claim, on the two windows, is a rearrangement of the
inequalities.

Fidelity: This is the definition of G_ab and E_ab in the text, with the proof that it is well defined. Both clusters
are given by lists of their labels. -/
def WINLIFT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ a → Lists χ a' → IsWindow χ a a' G →
      (∀ (j : B) (p : ℤ), ∃ n : B → ℤ,
        (∀ i m, (time χ (a' j) p - χ.order ≤ time χ (a i) m ∧ time χ (a i) m ≤ time χ (a' j) p + 1) ↔ m = n i) ∧
        lft χ p (a' j) = ∑ i, G i j • lft χ (n i) (a i) ∧ (∀ g : B → ℝ, lft χ p (a' j) = ∑ i, g i • lft χ (n i) (a i) → ∀ i, g i = G i j) ∧
        ∀ i, time χ (a' j) p + 1 - time χ (a i) (n i) = Eab χ a a' i j) ∧
      (∀ i j, a i = a' j → (∀ i', G i' j = if i' = i then 1 else 0) ∧ Eab χ a a' i j = 1) ∧
      ∀ ta T : ℤ, (T - χ.order ≤ ta ∧ ta ≤ T + 1) ↔ (ta - 1 ≤ T ∧ T ≤ ta + χ.order)

/-- **Text after Theorem 2.5.** (1) A set `E` of `n - 1` pairwise compatible labels lies in exactly two clusters `E ∪ {x}` and `E ∪ {x'}`. (2) In every window of `h + 2` consecutive times the
roots of the lifts of `x` and `x'` lie on opposite sides of the hyperplane that the roots of the lifts of `E` span: for lists `b`, `b'` of the two clusters that differ only at the
index `i0`, there is a linear function that is 0 on the roots of the lifts of `E`, and only on their span, positive at the root of `x` and negative at the root of `x'`. (3) For every `s`,
each `v` in `V` has exactly one canonical decomposition `v = ∑ e_z d_z` in the window `[s - 1, s + h]`, with `e_z > 0` and lifts `z` of pairwise compatible labels.

Source: a step for Example 13.6 of the paper "Cluster parking functions and the doubled cluster fan": the facts on the
cluster fan that the text uses.

Hand proof: (1) A set E of n-1 pairwise compatible labels is contained in exactly two clusters, by the library theorem
on the cluster complex. Each cluster has n elements, so the two clusters are E with one more label x or x'.

(2) The roots of the lifts of E and x in the window form a basis of V. Let L be the coordinate of x in this basis. It
is 0 exactly on the span of the roots of the lifts of E, and it is 1 at the root of x. By the flip equation (Lemma
3.14) the root of the later one of the lifts of x and x' is a negative multiple of the root of the earlier one plus a
combination of roots of lifts of E in the window. So L is negative at the root of x'.

(3) The cones on the roots of compatible lifts in a window cover V, so an expression with positive coefficients
exists. Two such cones meet in the cone on their common roots, and the roots of one cone are linearly independent. So
both expressions use the same lifts with the same coefficients.

Fidelity: The window is [s-1, s+h] in (3), and any window of h+2 consecutive times in (2). The statement is for every
finite irreducible group and not only for the type of the example. -/
def FANTEXT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ E ∈ gammaC χ, E.card + 1 = Fintype.card B → ∃ x x', x ≠ x' ∧ x ∉ E ∧ x' ∉ E ∧ ∀ C, (IsCluster χ C ∧ E ⊆ C) ↔ (C = insert x E ∨ C = insert x' E)) ∧
    (∀ (b b' : B → B →₀ ℝ) (i0 : B), Lists χ b → Lists χ b' → (∀ e, e ≠ i0 → b e = b' e) → b i0 ≠ b' i0 → ∀ (s : ℤ) (n : B → ℤ) (q : ℤ),
      (∀ e, s ≤ time χ (b e) (n e) ∧ time χ (b e) (n e) ≤ s + χ.order + 1) → s ≤ time χ (b' i0) q → time χ (b' i0) q ≤ s + χ.order + 1 →
        ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ v, L v = 0 ↔ v ∈ Submodule.span ℝ ((fun e => lft χ (n e) (b e)) '' {e | e ≠ i0})) ∧
          0 < L (lft χ (n i0) (b i0)) ∧ L (lft χ q (b' i0)) < 0) ∧
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (v : B →₀ ℝ),
      ∃! p : Finset (ℤ × B) × (ℤ × B → ℝ), Fam χ ω (s - 1) p.1 ∧ (∀ z ∈ p.1, 0 < p.2 z) ∧ (∀ z ∉ p.1, p.2 z = 0) ∧ v = ∑ z ∈ p.1, p.2 z • dd χ z

theorem labels : LABELS := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst
  obtain ⟨-, -, -, -, hinv, -, hPl⟩ := FANPLACE.unitProof_FANPLACE.1 B W M cs hM χ ω hω st hst
  have hL := FANPLACE.unitProof_FANPLACE.2.1 B W M cs hM χ ω hω st hst
  have hsp : ∀ x, Pl χ x → Pl χ (sh χ st x) := fun x hx => (hPl x.1 x.2 hx).2.2
  have hinj : Function.Injective (sh χ st) := by
    rintro ⟨t, i⟩ ⟨t', i'⟩ h
    simp only [sh, Prod.mk.injEq] at h
    exact Prod.ext (by simp only; linarith [h.1]) (hinv.injective h.2)
  have hback : ∀ x, Pl χ x → ∃ y, Pl χ y ∧ sh χ st y = x := fun x hx => by
    refine ⟨(x.1 - χ.order - 2, st x.2), ?_, Prod.ext (by simp only [sh]; ring) (hinv x.2)⟩
    have h1 := (hPl x.1 x.2 hx).2.2
    unfold Pl at h1 hx ⊢
    simp only at h1 hx ⊢
    rw [h1]; congr 1; exact propext (by omega)
  have hit : ∀ (n : ℕ) x, ((sh χ st)^[n] x).1 = x.1 + n * ((χ.order : ℤ) + 2) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [Function.iterate_succ_apply', sh, ih]; push_cast; ring
  have hitP : ∀ (n : ℕ) x, Pl χ x → Pl χ ((sh χ st)^[n] x) := by
    intro n; induction n with
    | zero => exact fun x h => h
    | succ n ih => intro x h; rw [Function.iterate_succ_apply']; exact hsp _ (ih x h)
  have hitB : ∀ (n : ℕ) x, Pl χ x → ∃ y, Pl χ y ∧ (sh χ st)^[n] y = x := by
    intro n; induction n with
    | zero => exact fun x h => ⟨x, h, rfl⟩
    | succ n ih =>
      intro x h
      obtain ⟨y, hy, e⟩ := hback x h
      obtain ⟨z, hz, e'⟩ := ih y hy
      exact ⟨z, hz, by rw [Function.iterate_succ_apply', e', e]⟩
  have hpos : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have uniq : ∀ (n m : ℕ) (x u v : ℤ × B), ((sh χ st)^[n] x = u ∨ (sh χ st)^[n] u = x) → ((sh χ st)^[m] x = v ∨ (sh χ st)^[m] v = x) → u.1 - v.1 < χ.order + 2 →
      v.1 - u.1 < χ.order + 2 → u = v := by
    intro n m x u v h1 h2 h3 h4
    have e1 : ∀ k : ℕ, ∀ p q, (sh χ st)^[k] p = q → q.1 = p.1 + k * ((χ.order : ℤ) + 2) := fun k p q h => by rw [← h, hit]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have a1 := e1 _ _ _ h1; have a2 := e1 _ _ _ h2
      have : (n : ℤ) = m := by nlinarith
      have : n = m := by exact_mod_cast this
      rw [← h1, ← h2, this]
    · have a1 := e1 _ _ _ h1; have a2 := e1 _ _ _ h2
      have h5 : ((n : ℤ) + m) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by nlinarith
      have h6 := lt_of_mul_lt_mul_right h5 hpos.le
      have hn : n = 0 := by omega
      have hm : m = 0 := by omega
      subst hn; subst hm
      exact h1.symm.trans h2.symm
    · have a1 := e1 _ _ _ h1; have a2 := e1 _ _ _ h2
      have h5 : ((n : ℤ) + m) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by nlinarith
      have h6 := lt_of_mul_lt_mul_right h5 hpos.le
      have hn : n = 0 := by omega
      have hm : m = 0 := by omega
      subst hn; subst hm
      exact h1.trans h2
    · have a1 := e1 _ _ _ h1; have a2 := e1 _ _ _ h2
      have : (n : ℤ) = m := by nlinarith
      have : n = m := by exact_mod_cast this
      subst this
      exact hinj.iterate n (h1.trans h2.symm)
  refine ⟨⟨fun x hx => hsp x hx, hinj.injOn, fun x hx => by obtain ⟨y, hy, e⟩ := hback x hx; exact ⟨y, hy, e⟩⟩, fun x hx s => ?_, fun x y hx hy => ?_⟩
  · -- the lift in the window
    obtain ⟨k, r, hr0, hr1, e⟩ : ∃ k r : ℤ, 0 ≤ r ∧ r < (χ.order : ℤ) + 2 ∧ s - x.1 = k * ((χ.order : ℤ) + 2) - r := by
      refine ⟨-((x.1 - s) / ((χ.order : ℤ) + 2)), (x.1 - s) % ((χ.order : ℤ) + 2), Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos, ?_⟩
      have := Int.emod_add_mul_ediv (x.1 - s) ((χ.order : ℤ) + 2)
      linarith
    have key : ∃ x', Pl χ x' ∧ SameLabel χ st x x' ∧ x'.1 = x.1 + k * ((χ.order : ℤ) + 2) := by
      rcases le_total 0 k with hk | hk
      · lift k to ℕ using hk
        exact ⟨_, hitP k x hx, ⟨k, Or.inl rfl⟩, hit k x⟩
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := ⟨k.natAbs, by omega⟩
        obtain ⟨y, hy, e'⟩ := hitB n x hx
        have := hit n y
        rw [e'] at this
        exact ⟨y, hy, ⟨n, Or.inr e'⟩, by rw [this]; ring⟩
    obtain ⟨x', h1, h2, h3⟩ := key
    refine ⟨x', ⟨h1, h2, by linarith, by linarith⟩, ?_⟩
    rintro u ⟨-, ⟨n, hn⟩, h4, h5⟩
    obtain ⟨m, hm⟩ := h2
    exact uniq n m x u x' hn hm (by linarith) (by linarith)
  · obtain ⟨⟨a1, a2⟩, ⟨⟨a3, a4, a5, a6, a7, a8⟩, a9⟩, a10, ⟨a11, a12, a13, a14⟩, a15⟩ := hL y x hy hx
    obtain ⟨-, ⟨⟨-, -, -, -, b7, b8⟩, -⟩, b10, ⟨-, -, b13, -⟩, -⟩ := hL x y hx hy
    have e1 : ∀ u v : B →₀ ℝ, ip M (-F16.CoxeterSystem.geometricRepresentation cs (gam χ) u) (-F16.CoxeterSystem.geometricRepresentation cs (gam χ) v) = ip M u v := fun u v => by
      unfold ip; simp only [map_neg, LinearMap.neg_apply, neg_neg]; rw [F16.Glue.geometricForm_geometricRepresentation]
    have e2 : ∀ u v : B →₀ ℝ, ip M u (-v) = -ip M u v := fun u v => by unfold ip; rw [map_neg]; ring
    have h4 : x.1 = y.1 → x ≠ y → ip M (dd χ y) (ll χ ω x) = 0 := fun h hne => by rw [a2 h.symm, ite_eq_right (fun e => hne e.symm)]
    have h5 : x.1 - y.1 = 1 ∨ x.1 - y.1 = χ.order + 1 → ip M (dd χ y) (ll χ ω x) = 0 := fun h => a10 (h.imp id Or.inr)
    refine ⟨by unfold sh; rw [a7, b8, e1], ?_, ?_, fun h hne => ⟨h4 h hne, ?_⟩, h5, fun hne h0 h1 => ?_⟩
    · unfold sh; rw [a8, e2, a6]
    · exact a13.symm
    · have := (hL x y hx hy).1.2 h
      rw [this, ite_eq_right hne]
    · rcases h0.eq_or_lt with h | h
      · exact (h4 (by linarith) hne).le
      · rcases lt_or_ge (χ.order : ℤ) (x.1 - y.1) with h' | h'
        · exact (h5 (Or.inr (by omega))).le
        · exact a9 (by omega) h'

theorem winlift : WINLIFT := by
  intro B W _ _ M _ _ cs hM χ a a' G ha ha' hG
  have hpos : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hloc : ∀ (v : B →₀ ℝ) (m n s : ℤ), s ≤ time χ v m → time χ v m ≤ s + χ.order + 1 → s ≤ time χ v n → time χ v n ≤ s + χ.order + 1 → m = n := by
    intro v m n s h1 h2 h3 h4
    unfold time at *
    have h5 : (m - n) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by linarith
    have h6 : (n - m) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by linarith
    have := lt_of_mul_lt_mul_right h5 hpos.le
    have := lt_of_mul_lt_mul_right h6 hpos.le
    omega
  refine ⟨fun j p => ?_, fun i j hij => ?_, fun ta T => by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith⟩
  · have hw := fun i => FANTWO.numwin cs χ hM ha ha' i j p
    have he := FANTWO.expl cs χ hG j p
    refine ⟨fun i => p + num χ (a i) (a' j), fun i m => ⟨fun h => ?_, fun h => by rw [h]; exact hw i⟩, he, fun g hg => ?_, fun i => ?_⟩
    · exact hloc (a i) m _ (time χ (a' j) p - χ.order) h.1 (by linarith [h.2]) (hw i).1 (by linarith [(hw i).2])
    · have hI := FANFLIP.indep cs χ hM ha (fun i => p + num χ (a i) (a' j)) (time χ (a' j) p - χ.order) (fun i => (hw i).1) (fun i => by linarith [(hw i).2])
      have h0 : ∑ i, (g i - G i j) • lft χ (p + num χ (a i) (a' j)) (a i) = 0 := by
        rw [Finset.sum_congr rfl fun i _ => sub_smul (g i) (G i j) _, Finset.sum_sub_distrib, ← hg, ← he, sub_self]
      exact fun i => sub_eq_zero.1 (hI _ h0 i)
    · unfold Eab time; ring
  · have hn : num χ (a i) (a' j) = 0 := by rw [hij]; exact FANFLIP.num_self cs χ _
    have hw := fun i => FANTWO.numwin cs χ hM ha ha' i j 0
    have he := FANTWO.expl cs χ hG j 0
    have hI := FANFLIP.indep cs χ hM ha (fun i => 0 + num χ (a i) (a' j)) (time χ (a' j) 0 - χ.order) (fun i => (hw i).1) (fun i => by linarith [(hw i).2])
    refine ⟨fun i' => ?_, ?_⟩
    · have h0 : ∑ i', (G i' j - if i' = i then 1 else 0) • lft χ (0 + num χ (a i') (a' j)) (a i') = 0 := by
        rw [Finset.sum_congr rfl fun i' _ => sub_smul (G i' j) _ _, Finset.sum_sub_distrib, ← he]
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hn, hij, zero_add, sub_self]
      exact sub_eq_zero.1 (hI _ h0 i')
    · unfold Eab time; rw [hn, hij]; ring

theorem ridge1 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ E ∈ gammaC χ, E.card + 1 = Fintype.card B → ∃ x x', x ≠ x' ∧ x ∉ E ∧ x' ∉ E ∧ ∀ C, (IsCluster χ C ∧ E ⊆ C) ↔ (C = insert x E ∨ C = insert x' E) := by
  classical
  intro E hE hc
  obtain ⟨S1, S2, hne, hS⟩ := Finset.card_eq_two.1 (F60.gamma_ridge2 cs χ E hE hc)
  have hm : ∀ f, (IsCluster χ f ∧ E ⊆ f) ↔ (f = S1 ∨ f = S2) := fun f => by
    have h := Finset.ext_iff.1 hS f
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h
    rw [← h, F76.OneSheet.isCluster_iff cs χ f]; tauto
  have hins : ∀ f, (f = S1 ∨ f = S2) → ∃ x, x ∉ E ∧ f = insert x E := fun f hf => by
    obtain ⟨h1, h2⟩ := (hm f).2 hf
    have h3 := ((F76.OneSheet.isCluster_iff cs χ f).1 h1).2
    have h4 : (f \ E).card = 1 := by rw [Finset.card_sdiff_of_subset h2, h3]; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h4
    refine ⟨x, (Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x : x ∈ f \ E)).2, ?_⟩
    rw [← Finset.sdiff_union_of_subset h2, hx, Finset.insert_eq]
  obtain ⟨x, hx, e⟩ := hins S1 (Or.inl rfl)
  obtain ⟨x', hx', e'⟩ := hins S2 (Or.inr rfl)
  exact ⟨x, x', fun h => hne (by rw [e, e', h]), hx, hx', fun C => by rw [hm, e, e']⟩

theorem sides {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (b b' : B → B →₀ ℝ) (i0 : B) (hb : Lists χ b) (hb' : Lists χ b') (hE : ∀ e, e ≠ i0 → b e = b' e) (hne : b i0 ≠ b' i0) (s : ℤ) (n : B → ℤ) (q : ℤ)
    (hn : ∀ e, s ≤ time χ (b e) (n e) ∧ time χ (b e) (n e) ≤ s + χ.order + 1) (hq : s ≤ time χ (b' i0) q) (hq' : time χ (b' i0) q ≤ s + χ.order + 1) :
        ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, (∀ v, L v = 0 ↔ v ∈ Submodule.span ℝ ((fun e => lft χ (n e) (b e)) '' {e | e ≠ i0})) ∧
          0 < L (lft χ (n i0) (b i0)) ∧ L (lft χ q (b' i0)) < 0 := by
  have hpos : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hloc : ∀ (v : B →₀ ℝ) (m n s : ℤ), s ≤ time χ v m → time χ v m ≤ s + χ.order + 1 → s ≤ time χ v n → time χ v n ≤ s + χ.order + 1 → m = n := by
    intro v m n s h1 h2 h3 h4
    unfold time at *
    have h5 : (m - n) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by linarith
    have h6 : (n - m) * ((χ.order : ℤ) + 2) < 1 * ((χ.order : ℤ) + 2) := by linarith
    have := lt_of_mul_lt_mul_right h5 hpos.le
    have := lt_of_mul_lt_mul_right h6 hpos.le
    omega
  have hI : LinearIndependent ℝ fun e => lft χ (n e) (b e) :=
    Fintype.linearIndependent_iff.2 fun g hg => FANFLIP.indep cs χ hM hb n s (fun i => (hn i).1) (fun i => (hn i).2) g hg
  have : Nonempty B := hM.1
  let β := basisOfLinearIndependentOfCardEqFinrank hI (by rw [Module.finrank_finsupp_self])
  have hβ : ∀ e, β e = lft χ (n e) (b e) := fun e => by simp [β]
  have hβ' : (⇑β : B → B →₀ ℝ) = fun e => lft χ (n e) (b e) := funext hβ
  let L := β.coord i0
  have hL : ∀ e, L (lft χ (n e) (b e)) = if e = i0 then 1 else 0 := fun e => by
    rw [← hβ]; simp only [L, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hz : ∀ (c : B → ℝ) (n1 : B → ℤ), c i0 = 0 → (∀ e, c e ≠ 0 → s ≤ time χ (b e) (n1 e) ∧ time χ (b e) (n1 e) ≤ s + χ.order + 1) → L (∑ e, c e • lft χ (n1 e) (b e)) = 0 := by
    intro c n1 h0 h1
    rw [map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hc : c e = 0
    · rw [hc, zero_smul, map_zero]
    · rw [hloc (b e) (n1 e) (n e) s (h1 e hc).1 (h1 e hc).2 (hn e).1 (hn e).2, map_smul, hL, ite_eq_right (fun h => hc (by rw [h, h0])), smul_zero]
  refine ⟨L, fun v => ?_, by rw [hL, ite_eq_left rfl]; exact one_pos, ?_⟩
  · rw [← hβ', β.mem_span_image]
    simp only [L, Module.Basis.coord_apply]
    constructor
    · intro h x hx hx'
      exact (Finsupp.mem_support_iff.1 hx) (by rw [hx']; exact h)
    · intro h
      by_contra h'
      exact h (Finsupp.mem_support_iff.2 h') rfl
  · rcases le_total (time χ (b i0) (n i0)) (time χ (b' i0) q) with h | h
    · obtain ⟨-, m, m', c, c', n1, n1', hm, -, h0, -, h1, -, e, -⟩ := FANFLIP.unitProof_FANFLIP B W M cs hM χ b b' i0 hb hb' hE hne (n i0) q h (by linarith [(hn i0).1])
      rw [e, map_add, map_smul, hz c n1 h0 (fun e he => ⟨(hn i0).1.trans (h1 e he).1, (h1 e he).2.trans hq'⟩), hL, ite_eq_left rfl, add_zero, smul_eq_mul, mul_one]
      exact hm
    · obtain ⟨-, m, m', c, c', n1, n1', hm, -, h0, -, h1, -, e, -⟩ := FANFLIP.unitProof_FANFLIP B W M cs hM χ b' b i0 hb' hb (fun e he => (hE e he).symm) hne.symm q (n i0) h (by linarith [(hn i0).2])
      have e2 : ∑ e, c e • lft χ (n1 e) (b' e) = ∑ e, c e • lft χ (n1 e) (b e) := Finset.sum_congr rfl fun e _ => by
        by_cases he : e = i0
        · rw [he, h0, zero_smul, zero_smul]
        · rw [hE e he]
      have e3 := congrArg L e
      rw [e2, map_add, map_smul, hz c n1 h0 (fun e he => ?_), hL, ite_eq_left rfl, add_zero, smul_eq_mul] at e3
      · by_contra h'
        have := mul_nonpos_of_nonpos_of_nonneg hm.le (not_lt.1 h')
        linarith
      · have he' : e ≠ i0 := fun h => he (by rw [h, h0])
        have := h1 e he
        rw [← hE e he'] at this
        exact ⟨hq.trans this.1, this.2.trans (hn i0).2⟩

theorem canon1 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (s : ℤ) (v : B →₀ ℝ) :
      ∃! p : Finset (ℤ × B) × (ℤ × B → ℝ), Fam χ ω (s - 1) p.1 ∧ (∀ z ∈ p.1, 0 < p.2 z) ∧ (∀ z ∉ p.1, p.2 z = 0) ∧ v = ∑ z ∈ p.1, p.2 z • dd χ z := by
  obtain ⟨hsub, hI, hint, -⟩ := FANREST.unitProof_FANREST.1 B W M cs hM χ ω hω s
  obtain ⟨Z, e, h1, h2, h3⟩ := (FANPLACE.unitProof_FANPLACE.2.2.2.2.2.1 B W M cs hM χ ω hω s v).1
  have huniq : ∀ (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ), Fam χ ω (s - 1) Z → Fam χ ω (s - 1) Z' → (∀ z ∈ Z, 0 < e z) → (∀ z ∈ Z', 0 < e' z) → v = ∑ z ∈ Z, e z • dd χ z →
      v = ∑ z ∈ Z', e' z • dd χ z → ∃ f : ℤ × B → ℝ, (∀ z ∈ Z, e z = if z ∈ Z' then f z else 0) ∧ v = ∑ z ∈ Z ∩ Z', f z • dd χ z := by
    intro Z Z' e e' hZ hZ' he he' hv hv'
    have hm : v ∈ FANREST.pos χ Z ∩ FANREST.pos χ Z' := ⟨⟨e, fun z hz => (he z hz).le, hv⟩, ⟨e', fun z hz => (he' z hz).le, hv'⟩⟩
    rw [hint Z Z' hZ hZ'] at hm
    obtain ⟨f, -, hf⟩ := hm
    refine ⟨f, ?_, hf⟩
    have h0 : ∑ z ∈ Z, (e z - if z ∈ Z' then f z else 0) • dd χ z = 0 := by
      rw [Finset.sum_congr rfl fun z _ => sub_smul (e z) _ _, Finset.sum_sub_distrib, ← hv, hf]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, sub_self]
    have h4 := linearIndependent_iff'.1 (hI Z hZ) Finset.univ (fun z => e z - if (z : ℤ × B) ∈ Z' then f z else 0) (by
      rw [← h0]; exact Finset.sum_coe_sort Z fun z => (e z - if z ∈ Z' then f z else 0) • dd χ z)
    exact fun z hz => sub_eq_zero.1 (h4 ⟨z, hz⟩ (Finset.mem_univ _))
  have hle : ∀ (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ), Fam χ ω (s - 1) Z → Fam χ ω (s - 1) Z' → (∀ z ∈ Z, 0 < e z) → (∀ z ∈ Z', 0 < e' z) → v = ∑ z ∈ Z, e z • dd χ z →
      v = ∑ z ∈ Z', e' z • dd χ z → Z ⊆ Z' := fun Z Z' e e' a1 a2 a3 a4 a5 a6 z hz => by
    obtain ⟨f, hf, -⟩ := huniq Z Z' e e' a1 a2 a3 a4 a5 a6
    by_contra h
    have := hf z hz
    rw [ite_eq_right h] at this
    exact (a3 z hz).ne' this
  refine ⟨(Z, fun z => if z ∈ Z then e z else 0), ⟨h1, fun z hz => by dsimp only; rw [ite_eq_left hz]; exact h2 z hz, fun z hz => by dsimp only; rw [ite_eq_right hz],
    h3.trans (Finset.sum_congr rfl fun z hz => by dsimp only; rw [ite_eq_left hz])⟩, ?_⟩
  rintro ⟨Z', e'⟩ ⟨a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3 a4
  have hZ : Z' = Z := Finset.Subset.antisymm (hle _ _ _ _ a1 h1 a2 h2 a4 h3) (hle _ _ _ _ h1 a1 h2 a2 h3 a4)
  subst hZ
  refine Prod.ext rfl (funext fun z => ?_)
  dsimp only
  split_ifs with hz
  · have h0 : ∑ z ∈ Z', (e' z - e z) • dd χ z = 0 := by
      rw [Finset.sum_congr rfl fun z _ => sub_smul (e' z) _ _, Finset.sum_sub_distrib, ← a4, ← h3, sub_self]
    have h4 := linearIndependent_iff'.1 (hI Z' h1) Finset.univ (fun z => e' z - e z) (by
      rw [← h0]; exact Finset.sum_coe_sort Z' fun z => (e' z - e z) • dd χ z)
    exact sub_eq_zero.1 (h4 ⟨z, hz⟩ (Finset.mem_univ _))
  · exact a3 z hz

theorem fantext : FANTEXT := fun _ _ _ _ _ _ _ cs hM χ => ⟨ridge1 cs χ, sides cs hM χ, canon1 cs hM χ⟩

end P7

section P11

open F1 F16 F74

/-- **Section 6.1.** Let `Φ` be a complete simplicial fan in a space `U` of dimension `d`, and let `A` be a face with `m` vertices. The link of `A` in the simplicial complex `Φ` is the complex of a
complete simplicial fan in a space of dimension `d - m`: in the quotient of `U` by the span of the vectors of `A`, with the images of the vectors.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Let N be the span of the vectors of A. The vectors of A are linearly independent, so N has dimension m,
and U/N has dimension d-m. Let c be a face of the link. The vectors of c and A together are independent, so the images
of the vectors of c in U/N are independent. Let x be in the image cones of two faces c and c' of the link. Add
positive multiples of the vectors of A to representatives of x until the two representatives are equal. This common
point is in the cones on c with A and on c' with A, so it is in the cone on their intersection. The image of this is
in the cone on the intersection of c and c'. For a point u add a large multiple of the sum of the vectors of A; the
result lies in a cone that contains A, and this gives a cone of the link that contains the image of u.

Fidelity: The fan is complete in the whole space U. The version for a fan in a subspace is in the statement on
combinatorial spheres. -/
def LINKFAN : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [LinearOrder ι] (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ → ∀ A ∈ Φ,
    Module.finrank ℝ (U ⧸ Submodule.span ℝ (ρ '' (A : Set ι))) + A.card = Module.finrank ℝ U ∧
      IsCompleteFan (⊤ : Submodule ℝ (U ⧸ Submodule.span ℝ (ρ '' (A : Set ι)))) (fun a => (Submodule.span ℝ (ρ '' (A : Set ι))).mkQ (ρ a)) (link Φ A)

theorem linkfan : LINKFAN := by
  classical
  intro U ι _ _ _ _ ρ Φ hΦ A hA
  obtain ⟨⟨hE, hsub⟩, -, hI, hint, hcov⟩ := hΦ
  set N := Submodule.span ℝ (ρ '' (A : Set ι)) with hN
  have hlk : ∀ c, c ∈ link Φ A ↔ c ∈ Φ ∧ Disjoint c A ∧ c ∪ A ∈ Φ := fun c => by unfold link; rw [Finset.mem_filter]
  have hmem : ∀ x, x ∈ N ↔ ∃ m : ι → ℝ, x = ∑ a ∈ A, m a • ρ a := fun x => by
    rw [hN, Submodule.mem_span_image_finset_iff_exists_fun]
    constructor
    · rintro ⟨m, h⟩
      refine ⟨fun a => if h : a ∈ A then m ⟨a, h⟩ else 0, ?_⟩
      rw [← h, ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [dite_eq_left a.2]
    · rintro ⟨m, h⟩
      exact ⟨fun a => m a, by rw [h, ← Finset.sum_coe_sort A]⟩
  -- coefficients of an independent family
  have coef : ∀ c ∈ Φ, ∀ g g' : ι → ℝ, ∑ a ∈ c, g a • ρ a = ∑ a ∈ c, g' a • ρ a → ∀ a ∈ c, g a = g' a := by
    intro c hc g g' h a ha
    have h0 : ∑ a ∈ c, (g a - g' a) • ρ a = 0 := by
      rw [Finset.sum_congr rfl fun a _ => sub_smul (g a) (g' a) (ρ a), Finset.sum_sub_distrib, h, sub_self]
    have h4 := linearIndependent_iff'.1 (hI c hc) Finset.univ (fun z => g z - g' z) (by rw [← h0]; exact Finset.sum_coe_sort c fun z => (g z - g' z) • ρ z)
    exact sub_eq_zero.1 (h4 ⟨a, ha⟩ (Finset.mem_univ _))
  have qsum : ∀ (c : Finset ι) (l : ι → ℝ), ∑ a ∈ c, l a • N.mkQ (ρ a) = N.mkQ (∑ a ∈ c, l a • ρ a) := fun c l => by simp only [map_sum, map_smul]
  have qzero : ∀ (l : ι → ℝ), N.mkQ (∑ a ∈ A, l a • ρ a) = 0 := fun l => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem]; exact ⟨l, rfl⟩
  refine ⟨?_, ⟨(hlk ∅).2 ⟨hE, Finset.disjoint_empty_left _, by rw [Finset.empty_union]; exact hA⟩, fun s hs t ht => ?_⟩, fun _ _ _ _ => Submodule.mem_top, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · have h1 : Module.finrank ℝ N = A.card := by
      have := finrank_span_eq_card (hI A hA)
      rw [Fintype.card_coe] at this
      have hr : ρ '' (A : Set ι) = Set.range fun a : A => ρ (a : ι) := by rw [Set.image_eq_range]; rfl
      rw [hN, hr]; exact this
    rw [← h1]; exact Submodule.finrank_quotient_add_finrank N
  · obtain ⟨h1, h2, h3⟩ := (hlk s).1 hs
    exact (hlk t).2 ⟨hsub s h1 t ht, Finset.disjoint_of_subset_left ht h2, hsub _ h3 _ (Finset.union_subset_union_left ht)⟩
  · obtain ⟨h1, h2, h3⟩ := (hlk c).1 hc
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    let g' : ι → ℝ := fun a => if h : a ∈ c then (if (⟨a, h⟩ : c) ∈ S then g ⟨a, h⟩ else 0) else 0
    have e1 : ∑ a ∈ c, g' a • ρ a = ∑ i ∈ S, g i • ρ i := by
      rw [← Finset.sum_coe_sort c]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by simp only [g']; rw [dite_eq_left x.2, ite_eq_right hx, zero_smul])]
      exact Finset.sum_congr rfl fun x hx => by simp only [g']; rw [dite_eq_left x.2, ite_eq_left hx]
    have e2 : N.mkQ (∑ i ∈ S, g i • ρ i) = 0 := by rw [← hg, map_sum]; exact Finset.sum_congr rfl fun x _ => map_smul _ _ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmem] at e2
    obtain ⟨m, hm⟩ := e2
    have e3 : ∑ a ∈ c ∪ A, (if a ∈ c then g' a else -m a) • ρ a = ∑ a ∈ c ∪ A, (0 : ι → ℝ) a • ρ a := by
      have q1 : ∑ a ∈ c, (if a ∈ c then g' a else -m a) • ρ a = ∑ a ∈ A, m a • ρ a := by
        rw [← hm, ← e1]; exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]
      have q2 : ∑ a ∈ A, (if a ∈ c then g' a else -m a) • ρ a = -∑ a ∈ A, m a • ρ a := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_right (Finset.disjoint_right.1 h2 ha), neg_smul]
      rw [Finset.sum_union h2, q1, q2, add_neg_cancel]
      simp
    have := coef _ h3 _ _ e3 i (Finset.mem_union_left _ i.2)
    rw [ite_eq_left i.2] at this
    simp only [g'] at this
    rw [dite_eq_left i.2, ite_eq_left hi] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := (hlk c).1 hc
    obtain ⟨h1', h2', h3'⟩ := (hlk c').1 hc'
    ext x
    constructor
    · rintro ⟨⟨l, hl, hx⟩, ⟨l', hl', hx'⟩⟩
      rw [qsum] at hx hx'
      have h4 : (∑ a ∈ c, l a • ρ a) - ∑ a ∈ c', l' a • ρ a ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← hx, ← hx', sub_self]
      obtain ⟨m, hm⟩ := (hmem _).1 h4
      let y : U := (∑ a ∈ c, l a • ρ a) + ∑ a ∈ A, max (-m a) 0 • ρ a
      have y' : y = (∑ a ∈ c', l' a • ρ a) + ∑ a ∈ A, max (m a) 0 • ρ a := by
        have e : ∑ a ∈ A, max (m a) 0 • ρ a = (∑ a ∈ A, m a • ρ a) + ∑ a ∈ A, max (-m a) 0 • ρ a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← add_smul]; congr 1
          rcases le_total 0 (m a) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        rw [e, ← hm]; simp only [y]; abel
      have up : ∀ (d : Finset ι) (k n : ι → ℝ), Disjoint d A → (∀ a ∈ d, 0 ≤ k a) → (∀ a, 0 ≤ n a) → (∑ a ∈ d, k a • ρ a) + ∑ a ∈ A, n a • ρ a ∈ coneOf ρ (d ∪ A) := by
        intro d k n hd hk hn
        refine ⟨fun a => if a ∈ d then k a else n a, fun a _ => ?_, ?_⟩
        · dsimp only; split_ifs with h
          · exact hk a h
          · exact hn a
        · rw [Finset.sum_union hd]
          congr 1
          · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]
          · exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_right (Finset.disjoint_right.1 hd ha)]
      have hy : y ∈ coneOf ρ (c ∪ A) ∩ coneOf ρ (c' ∪ A) := ⟨up c l _ h2 hl fun a => le_max_right _ _, by rw [y']; exact up c' l' _ h2' hl' fun a => le_max_right _ _⟩
      rw [hint _ h3 _ h3', ← Finset.inter_union_distrib_right] at hy
      obtain ⟨k, hk, hyk⟩ := hy
      have hdis : Disjoint (c ∩ c') A := Finset.disjoint_of_subset_left Finset.inter_subset_left h2
      refine ⟨k, fun a ha => hk a (Finset.mem_union_left _ ha), ?_⟩
      rw [qsum]
      have e5 : N.mkQ y = N.mkQ (∑ a ∈ c ∩ c', k a • ρ a) := by rw [hyk, Finset.sum_union hdis, map_add, qzero, add_zero]
      have e6 : N.mkQ y = x := by simp only [y]; rw [map_add, qzero, add_zero, ← hx]
      rw [← e6, e5]
    · rintro ⟨l, hl, hx⟩
      have ext0 : ∀ d : Finset ι, c ∩ c' ⊆ d → x ∈ coneOf (fun a => N.mkQ (ρ a)) d := fun d hd => by
        refine ⟨fun a => if a ∈ c ∩ c' then l a else 0, fun a _ => ?_, ?_⟩
        · dsimp only; split_ifs with h
          · exact hl a h
          · exact le_rfl
        · rw [hx, ← Finset.sum_subset hd (fun a _ ha => by dsimp only; rw [ite_eq_right ha, zero_smul])]
          exact Finset.sum_congr rfl fun a ha => by dsimp only; rw [ite_eq_left ha]
      exact ⟨ext0 c Finset.inter_subset_left, ext0 c' Finset.inter_subset_right⟩
  · obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    let p : U := ∑ a ∈ A, (1 : ℝ) • ρ a
    choose f hf1 hf2 using fun n : ℕ => hcov (x + (n : ℝ) • p) Submodule.mem_top
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber fun n : ℕ => (⟨f n, hf1 n⟩ : Φ)
    have hinf : (((fun n : ℕ => (⟨f n, hf1 n⟩ : Φ)) ⁻¹' {c}) : Set ℕ).Infinite := Set.infinite_coe_iff.1 hc
    have hcn : ∀ n ∈ ((fun n : ℕ => (⟨f n, hf1 n⟩ : Φ)) ⁻¹' {c}), x + (n : ℝ) • p ∈ coneOf ρ (c : Finset ι) := fun n hn => by
      have h1 : (⟨f n, hf1 n⟩ : Φ) = c := hn
      have h2 : f n = c := congrArg Subtype.val h1
      rw [← h2]; exact hf2 n
    obtain ⟨n0, hn0⟩ := hinf.nonempty
    obtain ⟨n1, hn1, hlt⟩ := hinf.exists_gt n0
    obtain ⟨l0, hl0, e0⟩ := hcn n0 hn0
    obtain ⟨l1, hl1, e1⟩ := hcn n1 hn1
    have hd : (0 : ℝ) < (n1 : ℝ) - n0 := by have : (n0 : ℝ) < n1 := by exact_mod_cast hlt
                                            linarith
    -- the coefficients of `p` and `x` over the cone `c`
    let μ : ι → ℝ := fun a => ((n1 : ℝ) - n0)⁻¹ * (l1 a - l0 a)
    have hp : p = ∑ a ∈ (c : Finset ι), μ a • ρ a := by
      have h1 : ((n1 : ℝ) - n0) • p = ∑ a ∈ (c : Finset ι), (l1 a - l0 a) • ρ a := by
        rw [Finset.sum_congr rfl fun a _ => sub_smul (l1 a) (l0 a) (ρ a), Finset.sum_sub_distrib, ← e1, ← e0, sub_smul]; abel
      have h2 := congrArg (fun u => ((n1 : ℝ) - n0)⁻¹ • u) h1
      simp only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul, Finset.smul_sum] at h2
      exact h2
    let ξ : ι → ℝ := fun a => l0 a - n0 * μ a
    have hx : x = ∑ a ∈ (c : Finset ι), ξ a • ρ a := by
      rw [Finset.sum_congr rfl fun a _ => sub_smul (l0 a) (n0 * μ a) (ρ a), Finset.sum_sub_distrib, ← e0]
      rw [Finset.sum_congr rfl fun a _ => (smul_smul (n0 : ℝ) (μ a) (ρ a)).symm, ← Finset.smul_sum, ← hp, add_sub_cancel_right]
    have hμ : ∀ a ∈ (c : Finset ι), 0 ≤ μ a := by
      intro a ha
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨K, hK⟩ := exists_nat_gt (ξ a / (-μ a))
      obtain ⟨n, hn, hKn⟩ := hinf.exists_gt K
      obtain ⟨l, hl, e⟩ := hcn n hn
      have e' : ∑ b ∈ (c : Finset ι), l b • ρ b = ∑ b ∈ (c : Finset ι), (ξ b + n * μ b) • ρ b := by
        rw [← e, Finset.sum_congr rfl fun b _ => add_smul (ξ b) (n * μ b) (ρ b), Finset.sum_add_distrib, ← hx,
          Finset.sum_congr rfl fun b _ => (smul_smul (n : ℝ) (μ b) (ρ b)).symm, ← Finset.smul_sum, ← hp]
      have h1 := coef _ c.2 _ _ e' a ha
      have h2 := hl a ha
      rw [h1] at h2
      have h3 : ξ a / (-μ a) < n := hK.trans (by exact_mod_cast hKn)
      rw [div_lt_iff₀ (by linarith)] at h3
      linarith
    -- so `p` is in the cone of `c`, and `A ⊆ c`
    have hAc : A ⊆ (c : Finset ι) := by
      have h1 : p ∈ coneOf ρ A ∩ coneOf ρ (c : Finset ι) := ⟨⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩, ⟨μ, hμ, hp⟩⟩
      rw [hint A hA _ c.2] at h1
      obtain ⟨k, -, hk⟩ := h1
      intro a ha
      by_contra hac
      have h2 : ∑ b ∈ A, (1 : ℝ) • ρ b = ∑ b ∈ A, (if b ∈ A ∩ (c : Finset ι) then k b else 0) • ρ b := by
        have q : ∑ b ∈ A ∩ (c : Finset ι), (if b ∈ A ∩ (c : Finset ι) then k b else 0) • ρ b = ∑ b ∈ A, (if b ∈ A ∩ (c : Finset ι) then k b else 0) • ρ b :=
          Finset.sum_subset Finset.inter_subset_left (fun b _ hb => by rw [ite_eq_right hb, zero_smul])
        rw [← q]
        exact hk.trans (Finset.sum_congr rfl fun b hb => by rw [ite_eq_left hb])
      have h3 := coef A hA (fun _ => 1) _ h2 a ha
      rw [ite_eq_right (fun h => hac (Finset.mem_inter.1 h).2)] at h3
      exact one_ne_zero h3
    refine ⟨(c : Finset ι) \ A, (hlk _).2 ⟨hsub _ c.2 _ Finset.sdiff_subset, Finset.sdiff_disjoint, by rw [Finset.sdiff_union_of_subset hAc]; exact c.2⟩, l0, fun a ha => hl0 a (Finset.mem_sdiff.1 ha).1, ?_⟩
    rw [qsum]
    have h5 : N.mkQ (x + (n0 : ℝ) • p) = N.mkQ x := by
      rw [map_add, map_smul, show N.mkQ p = 0 from qzero fun _ => 1, smul_zero, add_zero]
    rw [← h5, e0, ← Finset.sum_sdiff hAc, map_add, qzero, add_zero]

end P11

section P10

/-- **Section 4.4.** `[k]_m = (z^k - z^(-k))/(z - z^(-1))` for `m = z + z^(-1)` is a polynomial in `m`: it is `S_{k-1}(m)` with the rescaled Chebyshev polynomials of the second kind;
and `[k]_{2 cos θ} = sin(kθ)/sin θ`. (The value is stated for all `z ≠ 0`, `z ≠ ±1` in a field.)

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Let S_n be the rescaled Chebyshev polynomials, with S_0 = 1, S_1 = m and S_(n+2) = m S_(n+1) - S_n. For m
= z + 1/z the numbers (z^(n+1) - z^(-n-1))/(z - 1/z) satisfy the same recursion and the same start values, so they are
equal, for all integers n by induction in both directions. The formula with the sine is the same identity on the unit
circle.

Fidelity: k is any integer. The first formula is for a field and z with z^2 different from 1. -/
def BRACKET : Prop :=
  (∀ (K : Type) [Field K] (z : K), z ≠ 0 → z ^ 2 ≠ 1 → ∀ k : ℤ,
    (z ^ k - z ^ (-k)) / (z - z⁻¹) = (Polynomial.Chebyshev.S K (k - 1)).eval (z + z⁻¹)) ∧
  ∀ (θ : ℝ), Real.sin θ ≠ 0 → ∀ k : ℤ, (Polynomial.Chebyshev.S ℝ (k - 1)).eval (2 * Real.cos θ) = Real.sin (k * θ) / Real.sin θ

/-- **Section 11, the times at which a vector is real.** `m ≥ 1`, `h ≥ 2`, `L = mh + 2`, `k₀ = ⌈m/2⌉`, `t* = k₀h + 1`. Then `h + 1 ≤ t* ≤ L - 1`; `m t* = k₀ L` for `m` even and
`m t* + 1 = k₀ L` for `m` odd; and for `0 ≤ t ≤ L - 1`: `L` divides `mt` only for `t = 0` and, if `m` is even, for `t = t*`; `L` divides `mt + 1` only if `m` is odd and `t = t*`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: For m even, m = 2 k_0, and m (k_0 h + 1) = k_0 (mh+2). For m odd, m+1 = 2 k_0, and m (k_0 h + 1) + 1 = k_0
(mh+2). So the number t* has the stated property. Let L divide mt. If m is odd, L = mh+2 and m have no common factor,
so L divides t, and t = 0. If m is even, k_0 h + 1 = L/2 divides k_0 t and has no common factor with k_0, so it
divides t; as t < L, t is 0 or t*. Let L divide mt+1. Then m is odd, because L and mt are even for even m. Then L
divides m(t - t*), so it divides t - t*, and t = t*.

Fidelity: All numbers are natural numbers, with h >= 2 and m >= 1. -/
def TSTAR : Prop :=
  ∀ m h : ℕ, 1 ≤ m → 2 ≤ h → ∀ L k₀ ts : ℕ, L = m * h + 2 → k₀ = (m + 1) / 2 → ts = k₀ * h + 1 →
    (h + 1 ≤ ts ∧ ts ≤ L - 1) ∧ (Even m → m * ts = k₀ * L) ∧ (Odd m → m * ts + 1 = k₀ * L) ∧
    ∀ t, t ≤ L - 1 → (L ∣ m * t ↔ (t = 0 ∨ (Even m ∧ t = ts))) ∧ (L ∣ m * t + 1 ↔ (Odd m ∧ t = ts))

/-- **Section 11, the two weights.** Let `q > 0` and `h ≥ 2`. The number `sin((h+1)η) + q sin(hη)` is positive for `η = π/(h+1)` and negative for `η = π/h`; so there is an `η` between
them where it is 0. For each such `η`, with `φ₁(j) = sin(jη)` and `φ₂(j) = sin(jη) + q sin((j-1)η)`, `j` real: `φ₁(0) = 0`, `φ₂(h+1) = 0`; both satisfy
`φ(j-1) + φ(j+1) = 2 cos η φ(j)`; `φ₂(j) = c sin((h+1-j)η)` with `c = sin η/sin(hη) > 0`; both are positive for `1 ≤ j ≤ h`; `φ₁(j) + q φ₁(j-1) = φ₂(j)` and
`φ₂(j) + q φ₂(j+1) = (1 + q² + 2q cos η) φ₁(j)`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: At eta = pi/(h+1) the value is 0 + q sin(pi/(h+1)) > 0. At eta = pi/h it is -sin(pi/h) + 0 < 0. So there
is a zero between, by the intermediate value theorem. Both functions satisfy the recursion by the addition formulas.
The equation for eta says that phi_2(h+1) = 0, and this gives phi_2(j) = c sin((h+1-j) eta) by the addition formulas.
For 1 <= j <= h the angles j eta and (h+1-j) eta are between 0 and pi, so both functions are positive. The last two
equations follow from the definition and from the recursion.

Fidelity: j is a real number. q > 0 and h >= 2. The zero is not claimed to be unique. -/
def TWOWEIGHTS : Prop :=
  ∀ (q : ℝ) (h : ℕ), 0 < q → 2 ≤ h →
    0 < Real.sin (((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1))) + q * Real.sin (h * (Real.pi / ((h : ℝ) + 1))) ∧
    Real.sin (((h : ℝ) + 1) * (Real.pi / h)) + q * Real.sin (h * (Real.pi / h)) < 0 ∧
    (∃ η, Real.pi / ((h : ℝ) + 1) < η ∧ η < Real.pi / h ∧ Real.sin (((h : ℝ) + 1) * η) + q * Real.sin (h * η) = 0) ∧
    ∀ η, Real.pi / ((h : ℝ) + 1) < η → η < Real.pi / h → Real.sin (((h : ℝ) + 1) * η) + q * Real.sin (h * η) = 0 →
      ∀ φ₁ φ₂ : ℝ → ℝ, (∀ j, φ₁ j = Real.sin (j * η)) → (∀ j, φ₂ j = Real.sin (j * η) + q * Real.sin ((j - 1) * η)) →
        φ₁ 0 = 0 ∧ φ₂ (h + 1) = 0 ∧ (∀ j, φ₁ (j - 1) + φ₁ (j + 1) = 2 * Real.cos η * φ₁ j) ∧ (∀ j, φ₂ (j - 1) + φ₂ (j + 1) = 2 * Real.cos η * φ₂ j) ∧
        0 < Real.sin η / Real.sin (h * η) ∧ (∀ j, φ₂ j = Real.sin η / Real.sin (h * η) * Real.sin (((h : ℝ) + 1 - j) * η)) ∧
        (∀ j : ℝ, 1 ≤ j → j ≤ h → 0 < φ₁ j ∧ 0 < φ₂ j) ∧ (∀ j, φ₁ j + q * φ₁ (j - 1) = φ₂ j) ∧
        ∀ j, φ₂ j + q * φ₂ (j + 1) = (1 + q ^ 2 + 2 * q * Real.cos η) * φ₁ j

theorem bracket : BRACKET := by
  constructor
  · intro K _ z hz h1 k
    have hd : z - z⁻¹ ≠ 0 := fun h => h1 (by
      have : z = z⁻¹ := sub_eq_zero.1 h
      rw [pow_two]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hz)
    rw [div_eq_iff hd]
    have key : ∀ n : ℤ, (Polynomial.Chebyshev.S K n).eval (z + z⁻¹) * (z - z⁻¹) = z ^ (n + 1) - z ^ (-(n + 1)) := by
      have step : ∀ n : ℤ, z ^ (n + 1) = z * z ^ n ∧ z ^ (-(n + 1)) = z⁻¹ * z ^ (-n) := fun n =>
        ⟨by rw [zpow_add₀ hz, zpow_one, mul_comm], by rw [neg_add, zpow_add₀ hz, zpow_neg_one, mul_comm]⟩
      intro n
      induction n using Polynomial.Chebyshev.induct with
      | zero => simp
      | one =>
        rw [Polynomial.Chebyshev.S_one, Polynomial.eval_X, (step 1).1, (step 1).2]; simp only [zpow_one, zpow_neg_one]; ring
      | add_two n ih1 ih2 =>
        rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc, ih1, ih2]
        have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
        rw [(step ((n : ℤ) + 2)).1, (step ((n : ℤ) + 2)).2, show ((n : ℤ) + 2) = ((n : ℤ) + 1) + 1 by ring, (step ((n : ℤ) + 1)).1, (step ((n : ℤ) + 1)).2, (step (n : ℤ)).1, (step (n : ℤ)).2]
        linear_combination (z * z ^ (n : ℤ) - z⁻¹ * z ^ (-(n : ℤ)) ) * 0 + (z ^ (n : ℤ) * z - z ^ (-(n : ℤ)) * z⁻¹) * hzz
      | neg_add_one n ih1 ih2 =>
        rw [Polynomial.Chebyshev.S_sub_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, sub_mul, mul_assoc, ih1, ih2]
        have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
        have e := step (-(n : ℤ) - 1)
        have e1 := step (-(n : ℤ) - 1 + 1)
        have e2 := step (-(n : ℤ) - 1 + 1 + 1)
        rw [show -(n : ℤ) + 1 + 1 = -(n : ℤ) - 1 + 1 + 1 + 1 by ring, show -(n : ℤ) + 1 = -(n : ℤ) - 1 + 1 + 1 by ring, e2.1, e2.2, e1.1, e1.2, e.1, e.2]
        linear_combination (z * z ^ (-(n : ℤ) - 1) - z⁻¹ * z ^ (-(-(n : ℤ) - 1))) * hzz
    have := key (k - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  · intro θ hθ k
    rw [eq_div_iff hθ]
    have := Polynomial.Chebyshev.S_two_mul_real_cos θ (k - 1)
    rw [this]; push_cast; ring_nf

theorem tstar : TSTAR := by
  rintro m h hm hh L k₀ ts rfl hk rfl
  have hk1 : 1 ≤ k₀ := by omega
  have hkm : k₀ ≤ m := by omega
  have he : Even m → m * (k₀ * h + 1) = k₀ * (m * h + 2) := fun e => by
    obtain ⟨a, ha⟩ := e
    have : m = 2 * k₀ := by omega
    subst this; ring
  have ho : Odd m → m * (k₀ * h + 1) + 1 = k₀ * (m * h + 2) := fun e => by
    obtain ⟨a, ha⟩ := e
    have h2 : m + 1 = 2 * k₀ := by omega
    calc m * (k₀ * h + 1) + 1 = m * k₀ * h + (m + 1) := by ring
      _ = _ := by rw [h2]; ring
  have hts : k₀ * h + 1 ≤ m * h + 1 := by have := Nat.mul_le_mul_right h hkm; omega
  have hts' : h + 1 ≤ k₀ * h + 1 := by have := Nat.mul_le_mul_right h hk1; omega
  refine ⟨⟨hts', by omega⟩, he, ho, fun t ht => ?_⟩
  -- `m t - s L = r` in small steps: `m * t = q L` with `q ≤ m - 1`
  have hcop : Odd m → Nat.Coprime (m * h + 2) m := fun e => by
    rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right]
    exact Nat.coprime_two_right.2 e
  constructor
  · constructor
    · intro hd
      rcases Nat.even_or_odd m with e | e
      · obtain ⟨a, ha⟩ := e
        have hm2 : m = 2 * k₀ := by omega
        have hd2 : k₀ * h + 1 ∣ k₀ * t := by
          have : 2 * (k₀ * h + 1) ∣ 2 * (k₀ * t) := by convert hd using 1 <;> rw [hm2] <;> ring
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
        have hc : Nat.Coprime (k₀ * h + 1) k₀ := by rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right _
        obtain ⟨c, hc'⟩ := hc.dvd_of_dvd_mul_left hd2
        have hlt : (k₀ * h + 1) * c < (k₀ * h + 1) * 2 := by
          rw [← hc']; have : m * h = 2 * (k₀ * h) := by rw [hm2]; ring
          omega
        have hc2 : c < 2 := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        interval_cases c
        · left; omega
        · right; exact ⟨⟨a, ha⟩, by omega⟩
      · left
        have := (hcop e).dvd_of_dvd_mul_left hd
        exact Nat.eq_zero_of_dvd_of_lt this (by omega)
    · rintro (rfl | ⟨e, rfl⟩)
      · simp
      · rw [he e]; exact Dvd.intro_left _ rfl
  · constructor
    · intro hd
      have hodd : Odd m := by
        rcases Nat.even_or_odd m with e | e
        · exfalso
          obtain ⟨a, ha⟩ := e
          have h2 : 2 ∣ m * t + 1 := (Dvd.intro (a * h + 1) (by rw [ha]; ring) : 2 ∣ m * h + 2).trans hd
          have h3 : 2 ∣ m * t := Dvd.intro (a * t) (by rw [ha]; ring)
          have := (Nat.dvd_add_right h3).1 h2
          omega
        · exact e
      refine ⟨hodd, ?_⟩
      have h1 : m * h + 2 ∣ m * (k₀ * h + 1) + 1 := by rw [ho hodd]; exact Dvd.intro_left _ rfl
      have h2 : (m * h + 2 : ℕ) ∣ ((m : ℤ) * ((t : ℤ) - ((k₀ * h + 1 : ℕ) : ℤ))).natAbs := by
        rw [← Int.natCast_dvd]
        have a := Int.natCast_dvd_natCast.2 hd
        have b := Int.natCast_dvd_natCast.2 h1
        have := dvd_sub a b
        convert this using 1; push_cast; ring
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
      have h3 := (hcop hodd).dvd_of_dvd_mul_left h2
      have h4 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
      omega
    · rintro ⟨e, rfl⟩
      rw [ho e]; exact Dvd.intro_left _ rfl

theorem twoweights : TWOWEIGHTS := by
  intro q h hq hh
  have hπ := Real.pi_pos
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0 : ℝ) < h := by linarith
  have a1 : ((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1)) = Real.pi := by field_simp
  have a2 : (h : ℝ) * (Real.pi / h) = Real.pi := by field_simp
  have a3 : (h : ℝ) * (Real.pi / ((h : ℝ) + 1)) = Real.pi - Real.pi / ((h : ℝ) + 1) := by field_simp; ring
  have a4 : ((h : ℝ) + 1) * (Real.pi / h) = Real.pi / h + Real.pi := by field_simp; ring
  have b1 : 0 < Real.sin (Real.pi / ((h : ℝ) + 1)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hπ (by linarith))
  have b2 : 0 < Real.sin (Real.pi / h) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self hπ (by linarith))
  have p1 : 0 < Real.sin (((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1))) + q * Real.sin (h * (Real.pi / ((h : ℝ) + 1))) := by
    rw [a1, a3, Real.sin_pi, Real.sin_pi_sub, zero_add]; positivity
  have p2 : Real.sin (((h : ℝ) + 1) * (Real.pi / h)) + q * Real.sin (h * (Real.pi / h)) < 0 := by
    rw [a2, a4, Real.sin_pi, Real.sin_add_pi]; linarith
  have hlt : Real.pi / ((h : ℝ) + 1) < Real.pi / h := div_lt_div_of_pos_left hπ h0 (by linarith)
  refine ⟨p1, p2, ?_, ?_⟩
  · have hc : ContinuousOn (fun η : ℝ => Real.sin (((h : ℝ) + 1) * η) + q * Real.sin (h * η)) (Set.Icc (Real.pi / ((h : ℝ) + 1)) (Real.pi / h)) := by fun_prop
    obtain ⟨η, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc' hlt.le hc ⟨p2.le, p1.le⟩
    refine ⟨η, lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_, h3⟩
    · subst e; exact p1.ne' h3
    · subst e; exact p2.ne h3
  · intro η h1 h2 h3 φ₁ φ₂ f1 f2
    have hη : 0 < η := lt_trans (by positivity) h1
    have hhη : h * η < Real.pi := by rw [← a2]; exact mul_lt_mul_of_pos_left h2 h0
    have hη1 : η < Real.pi := by nlinarith
    have s1 : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη hη1
    have s2 : 0 < Real.sin (h * η) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hhη
    have rec1 : ∀ x : ℝ, Real.sin ((x - 1) * η) + Real.sin ((x + 1) * η) = 2 * Real.cos η * Real.sin (x * η) := fun x => by
      rw [show (x - 1) * η = x * η - η by ring, show (x + 1) * η = x * η + η by ring, Real.sin_sub, Real.sin_add]; ring
    have pc : 0 < Real.sin η / Real.sin (h * η) := div_pos s1 s2
    have e1 : Real.sin (h * η) * Real.cos η + Real.cos (h * η) * Real.sin η + q * Real.sin (h * η) = 0 := by
      rw [← Real.sin_add, show (h : ℝ) * η + η = ((h : ℝ) + 1) * η by ring]; exact h3
    have e2 : ∀ j, φ₂ j = Real.sin η / Real.sin (h * η) * Real.sin (((h : ℝ) + 1 - j) * η) := fun j => by
      rw [f2, div_mul_eq_mul_div, eq_div_iff s2.ne', show (j - 1) * η = j * η - η by ring, show ((h : ℝ) + 1 - j) * η = (h * η + η) - j * η by ring, Real.sin_sub (h * η + η), Real.sin_sub (j * η), Real.sin_add,
        Real.cos_add]
      have e3 := Real.sin_sq_add_cos_sq η
      linear_combination (Real.sin (j * η) * Real.cos η - Real.cos (j * η) * Real.sin η) * e1 - (Real.sin (j * η) * Real.sin (h * η)) * e3
    refine ⟨by rw [f1]; simp, ?_, fun j => ?_, fun j => ?_, pc, e2, fun j hj hj' => ⟨?_, ?_⟩, fun j => by rw [f1, f1, f2], fun j => ?_⟩
    · rw [f2, add_sub_cancel_right]; exact h3
    · rw [f1, f1, f1]; exact rec1 j
    · rw [f2, f2, f2]
      have := rec1 (j - 1)
      have := rec1 j
      rw [show j + 1 - 1 = (j - 1) + 1 by ring]
      linarith [congrArg (q * ·) (rec1 (j - 1))]
    · rw [f1]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj' hη.le) hhη)
    · rw [e2]
      refine mul_pos pc (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hη) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hη.le) hhη))
    · rw [f2, f2, f1, add_sub_cancel_right]
      linarith [congrArg (q * ·) (rec1 j)]

/-- **Question 8.7.** The number `e^(2πij/L)` is real if and only if `L` divides `2j`; for `0 ≤ j < L` this is the case only for `j = 0` and, if `L` is even, for `j = L/2`.

Source: a step for Question 13.4 of the paper "Cluster parking functions and the doubled cluster fan" (text of an
earlier version on the real eigenvalues).

Hand proof: The imaginary part of exp(2 pi i j/L) is sin(2 pi j/L). It is 0 if and only if 2 pi j/L = n pi for an
integer n, that is, 2j = nL. If 0 <= j < L, then 0 <= 2j < 2L, so L divides 2j only for 2j = 0 and 2j = L.

Fidelity: L >= 1 is any natural number and j is an integer. The value j = L/2 is written as 2j = L, so it occurs only
for even L. -/
def REALROOT : Prop :=
  ∀ (L : ℕ) (j : ℤ), 1 ≤ L → ((Complex.exp (2 * Real.pi * Complex.I * j / L)).im = 0 ↔ (L : ℤ) ∣ 2 * j) ∧
    (0 ≤ j → j < L → ((L : ℤ) ∣ 2 * j ↔ (j = 0 ∨ 2 * j = L)))

theorem realroot : REALROOT := by
  intro L j hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  constructor
  · have e : (2 * Real.pi * Complex.I * j / L : ℂ) = ((2 * Real.pi * j / L : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [eq_div_iff hL0.ne'] at hn
      have h2 : Real.pi * ((L : ℝ) * n) = Real.pi * (2 * j) := by linarith
      have h3 := mul_left_cancel₀ Real.pi_ne_zero h2
      exact_mod_cast h3.symm
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h3 : (2 * j : ℝ) = L * n := by exact_mod_cast hn
      rw [eq_div_iff hL0.ne']
      linear_combination (-Real.pi) * h3
  · intro h0 h1
    constructor
    · rintro ⟨n, hn⟩
      have a1 : 0 ≤ n := by
        by_contra h; have : (L : ℤ) * n < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hL) (by omega)
        omega
      have a2 : n < 2 := by
        by_contra h; have : (L : ℤ) * 2 ≤ L * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · left; omega
      · right; omega
    · rintro (rfl | h)
      · simp
      · exact ⟨1, by omega⟩

end P10

section P12

/-- the span of the parts `A t` of a grading with `t ∈ S` -/
def prt {H : Type} [AddCommGroup H] [Module ℝ H] (A : ℤ → Submodule ℝ H) (S : Set ℤ) : Submodule ℝ H := ⨆ t ∈ S, A t

/-- the cut space `V_s = A_{<s} ∩ B_{≥s}` -/
def cutS {H : Type} [AddCommGroup H] [Module ℝ H] (A B : ℤ → Submodule ℝ H) (s : ℤ) : Submodule ℝ H := prt A (Set.Iio s) ⊓ prt B (Set.Ici s)

/-- **Section 4.2, and Section 11.3 for `sh_m` in the place of `sh`.** The construction of the cut spaces and of the operators uses only the inclusions (4.AB) and the shift. Let `H = ⨁ A_t = ⨁ B_t` be
two gradings with `B_T ⊆ ⨁_{T-h ≤ t ≤ T} A_t` and `A_t ⊆ ⨁_{t ≤ T ≤ t+h} B_T`. Let `α_s`, `β_s` be the projections onto `A_{<s}` and `B_{≥s}` of the two gradings. Then `B_{<s} ⊆ A_{<s}`,
`A_{≥s} ⊆ B_{≥s}`, `A_{<s} = B_{<s} ⊕ V_s`, `H = B_{<s} ⊕ V_s ⊕ A_{≥s}`, and `V_s` lies in the span of the `A_t` with `s - h ≤ t ≤ s - 1`. The projection `P_s` onto `V_s` along the other two
summands is `α_s β_s = β_s α_s`. For `w ∈ V_s`: `Up w = P_{s+1} w` is `w` minus its part in `B_s`, `Dn w = P_{s-1} w` is `w` minus its part in `A_{s-1}`, and `Up^k w = β_{s+k} w`,
`Dn^k w = α_{s-k} w`. A linear bijection that maps `A_t` onto `A_{t+L}` and `B_t` onto `B_{t+L}` maps `V_s` onto `V_{s+L}` and commutes with the projections, so with `Up` and `Dn`. A linear map that is
injective on the span of the `A_t`, `s - h ≤ t ≤ s - 1`, is injective on `V_s`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The inclusions give B_(<s) in A_(<s) and A_(>=s) in B_(>=s). Let alpha and beta be the two projections at
s. For z in H the vector z - beta z is in B_(<s), so alpha fixes it; and z - alpha z is in A_(>=s), so beta fixes it.
This gives alpha beta = beta alpha. The product is the identity on V_s and is 0 on B_(<s) and on A_(>=s), and z minus
its image is in the sum of these two. So H is the direct sum of the three spaces. A vector of V_s has parts only in
the A_t with t < s and, by the inclusion for B, only with t >= s-h. For w in V_s the projection P_(s+1) w is
beta_(s+1) w, which removes the part in B_s; in the same way P_(s-1) removes the part in A_(s-1). The formulas for the
powers follow by induction. A bijection that shifts both gradings carries each of the subspaces to the shifted one, so
it commutes with the projections.

Fidelity: The statement is for two abstract gradings of a real vector space with the two inclusions. So it applies to
the shift of each m. -/
def CUTSPACES : Prop :=
  ∀ (H V : Type) [AddCommGroup H] [Module ℝ H] [AddCommGroup V] [Module ℝ V] (A B : ℤ → Submodule ℝ H) (h : ℕ), DirectSum.IsInternal A → DirectSum.IsInternal B →
    (∀ T : ℤ, B T ≤ prt A (Set.Icc (T - h) T)) → (∀ t : ℤ, A t ≤ prt B (Set.Icc t (t + h))) →
      ∃ α β P : ℤ → H →ₗ[ℝ] H,
        (∀ s, (∀ z ∈ prt A (Set.Iio s), α s z = z) ∧ (∀ z ∈ prt A (Set.Ici s), α s z = 0) ∧ (∀ z ∈ prt B (Set.Ici s), β s z = z) ∧ ∀ z ∈ prt B (Set.Iio s), β s z = 0) ∧
        (∀ s, prt B (Set.Iio s) ≤ prt A (Set.Iio s) ∧ prt A (Set.Ici s) ≤ prt B (Set.Ici s) ∧
          prt B (Set.Iio s) ⊔ cutS A B s = prt A (Set.Iio s) ∧ Disjoint (prt B (Set.Iio s)) (cutS A B s) ∧
          IsCompl (cutS A B s) (prt B (Set.Iio s) ⊔ prt A (Set.Ici s)) ∧ cutS A B s ≤ prt A (Set.Icc (s - h) (s - 1)) ∧
          (∀ z, P s z ∈ cutS A B s ∧ z - P s z ∈ prt B (Set.Iio s) ⊔ prt A (Set.Ici s)) ∧ P s = α s ∘ₗ β s ∧ P s = β s ∘ₗ α s ∧
          ∀ w ∈ cutS A B s, w - P (s + 1) w ∈ B s ∧ w - P (s - 1) w ∈ A (s - 1) ∧
            ∀ k : ℕ, Nat.rec w (fun i u => P (s + i + 1) u) k = β (s + k) w ∧ Nat.rec w (fun i u => P (s - i - 1) u) k = α (s - k) w) ∧
        (∀ (L : ℤ) (σ : H ≃ₗ[ℝ] H), (∀ t, (A t).map (σ : H →ₗ[ℝ] H) = A (t + L)) → (∀ t, (B t).map (σ : H →ₗ[ℝ] H) = B (t + L)) →
          ∀ s, (cutS A B s).map (σ : H →ₗ[ℝ] H) = cutS A B (s + L) ∧ ∀ z, P (s + L) (σ z) = σ (P s z)) ∧
        ∀ (ϱ : H →ₗ[ℝ] V) (s : ℤ), Set.InjOn ϱ (prt A (Set.Icc (s - h) (s - 1))) → Set.InjOn ϱ (cutS A B s)

section Aux
variable {H : Type} [AddCommGroup H] [Module ℝ H]

theorem prt_mono {A : ℤ → Submodule ℝ H} {S T : Set ℤ} (h : S ⊆ T) : prt A S ≤ prt A T := biSup_mono h
theorem prt_le {A : ℤ → Submodule ℝ H} {S : Set ℤ} {N : Submodule ℝ H} (h : ∀ t ∈ S, A t ≤ N) : prt A S ≤ N := iSup₂_le h
theorem le_prt {A : ℤ → Submodule ℝ H} {S : Set ℤ} {t : ℤ} (h : t ∈ S) : A t ≤ prt A S := le_iSup₂_of_le t h le_rfl
theorem prt_union (A : ℤ → Submodule ℝ H) (S T : Set ℤ) : prt A (S ∪ T) = prt A S ⊔ prt A T := iSup_union
theorem prt_single (A : ℤ → Submodule ℝ H) (t : ℤ) : prt A {t} = A t := iSup_singleton

theorem prt_disj {A : ℤ → Submodule ℝ H} (hA : DirectSum.IsInternal A) {S T : Set ℤ} (h : Disjoint S T) : Disjoint (prt A S) (prt A T) :=
  hA.submodule_iSupIndep.disjoint_biSup_biSup h

theorem prt_top {A : ℤ → Submodule ℝ H} (hA : DirectSum.IsInternal A) {S T : Set ℤ} (h : S ∪ T = Set.univ) : prt A S ⊔ prt A T = ⊤ := by
  rw [← prt_union, h]; unfold prt; rw [iSup_univ]; exact hA.submodule_iSup_eq_top

theorem prt_compl {A : ℤ → Submodule ℝ H} (hA : DirectSum.IsInternal A) (s : ℤ) : IsCompl (prt A (Set.Iio s)) (prt A (Set.Ici s)) :=
  ⟨prt_disj hA (Set.disjoint_left.2 fun _ h1 h2 => absurd (Set.mem_Iio.1 h1) (not_lt.2 (Set.mem_Ici.1 h2))), codisjoint_iff.2 (prt_top hA Set.Iio_union_Ici)⟩

theorem prt_map {A : ℤ → Submodule ℝ H} {σ : H →ₗ[ℝ] H} {L : ℤ} (h : ∀ t, (A t).map σ = A (t + L)) (S T : Set ℤ) (hST : ∀ t, t ∈ T ↔ t - L ∈ S) : (prt A S).map σ = prt A T := by
  apply le_antisymm
  · unfold prt; rw [Submodule.map_iSup]
    refine iSup_le fun t => ?_
    rw [Submodule.map_iSup]
    exact iSup_le fun ht => by rw [h]; exact le_prt (A := A) ((hST _).2 (by rwa [add_sub_cancel_right]))
  · refine prt_le fun t ht => ?_
    have := h (t - L)
    rw [sub_add_cancel] at this
    rw [← this]
    exact Submodule.map_mono (le_prt ((hST t).1 ht))

/-- a part of `Z` that is split by the complement: if `z = x + y`, `x ∈ prt S`, `y ∈ prt T`, and `z ∈ prt (S ∪ {t})` -/
theorem prt_split {A : ℤ → Submodule ℝ H} (hA : DirectSum.IsInternal A) {S T : Set ℤ} {R : Set ℤ} (hST : Disjoint S T) (hR : R ⊆ T) {z x y : H} (hz : z ∈ prt A (S ∪ R)) (hx : x ∈ prt A S)
    (hy : y ∈ prt A T) (e : z = x + y) : y ∈ prt A R := by
  rw [prt_union] at hz
  obtain ⟨x', hx', y', hy', e'⟩ := Submodule.mem_sup.1 hz
  have h1 : y - y' ∈ prt A S := by
    have : y - y' = x' - x := by rw [sub_eq_sub_iff_add_eq_add, add_comm y x, ← e, ← e', add_comm]
    rw [this]; exact sub_mem hx' hx
  have h2 : y - y' ∈ prt A T := sub_mem hy (prt_mono hR hy')
  have h3 := (Submodule.disjoint_def.1 (prt_disj hA hST)) _ h1 h2
  rw [sub_eq_zero.1 h3]; exact hy'

end Aux

theorem cutspaces : CUTSPACES := by
  intro H V _ _ _ _ A B h hA hB h1 h2
  have cA := prt_compl hA
  have cB := prt_compl hB
  let α : ℤ → H →ₗ[ℝ] H := fun s => (prt A (Set.Iio s)).subtype ∘ₗ Submodule.linearProjOfIsCompl _ _ (cA s)
  let β : ℤ → H →ₗ[ℝ] H := fun s => (prt B (Set.Ici s)).subtype ∘ₗ Submodule.linearProjOfIsCompl _ _ (cB s).symm
  have a1 : ∀ s, ∀ z ∈ prt A (Set.Iio s), α s z = z := fun s z hz => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left (cA s) ⟨z, hz⟩)
  have a2 : ∀ s, ∀ z ∈ prt A (Set.Ici s), α s z = 0 := fun s z hz => congrArg Subtype.val ((Submodule.linearProjOfIsCompl_apply_eq_zero_iff (cA s)).2 hz)
  have b1 : ∀ s, ∀ z ∈ prt B (Set.Ici s), β s z = z := fun s z hz => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left (cB s).symm ⟨z, hz⟩)
  have b2 : ∀ s, ∀ z ∈ prt B (Set.Iio s), β s z = 0 := fun s z hz => congrArg Subtype.val ((Submodule.linearProjOfIsCompl_apply_eq_zero_iff (cB s).symm).2 hz)
  have a3 : ∀ s z, α s z ∈ prt A (Set.Iio s) := fun s z => Subtype.prop _
  have b3 : ∀ s z, β s z ∈ prt B (Set.Ici s) := fun s z => Subtype.prop _
  have a4 : ∀ s z, z - α s z ∈ prt A (Set.Ici s) := fun s z => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (show z ∈ prt A (Set.Iio s) ⊔ prt A (Set.Ici s) by rw [(cA s).sup_eq_top]; trivial)
    rw [map_add, a1 s x hx, a2 s y hy, add_zero, add_sub_cancel_left]; exact hy
  have b4 : ∀ s z, z - β s z ∈ prt B (Set.Iio s) := fun s z => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (show z ∈ prt B (Set.Iio s) ⊔ prt B (Set.Ici s) by rw [(cB s).sup_eq_top]; trivial)
    rw [map_add, b2 s x hx, b1 s y hy, zero_add, add_sub_cancel_right]; exact hx
  have iBA : ∀ s, prt B (Set.Iio s) ≤ prt A (Set.Iio s) := fun s => prt_le fun T hT => (h1 T).trans (prt_mono fun t ht => lt_of_le_of_lt ht.2 hT)
  have iAB : ∀ s, prt A (Set.Ici s) ≤ prt B (Set.Ici s) := fun s => prt_le fun t ht => (h2 t).trans (prt_mono fun T hT => le_trans ht hT.1)
  -- `β` keeps `A_{<s}`, and `α` keeps `B_{≥s}`
  have ba : ∀ s, ∀ z ∈ prt A (Set.Iio s), β s z ∈ cutS A B s := fun s z hz => ⟨by have := sub_mem hz (iBA s (b4 s z)); rwa [sub_sub_cancel] at this, b3 s z⟩
  have ab : ∀ s, ∀ z ∈ prt B (Set.Ici s), α s z ∈ cutS A B s := fun s z hz => ⟨a3 s z, by have := sub_mem hz (iAB s (a4 s z)); rwa [sub_sub_cancel] at this⟩
  have hcomm : ∀ s, α s ∘ₗ β s = β s ∘ₗ α s := fun s => LinearMap.ext fun z => by
    change α s (β s z) = β s (α s z)
    have e1 : α s (β s z) = α s z - α s (z - β s z) := by rw [map_sub, sub_sub_cancel]
    have e2 : β s (α s z) = α s z - (α s z - β s (α s z)) := by rw [sub_sub_cancel]
    have e3 : α s (z - β s z) = z - β s z := a1 s _ (iBA s (b4 s z))
    have e4 : β s (z - α s z) = z - α s z := b1 s _ (iAB s (a4 s z))
    rw [map_sub] at e4
    rw [e1, e3]
    have : β s (α s z) = β s z - (z - α s z) := by rw [← e4, sub_sub_cancel]
    rw [this]; abel
  have hP : ∀ s z, (α s ∘ₗ β s) z ∈ cutS A B s ∧ z - (α s ∘ₗ β s) z ∈ prt B (Set.Iio s) ⊔ prt A (Set.Ici s) := fun s z => by
    refine ⟨ab s _ (b3 s z), Submodule.mem_sup.2 ⟨z - β s z, b4 s z, β s z - α s (β s z), a4 s _, ?_⟩⟩
    change _ = z - α s (β s z); abel
  have hsup : ∀ s, prt B (Set.Iio s) ⊔ cutS A B s = prt A (Set.Iio s) := fun s => by
    apply le_antisymm (sup_le (iBA s) inf_le_left)
    intro z hz
    exact Submodule.mem_sup.2 ⟨z - β s z, b4 s z, β s z, ba s z hz, by abel⟩
  have hdis : ∀ s, Disjoint (prt B (Set.Iio s)) (cutS A B s) := fun s => (cB s).disjoint.mono_right inf_le_right
  have hP0 : ∀ s, ∀ z ∈ prt B (Set.Iio s) ⊔ prt A (Set.Ici s), (α s ∘ₗ β s) z = 0 := fun s z hz => by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    change α s (β s (x + y)) = 0
    rw [map_add, b2 s x hx, b1 s y (iAB s hy), zero_add, a2 s y hy]
  have hP1 : ∀ s, ∀ z ∈ cutS A B s, (α s ∘ₗ β s) z = z := fun s z hz => by
    change α s (β s z) = z
    rw [b1 s z hz.2, a1 s z hz.1]
  have hcompl : ∀ s, IsCompl (cutS A B s) (prt B (Set.Iio s) ⊔ prt A (Set.Ici s)) := fun s => by
    refine ⟨Submodule.disjoint_def.2 fun z hz hz' => by rw [← hP1 s z hz, hP0 s z hz'], codisjoint_iff.2 (eq_top_iff.2 fun z _ => ?_)⟩
    exact Submodule.mem_sup.2 ⟨_, (hP s z).1, _, (hP s z).2, by abel⟩
  have hwin : ∀ s, cutS A B s ≤ prt A (Set.Icc (s - h) (s - 1)) := fun s z hz => by
    have hz2 : z ∈ prt A (Set.Ici (s - h)) := (prt_le (N := prt A (Set.Ici (s - h))) fun T hT => (h1 T).trans (prt_mono fun t ht => by
      have := ht.1; have h3 : s ≤ T := hT; change s - h ≤ t; linarith)) hz.2
    have hz3 : z ∈ prt A (Set.Iio (s - h) ∪ Set.Icc (s - h) (s - 1)) := prt_mono (fun t ht => by
      have h3 : t < s := ht
      rcases lt_or_ge t (s - h) with h4 | h4
      · exact Or.inl h4
      · exact Or.inr ⟨h4, by omega⟩) hz.1
    exact prt_split hA (S := Set.Iio (s - h)) (T := Set.Ici (s - h)) (Set.disjoint_left.2 fun _ h1 h2 => absurd (Set.mem_Iio.1 h1) (not_lt.2 (Set.mem_Ici.1 h2))) (R := Set.Icc (s - h) (s - 1)) (fun t ht => ht.1) hz3 (zero_mem _) hz2 (zero_add z).symm
  -- one step up and one step down
  have up1 : ∀ s, ∀ w ∈ cutS A B s, ∀ k : ℕ, β (s + k) w ∈ cutS A B (s + k) := fun s w hw k => ba _ _ (prt_mono (Set.Iio_subset_Iio (by omega)) hw.1)
  have dn1 : ∀ s, ∀ w ∈ cutS A B s, ∀ k : ℕ, α (s - k) w ∈ cutS A B (s - k) := fun s w hw k => ab _ _ (prt_mono (Set.Ici_subset_Ici.2 (by omega)) hw.2)
  have upP : ∀ s, ∀ w ∈ cutS A B s, (α (s + 1) ∘ₗ β (s + 1)) w = β (s + 1) w := fun s w hw => a1 _ _ (by have := up1 s w hw 1; rw [Nat.cast_one] at this; exact this.1)
  have dnP : ∀ s, ∀ w ∈ cutS A B s, (α (s - 1) ∘ₗ β (s - 1)) w = α (s - 1) w := fun s w hw => by
    rw [hcomm]; exact b1 _ _ (by have := dn1 s w hw 1; rw [Nat.cast_one] at this; exact this.2)
  have bb : ∀ s s' w, s ≤ s' → β s' (β s w) = β s' w := fun s s' w hs => by
    have : β s' (w - β s w) = 0 := b2 _ _ (prt_mono (Set.Iio_subset_Iio hs) (b4 s w))
    rw [map_sub, sub_eq_zero] at this; exact this.symm
  have aa : ∀ s s' w, s' ≤ s → α s' (α s w) = α s' w := fun s s' w hs => by
    have : α s' (w - α s w) = 0 := a2 _ _ (prt_mono (Set.Ici_subset_Ici.2 hs) (a4 s w))
    rw [map_sub, sub_eq_zero] at this; exact this.symm
  refine ⟨α, β, fun s => α s ∘ₗ β s, fun s => ⟨a1 s, a2 s, b1 s, b2 s⟩, fun s => ⟨iBA s, iAB s, hsup s, hdis s, hcompl s, hwin s, hP s, rfl, hcomm s, fun w hw => ⟨?_, ?_, fun k => ⟨?_, ?_⟩⟩⟩, ?_, ?_⟩
  · simp only; rw [upP s w hw, ← prt_single B s]
    refine prt_split hB (S := Set.Ici (s + 1)) (T := Set.Iio (s + 1)) (z := w) (x := β (s + 1) w) (Set.disjoint_left.2 fun _ h1 h2 => absurd (Set.mem_Iio.1 h2) (not_lt.2 (Set.mem_Ici.1 h1)))
      (fun t ht => by rw [Set.mem_singleton_iff] at ht; subst ht; exact Set.mem_Iio.2 (lt_add_one t)) (prt_mono (fun t ht => ?_) hw.2) (b3 _ _) (b4 _ _) (by abel)
    rcases eq_or_lt_of_le (show s ≤ t from ht) with h3 | h3
    · exact Or.inr h3.symm
    · exact Or.inl (show s + 1 ≤ t from h3)
  · simp only; rw [dnP s w hw, ← prt_single A (s - 1)]
    refine prt_split hA (S := Set.Iio (s - 1)) (T := Set.Ici (s - 1)) (z := w) (x := α (s - 1) w) (Set.disjoint_left.2 fun _ h1 h2 => absurd (Set.mem_Iio.1 h1) (not_lt.2 (Set.mem_Ici.1 h2)))
      (fun t ht => by rw [Set.mem_singleton_iff] at ht; subst ht; exact Set.mem_Ici.2 le_rfl) (prt_mono (fun t ht => ?_) hw.1) (a3 _ _) (a4 _ _) (by abel)
    have h3 : t < s := ht
    rcases eq_or_ne t (s - 1) with h4 | h4
    · exact Or.inr h4
    · exact Or.inl (show t < s - 1 by omega)
  · induction k with
    | zero => simp only [Nat.cast_zero, add_zero]; exact (b1 s w hw.2).symm
    | succ k ih =>
      change (α (s + k + 1) ∘ₗ β (s + k + 1)) (Nat.rec w (fun i u => (α (s + i + 1) ∘ₗ β (s + i + 1)) u) k) = _
      rw [ih, upP _ _ (up1 s w hw k), bb _ _ _ (by linarith), Nat.cast_succ, add_assoc]
  · induction k with
    | zero => simp only [Nat.cast_zero, sub_zero]; exact (a1 s w hw.1).symm
    | succ k ih =>
      change (α (s - k - 1) ∘ₗ β (s - k - 1)) (Nat.rec w (fun i u => (α (s - i - 1) ∘ₗ β (s - i - 1)) u) k) = _
      rw [ih, dnP _ _ (dn1 s w hw k), aa _ _ _ (by linarith), Nat.cast_succ, sub_sub]
  · intro L σ hσA hσB s
    have mA : (prt A (Set.Iio s)).map (σ : H →ₗ[ℝ] H) = prt A (Set.Iio (s + L)) := prt_map hσA _ _ fun t => by rw [Set.mem_Iio, Set.mem_Iio]; omega
    have mA' : (prt A (Set.Ici s)).map (σ : H →ₗ[ℝ] H) = prt A (Set.Ici (s + L)) := prt_map hσA _ _ fun t => by rw [Set.mem_Ici, Set.mem_Ici]; omega
    have mB : (prt B (Set.Iio s)).map (σ : H →ₗ[ℝ] H) = prt B (Set.Iio (s + L)) := prt_map hσB _ _ fun t => by rw [Set.mem_Iio, Set.mem_Iio]; omega
    have mB' : (prt B (Set.Ici s)).map (σ : H →ₗ[ℝ] H) = prt B (Set.Ici (s + L)) := prt_map hσB _ _ fun t => by rw [Set.mem_Ici, Set.mem_Ici]; omega
    have mV : (cutS A B s).map (σ : H →ₗ[ℝ] H) = cutS A B (s + L) := by
      unfold cutS; rw [Submodule.map_inf _ σ.injective, mA, mB']
    refine ⟨mV, fun z => ?_⟩
    have e : σ z = σ ((α s ∘ₗ β s) z) + σ (z - (α s ∘ₗ β s) z) := by rw [← map_add, add_sub_cancel]
    have e1 : (α (s + L) ∘ₗ β (s + L)) (σ ((α s ∘ₗ β s) z)) = σ ((α s ∘ₗ β s) z) := hP1 (s + L) _ (by rw [← mV]; exact Submodule.mem_map_of_mem (hP s z).1)
    have e2 : (α (s + L) ∘ₗ β (s + L)) (σ (z - (α s ∘ₗ β s) z)) = 0 := hP0 (s + L) _ (by rw [← mB, ← mA', ← Submodule.map_sup]; exact Submodule.mem_map_of_mem (hP s z).2)
    change (α (s + L) ∘ₗ β (s + L)) (σ z) = σ ((α s ∘ₗ β s) z)
    rw [e, map_add, e1, e2, add_zero]
  · exact fun ϱ s hinj => hinj.mono (hwin s)

end P12

section P2

open F1 F16 F18 F74 L85Cyc

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

set_option linter.unusedSectionVars false

/-- `⟨R, S₁⟩`, as the composites of the two maps of the vertices -/
noncomputable def RSgrp (Q : CoxFactor) : Submonoid (Function.End (CPFVtx Q.B)) := Submonoid.closure {(Rx Q.chi : Function.End (CPFVtx Q.B)), Sx Q.chi}

/-- **Remark after Theorem 7.3.** The factors `(a, k)`, `k ∈ J a`, of `W` are copies of one coloured group `Q a`, and `T` is the permutation `p` of equal factors followed by
automorphisms `F ∘ w` of the complexes of the factors, with `F ∈ ⟨R, S₁⟩` and `w` in the group of the factor. Then for each factor, in a cycle of length `r` of `p`, the map `T^r` has the
form `F ∘ u` on the complex of this factor, with `F ∈ ⟨R, S₁⟩` and `u` in its group. So, if `T` is an automorphism of `CPF(W)`, the orbit complex is pure and Cohen-Macaulay over `ℤ`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: By induction on n, T^n maps the factor k to the factor p^n(k) by a map F u with F in the group that R and
S_1 generate and u in the group of the factor; one uses that F commutes with the group. For n = r, the length of the
cycle of k, the factor is mapped to itself. This is the hypothesis of the theorem on permuted factors, which gives
that the orbit complex is pure and Cohen-Macaulay over Z.

Fidelity: The factors are grouped into classes of equal coloured groups, and T permutes the factors of each class. -/
def PERMREM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Blocks cs χ)
    (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Function.End (CPFVtx (D.Q a).B)) (w : ∀ a, D.J a → (D.Q a).G) (T : CPFVtx B → CPFVtx B),
    (∀ a k, F a k ∈ RSgrp (D.Q a)) →
    (∀ a k, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi), T (D.emb a k v) = D.emb a (p a k) (F a (p a k) (act (D.Q a).cs (w a (p a k)) v))) →
    (∀ a k, ∃ G ∈ RSgrp (D.Q a), ∃ u : (D.Q a).G, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi),
      T^[Function.minimalPeriod (p a) k] (D.emb a k v) = D.emb a k (G (act (D.Q a).cs u v))) ∧
    (Set.BijOn T ↑(verts (cpf cs χ)) ↑(verts (cpf cs χ)) → (∀ s ⊆ verts (cpf cs χ), (s ∈ cpf cs χ ↔ s.image T ∈ cpf cs χ)) →
      IsPure (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T))

/-- **Section 9.3.** A height function determines the Coxeter element: if two orders `l`, `l'` of the simple reflections have a common height function, then their products are equal.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Induction on the length of the first order l. Let a be its first element, and let l' = p a q. If x is in p
and is joined to a in the diagram, then the height function of l says that the height of x is greater than that of a,
and the one of l' says the opposite. So no element of p is joined to a, and the reflection of a commutes with all
reflections of p. So the reflection of a can be moved to the front of the product of l'. The remaining orders have the
same height function, and the induction applies.

Fidelity: The group can be infinite or reducible here. An order is a list in which each node occurs once. -/
def HEIGHT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] (cs : CoxeterSystem M W) (l l' : List B), (∀ i, i ∈ l) → l.Nodup → (∀ i, i ∈ l') → l'.Nodup →
    ∀ ξ : B → ℤ, FTACY.HeightOf M l ξ → FTACY.HeightOf M l' ξ → (l.map cs.simple).prod = (l'.map cs.simple).prod

/-- **Section 6.2.** `Y` is a flat: the set of the common fixed points of a set `D` of reflections. `W_Y`, the group of the elements that fix `Y` pointwise, is generated by reflections,
and `Y` is the set of its fixed points.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The elements that fix the set Y pointwise form a group that is generated by the reflections in it, by the
theorem on stabilisers in a finite reflection group. The reflections in D are in this group, so a point that is fixed
by the group is fixed by D, and it is in Y. The other inclusion is clear.

Fidelity: Y is given as the common fixed space of a set D of reflections. W can be reducible. -/
def FLATFIX : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (D : Set W), (∀ t ∈ D, ∃ r, F9.IsPosRootOf cs t r) →
    ∀ Y : Set (B →₀ ℝ), Y = {x | ∀ t ∈ D, F16.CoxeterSystem.geometricRepresentation cs t x = x} →
      ∃ WY : Subgroup W, (∀ g, g ∈ WY ↔ ∀ y ∈ Y, F16.CoxeterSystem.geometricRepresentation cs g y = y) ∧
        WY = Subgroup.closure {t | t ∈ WY ∧ ∃ r, F9.IsPosRootOf cs t r} ∧ Y = {x | ∀ g ∈ WY, F16.CoxeterSystem.geometricRepresentation cs g x = x}

/-- **Section 5.1.** The complex `CPF(W)` has `|W| Cat(W)` facets, where `Cat(W)` is the number of clusters.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Each facet of the complex is the set of the vertices over a cluster f with one element u of W. The facet
determines f, because f is the set of its labels. It determines u, because the vectors of a facet are a basis of V. So
the facets correspond to the pairs (f, u).

Fidelity: Cat(W) is defined here as the number of clusters. The product formula for this number is not part of the
statement. -/
def NUMF : Prop := ∀ Q : CoxFactor, (facets (cpf Q.cs Q.chi)).card = Nat.card Q.G * FANCOUNT.Cat Q.chi

theorem rs_vert (Q : CoxFactor) {F : Function.End (CPFVtx Q.B)} (hF : F ∈ RSgrp Q) : ∀ v ∈ verts (cpf Q.cs Q.chi), F v ∈ verts (cpf Q.cs Q.chi) := by
  unfold RSgrp at hF
  induction hF using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun v hv => F47.OptApi.rx_mem_verts _ _ hv
    · exact fun v hv => F52.Shared.sx_mem_verts Q hv
  | one => exact fun v hv => hv
  | mul x y _ _ h1 h2 => exact fun v hv => h1 _ (h2 v hv)

theorem rs_act (Q : CoxFactor) {F : Function.End (CPFVtx Q.B)} (hF : F ∈ RSgrp Q) (u : Q.G) : ∀ v ∈ verts (cpf Q.cs Q.chi), F (act Q.cs u v) = act Q.cs u (F v) := by
  unfold RSgrp at hF
  induction hF using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun v hv => F52.Shared.rx_act Q u hv
    · exact fun v hv => F52.Shared.sx_act Q u hv
  | one => exact fun v _ => rfl
  | mul x y _ hy h1 h2 =>
    intro v hv
    change x (y (act Q.cs u v)) = act Q.cs u (x (y v))
    rw [h2 v hv, h1 _ (rs_vert Q hy v hv)]

theorem permrem : PERMREM := by
  intro B W _ _ M _ _ cs χ D p F w T hF hT
  have it : ∀ a k (n : ℕ), ∃ G ∈ RSgrp (D.Q a), ∃ u : (D.Q a).G, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi), T^[n] (D.emb a k v) = D.emb a ((p a)^[n] k) (G (act (D.Q a).cs u v)) := by
    intro a k n
    induction n with
    | zero => exact ⟨1, one_mem _, 1, fun v _ => by rw [F52.Shared.act_one]; rfl⟩
    | succ n ih =>
      obtain ⟨G, hG, u, h⟩ := ih
      have k' := (p a)^[n] k
      refine ⟨F a (p a ((p a)^[n] k)) * G, mul_mem (hF _ _) hG, w a (p a ((p a)^[n] k)) * u, fun v hv => ?_⟩
      have hv' := F44.Vert.act_mem_verts (D.Q a).cs (D.Q a).chi u hv
      rw [Function.iterate_succ_apply', h v hv, hT a _ _ (rs_vert _ hG _ hv'), Function.iterate_succ_apply', F52.Shared.act_mul, ← rs_act _ hG _ _ hv']
      rfl
  have h1 : ∀ a k, ∃ G ∈ RSgrp (D.Q a), ∃ u : (D.Q a).G, ∀ v ∈ verts (cpf (D.Q a).cs (D.Q a).chi),
      T^[Function.minimalPeriod (p a) k] (D.emb a k v) = D.emb a k (G (act (D.Q a).cs u v)) := fun a k => by
    obtain ⟨G, hG, u, h⟩ := it a k (Function.minimalPeriod (p a) k)
    rw [Function.iterate_minimalPeriod] at h
    exact ⟨G, hG, u, h⟩
  refine ⟨h1, fun hB hS => ?_⟩
  let π : Equiv.Perm (Σ a, D.J a) := Equiv.sigmaCongrRight p
  have hπ : ∀ (a) (k : D.J a) (n : ℕ), π^[n] ⟨a, k⟩ = ⟨a, (p a)^[n] k⟩ := fun a k n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  refine FANPERM.unitProof_FANPERM B W M cs χ D T π hB hS (fun i v hv => ?_) fun i => ?_
  · obtain ⟨a, k⟩ := i
    exact ⟨_, rs_vert _ (hF a (p a k)) _ (F44.Vert.act_mem_verts (D.Q a).cs (D.Q a).chi (w a (p a k)) hv), hT a k v hv⟩
  · obtain ⟨a, k⟩ := i
    have hm : Function.minimalPeriod π ⟨a, k⟩ = Function.minimalPeriod (p a) k := by
      refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [hπ]
      constructor
      · intro h; simpa using h
      · intro h; rw [h]
    obtain ⟨G, hG, u, h⟩ := h1 a k
    exact ⟨0, G, hG, u, fun v hv => by rw [hm]; exact h v hv⟩

theorem height : HEIGHT := by
  intro B W _ M _ cs l l' hl hn hl' hn' ξ hξ hξ'
  have key : ∀ l l' : List B, l.Nodup → l'.Nodup → (∀ i, i ∈ l ↔ i ∈ l') → FTACY.HeightOf M l ξ → FTACY.HeightOf M l' ξ → (l.map cs.simple).prod = (l'.map cs.simple).prod := by
    intro l
    induction l with
    | nil =>
      intro l' _ _ h _ _
      cases l' with
      | nil => rfl
      | cons b l' => exact absurd ((h b).2 (List.mem_cons_self)) (List.not_mem_nil)
    | cons a t ih =>
      intro l' hn hn' h hh hh'
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ((h a).1 List.mem_cons_self)
      have hat : a ∉ t := (List.nodup_cons.1 hn).1
      have hpq := List.nodup_middle.1 hn'
      have hc : ∀ x ∈ p, Commute (cs.simple x) (cs.simple a) := by
        intro x hx
        have hxa : x ≠ a := fun e => (List.nodup_cons.1 hpq).1 (List.mem_append_left _ (e ▸ hx))
        have hxt : x ∈ t := (List.mem_cons.1 ((h x).2 (List.mem_append_left _ hx))).resolve_left hxa
        have h1 := (List.pairwise_cons.1 hh).1 x hxt
        have h2 := (List.pairwise_append.1 hh').2.2 x hx a List.mem_cons_self
        have hna : ¬ (coxeterGraph M).Adj x a := fun hadj => by have := h1 hadj.symm; have := h2 hadj; omega
        have hM : M x a = 2 := by
          by_contra h3
          exact hna ⟨hxa, Or.inl h3⟩
        have h4 : (cs.simple x * cs.simple a) ^ 2 = 1 := by have := cs.simple_mul_simple_pow x a; rwa [hM] at this
        have h5 : cs.simple x * cs.simple a * (cs.simple x * cs.simple a) = 1 := by rw [← pow_two]; exact h4
        have h6 := eq_inv_of_mul_eq_one_left h5
        rw [mul_inv_rev, cs.inv_simple, cs.inv_simple] at h6
        exact h6
      have hc' : Commute (p.map cs.simple).prod (cs.simple a) := Commute.list_prod_left _ _ fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hc x hx
      have hr := ih (p ++ q) (List.nodup_cons.1 hn).2 (List.nodup_cons.1 hpq).2 (fun i => by
        have h1 := h i
        rw [List.mem_cons, List.mem_append, List.mem_cons] at h1
        rw [List.mem_append]
        constructor
        · intro hi
          rcases h1.1 (Or.inr hi) with h2 | h2 | h2
          · exact Or.inl h2
          · exact absurd (h2 ▸ hi) hat
          · exact Or.inr h2
        · intro hi
          refine (h1.2 (hi.imp id Or.inr)).resolve_left fun e => (List.nodup_cons.1 hpq).1 (List.mem_append.2 (e ▸ hi))) (List.pairwise_cons.1 hh).2 (by
        have h1 := List.pairwise_append.1 hh'
        exact List.pairwise_append.2 ⟨h1.1, (List.pairwise_cons.1 h1.2.1).2, fun x hx y hy => h1.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩)
      rw [List.map_cons, List.prod_cons, hr, List.map_append, List.prod_append, List.map_append, List.prod_append, List.map_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, hc'.eq]
  exact key l l' hn hn' (fun i => ⟨fun _ => hl' i, fun _ => hl i⟩) hξ hξ'

/-- the pointwise stabilizer of a set is generated by the reflections in it: -/
theorem stab_gen {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (Y : Set (B →₀ ℝ)) :
    {g : W | ∀ x ∈ Y, F16.CoxeterSystem.geometricRepresentation cs g x = x} =
      (Subgroup.closure {t : W | (∃ r, F9.IsPosRootOf cs t r) ∧ ∀ x ∈ Y, F16.CoxeterSystem.geometricRepresentation cs t x = x} : Set W) := by
  obtain ⟨act1, st⟩ := W2.unitProof_W2 B W M cs
  have e : {t : W | ∃ r ∈ F16.roots cs, F16.IsRootReflection cs r t ∧ ∀ x ∈ Y, W2.formP M r x = 0} =
      {t : W | (∃ r, F9.IsPosRootOf cs t r) ∧ ∀ x ∈ Y, F16.CoxeterSystem.geometricRepresentation cs t x = x} := by
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, hrt, h0⟩
      obtain ⟨p, hp, -⟩ := (F9.Glue.rootReflection_bijective cs).2 t (by obtain ⟨w, i, -, h⟩ := hrt; exact ⟨w, i, h⟩)
      exact ⟨⟨p, hp⟩, fun x hx => by rw [act1 r t hr hrt x, h0 x hx, zero_smul, sub_zero]⟩
    · rintro ⟨⟨r, hr⟩, h⟩
      refine ⟨r, hr.1.1, hr.2, fun x hx => ?_⟩
      have h1 := h x hx
      rw [act1 r t hr.1.1 hr.2 x] at h1
      exact (smul_eq_zero.mp (sub_eq_self.mp h1)).resolve_right (F16.Glue.root_ne_zero cs hr.1.1)
  ext g
  have h := st Y g
  rw [e] at h
  exact h

theorem flatfix : FLATFIX := by
  intro B W _ M _ _ cs D hD Y hY
  have h := stab_gen cs Y
  refine ⟨Subgroup.closure {t : W | (∃ r, F9.IsPosRootOf cs t r) ∧ ∀ x ∈ Y, F16.CoxeterSystem.geometricRepresentation cs t x = x}, ?_, ?_, ?_⟩
  · intro g
    rw [← SetLike.mem_coe, ← h]; rfl
  · congr 1
    ext t
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← SetLike.mem_coe, ← h]
    exact and_comm
  · ext x
    constructor
    · intro hx g hg
      rw [← SetLike.mem_coe, ← h] at hg
      exact hg x hx
    · intro hx
      rw [hY]
      intro t ht
      refine hx t (Subgroup.subset_closure ⟨hD t ht, fun y hy => ?_⟩)
      rw [hY] at hy
      exact hy t ht

theorem numf : NUMF := by
  intro Q
  classical
  let : Fintype Q.G := Fintype.ofFinite _
  have hcat : FANCOUNT.Cat Q.chi = ((gammaC Q.chi).filter fun f => f.card = Fintype.card Q.B).card := by
    unfold FANCOUNT.Cat
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun C => by rw [F76.OneSheet.isCluster_iff Q.cs Q.chi C, Finset.mem_filter])
  have h : facets (cpf Q.cs Q.chi) =
      (((gammaC Q.chi).filter fun f => f.card = Fintype.card Q.B) ×ˢ (Finset.univ : Finset Q.G)).image fun p => F60.Ridge.FF Q.cs Q.chi p.1 p.2 := by
    ext s
    rw [F60.Ridge.facet_iff, Finset.mem_image]
    constructor
    · rintro ⟨f, hf, hc, u, rfl⟩
      exact ⟨(f, u), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hf, hc⟩, Finset.mem_univ _⟩, rfl⟩
    · rintro ⟨⟨f, u⟩, hp, rfl⟩
      obtain ⟨hf, hc⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
      exact ⟨f, hf, hc, u, rfl⟩
  rw [h, hcat, Finset.card_image_of_injOn, Finset.card_product, mul_comm, Nat.card_eq_fintype_card, Finset.card_univ]
  rintro ⟨f, u⟩ hp ⟨f', u'⟩ - hff
  have h1 := F60.Ridge.FF_inj_f Q.cs Q.chi hff
  dsimp only at h1 hff
  subst h1
  obtain ⟨hf, hc⟩ := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
  exact Prod.ext rfl (F60.Ridge.FF_inj_u Q.cs Q.chi (F60.cluster_stab Q.cs Q.chi f hf hc).1 hff)

/-- **Sections 6.2, 7.1 and 8.** (1) A face of `CPF(W)` has at most one vertex over each label. (2) The case `j = 0` of Theorem D: a face `τ` satisfies `w(τ) = τ` if and only if it is a face of
`CPF(W)_Y` for `Y = ker(w - 1)`, that is, all its points are fixed by `w`. (3) If `wY ⊆ Y`, then each `F ∘ w` with `F ∈ ⟨R, S₁⟩` maps faces of `CPF(W)_Y` to faces of `CPF(W)_Y`.

Source: a step for Question 13.4 of the paper "Cluster parking functions and the doubled cluster fan": facts on the
faces that are used for the orbit complexes with j = 0.

Hand proof: (1) A face has the form of a set of vertices over the labels of a set of compatible labels, all with one
element g of W. So the label determines the vertex.

(2) Let w(tau) = tau for a face tau. The action of w keeps the label of a vertex, so by (1) it fixes each vertex of
tau, and the points are fixed by w. The converse is clear, because w keeps the label and fixes the point.

(3) R and S_1 are automorphisms of the complex. Each of them keeps the point of a vertex or changes its sign, so the
points stay in the subspace Y. The same holds for products. The element w maps faces to faces, and it keeps Y by the
hypothesis.

Fidelity: In (3) only w Y contained in Y is assumed, and Y is any real subspace. The case j = 0 is the identity among
the powers of R. -/
def FACES : Prop :=
  ∀ Q : CoxFactor, (∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v') ∧
    (∀ w : Q.G, ∀ s ∈ cpf Q.cs Q.chi, (s.image (act Q.cs w) = s ↔ ∀ v ∈ s, v.pt ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w - 1))) ∧
    ∀ (Y : Submodule ℝ (Q.B →₀ ℝ)) (w : Q.G), (∀ y ∈ Y, F16.CoxeterSystem.geometricRepresentation Q.cs w y ∈ Y) → ∀ F ∈ RSgrp Q, ∀ s ∈ cpf Q.cs Q.chi, (∀ v ∈ s, v.pt ∈ Y) →
      s.image (fun v => F (act Q.cs w v)) ∈ cpf Q.cs Q.chi ∧ ∀ v ∈ s.image (fun v => F (act Q.cs w v)), v.pt ∈ Y

theorem faces : FACES := by
  intro Q
  have inj : ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v' := fun s hs v hv v' hv' h => F16.CpfApi.cpf_root_injOn Q.cs Q.chi s hs v hv v' hv' h
  have vs : ∀ s ∈ cpf Q.cs Q.chi, ∀ v ∈ s, v ∈ verts (cpf Q.cs Q.chi) := fun s hs v hv => HXL85CYC.vert_of' Q.cs Q.chi hs hv
  refine ⟨inj, fun w s hs => ⟨fun h v hv => ?_, fun h => ?_⟩, fun Y w hw F hF => ?_⟩
  · have h1 : act Q.cs w v ∈ s := by rw [← h]; exact Finset.mem_image_of_mem _ hv
    have h2 := inj s hs _ h1 v hv rfl
    have h3 := congrArg CPFVtx.pt h2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact h3
  · have h1 : ∀ v ∈ s, act Q.cs w v = v := fun v hv => by
      have := h v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
      exact congrArg (CPFVtx.mk v.root) this
    ext v
    rw [Finset.mem_image]
    exact ⟨fun ⟨a, ha, e⟩ => by rw [h1 a ha] at e; exact e ▸ ha, fun hv => ⟨v, hv, h1 v hv⟩⟩
  · have step : ∀ s ∈ cpf Q.cs Q.chi, (∀ v ∈ s, v.pt ∈ Y) → s.image F ∈ cpf Q.cs Q.chi ∧ ∀ v ∈ s.image F, v.pt ∈ Y := by
      unfold RSgrp at hF
      induction hF using Submonoid.closure_induction with
      | mem x hx =>
        intro s hs hY
        rcases hx with rfl | rfl
        · refine ⟨((F52.Shared.rx_isSimpAut Q).2 s (vs s hs)).1 hs, fun v hv => ?_⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
          rw [(F44.rx_eq Q.cs Q.chi (F52.Shared.l1_44 Q) u (vs s hs u hu)).1]
          dsimp only
          split_ifs
          · exact Y.neg_mem (hY u hu)
          · exact hY u hu
        · refine ⟨((F52.Shared.fx_isSimpAut Q Refl.S).2 s (vs s hs)).1 hs, fun v hv => ?_⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
          rw [F44.sx_eq Q.cs Q.chi u (vs s hs u hu)]
          dsimp only
          split_ifs
          · exact hY u hu
          · exact Y.neg_mem (hY u hu)
      | one => intro s hs hY; rw [show ((1 : Function.End (CPFVtx Q.B)) : CPFVtx Q.B → CPFVtx Q.B) = id from rfl, Finset.image_id]; exact ⟨hs, hY⟩
      | mul x y _ _ h1 h2 =>
        intro s hs hY
        obtain ⟨a, b⟩ := h2 s hs hY
        have := h1 _ a b
        have e : s.image (x * y) = (s.image y).image x := by
          ext v
          constructor
          · intro h; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h; exact Finset.mem_image_of_mem x (Finset.mem_image_of_mem y hu)
          · intro h; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht; exact Finset.mem_image_of_mem (x * y) hu
        rw [e]; exact this
    intro s hs hY
    have ha := F16.CpfApi.act_mem_cpf Q.cs Q.chi s hs w
    have := step (s.image (act Q.cs w)) ha (fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv; exact hw _ (hY u hu))
    have e : s.image (fun v => F (act Q.cs w v)) = (s.image (act Q.cs w)).image F := by
      ext v
      constructor
      · intro h; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h; exact Finset.mem_image_of_mem F (Finset.mem_image_of_mem (act Q.cs w) hu)
      · intro h; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht; exact Finset.mem_image_of_mem (fun v => F (act Q.cs w v)) hu
    rw [e]; exact this

end P2

section P1

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `R` and `S₁` generate a dihedral group of order `2N`, `N ≥ 3`, with `S₂ = R⁻¹ S₁`: `R` has the order `N`, `S₁` is an involution and not a power of `R`; the elements that are not powers
of `R` are the reflections `R^k S₁`; `R^l S₁ R^(-l) = R^(2l) S₁` and `R^l S₂ R^(-l) = R^(2l-1) S₁`; each reflection is conjugate to `S₁` or to `S₂`; and `S₁`, `S₂` are conjugate to each
other exactly when `N` is odd. So the reflections form one conjugacy class for `N` odd and two for `N` even. -/
def IsDih {G : Type*} [Group G] (N : ℕ) (R S₁ S₂ : G) : Prop :=
  orderOf R = N ∧ S₁ * S₁ = 1 ∧ S₂ = R⁻¹ * S₁ ∧ S₁ ∉ Subgroup.zpowers R ∧
  Nonempty (DihedralGroup N ≃* Subgroup.closure ({R, S₁} : Set G)) ∧ Nat.card (Subgroup.closure ({R, S₁} : Set G)) = 2 * N ∧
  (∀ g ∈ Subgroup.closure ({R, S₁} : Set G), g ∉ Subgroup.zpowers R → ∃ k : ℤ, g = R ^ k * S₁) ∧
  (∀ l : ℤ, R ^ l * S₁ * R ^ (-l) = R ^ (2 * l) * S₁ ∧ R ^ l * S₂ * R ^ (-l) = R ^ (2 * l - 1) * S₁) ∧
  (∀ k : ℤ, ∃ g ∈ Subgroup.closure ({R, S₁} : Set G), g * (R ^ k * S₁) * g⁻¹ = S₁ ∨ g * (R ^ k * S₁) * g⁻¹ = S₂) ∧
  ((∃ g ∈ Subgroup.closure ({R, S₁} : Set G), g * S₁ * g⁻¹ = S₂) ↔ Odd N)

theorem isDih_of {G : Type*} [Group G] {N : ℕ} (hN : 3 ≤ N) {R S : G} (hR : orderOf R = N) (hS : S * S = 1) (hRS : R * S * R = S) :
    IsDih N R S (R⁻¹ * S) := by
  have : NeZero N := ⟨by omega⟩
  have hSi : S⁻¹ = S := inv_eq_of_mul_eq_one_left hS
  have hc1 : S * R * S⁻¹ = R⁻¹ := by
    rw [hSi]; refine eq_inv_of_mul_eq_one_left ?_
    calc S * R * S * R = S * (R * S * R) := by group
      _ = 1 := by rw [hRS, hS]
  have hc : ∀ k : ℤ, S * R ^ k = R ^ (-k) * S := by
    intro k
    have : S * R ^ k * S⁻¹ = R ^ (-k) := by
      rw [← conj_zpow, hc1, inv_zpow, zpow_neg]
    rw [← this]; group
  have h1 : S ∉ Subgroup.zpowers R := by
    rintro ⟨k, hk⟩
    have h2 : R * S = S * R := by rw [← hk]; change R * R ^ k = R ^ k * R; group
    have h3 : R ^ 2 = 1 := by
      have : R * S * R = R ^ 2 * S := by rw [mul_assoc, ← h2, ← mul_assoc, pow_two]
      rw [this] at hRS
      exact mul_eq_right.1 hRS
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hR] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hRN : R ^ N = 1 := by rw [← hR]; exact pow_orderOf_eq_one R
  have hRm : R ∈ Subgroup.closure ({R, S} : Set G) := Subgroup.subset_closure (by simp)
  have hSm : S ∈ Subgroup.closure ({R, S} : Set G) := Subgroup.subset_closure (by simp)
  have hel : ∀ g ∈ Subgroup.closure ({R, S} : Set G), (∃ k : ℤ, g = R ^ k) ∨ ∃ k : ℤ, g = R ^ k * S := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Or.inl ⟨1, by simp⟩
      · exact Or.inr ⟨0, by simp⟩
    | one => exact Or.inl ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a + b, by rw [zpow_add]⟩
      · exact Or.inr ⟨a + b, by rw [zpow_add, mul_assoc]⟩
      · exact Or.inr ⟨a - b, by rw [mul_assoc, hc, ← mul_assoc, ← zpow_add]; rfl⟩
      · exact Or.inl ⟨a - b, by rw [mul_assoc, ← mul_assoc S, hc, mul_assoc, hS, mul_one, ← zpow_add]; rfl⟩
    | inv x _ hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨-a, by rw [zpow_neg]⟩
      · exact Or.inr ⟨a, by rw [mul_inv_rev, hSi, ← zpow_neg, hc, neg_neg]⟩
  have hdS : ∀ l : ℤ, R ^ l * S * R ^ (-l) = R ^ (2 * l) * S := by
    intro l; rw [mul_assoc, hc, neg_neg, ← mul_assoc, ← zpow_add]; congr 2; ring
  have hdS2 : ∀ l : ℤ, R ^ l * (R⁻¹ * S) * R ^ (-l) = R ^ (2 * l - 1) * S := by
    intro l; rw [mul_assoc, mul_assoc, hc, neg_neg, ← mul_assoc, ← mul_assoc, ← zpow_neg_one, ← zpow_add, ← zpow_add]; congr 2; ring
  -- the isomorphism with the dihedral group
  let f : DihedralGroup N →* G := JV134.dlift (R := R) (S := S) hRN hS hRS
  have hfr : ∀ i : ZMod N, f (.r i) = R ^ i.val := fun i => rfl
  have hfs : ∀ i : ZMod N, f (.sr i) = S * R ^ i.val := fun i => rfl
  have hfi : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · rw [hfr] at h
      have h2 := orderOf_dvd_of_pow_eq_one h
      rw [hR] at h2
      have h3 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).1 h3]; rfl
    · rw [hfs] at h
      refine absurd ?_ h1
      rw [eq_inv_of_mul_eq_one_left h]
      exact inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers R) _)
  have hrange : f.range = Subgroup.closure ({R, S} : Set G) := by
    apply le_antisymm
    · rintro _ ⟨(i | i), rfl⟩
      · rw [hfr]; exact pow_mem hRm _
      · rw [hfs]; exact mul_mem hSm (pow_mem hRm _)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · refine ⟨.r 1, ?_⟩
        rw [hfr, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
      · refine ⟨.sr 0, ?_⟩
        rw [hfs, ZMod.val_zero, pow_zero, mul_one]
  have e : DihedralGroup N ≃* Subgroup.closure ({R, S} : Set G) := (MonoidHom.ofInjective hfi).trans (MulEquiv.subgroupCongr hrange)
  refine ⟨hR, hS, rfl, h1, ⟨e⟩, ?_, ?_, fun l => ⟨hdS l, hdS2 l⟩, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  · intro g hg hg'
    rcases hel g hg with ⟨k, rfl⟩ | h
    · exact absurd ⟨k, rfl⟩ hg'
    · exact h
  · intro k
    have hcj : ∀ l : ℤ, R ^ l * (R ^ k * S) * (R ^ l)⁻¹ = R ^ (2 * l + k) * S := by
      intro l; rw [← zpow_neg, mul_assoc, mul_assoc, hc, neg_neg, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]; congr 2; ring
    rcases Int.even_or_odd' k with ⟨l, hl | hl⟩
    · refine ⟨R ^ (-l), zpow_mem hRm _, Or.inl ?_⟩
      rw [hcj, hl, show 2 * -l + 2 * l = 0 by ring, zpow_zero, one_mul]
    · refine ⟨R ^ (-l - 1), zpow_mem hRm _, Or.inr ?_⟩
      rw [hcj, hl, show 2 * (-l - 1) + (2 * l + 1) = -1 by ring, zpow_neg_one]
  · constructor
    · rintro ⟨g, hg, h⟩
      have key : ∀ l : ℤ, R ^ (2 * l) * S = R⁻¹ * S → Odd N := by
        intro l hl
        have h2 : R ^ (2 * l + 1) = 1 := by
          rw [zpow_add, zpow_one, mul_right_cancel hl, inv_mul_cancel]
        have h3 : (N : ℤ) ∣ 2 * l + 1 := by rw [← hR]; exact orderOf_dvd_iff_zpow_eq_one.2 h2
        have h4 : Odd (N : ℤ) := by
          rcases h3 with ⟨c, hc'⟩
          have : Odd ((N : ℤ) * c) := ⟨l, by rw [← hc']⟩
          exact (Int.odd_mul.1 this).1
        exact_mod_cast h4
      rcases hel g hg with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact key a (by rw [← hdS, zpow_neg]; exact h)
      · refine key a ?_
        rw [← hdS, zpow_neg, ← h, mul_inv_rev, hSi]
        calc R ^ a * S * (R ^ a)⁻¹ = R ^ a * (S * S) * S * (R ^ a)⁻¹ := by rw [hS]; group
          _ = _ := by group
    · rintro ⟨a, ha⟩
      refine ⟨R ^ (a : ℤ), zpow_mem hRm _, ?_⟩
      rw [← zpow_neg, hdS]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      have : R ^ (2 * a + 1) = 1 := by rw [← ha]; exact hRN
      rw [← this, pow_succ, ← zpow_natCast]; push_cast; rfl

/-- **Text after Theorem 6.3, and Section 1.** `R`, `S₁`, `S₂` as permutations of the vertices of `CPF(W)`: `R` has the order `h + 2`, and `⟨R, S₁⟩` is dihedral of order `2(h + 2)`; it
commutes with `W`; and the orbit complex of each `R^k S₁ ∘ w` is isomorphic to that of `S₁ ∘ w` or to that of `S₂ ∘ w`.

Source: the paper "Cluster parking functions and the doubled cluster fan", Lemma 5.14 for m = 1, with the text on the
group that R and S_1 generate; also Lemma 2.12 of the geometry paper "Convex polytopes and cluster stability spaces
from doubled cluster fans".

Hand proof: On the vertices R^(h+2) = 1, and h+2 is the least exponent with this property. Also S_1^2 = 1 and R S_1 R
= S_1. So R and S_1 generate a dihedral group of order 2(h+2), and S_2 = R^(-1) S_1 = S_1 R. The maps R and S_1
commute with each element of W, so all elements of the group do.

For all integers k and l we have R^l (R^k S_1) = (R^(2l+k) S_1) R^l. For k even take l = -k/2. Then R^l carries R^k
S_1 w to S_1 w. For k odd take l = -(k+1)/2. Then it carries R^k S_1 w to R^(-1) S_1 w = S_2 w. As R^l is an
automorphism of the complex that commutes with w, the orbit complexes are isomorphic.

Fidelity: The maps are permutations of the vertices. The order of the group is part of the statement. The last clause,
on the orbit complexes of R^k S_1 w, is the reduction to the two reflections S_1 and S_2, and it is for every w in W. -/
def DIH1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ R S₁ S₂ : Equiv.Perm {v // v ∈ verts (cpf cs χ)},
      (∀ v, (R v).1 = Rx χ v.1) ∧ (∀ v, (S₁ v).1 = Sx χ v.1) ∧ (∀ v, (S₂ v).1 = SRx χ v.1) ∧
      IsDih (χ.order + 2) R S₁ S₂ ∧
      ∀ w : W, ∃ hw : ∀ v ∈ verts (cpf cs χ), act cs w v ∈ verts (cpf cs χ),
        (∀ F ∈ Subgroup.closure ({R, S₁} : Set (Equiv.Perm {v // v ∈ verts (cpf cs χ)})), ∀ v, (F ⟨act cs w v.1, hw v.1 v.2⟩).1 = act cs w (F v).1) ∧
        ∀ (k : ℤ) (T : CPFVtx B → CPFVtx B), (∀ v (hv : v ∈ verts (cpf cs χ)), T v = ((R ^ k * S₁) ⟨act cs w v, hw v hv⟩).1) →
          SimpIso (orbitC (cpf cs χ) T) (orbitC (cpf cs χ) (Tmap χ Refl.S w)) ∨ SimpIso (orbitC (cpf cs χ) T) (orbitC (cpf cs χ) (Tmap χ Refl.SR w))

/-- **Sections 9.2 and 11, text on `R`, `S₁`, `S₂`.** `m ≥ 1`, `L = mh + 2`, `ζ = exp(πi/L)`. There are permutations `R`, `S₁`, `S₂` of the vertices of `CPF^(m)(W)` with `ζ² ρ_ν(v) = ρ_ν(R v)`
for `ν = 1, 2`, `conj ρ₁(v) = ρ₁(S₁ v)` and `conj ρ₂(v) = ρ₂(S₂ v)`. (The library map `fuR` is the rotation of the labels, that is `R⁻¹`.) `R` has the order `L`, `S₂ = R⁻¹ S₁`, `⟨R, S₁⟩` is
dihedral of order `2(mh + 2)`, and it commutes with `W`.

Source: a step for Example 8.10 of the paper "Cluster parking functions and the doubled cluster fan": the maps R, S_1
and S_2 on the Fuss complex, as in Lemma 5.14.

Hand proof: The library has the rotation P and the reflection S of the vertices of the Fuss complex, with their effect
on the rays. Put L = mh+2. On the vertices P^L = 1, no smaller positive power of P fixes a vertex, S^2 = 1 and (S P)^2
= 1. Let R = P^(-1), S_1 = P^(L-m) S and S_2 = R^(-1) S_1. By the rules for the rays, zeta^2 times the ray of v is the
ray of R v, for both copies, and complex conjugation carries the first ray of v to the first ray of S_1 v and the
second ray of v to the second ray of S_2 v. As P S P = S, we get S_1^2 = 1 and R S_1 R = S_1. So R and S_1 generate a
dihedral group of order 2L. P and S commute with W, so all elements of this group do.

Fidelity: All m >= 1, both colourings and every rank. The example treats rank 1. In the statement the relation is S_2
= R^(-1) S_1, as in the paper. -/
def DIHM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∃ R S₁ S₂ : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)},
      (∀ v, R3EVEN.fuR χ m (R v).1 = v.1) ∧
      (∀ v b, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ m b v.1)) = FUSSRAY.ray χ m b (R v).1) ∧
      (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m false v.1) = FUSSRAY.ray χ m false (S₁ v).1) ∧ (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m true v.1) = FUSSRAY.ray χ m true (S₂ v).1) ∧
      IsDih (m * χ.order + 2) R S₁ S₂ ∧
      ∀ w : W, ∃ hw : ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuAct cs w v ∈ verts (P1OF.cpfL cs χ m),
        ∀ F ∈ Subgroup.closure ({R, S₁} : Set (Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)})), ∀ v, (F ⟨R3EVEN.fuAct cs w v.1, hw v.1 v.2⟩).1 = R3EVEN.fuAct cs w (F v).1

/-- a map that is a bijection of a finite set, as a permutation -/
theorem exists_perm {V : Type*} (X : Finset V) (f g : V → V) (hf : ∀ v ∈ X, f v ∈ X) (hg : ∀ v ∈ X, g v ∈ X) (h1 : ∀ v ∈ X, g (f v) = v) (h2 : ∀ v ∈ X, f (g v) = v) :
    ∃ p : Equiv.Perm {v // v ∈ X}, ∀ v, (p v).1 = f v.1 :=
  ⟨⟨fun v => ⟨f v.1, hf _ v.2⟩, fun v => ⟨g v.1, hg _ v.2⟩, fun v => Subtype.ext (h1 _ v.2), fun v => Subtype.ext (h2 _ v.2)⟩, fun _ => rfl⟩

theorem perm_pow {V : Type*} {X : Finset V} {f : V → V} {p : Equiv.Perm {v // v ∈ X}} (h : ∀ v, (p v).1 = f v.1) (n : ℕ) (v) : ((p ^ n) v).1 = f^[n] v.1 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih, h]; rfl

theorem order_of_free {V : Type*} {X : Finset V} (hX : X.Nonempty) {f : V → V} {p : Equiv.Perm {v // v ∈ X}} (h : ∀ v, (p v).1 = f v.1) {N : ℕ} (hN : 0 < N)
    (h1 : ∀ v ∈ X, f^[N] v = v) (h2 : ∀ v ∈ X, ∀ j, 0 < j → j < N → f^[j] v ≠ v) : orderOf p = N := by
  rw [orderOf_eq_iff hN]
  constructor
  · ext1 v; exact Subtype.ext (by rw [perm_pow h, h1 _ v.2]; rfl)
  · intro j hj hj0 he
    obtain ⟨v, hv⟩ := hX
    have := congrArg Subtype.val (DFunLike.congr_fun he ⟨v, hv⟩)
    rw [perm_pow h] at this
    exact h2 v hv j hj0 hj this

theorem dih1 : DIH1 := by
  intro B W _ _ M _ _ cs hM χ
  let Q : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
  have hne : (verts (cpf cs χ)).Nonempty := by
    obtain ⟨i⟩ := hM.1
    exact ⟨⟨-simpleRoot i, xv χ (-simpleRoot i)⟩, (F44.Vert.mem_verts_cpf cs χ _).2 ⟨(F16.CpfApi.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩), 1, by rw [map_one]; rfl⟩⟩
  have hper : ∀ v ∈ verts (cpf cs χ), (Rx χ)^[χ.order + 2] v = v := fun v hv => F52.Shared.rx_period Q hv
  obtain ⟨R, hR⟩ := exists_perm (verts (cpf cs χ)) (Rx χ) ((Rx χ)^[χ.order + 1]) (fun v hv => F52.Shared.rx_mem_verts Q hv) (fun v hv => F52.Shared.rx_iter_mem_verts Q _ hv)
    (fun v hv => by rw [← Function.iterate_succ_apply]; exact hper v hv) (fun v hv => by rw [← Function.iterate_succ_apply' (Rx χ)]; exact hper v hv)
  obtain ⟨S, hS⟩ := exists_perm (verts (cpf cs χ)) (Sx χ) (Sx χ) (fun v hv => F52.Shared.sx_mem_verts Q hv) (fun v hv => F52.Shared.sx_mem_verts Q hv)
    (fun v hv => F52.Shared.sx_sx Q hv) (fun v hv => F52.Shared.sx_sx Q hv)
  have ho : orderOf R = χ.order + 2 := by
    apply Nat.dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one (by ext1 v; exact Subtype.ext (by rw [perm_pow hR]; exact hper _ v.2))
    · refine F52.Shared.rx_dvd Q _ fun v hv => ?_
      rw [← perm_pow hR _ ⟨v, hv⟩, pow_orderOf_eq_one]; rfl
  have hSS : S * S = 1 := by ext1 v; exact Subtype.ext (by rw [Equiv.Perm.mul_apply, hS, hS]; exact F52.Shared.sx_sx Q v.2)
  have hRSR : R * S * R = S := by
    ext1 v; exact Subtype.ext (by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hR, hS, hR, hS]; exact F52.Shared.rx_sx_rx Q v.2)
  have hpos : 0 < χ.order := orderOf_pos _
  have hD := isDih_of (by omega) ho hSS hRSR
  have hS2 : R⁻¹ * S = S * R := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact hRSR.symm
  refine ⟨R, S, R⁻¹ * S, hR, hS, fun v => by rw [hS2, Equiv.Perm.mul_apply, hS, hR]; rfl, hD, fun w => ⟨fun v hv => F44.Vert.act_mem_verts cs χ w hv, ?_, ?_⟩⟩
  · intro F hF
    induction hF using Subgroup.closure_induction with
    | mem x hx =>
      intro v
      rcases hx with rfl | rfl
      · rw [hR, hR]; exact F52.Shared.rx_act Q w v.2
      · rw [hS, hS]; exact F52.Shared.sx_act Q w v.2
    | one => intro v; rfl
    | mul x y _ _ hx hy =>
      intro v
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hx]
      exact congrArg (fun z => (x z).1) (Subtype.ext (hy v))
    | inv x _ hx =>
      intro v
      have h := hx (x⁻¹ v)
      rw [← Equiv.Perm.mul_apply x, mul_inv_cancel, Equiv.Perm.one_apply] at h
      have h2 : (⟨act cs w v.1, F44.Vert.act_mem_verts cs χ w v.2⟩ : {v // v ∈ verts (cpf cs χ)}) = x ⟨act cs w (x⁻¹ v).1, F44.Vert.act_mem_verts cs χ w (x⁻¹ v).2⟩ := Subtype.ext h.symm
      rw [h2, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  · intro k T hT
    have main : ∀ (l : ℤ) (F : Refl) (S' : Equiv.Perm {v // v ∈ verts (cpf cs χ)}), (∀ v, (S' v).1 = Fx χ F v.1) → R ^ l * (R ^ k * S) = S' * R ^ l →
        SimpIso (orbitC (cpf cs χ) T) (orbitC (cpf cs χ) (Tmap χ F w)) := by
      intro l F S' hS' hl
      obtain ⟨n, hn⟩ : ∃ n : ℕ, R ^ l = R ^ n := by
        have : R ^ l ∈ Submonoid.powers R := mem_powers_iff_mem_zpowers.2 ⟨l, rfl⟩
        obtain ⟨n, hn⟩ := this
        exact ⟨n, hn.symm⟩
      refine (F56.orbit_conj (cpf cs χ) (F16.cpf_isComplex cs χ) ((Rx χ)^[n]) T (Tmap χ F w) (F56.Rot.iterate_rx_isSimpAut Q n) (fun v hv => ?_) fun v hv => ?_).2
      · rw [hT v hv]; exact Subtype.prop _
      · have hw := F44.Vert.act_mem_verts cs χ w hv
        have h := congrArg Subtype.val (DFunLike.congr_fun hl ⟨act cs w v, hw⟩)
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply (f := S'), hS', hn, perm_pow hR, perm_pow hR] at h
        rw [hT v hv, h]
        change Fx χ F ((Rx χ)^[n] (act cs w v)) = Fx χ F (act cs w ((Rx χ)^[n] v))
        rw [F56.Rot.iterate_rx_act Q w n hv]
    have hj : ∀ l : ℤ, R ^ l * (R ^ k * S) = R ^ (2 * l + k) * S * R ^ l := by
      intro l
      have h := (hD.2.2.2.2.2.2.2.1 l).1
      have h3 : R ^ l * S = R ^ (2 * l) * S * R ^ l := by rw [← h]; group
      rw [← mul_assoc, ← zpow_add, add_comm l k, zpow_add, mul_assoc, h3, add_comm (2 * l), zpow_add]
      simp only [mul_assoc]
    rcases Int.even_or_odd' k with ⟨l, hl | hl⟩
    · refine Or.inl (main (-l) Refl.S S (fun v => hS v) ?_)
      rw [hj, hl, show 2 * -l + 2 * l = 0 by ring, zpow_zero, one_mul]
    · refine Or.inr (main (-l - 1) Refl.SR (R⁻¹ * S) (fun v => by rw [hS2, Equiv.Perm.mul_apply, hS, hR]; rfl) ?_)
      rw [hj, hl, show 2 * (-l - 1) + (2 * l + 1) = -1 by ring, zpow_neg_one]

theorem fu_comm {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
    (w : W) : ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuR χ m (R3EVEN.fuAct cs w v) = R3EVEN.fuAct cs w (R3EVEN.fuR χ m v) ∧
      (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (R3EVEN.fuAct cs w v)) = R3EVEN.fuAct cs w ((R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)) := by
  obtain ⟨st, V, -, h1, -, ⟨-, h2, -⟩, -, h3, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  intro v hv
  obtain ⟨x, g, hx, -, -, rfl⟩ := h2 v hv
  have mulr : ∀ (a b : W) (u : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (a * b) u = F16.CoxeterSystem.geometricRepresentation cs a (F16.CoxeterSystem.geometricRepresentation cs b u) :=
    fun a b u => by rw [map_mul]; rfl
  obtain ⟨a1, a2, a3⟩ := h3 x hx g _ rfl
  obtain ⟨-, b2, b3⟩ := h3 x hx (w * g) _ rfl
  rw [mulr] at b2 b3
  obtain ⟨c1, -, -⟩ := h3 _ (h1 x hx).1.1 g (-F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x)) (by rw [(h1 x hx).1.2.2, map_neg])
  have hx' : FUSSPL.IsPl χ (-x.1, x.2) := by
    unfold FUSSPL.IsPl at hx ⊢
    simp only
    rw [hx]; congr 1; exact propext (by omega)
  obtain ⟨d1, -, -⟩ := h3 _ hx' (g * FUSSPL.Fw χ x.1 * (FUSSPL.Fw χ (-x.1))⁻¹) (F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x)) (by
    unfold FUSSPL.lv
    simp only
    rw [← mulr, ← mulr, inv_mul_cancel_right])
  exact ⟨by rw [a1, b2, a2, c1, map_neg], by rw [a1, b3, a3, d1]⟩

theorem dihm : DIHM := by
  intro B W _ _ M _ _ cs hM χ m hm
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hv := U.1
  have hg := U.2.2.2.1
  have hne : (verts (P1OF.cpfL cs χ m)).Nonempty := by
    obtain ⟨i⟩ := hM.1
    let Q : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := P1MKB.swapC χ, irr := hM }
    refine ⟨_, (FUSSRAY.mem_verts Q (χ := χ) rfl hm _).2 ⟨((simpleRoot i, 1), P1MK.vec Q m true (simpleRoot i, 1)), Or.inl ⟨⟨?_, fun j => ?_⟩, le_rfl, hm⟩, ⟨1, by change _ = F16.CoxeterSystem.geometricRepresentation cs 1 _; rw [map_one]; rfl⟩, rfl⟩⟩
    · exact ⟨1, i, by rw [map_one]; rfl⟩
    · simp only [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num
  have hm1 : ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuR χ m v ∈ verts (P1OF.cpfL cs χ m) := fun v h => (hv v h).2.1
  have hit : ∀ n, ∀ v ∈ verts (P1OF.cpfL cs χ m), (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) := by
    intro n; induction n with
    | zero => exact fun v h => h
    | succ n ih => exact fun v h => ih _ (hm1 v h)
  obtain ⟨R, hR⟩ := exists_perm (verts (P1OF.cpfL cs χ m)) (R3EVEN.fuR χ m) ((R3EVEN.fuR χ m)^[m * χ.order + 1]) hm1 (hit _)
    (fun v h => by rw [← Function.iterate_succ_apply]; exact (hg v h).1) (fun v h => by rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m)]; exact (hg v h).1)
  obtain ⟨S, hS⟩ := exists_perm (verts (P1OF.cpfL cs χ m)) (R3EVEN.fuS χ m) (R3EVEN.fuS χ m) (fun v h => (hv v h).2.2.1) (fun v h => (hv v h).2.2.1)
    (fun v h => (hg v h).2.2.1) (fun v h => (hg v h).2.2.1)
  have hpos : 0 < χ.order := orderOf_pos _
  have hmh : 1 ≤ m * χ.order := Nat.mul_pos hm hpos
  have ho : orderOf R = m * χ.order + 2 := order_of_free hne hR (by omega) (fun v h => (hg v h).1) fun v h => (hg v h).2.1
  have hSS : S * S = 1 := by ext1 v; exact Subtype.ext (by rw [Equiv.Perm.mul_apply, hS, hS]; exact (hg _ v.2).2.2.1)
  have h4 : S * R * (S * R) = 1 := by
    ext1 v; exact Subtype.ext (by simp only [Equiv.Perm.mul_apply, hR, hS]; exact (hg _ v.2).2.2.2)
  have hRSR : R * S * R = S := by
    have : S * (R * S * R) = 1 := by rw [← h4]; group
    calc R * S * R = S * S * (R * S * R) := by rw [hSS, one_mul]
      _ = S := by rw [mul_assoc, this, mul_one]
  have hD := isDih_of (N := m * χ.order + 2) (by omega) ho hSS hRSR
  set e := m * χ.order + 2 - m
  have hSi : S⁻¹ = S := inv_eq_of_mul_eq_one_left hSS
  have hRe : ∀ n : ℕ, R ^ n * S * R ^ n = S := fun n => JV134.pow_conj hRSR n
  have hTT : R ^ e * S * (R ^ e * S) = 1 := by rw [← mul_assoc, hRe, hSS]
  have hRTR : R * (R ^ e * S) * R = R ^ e * S := by
    calc R * (R ^ e * S) * R = R ^ e * (R * S * R) := by simp only [← mul_assoc]; rw [← pow_succ', pow_succ]
      _ = _ := by rw [hRSR]
  -- the printed `R` is `P⁻¹` for the permutation `P` of `fuR`
  have hP : ∀ v, R3EVEN.fuR χ m (R⁻¹ v).1 = v.1 := fun v => by rw [← hR, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
  have hT1 : ∀ v, ((R ^ e * S) v).1 = (R3EVEN.fuR χ m)^[e] (R3EVEN.fuS χ m v.1) := fun v => by rw [Equiv.Perm.mul_apply, perm_pow hR, hS]
  have hRT : R⁻¹ * (R ^ e * S) * R⁻¹ = R ^ e * S := by
    calc R⁻¹ * (R ^ e * S) * R⁻¹ = R⁻¹ * (R * (R ^ e * S) * R) * R⁻¹ := by rw [hRTR]
      _ = _ := by group
  have hray : ∀ v : {v // v ∈ verts (P1OF.cpfL cs χ m)}, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ m true v.1) = FUSSRAY.ray χ m false (R⁻¹ v).1 := fun v => by
    have := (hv _ (R⁻¹ v).2).2.2.2.2.1
    rwa [hP] at this
  refine ⟨R⁻¹, R ^ e * S, R⁻¹⁻¹ * (R ^ e * S), hP, fun v b => ?_, fun v => ?_, fun v => ?_, isDih_of (by omega) (by rw [orderOf_inv]; exact ho) hTT hRT, fun w => ⟨fun v h => ((hv v h).1 w).1, ?_⟩⟩
  · cases b
    · rw [(hv _ v.2).2.2.2.1, hray]
    · rw [hray, (hv _ (R⁻¹ v).2).2.2.2.1]
  · rw [hT1]; exact (hv _ v.2).2.2.2.2.2.1
  · rw [inv_inv, Equiv.Perm.mul_apply, hR, hT1, ← Function.iterate_succ_apply' (R3EVEN.fuR χ m)]; exact (hv _ v.2).2.2.2.2.2.2
  · let A : {v // v ∈ verts (P1OF.cpfL cs χ m)} → {v // v ∈ verts (P1OF.cpfL cs χ m)} := fun v => ⟨R3EVEN.fuAct cs w v.1, ((hv v.1 v.2).1 w).1⟩
    have hinv : ∀ F : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}, (∀ v, F (A v) = A (F v)) → ∀ v, F⁻¹ (A v) = A (F⁻¹ v) := fun F h v => by
      rw [Equiv.Perm.inv_eq_iff_eq, h, ← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    have hRA : ∀ v, R (A v) = A (R v) := fun v => Subtype.ext (by rw [hR]; change _ = R3EVEN.fuAct cs w (R v).1; rw [hR]; exact (fu_comm cs hM χ hm w v.1 v.2).1)
    have hSA : ∀ v, (R ^ e * S) (A v) = A ((R ^ e * S) v) := fun v => Subtype.ext (by rw [hT1]; change _ = R3EVEN.fuAct cs w ((R ^ e * S) v).1; rw [hT1]; exact (fu_comm cs hM χ hm w v.1 v.2).2)
    have key : ∀ F ∈ Subgroup.closure ({R⁻¹, R ^ e * S} : Set (Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)})), ∀ v, F (A v) = A (F v) := by
      intro F hF
      induction hF using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact hinv R hRA
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact hSA
      | one => exact fun v => rfl
      | mul x y _ _ hx hy => exact fun v => by rw [Equiv.Perm.mul_apply, hy, hx]; rfl
      | inv x _ hx => exact hinv x hx
    exact fun F hF v => congrArg Subtype.val (key F hF v)

end P1

section P3

open F1 F16 F74 FANPOLY

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **Section 8, text before Proposition 8.4.** If the doubled cluster fan is the fan of the faces of `P` (a convex polytope with `0` in its interior), then the gauge function
of `P` is linear on each cone of the fan and strictly convex. If the fan is the normal fan of `P`, then the support function `z ↦ max_{q ∈ P} q z` of `P` is such a function.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Let P be the polytope whose face fan is the fan, and let L_c be the linear function that is 1 on the face
of the maximal cone c and at most 1 on P. On c the gauge function is L_c. Everywhere it is at least L_c, with equality
only on c. So it is the maximum of the functions L_c, and it is subadditive. If it is additive on z and z', take a
maximal cone c that contains z + z'; then L_c is equal to the gauge function at z and at z', so both are in c. If the
fan is the normal fan of P, take the vertex p_c of P in the place of L_c. The value of the support function at z in c
is p_c(z), and the same argument applies.

Fidelity: A strictly convex function is a function that is linear on the cones, subadditive, and additive for two
points only if they are in one cone. -/
def GAUGE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      (∀ P : Set ((B →₀ ℝ) × (B →₀ ℝ)), IsFaceFanOf cs χ ω k P → LinearOnCones cs χ ω k (gauge P) ∧ StrictlyConvex cs χ ω k (gauge P)) ∧
      ∀ P : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), IsNormalFanOf cs χ ω k P →
        (∀ z, ∃ p ∈ P, sSup ((fun q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ => q z) '' P) = p z ∧ ∀ q ∈ P, q z ≤ p z) ∧
        LinearOnCones cs χ ω k (fun z => sSup ((fun q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ => q z) '' P)) ∧
        StrictlyConvex cs χ ω k (fun z => sSup ((fun q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ => q z) '' P))

theorem gauge_unit : GAUGE := by
  intro B W _ _ M _ _ cs hM χ ω hω k hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hcov : ∀ z, ∃ c ∈ facets (Xi cs χ ω k), z ∈ coneOf (xiRay χ k) c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := facet_cover cs χ hF c hc
    exact ⟨f, hf, FTDIH.cone_mono h hz⟩
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  -- a function that is a maximum of linear functions `L c`, with `L c` the maximum exactly on the cone `c`
  have gen : ∀ (f : (B →₀ ℝ) × (B →₀ ℝ) → ℝ) (L : Finset (XiVtx B) → ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ),
      (∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, f z = L c z) → (∀ c ∈ facets (Xi cs χ ω k), ∀ z, L c z ≤ f z) →
      (∀ c ∈ facets (Xi cs χ ω k), ∀ z, L c z = f z → z ∈ coneOf (xiRay χ k) c) → LinearOnCones cs χ ω k f ∧ StrictlyConvex cs χ ω k f := by
    intro f L h1 h2 h3
    refine ⟨?_, fun z z' => ?_, fun z z' h => ?_⟩
    · rintro K ⟨c, hc, rfl⟩
      obtain ⟨g, hg, hcg⟩ := facet_cover cs χ hF c hc
      exact ⟨L g, fun z hz => h1 g hg z (FTDIH.cone_mono hcg hz)⟩
    · obtain ⟨c, hc, hz⟩ := hcov (z + z')
      rw [h1 c hc _ hz, map_add]
      exact add_le_add (h2 c hc z) (h2 c hc z')
    · obtain ⟨c, hc, hz⟩ := hcov (z + z')
      rw [h1 c hc _ hz, map_add] at h
      have a := h2 c hc z
      have b := h2 c hc z'
      exact ⟨_, ⟨c, hXi hc, rfl⟩, h3 c hc z (by linarith), h3 c hc z' (by linarith)⟩
  refine ⟨fun P hP => ?_, fun P hP => ?_⟩
  · choose! L hL1 hL2 using hP
    have h1 : ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, gauge P z = L c z := by
      intro c hc z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, hp, e, rfl⟩ := hz
      rw [map_smul, e, smul_eq_mul, mul_one]
      refine le_antisymm ?_ ?_
      · rcases ht.eq_or_lt with rfl | ht
        · rw [zero_smul, gauge_zero]
        · exact gauge_le_of_mem ht.le (Set.smul_mem_smul_set hp)
      · rcases ht.eq_or_lt with rfl | ht
        · exact gauge_nonneg _
        · refine le_csInf ⟨t, ht, Set.smul_mem_smul_set hp⟩ ?_
          rintro r ⟨hr, q, hq, e'⟩
          have h := congrArg (L c) e'
          simp only [map_smul, e, smul_eq_mul, mul_one] at h
          rw [← h]
          have := hL1 c hc q hq
          exact mul_le_of_le_one_right hr.le this
    have rep : ∀ z, ∃ p ∈ P, 0 ≤ gauge P z ∧ z = gauge P z • p := by
      intro z
      obtain ⟨c, hc, hz⟩ := hcov z
      have h := h1 c hc z hz
      rw [hL2 c hc] at hz
      obtain ⟨t, ht, p, hp, e, rfl⟩ := hz
      rw [map_smul, e, smul_eq_mul, mul_one] at h
      exact ⟨p, hp, gauge_nonneg _, by rw [h]⟩
    refine gen (gauge P) L h1 (fun c hc z => ?_) fun c hc z h => ?_
    · obtain ⟨p, hp, h0, e⟩ := rep z
      have : L c z = gauge P z * L c p := by conv_lhs => rw [e, map_smul, smul_eq_mul]
      rw [this]
      exact mul_le_of_le_one_right h0 (hL1 c hc p hp)
    · obtain ⟨p, hp, h0, e⟩ := rep z
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0, zero_smul] at e
        rw [e]; exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
      · have : L c z = gauge P z * L c p := by conv_lhs => rw [e, map_smul, smul_eq_mul]
        rw [this] at h
        rw [hL2 c hc]
        exact ⟨_, h0.le, p, hp, mul_left_cancel₀ h0.ne' (by rw [h, mul_one]), e⟩
  · choose! p hp1 hp2 using hP
    have h1 : ∀ c ∈ facets (Xi cs χ ω k), ∀ z ∈ coneOf (xiRay χ k) c, IsGreatest ((fun q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ => q z) '' P) (p c z) := by
      intro c hc z hz
      rw [hp2 c hc] at hz
      exact ⟨⟨_, hp1 c hc, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hz q hq⟩
    have h2 : ∀ z, ∃ p' ∈ P, sSup ((fun q : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ => q z) '' P) = p' z ∧ ∀ q ∈ P, q z ≤ p' z := by
      intro z
      obtain ⟨c, hc, hz⟩ := hcov z
      exact ⟨p c, hp1 c hc, (h1 c hc z hz).csSup_eq, fun q hq => (h1 c hc z hz).2 ⟨q, hq, rfl⟩⟩
    refine ⟨h2, gen _ p (fun c hc z hz => (h1 c hc z hz).csSup_eq) (fun c hc z => ?_) fun c hc z h => ?_⟩
    · obtain ⟨p', -, e, h⟩ := h2 z
      change _ ≤ sSup _
      rw [e]; exact h _ (hp1 c hc)
    · obtain ⟨p', -, e, h'⟩ := h2 z
      change _ = sSup _ at h
      rw [hp2 c hc]
      intro q hq
      rw [h, e]; exact h' q hq

end P3

section P4

open F1 F16 F74 FANPOLY FANEXB
open HXT41 (levIdx)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- **Section 9.1, first sentence.** In type `A_1` the vectors `ρ_ν(v)` are the eight vectors `ζ^j ω'`, `0 ≤ j < 8`, with `ζ = exp(πi/4)` and `ω' = ω/2` (the weight of the
printed text). They are pairwise different, so their convex hull is a regular octagon; they are its extreme points; and the fan is the fan of its faces.

Source: a step for Question 6.1 of the geometry paper "Convex polytopes and cluster stability spaces from doubled
cluster fans": the case of rank 1.

Hand proof: In type A_1 we have h = 2, so h+2 = 4 and zeta = exp(pi i/4). The group W is {1, -1}, and -1 = zeta^4. So
the rays of the two copies are the vectors zeta^j omega' for j = 0, ..., 7. For the edge between the vectors with the
numbers j and j+1 take the linear function with the value cos(t) + (sqrt(2) - 1) sin(t) at the angle t from the first
vector. It is 1 at the two ends of the edge. At the other six vectors it is sqrt(2) - 1, 1 - sqrt(2), -1, -1, 1 -
sqrt(2) and sqrt(2) - 1, so it is less than 1. So the eight vectors are different, they are the extreme points of
their convex hull, and the edges of the hull are the segments between neighbours. The maximal cones of the fan are the
eight sectors between neighbours. So the fan is the face fan of the octagon.

Fidelity: Rank 1 only, both colourings. omega' is half of the weight of the library, that is, the printed weight.
"Regular" is contained in the explicit list of the vectors. -/
def OCTAGON : Prop :=
  ∀ (M : CoxeterMatrix (Fin 1)) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : Fin 1 → Fin 1 →₀ ℝ), IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k →
      χ.order = 2 ∧ FTDIH.rays cs χ ω k = Set.range (fun j : Fin 8 => FANREAL.zpw χ (j : ℕ) ((1 / 2 : ℝ) • ω 0, 0)) ∧
      Function.Injective (fun j : Fin 8 => FANREAL.zpw χ (j : ℕ) ((1 / 2 : ℝ) • ω 0, 0)) ∧
      (convexHull ℝ (FTDIH.rays cs χ ω k)).extremePoints ℝ = FTDIH.rays cs χ ω k ∧
      IsFaceFanOf cs χ ω k (convexHull ℝ (FTDIH.rays cs χ ω k))

section
variable {M : CoxeterMatrix (Fin 1)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem sgn1 {ω0 : Fin 1 →₀ ℝ} (hω0 : ω0 = simpleRoot 0) {b : Fin 1 →₀ ℝ} (hb : b ∈ aPos cs) (n : ℤ) :
    ∃ g : W, F16.CoxeterSystem.geometricRepresentation cs g (xv χ b) = ((-1 : ℝ) ^ n) • ((1 / 2 : ℝ) • ω0) := by
  have h2 : ∀ v : Fin 1 →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (cs.simple 0) (v) = -v := by
    intro v
    have hv : v = v 0 • simpleRoot 0 := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp [simpleRoot]
    rw [hv, map_smul, sa, smul_neg]
  have h1 : ∀ v : Fin 1 →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs 1 (v) = v := fun v => by rw [map_one]; rfl
  rcases ap1 cs hb with rfl | rfl <;> rcases Int.even_or_odd n with h | h
  · exact ⟨1, by rw [h1, xv1, hω0, h.neg_one_zpow, one_smul]⟩
  · exact ⟨cs.simple 0, by rw [h2, xv1, hω0, h.neg_one_zpow, neg_one_smul]⟩
  · exact ⟨cs.simple 0, by rw [h2, xv1n, hω0, h.neg_one_zpow, one_smul, neg_neg]⟩
  · exact ⟨1, by rw [h1, xv1n, hω0, h.neg_one_zpow, neg_one_smul]⟩

theorem per8 (j n : ℤ) (z : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) : FANREAL.zpw χ (j + n * 8) z = FANREAL.zpw χ j z := by
  rw [FANREAL.zpw_add, show n * 8 = (n + n) * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring, zpw_turn, (FANPAIRS.even_add_self n).neg_one_zpow, one_smul]

theorem mod8 (j : ℤ) : ∃ i : Fin 8, ∃ n : ℤ, j = (i : ℕ) + n * 8 :=
  ⟨⟨(j % 8).toNat, by omega⟩, j / 8, by simp only; omega⟩

theorem rays1 {ω : Fin 1 → Fin 1 →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (Fin 1 →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    FTDIH.rays cs χ ω k = Set.range (fun j : Fin 8 => FANREAL.zpw χ (j : ℕ) ((1 / 2 : ℝ) • ω 0, 0)) := by
  have hω0 := om1 cs hω
  have hv : ∀ v : XiVtx (Fin 1), {v} ∈ Xi cs χ ω k ↔ v.vtx ∈ verts (cpf cs χ) := by
    intro v
    have h := F74.xi_half_faces cs χ ω k (ROTCM.u1e _ W M cs irr1 χ ω hω k hk) v.half {v.vtx}
    rw [Finset.image_singleton] at h
    exact h.trans ((F16.singleton_mem_cpf cs χ v.vtx).trans (F44.Vert.mem_verts_cpf cs χ v.vtx).symm)
  ext z
  constructor
  · rintro ⟨⟨h, b, p⟩, hv', rfl⟩
    obtain ⟨hb, g, hg⟩ := (F44.Vert.mem_verts_cpf cs χ _).1 ((hv _).1 hv')
    simp only at hb hg
    subst hg
    obtain ⟨n, hn⟩ := u_form cs χ hω0 hk hb g h
    obtain ⟨i, m, hi⟩ := mod8 (levIdx χ b + (if h then 1 else 0) + n * 4)
    exact ⟨i, by dsimp only; rw [hn, hi, per8 cs]⟩
  · rintro ⟨i, rfl⟩
    have key : ∃ b ∈ aPos cs, ∃ h : Bool, ∃ n : ℤ, ((i : ℕ) : ℤ) = levIdx χ b + (if h then 1 else 0) + n * 4 := by
      have hi := i.2
      have hd : ∀ (j : ℤ) (p : ℕ), p ≤ 1 → ∃ (q : ℕ) (h : Bool) (n : ℤ), (q = p ∨ q = p + 2) ∧ j = q + (if h then 1 else 0) + n * 4 := by
        intro j p hp
        have : (j - p) % 4 = 0 ∨ (j - p) % 4 = 1 ∨ (j - p) % 4 = 2 ∨ (j - p) % 4 = 3 := by omega
        rcases this with h | h | h | h
        · exact ⟨p, false, (j - p) / 4, Or.inl rfl, by simp; omega⟩
        · exact ⟨p, true, (j - p) / 4, Or.inl rfl, by simp; omega⟩
        · exact ⟨p + 2, false, (j - p) / 4, Or.inr rfl, by simp; omega⟩
        · exact ⟨p + 2, true, (j - p) / 4, Or.inr rfl, by simp; omega⟩
      rcases lv1 cs χ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨q, h, n, hq, e⟩ := hd (i : ℕ) 0 (by omega)
        rcases hq with rfl | rfl
        · exact ⟨_, ap1n cs, h, n, by rw [h2]; exact e⟩
        · exact ⟨_, ap1p cs, h, n, by rw [h1]; exact e⟩
      · obtain ⟨q, h, n, hq, e⟩ := hd (i : ℕ) 1 (by omega)
        rcases hq with rfl | rfl
        · exact ⟨_, ap1p cs, h, n, by rw [h1]; exact e⟩
        · exact ⟨_, ap1n cs, h, n, by rw [h2]; exact e⟩
    obtain ⟨b, hb, h, n, e⟩ := key
    obtain ⟨g, hg⟩ := sgn1 cs χ hω0 hb n
    refine ⟨⟨h, ⟨b, F16.CoxeterSystem.geometricRepresentation cs g (xv χ b)⟩⟩, (hv _).2 (vert_mk cs χ hb g), ?_⟩
    rw [ray_zpw cs χ irr1 hk h (vert_mk cs χ hb g)]
    dsimp only
    rw [hg, e, FANREAL.zpw_add cs χ ((levIdx χ b : ℤ) + (if h then 1 else 0)), show n * 4 = n * ((χ.order : ℤ) + 2) by rw [order1 cs χ]; push_cast; ring, zpw_turn]
    congr 1
    exact Prod.ext rfl (by simp)

end

/-- linear functions `L c` with the value 1 on the vectors of `c` and a smaller value on all other vectors give the largest value on a cone exactly there -/
theorem strict_of {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U} {Φ : Finset (Finset ι)} {L : Finset ι → U →ₗ[ℝ] ℝ}
    (h1 : ∀ c ∈ Φ, ∀ a ∈ c, L c (ρ a) = 1) (h2 : ∀ c ∈ Φ, ∀ a ∉ c, L c (ρ a) < 1) :
    ∀ c0 ∈ Φ, ∀ x ∈ coneOf ρ c0, ∀ c ∈ Φ, L c x ≤ L c0 x ∧ (L c x = L c0 x → x ∈ coneOf ρ c) := by
  rintro c0 hc0 x ⟨l, hl, rfl⟩ c hc
  have hle : ∀ a, L c (ρ a) ≤ 1 := fun a => by
    by_cases h : a ∈ c
    · exact (h1 c hc a h).le
    · exact (h2 c hc a h).le
  have e0 : L c0 (∑ a ∈ c0, l a • ρ a) = ∑ a ∈ c0, l a := by
    rw [map_sum]; exact Finset.sum_congr rfl fun a ha => by rw [map_smul, h1 c0 hc0 a ha, smul_eq_mul, mul_one]
  have e1 : L c (∑ a ∈ c0, l a • ρ a) = ∑ a ∈ c0, l a * L c (ρ a) := by rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  have hterm : ∀ a ∈ c0, l a * L c (ρ a) ≤ l a := fun a ha => mul_le_of_le_one_right (hl a ha) (hle a)
  rw [e0, e1]
  refine ⟨Finset.sum_le_sum hterm, fun h => ?_⟩
  have h3 := (Finset.sum_eq_sum_iff_of_le hterm).1 h
  refine ⟨fun a => if a ∈ c0 then l a else 0, fun a _ => by dsimp only; split_ifs with h; exacts [hl a h, le_rfl], ?_⟩
  have h4 : ∀ a ∈ c0, a ∉ c → l a = 0 := fun a ha hac => by
    have := h3 a ha
    have h5 := h2 c hc a hac
    by_contra h6
    exact h5.ne (mul_left_cancel₀ h6 (by rw [this, mul_one]))
  have s1 : ∑ a ∈ c0, l a • ρ a = ∑ a ∈ c0 ∩ c, l a • ρ a :=
    (Finset.sum_subset Finset.inter_subset_left fun a ha hn => by rw [h4 a ha fun h => hn (Finset.mem_inter.2 ⟨ha, h⟩), zero_smul]).symm
  have s2 : ∑ a ∈ c, (if a ∈ c0 then l a else 0) • ρ a = ∑ a ∈ c0 ∩ c, (if a ∈ c0 then l a else 0) • ρ a :=
    (Finset.sum_subset Finset.inter_subset_right fun a ha hn => by rw [ite_eq_right fun h => hn (Finset.mem_inter.2 ⟨h, ha⟩), zero_smul]).symm
  rw [s1, s2]
  exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left (Finset.mem_inter.1 ha).1]

section
variable {M : CoxeterMatrix (Fin 1)} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the value of the supporting function of the edge between the vectors `0` and `1` at the vector `n` -/
noncomputable def gv (n : ℤ) : ℝ := Real.cos (n * (Real.pi / 4)) + (√2 - 1) * Real.sin (n * (Real.pi / 4))

theorem gv_val : gv 0 = 1 ∧ gv 1 = 1 ∧ ∀ i : ℕ, 2 ≤ i → i < 8 → gv i < 1 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a0 : gv 0 = 1 := by simp [gv]
  have a1 : gv 1 = 1 := by
    unfold gv; push_cast; rw [one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith
  have hs : ∀ n : ℤ, gv (n + 4) = -gv n := fun n => by
    unfold gv
    rw [show ((n + 4 : ℤ) : ℝ) * (Real.pi / 4) = n * (Real.pi / 4) + Real.pi by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]; ring
  have a2 : gv 2 = √2 - 1 := by
    unfold gv; rw [show ((2 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have a3 : gv 3 = 1 - √2 := by
    unfold gv
    rw [show ((3 : ℤ) : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 by push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith
  refine ⟨a0, a1, fun i h h' => ?_⟩
  have b4 := hs 0; have b5 := hs 1; have b6 := hs 2; have b7 := hs 3
  norm_num at b4 b5 b6 b7
  interval_cases i <;> push_cast
  · rw [a2]; linarith
  · rw [a3]; linarith
  · rw [b4, a0]; norm_num
  · rw [b5, a1]; norm_num
  · rw [b6, a2]; linarith
  · rw [b7, a3]; linarith

theorem gv_per (n m : ℤ) : gv (n + m * 8) = gv n := by
  unfold gv
  rw [show ((n + m * 8 : ℤ) : ℝ) * (Real.pi / 4) = n * (Real.pi / 4) + m * (2 * Real.pi) by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem octagon : OCTAGON := by
  intro M W _ _ cs χ ω hω k hk
  have ho := order1 cs χ
  have hω0 := om1 cs hω
  have hR := rays1 cs χ hω hk
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 _ W M cs irr1 χ ω hω k hk
  have hcones := (typeA1 M W cs χ ω hω k hk).1
  set u : (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) := ((1 / 2 : ℝ) • ω 0, 0) with hu
  let ρ : Fin 8 → (Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ) := fun j => FANREAL.zpw χ (j : ℕ) u
  let ℓ : ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) →ₗ[ℝ] ℝ :=
    (2 : ℝ) • (Finsupp.lapply 0 ∘ₗ LinearMap.fst ℝ _ _) + (2 * (√2 - 1)) • (Finsupp.lapply 0 ∘ₗ LinearMap.snd ℝ _ _)
  have hℓ : ∀ n : ℤ, ℓ (FANREAL.zpw χ n u) = gv n := by
    intro n
    have e : (n : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)) = n * (Real.pi / 4) := by rw [ho]; norm_num
    simp only [ℓ, FANREAL.zpw, e, hu, hω0, gv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Finsupp.lapply_apply,
      smul_zero, sub_zero, add_zero, Finsupp.smul_apply, simpleRoot, Finsupp.single_eq_same, smul_eq_mul]
    ring
  let Lz : ℤ → ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) →ₗ[ℝ] ℝ := fun n => ℓ ∘ₗ ROTCM.rotL (Fin 1) (((-n : ℤ) : ℝ) * (Real.pi / ((χ.order : ℝ) + 2)))
  have hLz : ∀ n m : ℤ, Lz n (FANREAL.zpw χ m u) = gv (m - n) := fun n m => by
    change ℓ (ROTCM.rotL (Fin 1) _ _) = _
    rw [← FANREAL.zpw_eq cs χ, ← FANREAL.zpw_add cs χ, hℓ]; congr 1; ring
  have hnext : ∀ j : Fin 8, ρ (j + 1) = FANREAL.zpw χ ((j : ℕ) + 1) u := by
    intro j
    change FANREAL.zpw χ ((j + 1 : Fin 8) : ℕ) u = _
    rw [Fin.val_add]
    have h : (((j : ℕ) + 1 : ℕ) : ℤ) = (((j : ℕ) + ((1 : Fin 8) : ℕ)) % 8 : ℕ) + (((j : ℕ) + 1) / 8 : ℕ) * 8 := by
      have : ((1 : Fin 8) : ℕ) = 1 := rfl
      rw [this]; omega
    rw [show ((j : ℕ) : ℤ) + 1 = (((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, h, per8 cs χ]
  let Φ : Finset (Finset (Fin 8)) := Finset.univ.image fun j => {j, j + 1}
  have hΦ : ∀ c ∈ Φ, ∃ j : Fin 8, c = {j, j + 1} := fun c hc => by
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 hc; exact ⟨j, h.symm⟩
  have hform : ∀ c ∈ Φ, ∃ L : ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) →ₗ[ℝ] ℝ, (∀ a ∈ c, L (ρ a) = 1) ∧ ∀ a ∉ c, L (ρ a) < 1 := by
    intro c hc
    obtain ⟨j, rfl⟩ := hΦ c hc
    have hv : ∀ a : Fin 8, Lz (j : ℕ) (ρ a) = gv ((a - j : Fin 8) : ℕ) := fun a => by
      change Lz (j : ℕ) (FANREAL.zpw χ (a : ℕ) u) = _
      rw [hLz, Fin.val_sub]
      have hj := j.2; have ha := a.2
      have : (((8 - (j : ℕ) + a) % 8 : ℕ) : ℤ) = ((a : ℕ) : ℤ) - (j : ℕ) + (if (j : ℕ) ≤ a then 0 else 1) * 8 := by split_ifs <;> omega
      rw [this, gv_per]
    refine ⟨Lz (j : ℕ), fun a ha => ?_, fun a ha => ?_⟩
    · rw [hv]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rw [sub_self]; exact gv_val.1
      · rw [add_sub_cancel_left]; exact gv_val.2.1
    · rw [hv]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      refine gv_val.2.2 _ ?_ (a - j).2
      by_contra h
      have : a - j = 0 ∨ a - j = 1 := by
        have h3 : ((a - j : Fin 8) : ℕ) = 0 ∨ ((a - j : Fin 8) : ℕ) = 1 := by omega
        exact h3.imp (fun h => Fin.ext h) fun h => Fin.ext h
      rcases this with h | h
      · exact ha.1 (sub_eq_zero.1 h)
      · exact ha.2 (sub_eq_iff_eq_add'.1 h)
  choose! L hL1 hL2 using hform
  have hj1 : ∀ j : Fin 8, j ≠ j + 1 := by decide
  have hjn : ∀ j : Fin 8, j ∉ ({j + 1, j + 1 + 1} : Finset (Fin 8)) := by decide
  have hcone : ∀ j : Fin 8, coneOf ρ {j, j + 1} = sec χ (ω 0) (j : ℕ) := by
    intro j
    rw [← scale_sec cs χ]
    ext z
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨l j, l (j + 1), hl _ (by simp), hl _ (by simp), ?_⟩
      rw [Finset.sum_pair (hj1 j), hnext]
    · rintro ⟨s, t, hs, ht, rfl⟩
      refine ⟨fun a => if a = j then s else t, fun a _ => by dsimp only; split_ifs <;> assumption, ?_⟩
      rw [Finset.sum_pair (hj1 j), hnext]
      dsimp only
      rw [ite_eq_left rfl, ite_eq_right (hj1 j).symm]
  have hmemΦ : ∀ j : Fin 8, ({j, j + 1} : Finset (Fin 8)) ∈ Φ := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hfc : ∀ f ∈ facets (Xi cs χ ω k), ∃ c ∈ Φ, coneOf (xiRay χ k) f = coneOf ρ c := by
    intro f hf
    have : coneOf (xiRay χ k) f ∈ {K | ∃ j : ℤ, 0 ≤ j ∧ j < 8 ∧ K = sec χ (ω 0) j} := by rw [← hcones]; exact ⟨f, hf, rfl⟩
    obtain ⟨j, h0, h8, e⟩ := this
    lift j to ℕ using h0
    exact ⟨_, hmemΦ ⟨j, by omega⟩, by rw [e, hcone]⟩
  have hpt : ∀ z, ∃ c ∈ Φ, z ∈ coneOf ρ c := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨f, hf, h⟩ := facet_cover cs χ hF c hc
    obtain ⟨d, hd, e⟩ := hfc f hf
    exact ⟨d, hd, by rw [← e]; exact FTDIH.cone_mono h hz⟩
  have hinj : Function.Injective ρ := by
    intro a b hab
    by_contra hne
    rcases Decidable.em (a = b + 1) with h | h
    · subst h
      have h1 := hL2 _ (hmemΦ (b + 1)) b (hjn b)
      have h2 := hL1 _ (hmemΦ (b + 1)) (b + 1) (by simp)
      rw [hab] at h2; exact h1.ne h2
    · have h1 := hL2 _ (hmemΦ b) a (by simp [hne, h])
      have h2 := hL1 _ (hmemΦ b) b (by simp)
      rw [hab] at h1; exact h1.ne h2
  have hI : ∀ c ∈ Φ, LinearIndependent ℝ fun a : c => ρ (a : Fin 8) := by
    intro c hc
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨j, rfl⟩ := hΦ c hc
    have hs : ∀ l : ((Fin 1 →₀ ℝ) × (Fin 1 →₀ ℝ)) →ₗ[ℝ] ℝ, g ⟨j, by simp⟩ * l (ρ j) + g ⟨j + 1, by simp⟩ * l (ρ (j + 1)) = 0 := by
      intro l
      have h := congrArg l hg
      rw [map_sum, map_zero] at h
      rw [← h]
      have hu : (Finset.univ : Finset {x // x ∈ ({j, j + 1} : Finset (Fin 8))}) = {⟨j, by simp⟩, ⟨j + 1, by simp⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact hx
      rw [hu, Finset.sum_pair (fun h => hj1 j (congrArg Subtype.val h)), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have a1 := hs (L {j, j + 1})
    have a2 := hs (L {j + 1, j + 1 + 1})
    rw [hL1 _ (hmemΦ j) j (by simp), hL1 _ (hmemΦ j) (j + 1) (by simp)] at a1
    rw [hL1 _ (hmemΦ (j + 1)) (j + 1) (by simp)] at a2
    have a3 := hL2 _ (hmemΦ (j + 1)) j (hjn j)
    have b1 : g ⟨j, by simp⟩ = 0 := by
      have : g ⟨j, by simp⟩ * (L {j + 1, j + 1 + 1} (ρ j) - 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have b2 : g ⟨j + 1, by simp⟩ = 0 := by rw [b1] at a1; linarith
    rintro ⟨x, hx⟩
    have hx' := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact b1
    · exact b2
  obtain ⟨f, f1, f2, f3, f4, f5, f6, f7⟩ := FTDIH.hull_data (ρ := ρ) ⟨_, hmemΦ 0⟩ (fun c hc => by obtain ⟨j, rfl⟩ := hΦ c hc; exact ⟨j, by simp⟩) hI hL1 (strict_of hL1 hL2) hpt
    (R := FTDIH.rays cs χ ω k) (fun c hc v hv => by rw [hR]; exact ⟨v, rfl⟩) (by rw [hR]; rintro _ ⟨v, rfl⟩; exact ⟨_, hmemΦ v, v, by simp, rfl⟩)
  refine ⟨ho, hR, hinj, f7, fun c hc => ?_⟩
  obtain ⟨d, hd, e⟩ := hfc c hc
  exact ⟨L d, (f6 d hd).1, by rw [e]; exact (f6 d hd).2⟩

end

end P4

section P5

open F1 F16 F74 FANCHAR
open HXT41 (levIdx)

set_option linter.unusedSectionVars false

/-- **Section 8, the question on the operator `M`.** Type `A_3`, either colouring: there is a pair of clusters with `det(m - M) = (m² - 1)(m⁴ - 2m² - 1)`, where `M = Up + Dn`, and this `M`
has an eigenvalue that is not real.

Source: the paper "Cluster parking functions and the doubled cluster fan", Question 13.5: the statement that for type
A_3 the polynomial (m^2-1)(m^4-2m^2-1) occurs.

Hand proof: Here h = 4. If the outer nodes have the first colour, let C consist of -alpha_1, -alpha_3 and alpha_2, and
let D consist of alpha_1+alpha_2, alpha_2+alpha_3 and alpha_1+alpha_2+alpha_3. The times in C are 0, 0, 1 and those in
D are 2, 2, 3. The matrix of the numbers G_ab has the rows (-1, 0, -1), (0, -1, -1), (1, 1, 1), and the numbers E_ab
are (3, 3, 4), (3, 3, 4), (2, 2, 3). So det(G_ab) = -1. With [2] = m, [3] = m^2-1 and [4] = m^3-2m, the matrix ([E_ab]
G_ab) has the determinant -(m^2-1)(m^4-2m^2-1). The formula for the characteristic polynomial, det(m - M) = det([E_ab]
G_ab)/det(G_ab), gives the claim. If the middle node has the first colour, the clusters {-alpha_2, alpha_1, alpha_3}
and {alpha_1+alpha_2+alpha_3, alpha_2+alpha_3, alpha_1+alpha_2} give the same polynomial.

The polynomial m^4-2m^2-1 has the root i sqrt(sqrt(2)-1), because its square is m^2 = 1-sqrt(2). So M has an
eigenvalue that is not real.

Fidelity: Both colourings are included. The statement says that a pair of clusters with this polynomial exists, as
printed. The printed proof is a formula for a family of pairs of clusters; the formal proof is the direct calculation
for one pair. The question itself is not answered by this statement. -/
def TYPEA3 : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs),
    ∃ (a a' : Fin 3 → Fin 3 →₀ ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧
      (∃ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U ∧ IsDn χ a a' G D) ∧
      ∀ U D : Module.End ℝ (cutSeq χ a a' G), IsUp χ a a' G U → IsDn χ a a' G D →
        (∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D)) = (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) ∧
        ∃ z : ℂ, z.im ≠ 0 ∧ Module.End.HasEigenvalue ((U + D).baseChange ℂ) z

theorem nonreal {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (T : Module.End ℝ V)
    (h : ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ V) - T) = (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) :
    ∃ z : ℂ, z.im ≠ 0 ∧ Module.End.HasEigenvalue (T.baseChange ℂ) z := by
  have hc : T.charpoly = (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 1) := by
    refine Polynomial.funext fun m => ?_
    rw [LinearMap.eval_charpoly]
    refine Eq.trans (congrArg LinearMap.det ?_) ((h m).trans ?_)
    · rw [Algebra.algebraMap_eq_smul_one]
    · simp
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h4 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : √(√2 - 1) * √(√2 - 1) = √2 - 1 := Real.mul_self_sqrt (by linarith)
  refine ⟨(√(√2 - 1) : ℝ) * Complex.I, ?_, ?_⟩
  · have : 0 < √(√2 - 1) := Real.sqrt_pos.2 (by linarith)
    simp [this.ne']
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, hc, Polynomial.IsRoot.def]
    have h5' : ((√(√2 - 1) : ℝ) : ℂ) * ((√(√2 - 1) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) - 1 := by rw [← Complex.ofReal_mul, h5]; push_cast; ring
    have h2' : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, h2]; norm_num
    have e : (((√(√2 - 1) : ℝ) : ℂ) * Complex.I) ^ 2 = 1 - ((√2 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_sq, pow_two, h5']; ring
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    rw [show ∀ z : ℂ, z ^ 4 = (z ^ 2) ^ 2 from fun z => by ring, e]
    linear_combination (-((√2 : ℝ) : ℂ)) * h2'

namespace TA3

/-- the vector with the coordinates `x`, `y`, `z` in the simple roots -/
noncomputable def v (x y z : ℝ) : Fin 3 →₀ ℝ := x • simpleRoot 0 + y • simpleRoot 1 + z • simpleRoot 2

theorem v0 (x y z : ℝ) : v x y z 0 = x := by simp [v, simpleRoot]
theorem v1 (x y z : ℝ) : v x y z 1 = y := by simp [v, simpleRoot]
theorem v2 (x y z : ℝ) : v x y z 2 = z := by simp [v, simpleRoot]

theorem v_iff {x y z x' y' z' : ℝ} : v x y z = v x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  constructor
  · intro h
    exact ⟨by rw [← v0 x y z, h, v0], by rw [← v1 x y z, h, v1], by rw [← v2 x y z, h, v2]⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem r0 : (simpleRoot 0 : Fin 3 →₀ ℝ) = v 1 0 0 := by simp [v]
theorem r1 : (simpleRoot 1 : Fin 3 →₀ ℝ) = v 0 1 0 := by simp [v]
theorem r2 : (simpleRoot 2 : Fin 3 →₀ ℝ) = v 0 0 1 := by simp [v]
theorem ng (x y z : ℝ) : -v x y z = v (-x) (-y) (-z) := by unfold v; module
theorem sm (t x y z : ℝ) : t • v x y z = v (t * x) (t * y) (t * z) := by unfold v; module
theorem ad (x y z x' y' z' : ℝ) : v x y z + v x' y' z' = v (x + x') (y + y') (z + z') := by unfold v; module

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

theorem f00 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 0) (simpleRoot 0) = 1 := by
  exact F16.Glue.geometricForm_simpleRoot_self _
theorem f01 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 0) (simpleRoot 1) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 0 1 = 3 from rfl]; simp
theorem f02 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 0) (simpleRoot 2) = 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 0 2 = 2 from rfl]; simp
theorem f10 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 1) (simpleRoot 0) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 1 0 = 3 from rfl]; simp
theorem f11 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 1) (simpleRoot 1) = 1 := by
  exact F16.Glue.geometricForm_simpleRoot_self _
theorem f12 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 1) (simpleRoot 2) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 1 2 = 3 from rfl]; simp
theorem f20 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 2) (simpleRoot 0) = 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 2 0 = 2 from rfl]; simp
theorem f21 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 2) (simpleRoot 1) = -(1 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, show (CoxeterMatrix.A 3) 2 1 = 3 from rfl]; simp
theorem f22 : F16.CoxeterMatrix.geometricForm (CoxeterMatrix.A 3) (simpleRoot 2) (simpleRoot 2) = 1 := by
  exact F16.Glue.geometricForm_simpleRoot_self _

theorem s0 (x y z : ℝ) : ρ (cs.simple 0) (v x y z) = v (y - x) y z := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp only [v, map_add, map_smul, f00, f01, f02, smul_eq_mul]
  module

theorem s1 (x y z : ℝ) : ρ (cs.simple 1) (v x y z) = v x (x + z - y) z := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp only [v, map_add, map_smul, f10, f11, f12, smul_eq_mul]
  module

theorem s2 (x y z : ℝ) : ρ (cs.simple 2) (v x y z) = v x y (y - z) := by
  rw [F16.Glue.geometricRepresentation_simple_apply]
  simp only [v, map_add, map_smul, f20, f21, f22, smul_eq_mul]
  module

theorem m0 : (-simpleRoot 0 : Fin 3 →₀ ℝ) = v (-1) 0 0 := by rw [r0, ng, neg_zero]
theorem m1 : (-simpleRoot 1 : Fin 3 →₀ ℝ) = v 0 (-1) 0 := by rw [r1, ng, neg_zero]
theorem m2 : (-simpleRoot 2 : Fin 3 →₀ ℝ) = v 0 0 (-1) := by rw [r2, ng, neg_zero]

omit [Finite W] in
theorem pr2 (comm) : ({0, 2} : Finset (Fin 3)).noncommProd cs.simple comm = cs.simple 0 * cs.simple 2 :=
  (Finset.noncommProd_insert_of_notMem ({2} : Finset (Fin 3)) 0 cs.simple comm (by decide)).trans (by rw [Finset.noncommProd_singleton])

theorem app4 (g : W) (u : Fin 3 →₀ ℝ) : ρ (g ^ 4) u = ρ g (ρ g (ρ g (ρ g u))) := by
  rw [show g ^ 4 = g * (g * (g * g)) by simp only [pow_succ, pow_zero, one_mul, mul_assoc], F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
theorem app2 (g : W) (u : Fin 3 →₀ ℝ) : ρ (g ^ 2) u = ρ g (ρ g u) := by
  rw [show g ^ 2 = g * g by simp only [pow_succ, pow_zero, one_mul], F16.Glue.geometricRepresentation_mul_apply]

theorem vall (u : Fin 3 →₀ ℝ) : u = v (u 0) (u 1) (u 2) := by
  ext i; fin_cases i
  · exact (v0 _ _ _).symm
  · exact (v1 _ _ _).symm
  · exact (v2 _ _ _).symm

theorem not_comm {i j : Fin 3} (h : ρ (cs.simple i) (ρ (cs.simple j) (v 1 0 0 + v 0 0 1)) ≠ ρ (cs.simple j) (ρ (cs.simple i) (v 1 0 0 + v 0 0 1))) : χ.colour i ≠ χ.colour j := by
  intro e
  have := χ.comm i j e
  apply h
  rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, this]

theorem colours : χ.colour 0 ≠ χ.colour 1 ∧ χ.colour 2 ≠ χ.colour 1 := by
  refine ⟨not_comm cs χ ?_, not_comm cs χ ?_⟩
  · rw [ad, s0, s1, s1, s0, Ne, v_iff]; norm_num
  · rw [ad, s1, s2, s2, s1, Ne, v_iff]; norm_num

theorem irr : IsIrreducible (CoxeterMatrix.A 3) := FUSSFIX.irr_typeA (by norm_num)

/-- a list of three pairwise compatible labels -/
theorem cl (a : Fin 3 → Fin 3 →₀ ℝ) (inj : Function.Injective a) (hm : ∀ i, a i ∈ aPos cs) (h : ∀ i j, i ≠ j → Compat χ (a i) (a j)) : Lists χ a := by
  refine ⟨inj, (F76.OneSheet.isCluster_iff cs χ _).2 ⟨(F44.Bridge.mem_gammaC_iff χ _).2 ⟨?_, ?_⟩, by rw [Finset.card_image_of_injective _ inj]; rfl⟩⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hm i
  · intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h i j fun e => hxy (by rw [e])

/-- the polynomials `[k]_m` for `k ≤ 4` -/
theorem cheb (m : ℝ) : (Polynomial.Chebyshev.S ℝ 1).eval m = m ∧ (Polynomial.Chebyshev.S ℝ 2).eval m = m ^ 2 - 1 ∧ (Polynomial.Chebyshev.S ℝ 3).eval m = m ^ 3 - 2 * m := by
  have s1 : (Polynomial.Chebyshev.S ℝ 1).eval m = m := by rw [Polynomial.Chebyshev.S_one, Polynomial.eval_X]
  have s2 : (Polynomial.Chebyshev.S ℝ 2).eval m = m ^ 2 - 1 := by rw [Polynomial.Chebyshev.S_two]; simp
  refine ⟨s1, s2, ?_⟩
  rw [show (3 : ℤ) = 1 + 2 by norm_num, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, show (1 : ℤ) + 1 = 2 by norm_num, s1, s2]; ring

section W
variable (h0 : χ.colour 0 = false) (h1 : χ.colour 1 = true) (h2 : χ.colour 2 = false)
include h0 h1 h2

theorem pFW : χ.prod false = cs.simple 0 * cs.simple 2 := by
  have e : (Finset.univ.filter fun i => χ.colour i = false) = {0, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  exact pr2 cs _

theorem pTW : χ.prod true = cs.simple 1 := by
  have e : (Finset.univ.filter fun i => χ.colour i = true) = {1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  exact Finset.noncommProd_singleton _ _

theorem gamW (x y z : ℝ) : ρ (χ.prod true * χ.prod false) (v x y z) = v (y - x) (y - x + (y - z) - y) (y - z) := by
  rw [pFW cs χ h0 h1 h2, pTW cs χ h0 h1 h2]
  simp only [F16.Glue.geometricRepresentation_mul_apply, s0, s1, s2]

theorem genW (x y z : ℝ) (h : v x y z ≠ v 1 0 0 ∧ v x y z ≠ v 0 0 1 ∧ v x y z ≠ v 0 (-1) 0) : Rphi χ (v x y z) = v (y - x) (y - x + (y - z) - y) (y - z) := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_right, gamW cs χ h0 h1 h2]
  all_goals
    obtain ⟨n0, n2, n1⟩ := h
    rintro ⟨i, hi, h⟩
    fin_cases i
    all_goals first | exact n0 (Eq.trans h r0) | exact n1 (Eq.trans h m1) | exact n2 (Eq.trans h r2) | (simp [h0, h1, h2] at hi)

theorem RW0 : Rphi χ (v (-1) 0 0) = v 1 1 0 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW1 : Rphi χ (v 0 0 (-1)) = v 0 1 1 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW2 : Rphi χ (v 0 1 0) = v 1 1 1 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW3 : Rphi χ (v 1 1 0) = v 0 0 1 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW4 : Rphi χ (v 0 1 1) = v 1 0 0 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW5 : Rphi χ (v 1 1 1) = v 0 (-1) 0 := by
  rw [genW cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RW6 : Rphi χ (v 0 0 1) = v 0 0 (-1) := by
  unfold Rphi; rw [ite_eq_left ⟨2, h2, r2.symm⟩, ng]; norm_num

theorem RW7 : Rphi χ (v 1 0 0) = v (-1) 0 0 := by
  unfold Rphi; rw [ite_eq_left ⟨0, h0, r0.symm⟩, ng]; norm_num

theorem RW8 : Rphi χ (v 0 (-1) 0) = v 0 1 0 := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_left ⟨1, h1, m1.symm⟩, ng]
  · norm_num
  · rintro ⟨i, hi, h⟩
    fin_cases i
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, v_iff] at h
    all_goals norm_num at h

theorem ordW : χ.order = 4 := by
  unfold Bicolouring.order
  have h : ∀ u : Fin 3 →₀ ℝ, ρ ((χ.prod true * χ.prod false) ^ 4) u = u := fun u => by
    rw [vall u, app4]
    simp only [gamW cs χ h0 h1 h2, v_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have h4 : (χ.prod true * χ.prod false) ^ 4 = 1 :=
    F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun u => by rw [h, map_one]; rfl)
  have h2' : ¬ (χ.prod true * χ.prod false) ^ 2 = 1 := fun e => by
    have : ρ ((χ.prod true * χ.prod false) ^ 2) (v 1 0 0) = ρ 1 (v 1 0 0) := by rw [e]
    rw [app2, gamW cs χ h0 h1 h2, gamW cs χ h0 h1 h2, F16.Glue.geometricRepresentation_one_apply, v_iff] at this
    norm_num at this
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2') (by simpa using h4)

theorem lvlW : v (-1) 0 0 ∈ lev χ 0 ∧ v 0 0 (-1) ∈ lev χ 0 ∧ v 0 1 0 ∈ lev χ 1 ∧ v 1 1 0 ∈ lev χ 2 ∧ v 0 1 1 ∈ lev χ 2 ∧ v 1 1 1 ∈ lev χ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lev]; exact ⟨v (-1) 0 0, ⟨0, h0, m0.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v 0 0 (-1), ⟨2, h2, m2.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v 0 1 0, ⟨1, h1, r1.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v (-1) 0 0, ⟨0, h0, m0.symm⟩, RW0 cs χ h0 h1 h2⟩
  · simp only [lev]; exact ⟨v 0 0 (-1), ⟨2, h2, m2.symm⟩, RW1 cs χ h0 h1 h2⟩
  · simp only [lev]; exact ⟨v 0 1 0, ⟨1, h1, r1.symm⟩, RW2 cs χ h0 h1 h2⟩

theorem laW : Lists χ ![v (-1) 0 0, v 0 0 (-1), v 0 1 0] := by
  have hL := F44.OptApi.levelsL1_at cs irr χ
  have ho := ordW cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlW cs χ h0 h1 h2
  refine cl cs χ _ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v_iff] at h; norm_num at h)
  · intro i; fin_cases i
    · exact hL.1 _ (by omega) k0
    · exact hL.1 _ (by omega) k1
    · exact hL.1 _ (by omega) k2
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · refine ⟨0, 0, ?_, ?_⟩
      · change v (-1) 0 0 = _; rw [m0]
      · change (v 0 0 (-1)) 0 = 0; rw [v0]
    · refine ⟨0, 0, ?_, ?_⟩
      · change v (-1) 0 0 = _; rw [m0]
      · change (v 0 1 0) 0 = 0; rw [v0]
    · refine ⟨0, 2, ?_, ?_⟩
      · change v 0 0 (-1) = _; rw [m2]
      · change (v (-1) 0 0) 2 = 0; rw [v2]
    · refine ⟨0, 2, ?_, ?_⟩
      · change v 0 0 (-1) = _; rw [m2]
      · change (v 0 1 0) 2 = 0; rw [v2]
    · refine ⟨2, 1, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 1 0)) = _; rw [RW2 cs χ h0 h1 h2, RW5 cs χ h0 h1 h2, m1]
      · change (Rphi χ (Rphi χ (v (-1) 0 0))) 1 = 0; rw [RW0 cs χ h0 h1 h2, RW3 cs χ h0 h1 h2, v1]
    · refine ⟨2, 1, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 1 0)) = _; rw [RW2 cs χ h0 h1 h2, RW5 cs χ h0 h1 h2, m1]
      · change (Rphi χ (Rphi χ (v 0 0 (-1)))) 1 = 0; rw [RW1 cs χ h0 h1 h2, RW4 cs χ h0 h1 h2, v1]

theorem lbW : Lists χ ![v 1 1 0, v 0 1 1, v 1 1 1] := by
  have hL := F44.OptApi.levelsL1_at cs irr χ
  have ho := ordW cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlW cs χ h0 h1 h2
  refine cl cs χ _ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v_iff] at h; norm_num at h)
  · intro i; fin_cases i
    · exact hL.1 _ (by omega) k3
    · exact hL.1 _ (by omega) k4
    · exact hL.1 _ (by omega) k5
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · refine ⟨2, 2, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 1 0)) = _; rw [RW3 cs χ h0 h1 h2, RW6 cs χ h0 h1 h2, m2]
      · change (Rphi χ (Rphi χ (v 0 1 1))) 2 = 0; rw [RW4 cs χ h0 h1 h2, RW7 cs χ h0 h1 h2, v2]
    · refine ⟨2, 2, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 1 0)) = _; rw [RW3 cs χ h0 h1 h2, RW6 cs χ h0 h1 h2, m2]
      · change (Rphi χ (Rphi χ (v 1 1 1))) 2 = 0; rw [RW5 cs χ h0 h1 h2, RW8 cs χ h0 h1 h2, v2]
    · refine ⟨2, 0, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 1 1)) = _; rw [RW4 cs χ h0 h1 h2, RW7 cs χ h0 h1 h2, m0]
      · change (Rphi χ (Rphi χ (v 1 1 0))) 0 = 0; rw [RW3 cs χ h0 h1 h2, RW6 cs χ h0 h1 h2, v0]
    · refine ⟨2, 0, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 1 1)) = _; rw [RW4 cs χ h0 h1 h2, RW7 cs χ h0 h1 h2, m0]
      · change (Rphi χ (Rphi χ (v 1 1 1))) 0 = 0; rw [RW5 cs χ h0 h1 h2, RW8 cs χ h0 h1 h2, v0]
    · refine ⟨1, 1, ?_, ?_⟩
      · change Rphi χ (v 1 1 1) = _; rw [RW5 cs χ h0 h1 h2, m1]
      · change (Rphi χ (v 1 1 0)) 1 = 0; rw [RW3 cs χ h0 h1 h2, v1]
    · refine ⟨1, 1, ?_, ?_⟩
      · change Rphi χ (v 1 1 1) = _; rw [RW5 cs χ h0 h1 h2, m1]
      · change (Rphi χ (v 0 1 1)) 1 = 0; rw [RW4 cs χ h0 h1 h2, v1]

theorem finW : ∃ (a a' : Fin 3 → Fin 3 →₀ ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ G.det = -1 ∧
    ∀ m, (brM χ a a' G m).det = -((m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) := by
  have ho := ordW cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlW cs χ h0 h1 h2
  have hLEV : ∀ {a : Fin 3 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs irr χ
  replace k0 := hLEV (by omega) k0
  replace k1 := hLEV (by omega) k1
  replace k2 := hLEV (by omega) k2
  replace k3 := hLEV (by omega) k3
  replace k4 := hLEV (by omega) k4
  replace k5 := hLEV (by omega) k5
  have n0 : ∀ i j : Fin 3, num χ (![v (-1) 0 0, v 0 0 (-1), v 0 1 0] i) (![v 1 1 0, v 0 1 1, v 1 1 1] j) = 0 := by
    intro i j
    unfold num
    fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5, ho]
  have hE : ∀ i j : Fin 3, Eab χ ![v (-1) 0 0, v 0 0 (-1), v 0 1 0] ![v 1 1 0, v 0 1 1, v 1 1 1] i j = !![3, 3, 4; 3, 3, 4; 2, 2, 3] i j := by
    intro i j
    unfold Eab time
    rw [n0]
    fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5]
  refine ⟨![v (-1) 0 0, v 0 0 (-1), v 0 1 0], ![v 1 1 0, v 0 1 1, v 1 1 1], !![-1, 0, -1; 0, -1, -1; 1, 1, 1], laW cs χ h0 h1 h2, lbW cs χ h0 h1 h2, ?_, ?_, fun m => ?_⟩
  · intro j
    rw [Fin.sum_univ_three, n0, n0, n0, FANPAIRS.lft_zero, FANPAIRS.lft_zero, FANPAIRS.lft_zero]
    fin_cases j <;> simp <;> (unfold v; module)
  · rw [Matrix.det_fin_three]; simp
  · obtain ⟨s1, s2, s3⟩ := cheb m
    rw [Matrix.det_fin_three]
    simp only [brM, Matrix.of_apply, hE]
    simp [s1, s2, s3]
    ring

end W

section B
variable (h0 : χ.colour 0 = true) (h1 : χ.colour 1 = false) (h2 : χ.colour 2 = true)
include h0 h1 h2

theorem pFB : χ.prod false = cs.simple 1 := by
  have e : (Finset.univ.filter fun i => χ.colour i = false) = {1} := by ext i; fin_cases i <;> simp [h0, h1, h2]
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  exact Finset.noncommProd_singleton _ _

theorem pTB : χ.prod true = cs.simple 0 * cs.simple 2 := by
  have e : (Finset.univ.filter fun i => χ.colour i = true) = {0, 2} := by ext i; fin_cases i <;> simp [h0, h1, h2]
  unfold Bicolouring.prod
  refine (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans ?_
  exact pr2 cs _

theorem gamB (x y z : ℝ) : ρ (χ.prod true * χ.prod false) (v x y z) = v (x + z - y - x) (x + z - y) (x + z - y - z) := by
  rw [pFB cs χ h0 h1 h2, pTB cs χ h0 h1 h2]
  simp only [F16.Glue.geometricRepresentation_mul_apply, s0, s1, s2]

theorem genB (x y z : ℝ) (h : v x y z ≠ v 0 1 0 ∧ v x y z ≠ v (-1) 0 0 ∧ v x y z ≠ v 0 0 (-1)) : Rphi χ (v x y z) = v (x + z - y - x) (x + z - y) (x + z - y - z) := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_right, gamB cs χ h0 h1 h2]
  all_goals
    obtain ⟨n1, n0, n2⟩ := h
    rintro ⟨i, hi, h⟩
    fin_cases i
    all_goals first | exact n0 (Eq.trans h m0) | exact n1 (Eq.trans h r1) | exact n2 (Eq.trans h m2) | (simp [h0, h1, h2] at hi)

theorem RB0 : Rphi χ (v 0 (-1) 0) = v 1 1 1 := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB1 : Rphi χ (v 1 0 0) = v 0 1 1 := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB2 : Rphi χ (v 0 0 1) = v 1 1 0 := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB3 : Rphi χ (v 1 1 1) = v 0 1 0 := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB4 : Rphi χ (v 0 1 1) = v 0 0 (-1) := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB5 : Rphi χ (v 1 1 0) = v (-1) 0 0 := by
  rw [genB cs χ h0 h1 h2 _ _ _ (by simp only [Ne, v_iff]; norm_num)]; norm_num

theorem RB6 : Rphi χ (v 0 1 0) = v 0 (-1) 0 := by
  unfold Rphi; rw [ite_eq_left ⟨1, h1, r1.symm⟩, ng]; norm_num

theorem RB7 : Rphi χ (v 0 0 (-1)) = v 0 0 1 := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_left ⟨2, h2, m2.symm⟩, ng]
  · norm_num
  · rintro ⟨i, hi, h⟩
    fin_cases i
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, v_iff] at h
    all_goals norm_num at h

theorem RB8 : Rphi χ (v (-1) 0 0) = v 1 0 0 := by
  unfold Rphi
  rw [ite_eq_right, ite_eq_left ⟨0, h0, m0.symm⟩, ng]
  · norm_num
  · rintro ⟨i, hi, h⟩
    fin_cases i
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, r0, r1, r2, v_iff] at h
    all_goals norm_num at h

theorem ordB : χ.order = 4 := by
  unfold Bicolouring.order
  have h : ∀ u : Fin 3 →₀ ℝ, ρ ((χ.prod true * χ.prod false) ^ 4) u = u := fun u => by
    rw [vall u, app4]
    simp only [gamB cs χ h0 h1 h2, v_iff]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have h4 : (χ.prod true * χ.prod false) ^ 4 = 1 :=
    F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun u => by rw [h, map_one]; rfl)
  have h2' : ¬ (χ.prod true * χ.prod false) ^ 2 = 1 := fun e => by
    have : ρ ((χ.prod true * χ.prod false) ^ 2) (v 1 0 0) = ρ 1 (v 1 0 0) := by rw [e]
    rw [app2, gamB cs χ h0 h1 h2, gamB cs χ h0 h1 h2, F16.Glue.geometricRepresentation_one_apply, v_iff] at this
    norm_num at this
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2') (by simpa using h4)

theorem lvlB : v 0 (-1) 0 ∈ lev χ 0 ∧ v 1 0 0 ∈ lev χ 1 ∧ v 0 0 1 ∈ lev χ 1 ∧ v 1 1 1 ∈ lev χ 2 ∧ v 0 1 1 ∈ lev χ 3 ∧ v 1 1 0 ∈ lev χ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lev]; exact ⟨v 0 (-1) 0, ⟨1, h1, m1.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v 1 0 0, ⟨0, h0, r0.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v 0 0 1, ⟨2, h2, r2.symm⟩, rfl⟩
  · simp only [lev]; exact ⟨v 0 (-1) 0, ⟨1, h1, m1.symm⟩, RB0 cs χ h0 h1 h2⟩
  · simp only [lev]; exact ⟨v 1 0 0, ⟨0, h0, r0.symm⟩, RB1 cs χ h0 h1 h2⟩
  · simp only [lev]; exact ⟨v 0 0 1, ⟨2, h2, r2.symm⟩, RB2 cs χ h0 h1 h2⟩

theorem laB : Lists χ ![v 0 (-1) 0, v 1 0 0, v 0 0 1] := by
  have hL := F44.OptApi.levelsL1_at cs irr χ
  have ho := ordB cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlB cs χ h0 h1 h2
  refine cl cs χ _ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v_iff] at h; norm_num at h)
  · intro i; fin_cases i
    · exact hL.1 _ (by omega) k0
    · exact hL.1 _ (by omega) k1
    · exact hL.1 _ (by omega) k2
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · refine ⟨0, 1, ?_, ?_⟩
      · change v 0 (-1) 0 = _; rw [m1]
      · change (v 1 0 0) 1 = 0; rw [v1]
    · refine ⟨0, 1, ?_, ?_⟩
      · change v 0 (-1) 0 = _; rw [m1]
      · change (v 0 0 1) 1 = 0; rw [v1]
    · refine ⟨2, 2, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 0 0)) = _; rw [RB1 cs χ h0 h1 h2, RB4 cs χ h0 h1 h2, m2]
      · change (Rphi χ (Rphi χ (v 0 (-1) 0))) 2 = 0; rw [RB0 cs χ h0 h1 h2, RB3 cs χ h0 h1 h2, v2]
    · refine ⟨2, 2, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 0 0)) = _; rw [RB1 cs χ h0 h1 h2, RB4 cs χ h0 h1 h2, m2]
      · change (Rphi χ (Rphi χ (v 0 0 1))) 2 = 0; rw [RB2 cs χ h0 h1 h2, RB5 cs χ h0 h1 h2, v2]
    · refine ⟨2, 0, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 0 1)) = _; rw [RB2 cs χ h0 h1 h2, RB5 cs χ h0 h1 h2, m0]
      · change (Rphi χ (Rphi χ (v 0 (-1) 0))) 0 = 0; rw [RB0 cs χ h0 h1 h2, RB3 cs χ h0 h1 h2, v0]
    · refine ⟨2, 0, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 0 0 1)) = _; rw [RB2 cs χ h0 h1 h2, RB5 cs χ h0 h1 h2, m0]
      · change (Rphi χ (Rphi χ (v 1 0 0))) 0 = 0; rw [RB1 cs χ h0 h1 h2, RB4 cs χ h0 h1 h2, v0]

theorem lbB : Lists χ ![v 1 1 1, v 0 1 1, v 1 1 0] := by
  have hL := F44.OptApi.levelsL1_at cs irr χ
  have ho := ordB cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlB cs χ h0 h1 h2
  refine cl cs χ _ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v_iff] at h; norm_num at h)
  · intro i; fin_cases i
    · exact hL.1 _ (by omega) k3
    · exact hL.1 _ (by omega) k4
    · exact hL.1 _ (by omega) k5
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · refine ⟨2, 1, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 1 1)) = _; rw [RB3 cs χ h0 h1 h2, RB6 cs χ h0 h1 h2, m1]
      · change (Rphi χ (Rphi χ (v 0 1 1))) 1 = 0; rw [RB4 cs χ h0 h1 h2, RB7 cs χ h0 h1 h2, v1]
    · refine ⟨2, 1, ?_, ?_⟩
      · change Rphi χ (Rphi χ (v 1 1 1)) = _; rw [RB3 cs χ h0 h1 h2, RB6 cs χ h0 h1 h2, m1]
      · change (Rphi χ (Rphi χ (v 1 1 0))) 1 = 0; rw [RB5 cs χ h0 h1 h2, RB8 cs χ h0 h1 h2, v1]
    · refine ⟨1, 2, ?_, ?_⟩
      · change Rphi χ (v 0 1 1) = _; rw [RB4 cs χ h0 h1 h2, m2]
      · change (Rphi χ (v 1 1 1)) 2 = 0; rw [RB3 cs χ h0 h1 h2, v2]
    · refine ⟨1, 2, ?_, ?_⟩
      · change Rphi χ (v 0 1 1) = _; rw [RB4 cs χ h0 h1 h2, m2]
      · change (Rphi χ (v 1 1 0)) 2 = 0; rw [RB5 cs χ h0 h1 h2, v2]
    · refine ⟨1, 0, ?_, ?_⟩
      · change Rphi χ (v 1 1 0) = _; rw [RB5 cs χ h0 h1 h2, m0]
      · change (Rphi χ (v 1 1 1)) 0 = 0; rw [RB3 cs χ h0 h1 h2, v0]
    · refine ⟨1, 0, ?_, ?_⟩
      · change Rphi χ (v 1 1 0) = _; rw [RB5 cs χ h0 h1 h2, m0]
      · change (Rphi χ (v 0 1 1)) 0 = 0; rw [RB4 cs χ h0 h1 h2, v0]

theorem finB : ∃ (a a' : Fin 3 → Fin 3 →₀ ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ G.det = -1 ∧
    ∀ m, (brM χ a a' G m).det = -((m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) := by
  have ho := ordB cs χ h0 h1 h2
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := lvlB cs χ h0 h1 h2
  have hLEV : ∀ {a : Fin 3 →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p := HXT41.levIdx_eq cs irr χ
  replace k0 := hLEV (by omega) k0
  replace k1 := hLEV (by omega) k1
  replace k2 := hLEV (by omega) k2
  replace k3 := hLEV (by omega) k3
  replace k4 := hLEV (by omega) k4
  replace k5 := hLEV (by omega) k5
  have n0 : ∀ i j : Fin 3, num χ (![v 0 (-1) 0, v 1 0 0, v 0 0 1] i) (![v 1 1 1, v 0 1 1, v 1 1 0] j) = 0 := by
    intro i j
    unfold num
    fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5, ho]
  have hE : ∀ i j : Fin 3, Eab χ ![v 0 (-1) 0, v 1 0 0, v 0 0 1] ![v 1 1 1, v 0 1 1, v 1 1 0] i j = !![3, 4, 4; 2, 3, 3; 2, 3, 3] i j := by
    intro i j
    unfold Eab time
    rw [n0]
    fin_cases i <;> fin_cases j <;> simp [k0, k1, k2, k3, k4, k5]
  refine ⟨![v 0 (-1) 0, v 1 0 0, v 0 0 1], ![v 1 1 1, v 0 1 1, v 1 1 0], !![-1, -1, -1; 1, 0, 1; 1, 1, 0], laB cs χ h0 h1 h2, lbB cs χ h0 h1 h2, ?_, ?_, fun m => ?_⟩
  · intro j
    rw [Fin.sum_univ_three, n0, n0, n0, FANPAIRS.lft_zero, FANPAIRS.lft_zero, FANPAIRS.lft_zero]
    fin_cases j <;> simp <;> (unfold v; module)
  · rw [Matrix.det_fin_three]; simp
  · obtain ⟨s1, s2, s3⟩ := cheb m
    rw [Matrix.det_fin_three]
    simp only [brM, Matrix.of_apply, hE]
    simp [s1, s2, s3]
    ring

end B

theorem typeA3 : TYPEA3 := by
  intro W _ _ cs χ
  have key : ∃ (a a' : Fin 3 → Fin 3 →₀ ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ), Lists χ a ∧ Lists χ a' ∧ IsWindow χ a a' G ∧ G.det = -1 ∧
      ∀ m, (brM χ a a' G m).det = -((m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1)) := by
    obtain ⟨c1, c2⟩ := colours cs χ
    cases h1 : χ.colour 1
    · exact finB cs χ (by rw [h1] at c1; simpa using c1) h1 (by rw [h1] at c2; simpa using c2)
    · exact finW cs χ (by rw [h1] at c1; simpa using c1) h1 (by rw [h1] at c2; simpa using c2)
  obtain ⟨a, a', G, la, lb, hw, hd, hB⟩ := key
  have hF := ((FANCHAR.unitProof_FANCHAR _ W _ cs irr χ).1 _ _ la lb).2 _ hw
  have hfin := hF.2.1.1
  refine ⟨a, a', G, la, lb, hw, ⟨_, _, hF.2.1.2.1.choose_spec.1, hF.2.1.2.2.choose_spec.1⟩, fun U D hU hD => ?_⟩
  have h : ∀ m : ℝ, LinearMap.det (m • (1 : Module.End ℝ (cutSeq χ a a' G)) - (U + D)) = (m ^ 2 - 1) * (m ^ 4 - 2 * m ^ 2 - 1) := fun m => by
    have h := (hF.2.2 U D hU hD).1 m
    rw [hd, hB] at h; linarith
  exact ⟨h, nonreal _ h⟩

end TA3

end P5

section P6

open F1 F16 F74 FANPLACE

set_option linter.unusedSectionVars false

/-- **Section 9, the coordinates for `I_2(h)`.** `W` is irreducible of rank two, `i` is the node in `I_0`, `j` the node in `I_1`, `ψ = π/h`. Then `h ≥ 3`, `m_ij = h`, and there is exactly
one sequence `e_q`, `q ∈ ℤ`, with `e_0 = ω_i`, `e_1 = ω_j` and `e_{q-1} + e_{q+1} = 2 cos ψ e_q`. It has the following properties: `⟨e_p, e_q⟩ = cos((p-q)ψ) ⟨e_0, e_0⟩`, with
`⟨e_0, e_0⟩ > 0`, so all `e_q` have the same length, and the angle from `e_q` to `e_{q+1}` is `ψ`; `e_{q+h} = -e_q`; `s_i e_q = e_{2-q}`, `s_j e_q = e_{-q}`; `W` consists of the maps
`e_q ↦ e_{±q+2c}`, `c ∈ ℤ`; `γ = c_0 c_1` maps `e_q` to `e_{q+2}`; and the place at the time `t` has the vector `l_(t,x) = e_t`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: A sequence with the recursion is determined by its terms at 0 and 1, in both directions. So e_q exists and
is unique. The reflection s_i fixes e_1 and sends e_0 to e_2. Both q -> s_i e_q and q -> e_(2-q) satisfy the
recursion, so they are equal. In the same way s_j e_q = e_(-q). So c_0 c_1 maps e_q to e_(q+2), and by induction on
the length each element of W has the form q -> 2c+q or q -> 2c-q. The inner product with e_0 satisfies the recursion
of the cosine with the same start values: s_j fixes e_0 and exchanges e_1 and e_(-1), so 2 <e_0, e_1> = 2 cos(psi)
<e_0, e_0>. The powers of c_0 c_1 give the inner products of all pairs. The formula e_(q+h) = -e_q is a library
theorem for rank 2.

Fidelity: The weights of the statement are half of the library weights, that is, the printed ones. The angle is given
by the inner products. -/
def COORDS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∃ i j : B, χ.colour i = false ∧ χ.colour j = true ∧ (∀ x, x = i ∨ x = j) ∧ 3 ≤ χ.order ∧ M i j = χ.order ∧
      ∃ e : ℤ → B →₀ ℝ, (∀ f : ℤ → B →₀ ℝ, (f 0 = (1 / 2 : ℝ) • ω i ∧ f 1 = (1 / 2 : ℝ) • ω j ∧ ∀ q, f (q - 1) + f (q + 1) = (2 * Real.cos (Real.pi / χ.order)) • f q) ↔ f = e) ∧
        0 < ip M (e 0) (e 0) ∧ (∀ p q : ℤ, ip M (e p) (e q) = Real.cos (((p - q : ℤ) : ℝ) * (Real.pi / χ.order)) * ip M (e 0) (e 0)) ∧
        (∀ q, e (q + χ.order) = -e q) ∧
        (∀ q, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (e q) = e (2 - q) ∧ F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (e q) = e (-q)) ∧
        (∀ w : W, ∃ c : ℤ, (∀ q, F16.CoxeterSystem.geometricRepresentation cs w (e q) = e (q + 2 * c)) ∨ ∀ q, F16.CoxeterSystem.geometricRepresentation cs w (e q) = e (-q + 2 * c)) ∧
        (∀ c : ℤ, (∃ w : W, ∀ q, F16.CoxeterSystem.geometricRepresentation cs w (e q) = e (q + 2 * c)) ∧
          ∃ w : W, ∀ q, F16.CoxeterSystem.geometricRepresentation cs w (e q) = e (-q + 2 * c)) ∧
        (∀ q, F16.CoxeterSystem.geometricRepresentation cs (gam χ) (e q) = e (q + 2)) ∧
        ∀ x : ℤ × B, Pl χ x → ll χ ω x = e x.1

theorem seq_ext {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℝ} {f g : ℤ → V} (hf : ∀ q, f (q - 1) + f (q + 1) = a • f q) (hg : ∀ q, g (q - 1) + g (q + 1) = a • g q)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  have key : ∀ n : ℕ, (f n = g n ∧ f (n + 1) = g (n + 1)) ∧ (f (-n) = g (-n) ∧ f (-n + 1) = g (-n + 1)) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih
      refine ⟨⟨by push_cast; exact a2, ?_⟩, ?_, by push_cast; rw [show -((n : ℤ) + 1) + 1 = -n by ring]; exact a3⟩
      · have e1 := hf (n + 1); have e2 := hg (n + 1)
        rw [add_sub_cancel_right, a1, a2, ← e2, add_sub_cancel_right] at e1
        push_cast; exact add_left_cancel e1
      · have e1 := hf (-n); have e2 := hg (-n)
        rw [a3, a4, ← e2] at e1
        push_cast; rw [show -((n : ℤ) + 1) = -n - 1 by ring]; exact add_right_cancel e1
  funext q
  obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
  · exact (key n).1.1
  · exact (key n).2.1

theorem coords : COORDS := by
  intro B W _ _ M _ _ cs hM hB χ ω hω
  obtain ⟨i, j, h2, h3, hm⟩ := FTDIH.exists_two cs χ hM hB
  refine ⟨i, j, h2.white, h2.black, h2.all, h3, hm, ?_⟩
  have hij : i ≠ j := FTDIH.ne2 cs h2
  have hp : ∀ (e : Bool) (x : B), χ.colour x = e → (∀ y, χ.colour y = e → y = x) → χ.prod e = cs.simple x := by
    intro e x hx hy
    have hf : (Finset.univ.filter fun y => χ.colour y = e) = {x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨hy y, fun h => h ▸ hx⟩
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr hf (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton x cs.simple)
  have p1 : χ.prod true = cs.simple j := hp true j h2.black fun y hy => (h2.all y).resolve_left fun e => by rw [e, h2.white] at hy; exact absurd hy (by decide)
  have p0 : χ.prod false = cs.simple i := hp false i h2.white fun y hy => (h2.all y).resolve_right fun e => by rw [e, h2.black] at hy; exact absurd hy (by decide)
  have mulv : ∀ (u v : W) (x : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (u * v) x =
      F16.CoxeterSystem.geometricRepresentation cs u (F16.CoxeterSystem.geometricRepresentation cs v x) := fun u v x => F16.Glue.geometricRepresentation_mul_apply cs u v x
  have hsq : ∀ e : Bool, χ.prod e * χ.prod e = 1 := F44.Bridge.prod_mul_self cs χ
  let a : ℝ := 2 * Real.cos (Real.pi / χ.order)
  let e : ℤ → B →₀ ℝ := fun q => F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FTDIH.X cs χ ω i j q)
  have hX : ∀ q, FTDIH.X cs χ ω i j (q - 1) + FTDIH.X cs χ ω i j (q + 1) = a • FTDIH.X cs χ ω i j q := fun q => by
    rw [FTDIH.X_rec cs h2 hω q, hm]; simp only [a]; abel
  have he : ∀ q, e (q - 1) + e (q + 1) = a • e q := fun q => by simp only [e]; rw [← map_add, hX, map_smul]
  have hF : ∀ x : ℤ × B, Pl χ x → ll χ ω x = e x.1 := fun x hx => by
    have hn : FTDIH.nd i j x.1 = x.2 := by
      unfold Pl at hx
      unfold FTDIH.nd
      split_ifs with h
      · rw [show decide (x.1 % 2 = 1) = true from decide_eq_true h] at hx
        exact ((h2.all x.2).resolve_left fun h' => by rw [h', h2.white] at hx; exact absurd hx (by decide)).symm
      · rw [show decide (x.1 % 2 = 1) = false from decide_eq_false h] at hx
        exact ((h2.all x.2).resolve_right fun h' => by rw [h', h2.black] at hx; exact absurd hx (by decide)).symm
    simp only [e]; unfold ll Fs FTDIH.X
    rw [mulv, hn, map_smul, map_smul]
    try rw [map_smul]
  have g0 : Fs χ 0 = 1 := by
    unfold Fs HXT190.gT
    rw [show ((0 : ℤ) - 1) / 2 = -1 by norm_num, ite_eq_left (show (0 : ℤ) % 2 = 0 by norm_num), zpow_neg_one, mul_inv_rev, inv_mul_cancel_right, mul_inv_cancel]
  have g1 : Fs χ 1 = χ.prod false := by
    unfold Fs HXT190.gT
    rw [show ((1 : ℤ) - 1) / 2 = 0 by norm_num, ite_eq_right (show ¬ (1 : ℤ) % 2 = 0 by norm_num), zpow_zero, one_mul, mul_one]
  have oner : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs 1 x = x := fun x => by rw [map_one]; rfl
  have e0 : e 0 = (1 / 2 : ℝ) • ω i := by
    rw [← hF (0, i) (by unfold Pl; simp [h2.white])]; unfold ll; simp only; rw [g0, oner]
  have e1 : e 1 = (1 / 2 : ℝ) • ω j := by
    rw [← hF (1, j) (by unfold Pl; simp [h2.black])]; unfold ll; simp only
    rw [g1, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.black]; decide)]
  have uni : ∀ f : ℤ → B →₀ ℝ, f 0 = e 0 → f 1 = e 1 → (∀ q, f (q - 1) + f (q + 1) = a • f q) → ∀ q, f q = e q := fun f h h' h'' q => congrFun (seq_ext h'' he h h') q
  have hs : ∀ (w : W) (q : ℤ), F16.CoxeterSystem.geometricRepresentation cs w (e (q - 1)) + F16.CoxeterSystem.geometricRepresentation cs w (e (q + 1)) =
      a • F16.CoxeterSystem.geometricRepresentation cs w (e q) := fun w q => by rw [← map_add, he, map_smul]
  have t1 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (e 1) = e 1 := by
    rw [← p0, e1, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.black]; decide)]
  have t2 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (e 0) = e 0 := by
    rw [← p1, e0, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [h2.white]; decide)]
  have t3 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (e 0) = e 2 := by
    have k := FTDIH.two_sides cs h2 hω (x := i) (y := j) (by rw [h2.white, h2.black]; decide) 1
    rw [oner, oner, oner, h2.white, p0, hm] at k
    have k' := he 1
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, e1] at k'
    refine add_left_cancel (a := e 0) ?_
    rw [k', e0, map_smul, ← smul_add, k, smul_comm]
  have t4 : F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (e 1) = e (-1) := by
    have k := FTDIH.two_sides cs h2 hω (x := j) (y := i) (by rw [h2.white, h2.black]; decide) 1
    rw [oner, oner, oner, h2.black, p1, M.symmetric, hm] at k
    have k' := he 0
    rw [show (0 : ℤ) - 1 = -1 by norm_num, zero_add, e0] at k'
    refine add_right_cancel (b := e 1) ?_
    rw [k', e1, map_smul, ← smul_add, add_comm, k, smul_comm]
  have si : ∀ q, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (e q) = e (2 - q) := fun q => by
    refine congrFun (seq_ext (a := a) (f := fun q => F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (e q)) (g := fun q => e (2 - q)) (hs _) (fun q => ?_) ?_ ?_) q
    · rw [show 2 - (q - 1) = (2 - q) + 1 by ring, show 2 - (q + 1) = (2 - q) - 1 by ring, add_comm, he]
    · rw [t3]; rfl
    · rw [t1]; rfl
  have sj : ∀ q, F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (e q) = e (-q) := fun q => by
    refine congrFun (seq_ext (a := a) (f := fun q => F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (e q)) (g := fun q => e (-q)) (hs _) (fun q => ?_) ?_ ?_) q
    · rw [show -(q - 1) = -q + 1 by ring, show -(q + 1) = -q - 1 by ring, add_comm, he]
    · rw [t2]; rfl
    · rw [t4]
  have hg : ∀ q, F16.CoxeterSystem.geometricRepresentation cs (gam χ) (e q) = e (q + 2) := fun q => by
    unfold gam; rw [mulv, p0, p1, sj, si]; congr 1; ring
  have hgz : ∀ c q : ℤ, F16.CoxeterSystem.geometricRepresentation cs (gam χ ^ c) (e q) = e (q + 2 * c) := by
    intro c
    induction c using Int.induction_on with
    | zero => intro q; rw [zpow_zero, oner]; congr 1; ring
    | succ n ih => intro q; rw [zpow_add_one, mulv, hg, ih]; congr 1; ring
    | pred n ih =>
      intro q
      have h := hg (q - 2)
      rw [sub_add_cancel] at h
      rw [zpow_sub_one, mulv, ← h, F16.Glue.geometricRepresentation_inv_apply_apply, ih]; congr 1; ring
  have hpos : ∀ x : B →₀ ℝ, x ≠ 0 → 0 < F16.CoxeterMatrix.geometricForm M x x := fun x hx => F26.Glue.geometricForm_pos cs x hx
  refine ⟨e, fun f => ⟨fun ⟨a1, a2, a3⟩ => funext (uni f (a1.trans e0.symm) (a2.trans e1.symm) a3), fun h => by rw [h]; exact ⟨e0, e1, he⟩⟩, ?_, ?_, fun q => ?_, fun q => ⟨si q, sj q⟩,
    fun w => ?_, fun c => ⟨⟨gam χ ^ c, hgz c⟩, ⟨gam χ ^ c * cs.simple j, fun q => by rw [mulv, sj, hgz]⟩⟩, hg, hF⟩
  · unfold ip
    refine mul_pos two_pos (hpos _ fun h => ?_)
    have := hω i i
    rw [e0] at h
    have h' : ω i = 0 := (smul_eq_zero.1 h).resolve_left (by norm_num)
    rw [h', map_zero, ite_eq_left rfl] at this
    exact zero_ne_one this
  · have hN : ∀ q, ip M (e q) (e q) = ip M (e 0) (e 0) := fun q => by
      simp only [e]; unfold ip
      rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation, FTDIH.X_norm cs h2 hω h3 hm]
    have hc : ip M (e 0) (e 1) = Real.cos (Real.pi / χ.order) * ip M (e 0) (e 0) := by
      have k := he 0
      have r1 : ip M (e 0) (e (-1)) = ip M (e 0) (e 1) := by
        unfold ip; rw [← F16.Glue.geometricForm_geometricRepresentation cs (cs.simple j) (e 0) (e 1), t2, t4]
      have k' := congrArg (ip M (e 0)) k
      rw [show (0 : ℤ) - 1 = -1 by norm_num, zero_add] at k'
      have r2 : ip M (e 0) (e (-1) + e 1) = ip M (e 0) (e (-1)) + ip M (e 0) (e 1) := by unfold ip; rw [map_add]; ring
      have r3 : ip M (e 0) (a • e 0) = a * ip M (e 0) (e 0) := by unfold ip; rw [map_smul, smul_eq_mul]; ring
      rw [r2, r3, r1] at k'
      simp only [a] at k'; linarith
    have hh : ∀ (u : B →₀ ℝ) (c : ℝ), ip M u (e 0) = Real.cos ((0 - c) * (Real.pi / χ.order)) * ip M (e 0) (e 0) →
        ip M u (e 1) = Real.cos ((1 - c) * (Real.pi / χ.order)) * ip M (e 0) (e 0) → ∀ q : ℤ, ip M u (e q) = Real.cos (((q : ℝ) - c) * (Real.pi / χ.order)) * ip M (e 0) (e 0) := by
      intro u c c0 c1 q
      refine congrFun (seq_ext (a := a) (f := fun q => ip M u (e q)) (g := fun q : ℤ => Real.cos (((q : ℝ) - c) * (Real.pi / χ.order)) * ip M (e 0) (e 0)) (fun q => ?_) (fun q => ?_) ?_ ?_) q
      · have k := congrArg (ip M u) (he q)
        have r2 : ip M u (e (q - 1) + e (q + 1)) = ip M u (e (q - 1)) + ip M u (e (q + 1)) := by unfold ip; rw [map_add]; ring
        have r3 : ip M u (a • e q) = a * ip M u (e q) := by unfold ip; rw [map_smul, smul_eq_mul]; ring
        rw [← r2, k, r3, smul_eq_mul]
      · push_cast
        rw [show ((q : ℝ) - 1 - c) * (Real.pi / χ.order) = (q - c) * (Real.pi / χ.order) - Real.pi / χ.order by ring,
          show ((q : ℝ) + 1 - c) * (Real.pi / χ.order) = (q - c) * (Real.pi / χ.order) + Real.pi / χ.order by ring, Real.cos_sub, Real.cos_add, smul_eq_mul]
        simp only [a]; ring
      · simpa using c0
      · simpa using c1
    have hsymm : ∀ u v : B →₀ ℝ, ip M u v = ip M v u := fun u v => by unfold ip; rw [F16.Glue.geometricForm_comm]
    have inv : ∀ (w : W) (u v : B →₀ ℝ), ip M (F16.CoxeterSystem.geometricRepresentation cs w u) (F16.CoxeterSystem.geometricRepresentation cs w v) = ip M u v := fun w u v => by
      unfold ip; rw [F16.Glue.geometricForm_geometricRepresentation]
    intro p q
    rcases Int.even_or_odd' p with ⟨c, h | h⟩
    · have k := inv (gam χ ^ c) (e 0) (e (q - 2 * c))
      rw [hgz, hgz, hh (e 0) 0 (by simp) (by rw [hc]; simp), show 0 + 2 * c = p by omega, show q - 2 * c + 2 * c = q by omega] at k
      rw [k, ← Real.cos_neg, h]; congr 2; push_cast; ring
    · have k := inv (gam χ ^ c) (e 1) (e (q - 2 * c))
      rw [hgz, hgz, hh (e 1) 1 (by rw [hsymm, hc, zero_sub, neg_one_mul, Real.cos_neg]) (by rw [hN]; simp), show 1 + 2 * c = p by omega, show q - 2 * c + 2 * c = q by omega] at k
      rw [k, ← Real.cos_neg, h]; congr 2; push_cast; ring
  · have := FTDIH.X_half cs h2 hω h3 hm q
    simp only [e]; rw [this, map_neg]
  · induction w using cs.simple_induction_left with
    | one => exact ⟨0, Or.inl fun q => by rw [oner]; congr 1; ring⟩
    | mul_simple_left w x ih =>
      obtain ⟨c, h | h⟩ := ih <;> rcases h2.all x with rfl | rfl
      · exact ⟨1 - c, Or.inr fun q => by rw [mulv, h, si]; congr 1; ring⟩
      · exact ⟨-c, Or.inr fun q => by rw [mulv, h, sj]; congr 1; ring⟩
      · exact ⟨1 - c, Or.inl fun q => by rw [mulv, h, si]; congr 1; ring⟩
      · exact ⟨-c, Or.inl fun q => by rw [mulv, h, sj]; congr 1; ring⟩

end P6

section P8

open F1 F16 F74 FANPLACE

set_option linter.unusedSectionVars false

/-- `x[r]`: the place at the time `t + rh` with the node `i` for even `r` and `i*` for odd `r`. It is the `r`-th power of `x ↦ x[1] = (t + h, i*)`. -/
noncomputable def pw {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (r : ℤ) (x : ℤ × B) : ℤ × B :=
  (x.1 + r * χ.order, if r % 2 = 0 then x.2 else st x.2)

/-- `sh_m x = x[m]⁺`: the shift of the Fuss parameter `m`; it adds `L = mh + 2` to the time. -/
noncomputable def shm {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : ℤ × B) : ℤ × B :=
  ((pw χ st m x).1 + 2, (pw χ st m x).2)

/-- `x` and `x'` are lifts of one label: `x' = σ^k x` for an integer `k` (`n` steps of `σ` up from one of the two to the other). -/
def SameOrbit {B : Type} (σ : ℤ × B → ℤ × B) (x x' : ℤ × B) : Prop := ∃ n : ℕ, σ^[n] x = x' ∨ σ^[n] x' = x

/-- **Section 11.1, places and `m`-labels.** `⟨y|x⟩ = ⟨d_y, l_x⟩`, `L = mh + 2`, `m ≥ 1`.
(1) `x[r]` is a place, `(x[r])[r'] = x[r + r']`, `d_{x[r]} = (-1)^r d_x` and `l_{x[r]} = (-1)^r l_x` for all integers `r`; and `sh_1 (x[-1]) = x⁺`.
(2) Signs: `⟨y|x⟩ = δ_xy` if `t_x = t_y`; `≥ 0` if `0 ≤ t_y - t_x ≤ h - 1`; `≤ 0` if `1 ≤ t_x - t_y ≤ h + 1`; `≥ 0` if `h + 1 ≤ t_x - t_y ≤ 2h + 1`; `= 0` if `t_y - t_x = -1`;
`⟨x|y⁺⟩ = -⟨y|x⟩` and `⟨x|sh_m y⟩ = -(-1)^m ⟨y|x⟩` for all places.
(3) `sh_m` is a permutation of the places; it multiplies `d` and `l` by `(-1)^m γ`; each window of `L` consecutive times has exactly one lift of each `m`-label.
(4) Compatibility does not depend on the lifts: let `x`, `y` be lifts of two different `m`-labels with `0 ≤ t_x - t_y ≤ L - 1`. For all other lifts `x'`, `y'` of the two labels,
`⟨y'|x'⟩ = 0` if and only if `⟨y|x⟩ = 0` when `0 ≤ t_x' - t_y' ≤ L - 1`, and `⟨x'|y'⟩ = 0` if and only if `⟨y|x⟩ = 0` when `0 ≤ t_y' - t_x' ≤ L - 1`.
(5) The expansion coefficients do not change if `sh_m` is applied to all places: `G_{sh_m a, sh_m b} = G_ab`.
(6) For `k₀ ∈ ℤ`: `l_{(0,i)} = ω_i` for `i ∈ I_0`, and `z_j = (1, j)[k₀]`, `j ∈ I_1`, is at the time `k₀h + 1` and has `l_{z_j} = (-1)^{k₀} ω_j`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The map x -> x[1] changes the time by h, replaces i by i* and changes the sign of d and l. Induction in
both directions gives x[r] for all integers r. The shift sh_m is x[m] followed by a change of the time by 2, so it
multiplies d and l by (-1)^m gamma. It is a permutation of the places that moves the time by L, so each window of L
times has exactly one lift of each m-label. The signs are those of the library for m = 1; the range from h+1 to 2h+1
follows from the range from 1 to h+1 for x[-1] and the change of the sign. For (4) let x' and y' be other lifts of the
two m-labels. If they are shifted by the same number, the inner product is the same. If not, the order of the two is
reversed, and the rule for y and its next lift changes the inner product by a factor 1 or -1 and exchanges the two
places; for equal times both numbers are 0. For (5) apply the linear map of the shift to the expansion.

Fidelity: m >= 1, both colourings. The relation "in one orbit" is written with a natural number of shifts in one of
the two directions. -/
def MPLACES : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ m : ℕ, 1 ≤ m →
      (∀ x, Pl χ x → ∀ r : ℤ, Pl χ (pw χ st r x) ∧ (∀ r', pw χ st r' (pw χ st r x) = pw χ st (r + r') x) ∧ dd χ (pw χ st r x) = ((-1 : ℝ) ^ r) • dd χ x ∧
        ll χ ω (pw χ st r x) = ((-1 : ℝ) ^ r) • ll χ ω x ∧ shm χ st 1 (pw χ st (-1) x) = (x.1 + 2, x.2)) ∧
      (∀ x y, Pl χ x → Pl χ y →
        (x.1 = y.1 → ip M (dd χ y) (ll χ ω x) = if x = y then 1 else 0) ∧
        (0 ≤ y.1 - x.1 → y.1 - x.1 ≤ χ.order - 1 → 0 ≤ ip M (dd χ y) (ll χ ω x)) ∧
        (1 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order + 1 → ip M (dd χ y) (ll χ ω x) ≤ 0) ∧
        (χ.order + 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ 2 * χ.order + 1 → 0 ≤ ip M (dd χ y) (ll χ ω x)) ∧
        (y.1 - x.1 = -1 → ip M (dd χ y) (ll χ ω x) = 0) ∧
        ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = -ip M (dd χ y) (ll χ ω x) ∧
        ip M (dd χ x) (ll χ ω (shm χ st m y)) = -((-1) ^ m * ip M (dd χ y) (ll χ ω x))) ∧
      (Set.BijOn (shm χ st m) {x | Pl χ x} {x | Pl χ x} ∧
        (∀ x, Pl χ x → (shm χ st m x).1 = x.1 + (m * χ.order + 2) ∧
          dd χ (shm χ st m x) = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (gam χ) (dd χ x) ∧
          ll χ ω (shm χ st m x) = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x)) ∧
        ∀ x, Pl χ x → ∀ s : ℤ, ∃! x', Pl χ x' ∧ SameOrbit (shm χ st m) x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + (m * χ.order + 2) - 1) ∧
      (∀ x y x' y', Pl χ x → Pl χ y → Pl χ x' → Pl χ y' → ¬ SameOrbit (shm χ st m) x y → SameOrbit (shm χ st m) x x' → SameOrbit (shm χ st m) y y' →
        0 ≤ x.1 - y.1 → x.1 - y.1 ≤ (m * χ.order + 2) - 1 →
          (0 ≤ x'.1 - y'.1 → x'.1 - y'.1 ≤ (m * χ.order + 2) - 1 → (ip M (dd χ y') (ll χ ω x') = 0 ↔ ip M (dd χ y) (ll χ ω x) = 0)) ∧
          (0 ≤ y'.1 - x'.1 → y'.1 - x'.1 ≤ (m * χ.order + 2) - 1 → (ip M (dd χ x') (ll χ ω y') = 0 ↔ ip M (dd χ y) (ll χ ω x) = 0))) ∧
      (∀ (S : Finset (ℤ × B)) (g : ℤ × B → ℝ) (b : ℤ × B), (∀ a ∈ S, Pl χ a) → Pl χ b → dd χ b = ∑ a ∈ S, g a • dd χ a →
        dd χ (shm χ st m b) = ∑ a ∈ S, g a • dd χ (shm χ st m a)) ∧
      ∀ k₀ : ℤ, (∀ i, χ.colour i = false → ll χ ω (0, i) = (1 / 2 : ℝ) • ω i) ∧
        ∀ j, χ.colour j = true → Pl χ (pw χ st k₀ (1, j)) ∧ (pw χ st k₀ (1, j)).1 = k₀ * χ.order + 1 ∧ ll χ ω (pw χ st k₀ (1, j)) = ((-1 : ℝ) ^ k₀) • ((1 / 2 : ℝ) • ω j)

/-- The numbers `∑ c_x k_x` for the expressions `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`; `k` is any cost of the places. -/
def Costs {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℤ × B → ℝ) (s : ℤ) (v : B →₀ ℝ) : Set ℝ :=
  {r | ∃ c : ℤ × B → ℝ, (∀ x, 0 ≤ c x) ∧ v = ∑ x ∈ FANWEIGHT.Win χ s, c x • dd χ x ∧ r = ∑ x ∈ FANWEIGHT.Win χ s, c x * k x}

/-- **Section 11.3, the functions `W^ν_s`.** Let `φ` be a function with `φ(j) > 0` for `1 ≤ j ≤ h` (by the clause on the two weights this holds for `φ₁` and `φ₂`) and `ρ > 0`. For `v ≥ 0`
in frame `s` the minimum `W_s(v)` of `∑ c_x ρ_x φ(t_x - s + 1)` over all expressions `v = ∑ c_x d_x`, `c_x ≥ 0`, `s ≤ t_x ≤ s + h - 1`, exists; `W_s(v) > 0` for `v ≠ 0`; and `W_s` is
sublinear: `W_s(rv) = r W_s(v)` for `r ≥ 0` and `W_s(v + v') ≤ W_s(v) + W_s(v')`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The costs of the expressions of v with a cost at most r_0 form a closed and bounded set of coefficient
vectors, because all weights are positive. So it is compact, and the minimum exists. If the minimum is 0, all
coefficients are 0, and v = 0. If c is an expression of v and c' one of v', then c + c' is an expression of v + v',
and r c is one of r v. So the minimum is subadditive, and it is homogeneous, by the same argument with 1/r.

Fidelity: The minimum is taken over the expressions with places in the window from s to s+h-1. The existence of an
expression for v in the given cone is a library theorem. -/
def MINIMA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (φ : ℝ → ℝ) (ρ : B → ℝ), (∀ j : ℝ, 1 ≤ j → j ≤ χ.order → 0 < φ j) → (∀ i, 0 < ρ i) → ∀ s : ℤ,
      ∃ Ws : (B →₀ ℝ) → ℝ, (∀ v, Nonneg χ ω s v → IsLeast (Costs χ (fun x => ρ x.2 * φ ((x.1 : ℝ) - s + 1)) s v) (Ws v) ∧ (v ≠ 0 → 0 < Ws v) ∧ ∀ r : ℝ, 0 ≤ r → Ws (r • v) = r * Ws v) ∧
        ∀ v v', Nonneg χ ω s v → Nonneg χ ω s v' → Ws (v + v') ≤ Ws v + Ws v'

/-- **Section 9.3, the bipartite case.** Let `ξ = 0` on `I_0` and `ξ = 1` on `I_1`. If `ξ` is a height function of the order `l` of the simple reflections, then their product is `γ = c_0 c_1`
(and there is such an order); the places of `ξ` are the places of Section 1, and `l^ξ_x = γ^((t - ξ(i))/2) ω_i = l_x`, `d^ξ_x = l^ξ_x - γ l^ξ_x = d_x`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Put the nodes of I_0 before the nodes of I_1. Nodes of one class are not joined, so the function 0, 1 is a
height function of this order, and the product of the reflections is c_0 c_1. The places of the height function are
the pairs with t - xi(i) even, and these are the places of the text. As gamma moves l by 2 in the time,
gamma^((t-xi(i))/2) omega_i = l_x, because omega_i is l at the time xi(i). The equation l - gamma l = d is the library
equation.

Fidelity: Both colourings. The equality of the products for all orders with one height function is the clause HEIGHT. -/
def BIPART : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ ξ : B → ℤ, (∀ i, ξ i = if χ.colour i then 1 else 0) →
      (∃ l : List B, (∀ i, i ∈ l) ∧ l.Nodup ∧ FTACY.HeightOf M l ξ ∧ (l.map cs.simple).prod = gam χ) ∧
      ∀ x : ℤ × B, (Pl χ x ↔ (2 : ℤ) ∣ x.1 - ξ x.2) ∧ (Pl χ x →
        F16.CoxeterSystem.geometricRepresentation cs (gam χ ^ ((x.1 - ξ x.2) / 2)) ((1 / 2 : ℝ) • ω x.2) = ll χ ω x ∧
        ll χ ω x - F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x) = dd χ x)

/-- One lift in each window, for a map that adds a positive number `N` to the time and permutes the places. -/
theorem window {B : Type} (σ : ℤ × B → ℤ × B) (P : ℤ × B → Prop) (N : ℤ) (hN : 0 < N) (h1 : ∀ x, P x → (σ x).1 = x.1 + N) (hσ : Set.BijOn σ {x | P x} {x | P x}) :
    (∀ n x, P x → P (σ^[n] x) ∧ (σ^[n] x).1 = x.1 + n * N) ∧ ∀ x, P x → ∀ s : ℤ, ∃! x', P x' ∧ SameOrbit σ x x' ∧ s ≤ x'.1 ∧ x'.1 ≤ s + N - 1 := by
  have hit : ∀ (n : ℕ) x, P x → P (σ^[n] x) ∧ (σ^[n] x).1 = x.1 + n * N := by
    intro n; induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      obtain ⟨a, b⟩ := ih x hx
      rw [Function.iterate_succ_apply']
      exact ⟨hσ.mapsTo a, by rw [h1 _ a, b]; push_cast; ring⟩
  have hinj : ∀ (n : ℕ) x y, P x → P y → σ^[n] x = σ^[n] y → x = y := by
    intro n; induction n with
    | zero => exact fun x y _ _ h => h
    | succ n ih =>
      intro x y hx hy h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih x y hx hy (hσ.injOn (hit n x hx).1 (hit n y hy).1 h)
  have hitB : ∀ (n : ℕ) x, P x → ∃ y, P y ∧ σ^[n] y = x := by
    intro n; induction n with
    | zero => exact fun x h => ⟨x, h, rfl⟩
    | succ n ih =>
      intro x h
      obtain ⟨y, hy, e⟩ := hσ.surjOn h
      obtain ⟨z, hz, e'⟩ := ih y hy
      exact ⟨z, hz, by rw [Function.iterate_succ_apply', e', e]⟩
  refine ⟨hit, fun x hx s => ?_⟩
  obtain ⟨k, r, hr0, hr1, e⟩ : ∃ k r : ℤ, 0 ≤ r ∧ r < N ∧ s - x.1 = k * N - r := by
    refine ⟨-((x.1 - s) / N), (x.1 - s) % N, Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN, ?_⟩
    have := Int.emod_add_mul_ediv (x.1 - s) N
    linarith
  have key : ∃ x', P x' ∧ SameOrbit σ x x' ∧ x'.1 = x.1 + k * N := by
    rcases le_total 0 k with hk | hk
    · lift k to ℕ using hk
      exact ⟨_, (hit k x hx).1, ⟨k, Or.inl rfl⟩, (hit k x hx).2⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := ⟨k.natAbs, by omega⟩
      obtain ⟨y, hy, e'⟩ := hitB n x hx
      have := (hit n y hy).2
      rw [e'] at this
      exact ⟨y, hy, ⟨n, Or.inr e'⟩, by rw [this]; ring⟩
  obtain ⟨x', h1', h2, h3⟩ := key
  refine ⟨x', ⟨h1', h2, by linarith, by linarith⟩, ?_⟩
  rintro u ⟨hu, ⟨n, hn⟩, h4, h5⟩
  obtain ⟨m, hm⟩ := h2
  have e1 : ∀ (k : ℕ) (p q : ℤ × B), P p → σ^[k] p = q → q.1 = p.1 + k * N := fun k p q hp h => by rw [← h, (hit k p hp).2]
  have cmp : ∀ a b : ℤ, a * N < b * N + N → b * N < a * N + N → a = b := fun a b h h' => by
    have h6 : (a - b) * N < 1 * N := by linarith
    have h7 : (b - a) * N < 1 * N := by linarith
    have := lt_of_mul_lt_mul_right h6 hN.le
    have := lt_of_mul_lt_mul_right h7 hN.le
    omega
  rcases hn with hn | hn <;> rcases hm with hm | hm
  · have a1 := e1 _ _ _ hx hn; have a2 := e1 _ _ _ hx hm
    have : (n : ℤ) = m := cmp _ _ (by linarith) (by linarith)
    have : n = m := by exact_mod_cast this
    rw [← hn, ← hm, this]
  · have a1 := e1 _ _ _ hx hn; have a2 := e1 _ _ _ h1' hm
    have : (n : ℤ) = -m := cmp _ _ (by linarith) (by linarith)
    have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hn0; subst hm0
    exact hn.symm.trans hm.symm
  · have a1 := e1 _ _ _ hu hn; have a2 := e1 _ _ _ hx hm
    have : (-n : ℤ) = m := cmp _ _ (by linarith) (by linarith)
    have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hn0; subst hm0
    exact hn.trans hm
  · have a1 := e1 _ _ _ hu hn; have a2 := e1 _ _ _ h1' hm
    have : (-n : ℤ) = -m := cmp _ _ (by linarith) (by linarith)
    have : n = m := by omega
    subst this
    exact hinj n u x' hu h1' (hn.trans hm.symm)

theorem mplaces : MPLACES := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst m hm
  have hinv : Function.Involutive st := st_inv cs hst
  have hh : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hhz : (2 : ℤ) ≤ χ.order := by exact_mod_cast hh
  have hP2 : ∀ {x : ℤ × B}, Pl χ x → Pl χ (x.1 + 2, x.2) := fun h => pl_2 cs χ h
  -- the powers of `x ↦ x[1]`
  have hpp : ∀ r r' x, pw χ st r' (pw χ st r x) = pw χ st (r + r') x := by
    intro r r' x
    unfold pw
    refine Prod.ext (by simp only; ring) ?_
    simp only
    rcases Int.emod_two_eq_zero_or_one r with h | h <;> rcases Int.emod_two_eq_zero_or_one r' with h' | h'
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (by omega)]
    · rw [ite_eq_left h, ite_eq_right (show ¬ r' % 2 = 0 by omega), ite_eq_right (by omega)]
    · rw [ite_eq_left h', ite_eq_right (show ¬ r % 2 = 0 by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (show ¬ r' % 2 = 0 by omega), ite_eq_right (show ¬ r % 2 = 0 by omega), ite_eq_left (by omega), hinv]
  have hp0 : ∀ x, pw χ st 0 x = x := fun x => by unfold pw; simp
  have hp1 : ∀ x, pw χ st 1 x = (x.1 + χ.order, st x.2) := fun x => by unfold pw; simp
  have hm1 : ∀ x, pw χ st (-1) x = (x.1 - χ.order, st x.2) := fun x => by unfold pw; refine Prod.ext (by simp only; ring) (by simp)
  have hall : ∀ r : ℤ, ∀ x, Pl χ x → Pl χ (pw χ st r x) ∧ dd χ (pw χ st r x) = ((-1 : ℝ) ^ r) • dd χ x ∧ ll χ ω (pw χ st r x) = ((-1 : ℝ) ^ r) • ll χ ω x := by
    intro r
    induction r using Int.induction_on with
    | zero => intro x hx; rw [hp0, zpow_zero, one_smul, one_smul]; exact ⟨hx, rfl, rfl⟩
    | succ n ih =>
      intro x hx
      obtain ⟨a, b, c⟩ := ih x hx
      rw [← hpp, hp1]
      refine ⟨pl_h cs χ hM hst a, ?_, ?_⟩
      · rw [dd_h cs χ hM hst (pw χ st n x), b, zpow_add₀ (by norm_num), zpow_one, mul_neg_one, neg_smul]
      · rw [ll_h cs χ hM hω hst (pw χ st n x), c, zpow_add₀ (by norm_num), zpow_one, mul_neg_one, neg_smul]
    | pred n ih =>
      intro x hx
      obtain ⟨a, b, c⟩ := ih x hx
      have hs : pw χ st (-n) x = pw χ st 1 (pw χ st (-n - 1) x) := by rw [hpp, sub_add_cancel]
      have hq : Pl χ (pw χ st (-n - 1) x) := by
        rw [show (-(n : ℤ) - 1) = -n + -1 by ring, ← hpp, hm1]; exact pl_hb cs χ hM hst a
      refine ⟨hq, ?_, ?_⟩
      · have := dd_h cs χ hM hst (pw χ st (-n - 1) x)
        rw [hs, hp1, this] at b
        rw [← neg_neg (dd χ (pw χ st (-n - 1) x)), b, zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one, neg_smul]
      · have := ll_h cs χ hM hω hst (pw χ st (-n - 1) x)
        rw [hs, hp1, this] at c
        rw [← neg_neg (ll χ ω (pw χ st (-n - 1) x)), c, zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one, neg_smul]
  have hshm : ∀ x, Pl χ x → Pl χ (shm χ st m x) ∧ (shm χ st m x).1 = x.1 + (m * χ.order + 2) ∧
      dd χ (shm χ st m x) = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (gam χ) (dd χ x) ∧
      ll χ ω (shm χ st m x) = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x) := by
    intro x hx
    obtain ⟨a, b, c⟩ := hall m x hx
    refine ⟨hP2 a, by unfold shm pw; simp only; ring, ?_, ?_⟩
    · unfold shm; rw [dd_2, b, map_smul, zpow_natCast]
    · unfold shm; rw [ll_2, c, map_smul, zpow_natCast]
  have hbij : Set.BijOn (shm χ st m) {x | Pl χ x} {x | Pl χ x} := by
    refine ⟨fun x hx => (hshm x hx).1, fun x _ y _ h => ?_, fun x hx => ?_⟩
    · have h1 : pw χ st m x = pw χ st m y := by
        unfold shm at h
        have := Prod.mk.inj h
        exact Prod.ext (by linarith [this.1]) this.2
      have := congrArg (pw χ st (-m)) h1
      rwa [hpp, hpp, add_neg_cancel, hp0, hp0] at this
    · have hx2 : Pl χ (x.1 - 2, x.2) := by
        change Pl χ x at hx
        unfold Pl at hx ⊢; simp only at hx ⊢; rw [hx]; congr 1; exact propext (by omega)
      refine ⟨pw χ st (-m) (x.1 - 2, x.2), (hall _ _ hx2).1, ?_⟩
      unfold shm
      rw [hpp, neg_add_cancel, hp0]
      exact Prod.ext (by simp) rfl
  have hNpos : (0 : ℤ) < m * χ.order + 2 := by positivity
  obtain ⟨hit, hwin⟩ := window (shm χ st m) (Pl χ) _ hNpos (fun x hx => (hshm x hx).2.1) hbij
  have e3 : ∀ x y, Pl χ x → Pl χ y → ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = -ip M (dd χ y) (ll χ ω x) := fun x y hx hy => n4b cs χ hM hω hx hy
  have e4 : ∀ x y, Pl χ x → Pl χ y → ip M (dd χ x) (ll χ ω (shm χ st m y)) = -((-1) ^ m * ip M (dd χ y) (ll χ ω x)) := fun x y hx hy => by
    obtain ⟨a, b, c⟩ := hall m y hy
    unfold shm
    rw [e3 x _ hx a, b, ip_smul, zpow_natCast]
  have ipsm : ∀ (r : ℝ) (u v : B →₀ ℝ), ip M u (r • v) = r * ip M u v := fun r u v => by rw [ip_symm, ip_smul, ip_symm]
  have sq1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have e5 : ∀ x y, Pl χ x → Pl χ y → ip M (dd χ (shm χ st m y)) (ll χ ω (shm χ st m x)) = ip M (dd χ y) (ll χ ω x) := fun x y hx hy => by
    rw [(hshm y hy).2.2.1, (hshm x hx).2.2.2, ip_smul, ipsm, ip_rep, ← mul_assoc, sq1, one_mul]
  have e5n : ∀ (n : ℕ) x y, Pl χ x → Pl χ y → ip M (dd χ ((shm χ st m)^[n] y)) (ll χ ω ((shm χ st m)^[n] x)) = ip M (dd χ y) (ll χ ω x) := by
    intro n; induction n with
    | zero => exact fun x y _ _ => rfl
    | succ n ih => intro x y hx hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e5 _ _ (hit n x hx).1 (hit n y hy).1, ih x y hx hy]
  have ee : ∀ x y, Pl χ x → Pl χ y → x.1 = y.1 → ip M (dd χ y) (ll χ ω x) = if x = y then 1 else 0 := fun x y hx hy h => by
    rw [n1e cs χ hM hω hy hx h.symm]; simp only [eq_comm]
  have neg : ∀ x y, Pl χ x → Pl χ y → 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order + 1 → ip M (dd χ y) (ll χ ω x) ≤ 0 := fun x y hx hy h h' => n2 cs χ hM hω hy hx h h'
  -- two pairs of lifts with one shift number
  have shiftpair : ∀ x y x' y', Pl χ x → Pl χ y → Pl χ x' → Pl χ y' → SameOrbit (shm χ st m) x x' → SameOrbit (shm χ st m) y y' → x'.1 - x.1 = y'.1 - y.1 →
      ip M (dd χ y') (ll χ ω x') = ip M (dd χ y) (ll χ ω x) := by
    intro x y x' y' hx hy hx' hy' ⟨n, hn⟩ ⟨k, hk⟩ h
    have lin : ∀ (a b : ℕ), (a : ℤ) * (m * χ.order + 2) = b * (m * χ.order + 2) → a = b := fun a b h => by exact_mod_cast mul_right_cancel₀ hNpos.ne' h
    have pos : ∀ a : ℕ, (0 : ℤ) ≤ a * (m * χ.order + 2) := fun a => by positivity
    have zer : ∀ a : ℕ, (a : ℤ) * (m * χ.order + 2) = 0 → a = 0 := fun a h => by
      have := (mul_eq_zero.1 h).resolve_right hNpos.ne'; exact_mod_cast this
    rcases hn with hn | hn <;> rcases hk with hk | hk
    · have a1 := (hit n x hx).2; have a2 := (hit k y hy).2
      rw [hn] at a1; rw [hk] at a2
      have : n = k := lin _ _ (by linarith)
      subst this
      rw [← hn, ← hk, e5n n x y hx hy]
    · have a1 := (hit n x hx).2; have a2 := (hit k y' hy').2
      rw [hn] at a1; rw [hk] at a2
      have n0 : n = 0 := zer n (by linarith [pos n, pos k])
      have k0 : k = 0 := zer k (by linarith [pos n, pos k])
      subst n0; subst k0
      change x = x' at hn; change y' = y at hk
      rw [← hn, hk]
    · have a1 := (hit n x' hx').2; have a2 := (hit k y hy).2
      rw [hn] at a1; rw [hk] at a2
      have n0 : n = 0 := zer n (by linarith [pos n, pos k])
      have k0 : k = 0 := zer k (by linarith [pos n, pos k])
      subst n0; subst k0
      change x' = x at hn; change y = y' at hk
      rw [hn, ← hk]
    · have a1 := (hit n x' hx').2; have a2 := (hit k y' hy').2
      rw [hn] at a1; rw [hk] at a2
      have : n = k := lin _ _ (by linarith)
      subst this
      rw [← hn, ← hk, e5n n x' y' hx' hy']
  -- the time difference of two lifts is a multiple of `L`
  have mult : ∀ x x', Pl χ x → Pl χ x' → SameOrbit (shm χ st m) x x' → ∃ k : ℤ, x'.1 - x.1 = k * (m * χ.order + 2) := by
    rintro x x' hx hx' ⟨n, h | h⟩
    · have := (hit n x hx).2; rw [h] at this; exact ⟨n, by linarith⟩
    · have := (hit n x' hx').2; rw [h] at this; exact ⟨-n, by linarith⟩
  have trans' : ∀ x y z, Pl χ x → Pl χ y → Pl χ z → SameOrbit (shm χ st m) x y → SameOrbit (shm χ st m) x z → y = z ∨ SameOrbit (shm χ st m) y z := by
    intro x y z hx hy hz ⟨n, hn⟩ ⟨k, hk⟩
    have hinj : ∀ (n : ℕ) x y, Pl χ x → Pl χ y → (shm χ st m)^[n] x = (shm χ st m)^[n] y → x = y := by
      intro n; induction n with
      | zero => exact fun x y _ _ h => h
      | succ n ih =>
        intro x y hx hy h
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact ih x y hx hy (hbij.injOn (hit n x hx).1 (hit n y hy).1 h)
    right
    rcases hn with hn | hn <;> rcases hk with hk | hk
    · rcases le_total n k with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact ⟨d, Or.inl (by rw [← hn, ← hk, add_comm, Function.iterate_add_apply])⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact ⟨d, Or.inr (by rw [← hn, ← hk, add_comm, Function.iterate_add_apply])⟩
    · exact ⟨n + k, Or.inr (by rw [Function.iterate_add_apply, hk, hn])⟩
    · exact ⟨k + n, Or.inl (by rw [Function.iterate_add_apply, hn, hk])⟩
    · rcases le_total n k with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact ⟨d, Or.inr (hinj n _ _ (hit d z hz).1 hy (by rw [← Function.iterate_add_apply, hk, hn]))⟩
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        exact ⟨d, Or.inl (hinj k _ _ (hit d y hy).1 hz (by rw [← Function.iterate_add_apply, hn, hk]))⟩
  refine ⟨fun x hx r => ⟨(hall r x hx).1, fun r' => hpp r r' x, (hall r x hx).2.1, (hall r x hx).2.2, ?_⟩, fun x y hx hy => ⟨ee x y hx hy, fun h h' => n1 cs χ hM hω hy hx h h', neg x y hx hy,
    fun h h' => ?_, fun h => n3 cs χ hM hω hy hx (Or.inl (by linarith)), e3 x y hx hy, e4 x y hx hy⟩, ⟨hbij, fun x hx => (hshm x hx).2, hwin⟩, fun x y x' y' hx hy hx' hy' hne hxx hyy h h' => ⟨fun k k' => ?_, fun k k' => ?_⟩,
    fun S g b hS hb he => ?_, fun k₀ => ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · unfold shm; rw [show ((1 : ℕ) : ℤ) = 1 from rfl, hpp]
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hp0]
  · obtain ⟨a, b, c⟩ := hall (-1) x hx
    have h1 := neg (pw χ st (-1) x) y a hy (by rw [hm1]; simp only; linarith) (by rw [hm1]; simp only; linarith)
    rw [c, ipsm, zpow_neg_one] at h1
    norm_num at h1; exact h1
  · -- the same order of the two lifts
    obtain ⟨a, ha⟩ := mult x x' hx hx' hxx
    obtain ⟨b, hb⟩ := mult y y' hy hy' hyy
    have hab : a = b := by
      have h1 : (a - b) * (m * χ.order + 2) < 1 * (m * χ.order + 2 : ℤ) := by linarith
      have h2 : (b - a) * (m * χ.order + 2) < 1 * (m * χ.order + 2 : ℤ) := by linarith
      have := lt_of_mul_lt_mul_right h1 hNpos.le
      have := lt_of_mul_lt_mul_right h2 hNpos.le
      omega
    rw [shiftpair x y x' y' hx hy hx' hy' hxx hyy (by rw [ha, hb, hab])]
  · -- the other order
    obtain ⟨a, ha⟩ := mult x x' hx hx' hxx
    obtain ⟨b, hb⟩ := mult y y' hy hy' hyy
    have hab : b = a ∨ b = a + 1 := by
      have h1 : (-1) * (m * χ.order + 2 : ℤ) < (b - a) * (m * χ.order + 2) := by linarith
      have h2 : (b - a) * (m * χ.order + 2) < 2 * (m * χ.order + 2 : ℤ) := by linarith
      have := lt_of_mul_lt_mul_right h1 hNpos.le
      have := lt_of_mul_lt_mul_right h2 hNpos.le
      omega
    rcases hab with hab | hab
    · -- one time: both numbers are 0
      subst hab
      have ht : x.1 = y.1 := by linarith
      have ht' : y'.1 = x'.1 := by linarith
      have n1' : x ≠ y := fun e => hne ⟨0, Or.inl e⟩
      have n2' : y' ≠ x' := fun e => by
        subst e
        have q1 : SameOrbit (shm χ st m) y' x := by obtain ⟨n, hn⟩ := hxx; exact ⟨n, hn.symm⟩
        have q2 : SameOrbit (shm χ st m) y' y := by obtain ⟨n, hn⟩ := hyy; exact ⟨n, hn.symm⟩
        rcases trans' y' x y hx' hx hy q1 q2 with q | q
        · exact n1' q
        · exact hne q
      rw [ee x y hx hy ht, ee y' x' hy' hx' ht', ite_eq_right n1', ite_eq_right n2']
    · -- `y'` is one shift higher
      obtain ⟨z, hz, hzy⟩ := hbij.surjOn hy'
      have hz1 : y'.1 = z.1 + (m * χ.order + 2) := by rw [← hzy]; exact (hshm z hz).2.1
      have hyz : SameOrbit (shm χ st m) y z := by
        have q1 : SameOrbit (shm χ st m) y' z := ⟨1, Or.inr hzy⟩
        have q2 : SameOrbit (shm χ st m) y' y := by obtain ⟨n, hn⟩ := hyy; exact ⟨n, hn.symm⟩
        rcases trans' y' y z hy' hy hz q2 q1 with q | q
        · exact ⟨0, Or.inl q⟩
        · exact q
      rw [← hzy, e4 x' z hx' hz, shiftpair x y x' z hx hy hx' hz hxx hyz (by rw [ha]; rw [hab] at hb; linarith)]
      rw [neg_eq_zero, mul_eq_zero, or_iff_right (pow_ne_zero m (by norm_num))]
  · rw [(hshm b hb).2.2.1, he, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hshm a (hS a ha)).2.2.1, map_smul, smul_comm]
  · unfold ll; simp only; rw [Fs_zero, map_one]; rfl
  · have hP : Pl χ ((1 : ℤ), j) := by unfold Pl; simp [hj]
    have h1 : ll χ ω ((1 : ℤ), j) = (1 / 2 : ℝ) • ω j := by
      unfold ll; simp only
      have := Fs_succ cs χ 0
      rw [zero_add, Fs_zero, one_mul] at this
      rw [this, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [hj]; decide)]
    refine ⟨(hall k₀ _ hP).1, by unfold pw; simp only; ring, by rw [(hall k₀ _ hP).2.2, h1]⟩

theorem minima : MINIMA := by
  intro B W _ _ M _ _ cs hM χ ω hω φ ρ hφ hρ s
  classical
  let k : ℤ × B → ℝ := fun x => ρ x.2 * φ ((x.1 : ℝ) - s + 1)
  have hk : ∀ x ∈ FANWEIGHT.Win χ s, 0 < k x := fun x hx => by
    obtain ⟨-, h1, h2⟩ := (FANWEIGHT.mem_Win cs χ).1 hx
    have a : (s : ℝ) ≤ x.1 := by exact_mod_cast h1
    have b : (x.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast h2
    exact mul_pos (hρ _) (hφ _ (by linarith) (by linarith))
  have nonneg : ∀ {v r}, r ∈ Costs χ k s v → 0 ≤ r := by
    rintro v r ⟨c, hc, -, rfl⟩
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (hk x hx).le
  have zero : (0 : ℝ) ∈ Costs χ k s 0 := ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  have add : ∀ {v v' r r'}, r ∈ Costs χ k s v → r' ∈ Costs χ k s v' → r + r' ∈ Costs χ k s (v + v') := by
    rintro v v' r r' ⟨c, hc, rfl, rfl⟩ ⟨c', hc', rfl, rfl⟩
    exact ⟨fun x => c x + c' x, fun x => add_nonneg (hc x) (hc' x), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_smul _ _ _).symm,
      by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_mul _ _ _).symm⟩
  have smul : ∀ {v r} {q : ℝ}, 0 ≤ q → r ∈ Costs χ k s v → q * r ∈ Costs χ k s (q • v) := by
    rintro v r q hq ⟨c, hc, rfl, rfl⟩
    exact ⟨fun x => q * c x, fun x => mul_nonneg hq (hc x), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _,
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm⟩
  have ex : ∀ v, Nonneg χ ω s v → (Costs χ k s v).Nonempty := fun v hv => by
    obtain ⟨r, c, h1, h2, -⟩ := FANWEIGHT.exp_ex cs χ hM hω (fun _ => 1) hv
    exact ⟨_, c, h1, h2, rfl⟩
  have least : ∀ v, (Costs χ k s v).Nonempty → IsLeast (Costs χ k s v) (sInf (Costs χ k s v)) := by
    rintro v ⟨r0, c0, hc0, hv0, hr0⟩
    let I := {x // x ∈ FANWEIGHT.Win χ s}
    let w : I → ℝ := fun x => k x.1
    have hw : ∀ x, 0 < w x := fun x => hk x.1 x.2
    let cost : (I → ℝ) → ℝ := fun c => ∑ x, c x * w x
    have hcost : Continuous cost := continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const
    let K : Set (I → ℝ) := {c | (∀ x, 0 ≤ c x) ∧ (∀ i : B, ∑ x, c x * (dd χ x.1) i = v i) ∧ cost c ≤ r0}
    have hKc : IsClosed K := by
      have e : K = (⋂ x : I, {c : I → ℝ | 0 ≤ c x}) ∩ ((⋂ i : B, {c : I → ℝ | ∑ x, c x * (dd χ x.1) i = v i}) ∩ {c | cost c ≤ r0}) := by
        ext c; simp only [K, Set.mem_inter_iff, Set.mem_iInter]; exact Iff.rfl
      rw [e]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        ((isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const) continuous_const).inter
          (isClosed_le hcost continuous_const))
    have hKb : K ⊆ Set.pi Set.univ fun x => Set.Icc 0 (r0 / w x) := by
      rintro c ⟨h1, -, h3⟩ x -
      refine ⟨h1 x, ?_⟩
      rw [le_div_iff₀ (hw x)]
      exact (Finset.single_le_sum (f := fun x => c x * w x) (fun y _ => mul_nonneg (h1 y) (hw y).le) (Finset.mem_univ x)).trans h3
    have hK : IsCompact K := (isCompact_univ_pi fun x => isCompact_Icc).of_isClosed_subset hKc hKb
    have trans1 : ∀ c : ℤ × B → ℝ, v = ∑ x ∈ FANWEIGHT.Win χ s, c x • dd χ x → ∀ i : B, ∑ x : I, c x.1 * (dd χ x.1) i = v i := fun c h i => by
      rw [h, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (FANWEIGHT.Win χ s)]; rfl
    have trans2 : ∀ c : ℤ × B → ℝ, ∑ x ∈ FANWEIGHT.Win χ s, c x * k x = cost fun x : I => c x.1 := fun c => by
      rw [← Finset.sum_coe_sort (FANWEIGHT.Win χ s)]
    have hne : (fun x : I => c0 x.1) ∈ K := ⟨fun x => hc0 x.1, trans1 c0 hv0, by rw [← trans2, ← hr0]⟩
    obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn ⟨_, hne⟩ hcost.continuousOn
    let c' : ℤ × B → ℝ := fun x => if h : x ∈ FANWEIGHT.Win χ s then c ⟨x, h⟩ else 0
    have hc' : (fun x : I => c' x.1) = c := funext fun x => by simp only [c']; rw [dite_eq_left x.2]
    have hexp : cost c ∈ Costs χ k s v := by
      refine ⟨c', fun x => by simp only [c']; split_ifs; exacts [hcK.1 _, le_rfl], ?_, by rw [trans2, hc']⟩
      ext i
      rw [← hcK.2.1 i, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (FANWEIGHT.Win χ s)]
      exact Finset.sum_congr rfl fun x _ => by rw [← hc']; rfl
    have hl : IsLeast (Costs χ k s v) (cost c) := by
      refine ⟨hexp, ?_⟩
      rintro r ⟨d, hd, hd1, rfl⟩
      rw [trans2]
      by_cases h : cost (fun x : I => d x.1) ≤ r0
      · exact hmin ⟨fun x => hd x.1, trans1 d hd1, h⟩
      · exact hcK.2.2.trans (not_le.1 h).le
    rw [hl.csInf_eq]; exact hl
  have bdd : ∀ v, BddBelow (Costs χ k s v) := fun v => ⟨0, fun r hr => nonneg hr⟩
  refine ⟨fun v => sInf (Costs χ k s v), fun v hv => ?_, fun v v' hv hv' => csInf_le (bdd _) (add (least v (ex v hv)).1 (least v' (ex v' hv')).1)⟩
  have hl := least v (ex v hv)
  refine ⟨hl, fun hne => ?_, fun r hr => ?_⟩
  · obtain ⟨c, hc, h1, h2⟩ := hl.1
    dsimp only
    rw [h2]
    by_contra hn
    have h0 := le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (hk x hx).le)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hc x) (hk x hx).le] at h0
    apply hne
    rw [h1]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases mul_eq_zero.1 (h0 x hx) with h | h
    · rw [h, zero_smul]
    · exact absurd h (hk x hx).ne'
  · dsimp only
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul, zero_mul]
      exact le_antisymm (csInf_le (bdd 0) zero) (le_csInf ⟨0, zero⟩ fun r h => nonneg h)
    · have h1 := smul hr.le hl.1
      refine le_antisymm (csInf_le (bdd _) h1) (le_csInf ⟨_, h1⟩ fun q hq => ?_)
      have h2 := smul (inv_nonneg.2 hr.le) hq
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
      have h3 := hl.2 h2
      rwa [inv_mul_eq_div, le_div_iff₀ hr, mul_comm] at h3

theorem bipart : BIPART := by
  intro B W _ _ M _ _ cs hM χ ω hω ξ hξ
  have hz : ∀ i, χ.colour i = false → ξ i = 0 := fun i h => by rw [hξ, h]; rfl
  have ho : ∀ i, χ.colour i = true → ξ i = 1 := fun i h => by rw [hξ, h]; rfl
  refine ⟨?_, fun x => ⟨?_, fun hx => ⟨?_, (n4a cs χ hM hω hx).symm⟩⟩⟩
  · let l : Bool → List B := fun e => (Finset.univ.filter fun i => χ.colour i = e).toList
    have ml : ∀ e i, i ∈ l e ↔ χ.colour i = e := fun e i => by simp [l]
    have pl : ∀ e, ((l e).map cs.simple).prod = χ.prod e := fun e => by
      unfold Bicolouring.prod
      rw [← Finset.noncommProd_toFinset (l e) cs.simple (fun i hi j hj _ => χ.comm i j (((ml e i).1 (List.mem_toFinset.1 hi)).trans ((ml e j).1 (List.mem_toFinset.1 hj)).symm)) (Finset.nodup_toList _)]
      exact Finset.noncommProd_congr (Finset.toList_toFinset _) (fun _ _ => rfl) _
    refine ⟨l false ++ l true, fun i => ?_, ?_, ?_, by rw [List.map_append, List.prod_append, pl, pl]; rfl⟩
    · rw [List.mem_append, ml, ml]; cases χ.colour i <;> simp
    · refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb e => ?_⟩
      have h1 := (ml _ _).1 ha; have h2 := (ml _ _).1 hb
      rw [e, h2] at h1; exact absurd h1 (by decide)
    · refine List.pairwise_append.2 ⟨?_, ?_, fun a ha b hb _ => by rw [hz a ((ml _ _).1 ha), ho b ((ml _ _).1 hb)]; norm_num⟩ <;>
      · refine List.pairwise_of_forall_mem_list fun a ha b hb h => ?_
        exact absurd (((ml _ _).1 hb).trans ((ml _ _).1 ha).symm) (FTACY.adj_colour cs χ h)
  · unfold Pl
    cases h : χ.colour x.2
    · rw [hz _ h]
      constructor
      · intro h1; have := of_decide_eq_false h1.symm; omega
      · intro h1; exact (decide_eq_false (by omega)).symm
    · rw [ho _ h]
      constructor
      · intro h1; have := of_decide_eq_true h1.symm; omega
      · intro h1; exact (decide_eq_true (by omega)).symm
  · have key : ∀ (c : ℤ) (y : ℤ × B), F16.CoxeterSystem.geometricRepresentation cs (gam χ ^ c) (ll χ ω y) = ll χ ω (y.1 + 2 * c, y.2) := by
      intro c
      induction c using Int.induction_on with
      | zero => intro y; rw [zpow_zero, map_one, mul_zero, add_zero]; rfl
      | succ n ih => intro y; rw [zpow_add_one, mulA, ← ll_2, ih]; congr 2; ring
      | pred n ih =>
        intro y
        have h := ll_2 cs χ (ω := ω) (y.1 - 2, y.2)
        simp only [sub_add_cancel] at h
        rw [zpow_sub_one, mulA, show ll χ ω y = ll χ ω (y.1, y.2) from rfl, h, F16.Glue.geometricRepresentation_inv_apply_apply, ih]; congr 2; simp only; ring
    have base : (1 / 2 : ℝ) • ω x.2 = ll χ ω (ξ x.2, x.2) := by
      unfold ll; simp only
      cases h : χ.colour x.2
      · rw [hz _ h, Fs_zero, map_one]; rfl
      · have := Fs_succ cs χ 0
        rw [zero_add, Fs_zero, one_mul] at this
        rw [ho _ h, this, map_smul, F44.Orth.prod_weight_ne cs χ hω (by rw [h]; decide)]
    have hd : (2 : ℤ) ∣ x.1 - ξ x.2 := by
      unfold Pl at hx
      cases h : χ.colour x.2
      · rw [h] at hx; rw [hz _ h]; have := of_decide_eq_false hx.symm; omega
      · rw [h] at hx; rw [ho _ h]; have := of_decide_eq_true hx.symm; omega
    rw [base, key]; simp only
    rw [Int.mul_ediv_cancel' hd, add_sub_cancel]

/-- **Section 11.2.** `LinkedAt x x' y y'`: the pair of the classes `[x; y]` and `[x'; y']`, given by lifts with `0 ≤ t_x' - t_x ≤ L - 1`, is linked. -/
def LinkedAt {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (x x' : ℤ × B) (y y' : B →₀ ℝ) : Prop :=
  ∃ g : W, y = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x) ∧ y' = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x') ∧
    (x'.1 - x.1 ≤ χ.order ∨ ip M (dd χ x) (ll χ ω x') = 0)

/-- **Section 11.2.** The definition of linked pairs does not depend on the lift: if `sh_m` is applied to both places, the vectors `y`, `y'` are multiplied by `(-1)^m`, and the pair is
linked for the new lifts if and only if it is linked for the old ones. For each facet `A` the pair `(A, A)` is linked: two vertices `[x; g l_x]`, `[x'; g l_x']` of one facet, with
`x`, `x'` equal or compatible, are linked.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The shift multiplies the vector l by (-1)^m gamma and keeps the time difference and the inner products. So
if the first pair is linked by g, the shifted pair, with the vectors multiplied by (-1)^m, is linked by g gamma^(-1),
and conversely. For two vertices of one facet take the element g of the facet. The remaining condition is that the
time difference is at most h or that the inner product is 0, and this holds for equal places and for compatible
places.

Fidelity: The definition of linked pairs is written for lifts with a time difference from 0 to L-1. -/
def LINKS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ m : ℕ, 1 ≤ m → ∀ x x', Pl χ x → Pl χ x' →
        (∀ y y', LinkedAt χ ω (shm χ st m x) (shm χ st m x') (((-1 : ℝ) ^ m) • y) (((-1 : ℝ) ^ m) • y') ↔ LinkedAt χ ω x x' y y') ∧
        ∀ g : W, (x = x' ∨ ip M (dd χ x) (ll χ ω x') = 0) →
          LinkedAt χ ω x x' (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x'))

/-- **Section 3.1, formula (3.Cs).** Let `A` be the set of the nodes `i ∈ I_s` for which the place `(s, i)` is a lift of a label of `C` (any subset of `I_s`). The reflections in the roots
`d_(s,i)`, `i ∈ A`, are the elements `F_s s_i F_s⁻¹`; the roots are pairwise orthogonal and the reflections commute, so their product `C_s` does not depend on the order; `C_s² = 1`;
`C_s = F_s (∏_{i ∈ A} s_i) F_s⁻¹`; and `C_s F_{s+1} = F_s c^C_s` with `c^C_s = ∏ s_i` over `i ∈ I_s \ A`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The reflection in d_(s,i) = F_s alpha_i is F_s s_i F_s^(-1). Nodes of one class have commuting
reflections, so their roots are orthogonal, and conjugation keeps this. So the product C_s is F_s (product of the s_i,
i in A) F_s^(-1), and its square is 1. As F_(s+1) = F_s c, where c is the product over the whole class, we get C_s
F_(s+1) = F_s (product over A)(product over A)(product over the rest) = F_s (product over the rest).

Fidelity: A is any set of nodes of the class at the time s; it does not have to come from a cluster. -/
def CSEQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : ℤ)
    (A : Finset B), (∀ i ∈ A, Pl χ (s, i)) →
      (∀ i, ∀ v, F16.CoxeterSystem.geometricRepresentation cs (Fs χ s * cs.simple i * (Fs χ s)⁻¹) v = v - ip M (dd χ (s, i)) v • dd χ (s, i)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ip M (dd χ (s, i)) (dd χ (s, j)) = 0) ∧
      ∃ (h1 : (A : Set B).Pairwise fun i j => Commute (Fs χ s * cs.simple i * (Fs χ s)⁻¹) (Fs χ s * cs.simple j * (Fs χ s)⁻¹)) (h2 : (A : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j))
        (h3 : (((Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1)) \ A : Finset B) : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j)),
        ∀ Cs : W, Cs = A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 → Cs * Cs = 1 ∧ Cs = Fs χ s * A.noncommProd cs.simple h2 * (Fs χ s)⁻¹ ∧
          Cs * Fs χ (s + 1) = Fs χ s * ((Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1)) \ A).noncommProd cs.simple h3

/-- **Section 11.1, the elements of a facet.** Let `C` be a set of places in the window `[s, s + L - 1]` with `⟨d_y, l_x⟩ = 0` for all different `x`, `y` in `C` with `t_y ≤ t_x` (lifts of pairwise
compatible `m`-labels), and let `C_s` be the product of the reflections in the roots `d_a`, `a ∈ C`, `t_a = s`. (1) If `y_a = g l_a` for the lifts `a` in `[s, s + L - 1]` and `y_{sh_m a} = (-1)^m y_a`,
then `y_a = g C_s l_a` for the lifts in `[s + 1, s + L]`: these are the `a ∈ C` with `t_a > s` and the `sh_m a` with `t_a = s`. So `f_{s+1} = f_s C_s`. (2) The `l_a`, `a ∈ C`, are linearly
independent, and so are the `d_a`; so for an `m`-cluster (`n` labels) there is only one `f_s` with `y_a = f_s l_a` for all `a ∈ C`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: (2) Let a combination of the vectors l_a be 0, and let y be the place with the least time among those with
a coefficient that is not 0. The product with d_y is 0 for all other places of the sum and 1 for y, so the coefficient
of y is 0, a contradiction. For the vectors d_a take the place with the greatest time. (1) Let C_s be the product of
the reflections in the roots at the time s. If a is at a later time, then l_a is orthogonal to these roots, so C_s l_a
= l_a. If a is at the time s, then C_s l_a = l_a - d_a = gamma l_a. So C_s gamma l_a = l_a, and this gives the formula
for the shifted place. For a cluster the vectors l_a are a basis of V, so g is determined by the vectors g l_a.

Fidelity: m >= 1. The set C is any set of places in the window with the stated vanishing products. -/
def FELTS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ m : ℕ, 1 ≤ m → ∀ (s : ℤ) (C : Finset (ℤ × B)), (∀ x ∈ C, Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + (m * χ.order + 2) - 1) →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → ip M (dd χ y) (ll χ ω x) = 0) →
        (∀ (A : Finset B), (∀ i, i ∈ A ↔ (s, i) ∈ C) →
          ∀ h1 : (A : Set B).Pairwise fun i j => Commute (Fs χ s * cs.simple i * (Fs χ s)⁻¹) (Fs χ s * cs.simple j * (Fs χ s)⁻¹),
            ∀ Cs : W, Cs = A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 → ∀ g : W, ∀ a ∈ C,
              (s < a.1 → F16.CoxeterSystem.geometricRepresentation cs (g * Cs) (ll χ ω a) = F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a)) ∧
              (a.1 = s → F16.CoxeterSystem.geometricRepresentation cs (g * Cs) (ll χ ω (shm χ st m a)) = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a))) ∧
        LinearIndependent ℝ (fun a : C => ll χ ω a) ∧ LinearIndependent ℝ (fun a : C => dd χ a) ∧
        (C.card = Fintype.card B → ∀ g g' : W, (∀ a ∈ C, F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a) = F16.CoxeterSystem.geometricRepresentation cs g' (ll χ ω a)) → g = g')

/-- **Section 11.2, text after Lemma 11.6.** If the pair of facets `(A, A')` is linked, then `A'` is determined by `A` and the `m`-cluster `D` of `A'`. Let `b` be a lift of a label of `D`, let `C` be the
`n` lifts of the `m`-cluster of `A` in the window `[t_b - L + 1, t_b]`, and let `f l_a`, `a ∈ C`, be the vectors of `A`. If `y'` is the vector of `A'` at `b`, then `⟨f l_a, y'⟩ = ⟨l_a, l_b⟩` for all
`a ∈ C`, and `y' = f l_b`. So two facets over `D` that are linked with `A` have the same vector at each `b`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: As the pairs are linked, for each a there is one g with f l_a = g l_a and y' = g l_b. So <f l_a, y'> =
<l_a, l_b>. The n vectors l_a are linearly independent by FELTS, so they are a basis of V. The vector f^(-1) y' - l_b
is orthogonal to all l_a, so it is 0, and y' = f l_b.

Fidelity: The n lifts are given as a set C of places in the window that ends at the time of b. -/
def DETER : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ m : ℕ, 1 ≤ m → ∀ (b : ℤ × B) (C : Finset (ℤ × B)), Pl χ b →
      (∀ x ∈ C, Pl χ x ∧ b.1 - (m * χ.order + 2) + 1 ≤ x.1 ∧ x.1 ≤ b.1) → (∀ x ∈ C, ∀ y ∈ C, x ≠ y → y.1 ≤ x.1 → ip M (dd χ y) (ll χ ω x) = 0) → C.card = Fintype.card B →
        ∀ (f : W) (y' : B →₀ ℝ), (∀ a ∈ C, LinkedAt χ ω a b (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) y') →
          (∀ a ∈ C, ip M (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) y' = ip M (ll χ ω a) (ll χ ω b)) ∧ y' = F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω b)

theorem links : LINKS := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst m hm x x' hx hx'
  obtain ⟨-, hB, ⟨-, hC, -⟩, -⟩ := mplaces B W M cs hM χ ω hω st hst m hm
  have sq1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hd : (shm χ st m x').1 - (shm χ st m x).1 = x'.1 - x.1 := by rw [(hC x hx).1, (hC x' hx').1]; ring
  have hi : ip M (dd χ (shm χ st m x)) (ll χ ω (shm χ st m x')) = ip M (dd χ x) (ll χ ω x') := by
    rw [(hC x hx).2.1, (hC x' hx').2.2, ip_smul, ip_symm, ip_smul, ip_symm, ip_rep, ← mul_assoc, sq1, one_mul]
  have cancel : ∀ u v : B →₀ ℝ, ((-1 : ℝ) ^ m) • u = ((-1 : ℝ) ^ m) • v ↔ u = v := fun u v => ⟨fun h => smul_right_injective _ (pow_ne_zero m (by norm_num)) h, fun h => by rw [h]⟩
  refine ⟨fun y y' => ⟨?_, ?_⟩, fun g h => ?_⟩
  · rintro ⟨g, h1, h2, h3⟩
    rw [(hC x hx).2.2, map_smul, cancel, ← mulA] at h1
    rw [(hC x' hx').2.2, map_smul, cancel, ← mulA] at h2
    rw [hd, hi] at h3
    exact ⟨g * gam χ, h1, h2, h3⟩
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨g * (gam χ)⁻¹, ?_, ?_, by rw [hd, hi]; exact h3⟩
    · rw [(hC x hx).2.2, map_smul, cancel, mulA, F16.Glue.geometricRepresentation_inv_apply_apply]; exact h1
    · rw [(hC x' hx').2.2, map_smul, cancel, mulA, F16.Glue.geometricRepresentation_inv_apply_apply]; exact h2
  · refine ⟨g, rfl, rfl, ?_⟩
    rcases h with rfl | h
    · left; rw [sub_self]; positivity
    · exact Or.inr h

theorem cseq : CSEQ := by
  intro B W _ _ M _ _ cs χ s A hA
  have hcomm : ∀ i j, Pl χ (s, i) → Pl χ (s, j) → Commute (cs.simple i) (cs.simple j) := fun i j hi hj => χ.comm i j (by unfold Pl at hi hj; exact hi.trans hj.symm)
  have href : ∀ i v, F16.CoxeterSystem.geometricRepresentation cs (Fs χ s * cs.simple i * (Fs χ s)⁻¹) v = v - ip M (dd χ (s, i)) v • dd χ (s, i) := by
    intro i v
    unfold dd ip
    simp only
    rw [mulA, mulA, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, F16.Glue.geometricRepresentation_apply_inv_apply]
    congr 3
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (Fs χ s) (simpleRoot i), F16.Glue.geometricRepresentation_apply_inv_apply]
  have horth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ip M (dd χ (s, i)) (dd χ (s, j)) = 0 := by
    intro i hi j hj hij
    unfold dd
    simp only
    rw [ip_rep]; unfold ip
    have h1 := F16.Glue.orderOf_simple_mul_simple cs i j
    have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by rw [(hcomm i j (hA i hi) (hA j hj)).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
    have h3 := orderOf_dvd_of_pow_eq_one h2
    rw [h1] at h3
    have h4 : M i j ≠ 1 := M.off_diagonal i j hij
    have h5 := Nat.le_of_dvd (by norm_num) h3
    have h6 : M i j ≠ 0 := by intro h0; rw [h0] at h3; norm_num at h3
    have h7 : M i j = 2 := by omega
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h7]; norm_num
  let c : W →* W := (MulAut.conj (Fs χ s)).toMonoidHom
  have hc : ∀ i, c (cs.simple i) = Fs χ s * cs.simple i * (Fs χ s)⁻¹ := fun i => rfl
  have h2 : (A : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) := fun i hi j hj _ => hcomm i j (hA i hi) (hA j hj)
  have h3 : (((Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1)) \ A : Finset B) : Set B).Pairwise fun i j => Commute (cs.simple i) (cs.simple j) := fun i hi j hj _ =>
    hcomm i j (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 hi)).1).2 (Finset.mem_filter.1 (Finset.mem_sdiff.1 (Finset.mem_coe.1 hj)).1).2
  have h1 : (A : Set B).Pairwise fun i j => Commute (Fs χ s * cs.simple i * (Fs χ s)⁻¹) (Fs χ s * cs.simple j * (Fs χ s)⁻¹) := fun i hi j hj h => (h2 hi hj h).map c
  refine ⟨href, horth, h1, h2, h3, ?_⟩
  rintro Cs rfl
  have hprod : A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 = Fs χ s * A.noncommProd cs.simple h2 * (Fs χ s)⁻¹ := (Finset.map_noncommProd A cs.simple h2 c).symm
  have hsq : A.noncommProd cs.simple h2 * A.noncommProd cs.simple h2 = 1 := by
    rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple h2 h2 (fun i hi j hj h => h2 hi hj h)]
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1 (fun i _ => by simp), one_pow]
  have hall : A.noncommProd cs.simple h2 * ((Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1)) \ A).noncommProd cs.simple h3 = χ.prod (decide (s % 2 = 1)) := by
    unfold Bicolouring.prod
    have hA' : A ⊆ Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1) := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hA i hi⟩
    rw [← Finset.noncommProd_union_of_disjoint Finset.disjoint_sdiff cs.simple (fun i hi j hj _ => by
      rw [Finset.mem_coe, Finset.union_sdiff_of_subset hA'] at hi hj
      exact hcomm i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2)]
    exact Finset.noncommProd_congr (Finset.union_sdiff_of_subset hA') (fun _ _ => rfl) _
  refine ⟨?_, hprod, ?_⟩
  · rw [hprod]
    calc _ = Fs χ s * (A.noncommProd cs.simple h2 * A.noncommProd cs.simple h2) * (Fs χ s)⁻¹ := by group
      _ = 1 := by rw [hsq]; group
  · rw [hprod, Fs_succ, ← hall]
    calc _ = Fs χ s * (A.noncommProd cs.simple h2 * A.noncommProd cs.simple h2) * ((Finset.univ.filter fun i => χ.colour i = decide (s % 2 = 1)) \ A).noncommProd cs.simple h3 := by group
      _ = _ := by rw [hsq, mul_one]

theorem felts : FELTS := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω st hst m hm s C hC hc
  obtain ⟨-, hB, ⟨-, hS, -⟩, -⟩ := mplaces B W M cs hM χ ω hω st hst m hm
  have ipsm : ∀ (r : ℝ) (u v : B →₀ ℝ), ip M u (r • v) = r * ip M u v := fun r u v => by rw [ip_symm, ip_smul, ip_symm]
  have hdiag : ∀ a ∈ C, ip M (dd χ a) (ll χ ω a) = 1 := fun a ha => by rw [(hB a a (hC a ha).1 (hC a ha).1).1 rfl, ite_eq_left rfl]
  have hlin : LinearIndependent ℝ (fun a : C => ll χ ω a) := by
    rw [Fintype.linearIndependent_iff]
    intro c h0
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨y, hy, hmin⟩ := (Finset.univ.filter fun i : C => c i ≠ 0).exists_min_image (fun i => (i : ℤ × B).1) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have h1 : ip M (dd χ y) (∑ i, c i • ll χ ω (i : ℤ × B)) = c y := by
      have hsum : ip M (dd χ y) (∑ i, c i • ll χ ω (i : ℤ × B)) = ∑ i, c i * ip M (dd χ y) (ll χ ω (i : ℤ × B)) := by
        unfold ip; rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by have := ipsm (c i) (dd χ y) (ll χ ω (i : ℤ × B)); unfold ip at this; exact this
      rw [hsum, Finset.sum_eq_single y]
      · rw [hdiag _ y.2, mul_one]
      · intro x _ hxy
        by_cases hx : c x = 0
        · rw [hx, zero_mul]
        · rw [hc x x.2 y y.2 (fun h => hxy (Subtype.ext h)) (hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h0] at h1
    have h2 : ip M (dd χ y) 0 = 0 := by unfold ip; rw [map_zero, mul_zero]
    exact (Finset.mem_filter.1 hy).2 (by rw [← h1, h2])
  have hlid : LinearIndependent ℝ (fun a : C => dd χ a) := by
    rw [Fintype.linearIndependent_iff]
    intro c h0
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    obtain ⟨y, hy, hmin⟩ := (Finset.univ.filter fun i : C => c i ≠ 0).exists_max_image (fun i => (i : ℤ × B).1) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have h1 : ip M (ll χ ω y) (∑ i, c i • dd χ (i : ℤ × B)) = c y := by
      have hsum : ip M (ll χ ω y) (∑ i, c i • dd χ (i : ℤ × B)) = ∑ i, c i * ip M (ll χ ω y) (dd χ (i : ℤ × B)) := by
        unfold ip; rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by have := ipsm (c i) (ll χ ω y) (dd χ (i : ℤ × B)); unfold ip at this; exact this
      rw [hsum, Finset.sum_eq_single y]
      · rw [ip_symm, hdiag _ y.2, mul_one]
      · intro x _ hxy
        by_cases hx : c x = 0
        · rw [hx, zero_mul]
        · rw [ip_symm, hc y y.2 x x.2 (fun h => hxy (Subtype.ext h).symm) (hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h0] at h1
    have h2 : ip M (ll χ ω y) 0 = 0 := by unfold ip; rw [map_zero, mul_zero]
    exact (Finset.mem_filter.1 hy).2 (by rw [← h1, h2])
  refine ⟨?_, hlin, hlid, ?_⟩
  · rintro A hA h1 Cs rfl g a ha
    have hAp : ∀ i ∈ A, Pl χ (s, i) := fun i hi => (hC _ ((hA i).1 hi)).1
    obtain ⟨href, -, -⟩ := cseq B W M cs χ s A hAp
    let F : Submonoid W := { carrier := {u | F16.CoxeterSystem.geometricRepresentation cs u (ll χ ω a) = ll χ ω a}, one_mem' := by simp only [Set.mem_ofPred_eq]; rw [map_one]; rfl, mul_mem' := fun {u v} hu hv => by
                                simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [mulA, hv, hu] }
    have hfix : ∀ i ∈ A, (s, i) ≠ a → Fs χ s * cs.simple i * (Fs χ s)⁻¹ ∈ F := fun i hi hne => by
      change F16.CoxeterSystem.geometricRepresentation cs _ (ll χ ω a) = ll χ ω a
      rw [href, hc a ha (s, i) ((hA i).1 hi) (Ne.symm hne) (hC a ha).2.1, zero_smul, sub_zero]
    constructor
    · intro hlt
      have : A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 ∈ F := Submonoid.noncommProd_mem F _ _ _ fun i hi => hfix i hi fun h => by rw [← h] at hlt; exact lt_irrefl _ hlt
      rw [mulA]; exact congrArg _ this
    · intro hs
      have ea : a = (s, a.2) := Prod.ext hs rfl
      have hi : a.2 ∈ A := (hA _).2 (by rw [← ea]; exact ha)
      have hrest : (A.erase a.2).noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) (h1.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))) ∈ F :=
        Submonoid.noncommProd_mem F _ _ _ fun i hi' => hfix i (Finset.mem_of_mem_erase hi') fun h => (Finset.mem_erase.1 hi').1 (by rw [← h])
      have hprod := Finset.mul_noncommProd_erase A hi (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1
      have hla : F16.CoxeterSystem.geometricRepresentation cs (A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1) (ll χ ω a) = ll χ ω a - dd χ a := by
        rw [← hprod, mulA, show F16.CoxeterSystem.geometricRepresentation cs _ (ll χ ω a) = ll χ ω a from hrest, href, ← ea, hdiag a ha, one_smul]
      have hg : F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω a) = ll χ ω a - dd χ a := by rw [n4a cs χ hM hω (hC a ha).1]; abel
      have hsq : A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 * A.noncommProd (fun i => Fs χ s * cs.simple i * (Fs χ s)⁻¹) h1 = 1 := by
        obtain ⟨-, -, h1', h2, h3, hC'⟩ := cseq B W M cs χ s A hAp
        exact (hC' _ rfl).1
      rw [(hS a (hC a ha).1).2.2, hg, ← hla, map_smul, mulA, ← mulA _ (A.noncommProd _ _), hsq, map_one]; rfl
  · intro hcard g g' h
    have hspan : Submodule.span ℝ (Set.range fun a : C => ll χ ω a) = ⊤ := hlin.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard, Module.finrank_finsupp_self])
    have he : F16.CoxeterSystem.geometricRepresentation cs g = F16.CoxeterSystem.geometricRepresentation cs g' := LinearMap.ext_on hspan (by rintro _ ⟨a, rfl⟩; exact h a a.2)
    exact F16.Glue.geometricRepresentation_injective cs he

theorem deter : DETER := by
  intro B W _ _ M _ _ cs hM χ ω hω m hm b C hb hC hc hcard f y' hl
  have hst : ∃ st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by
    obtain ⟨st, h, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
    exact ⟨st, h⟩
  obtain ⟨st, hst⟩ := hst
  obtain ⟨-, hlin, -⟩ := felts B W M cs hM χ ω hω st hst m hm (b.1 - (m * χ.order + 2) + 1) C (fun x hx => ⟨(hC x hx).1, (hC x hx).2.1, by have := (hC x hx).2.2; linarith⟩) hc
  have h1 : ∀ a ∈ C, ip M (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) y' = ip M (ll χ ω a) (ll χ ω b) := fun a ha => by
    obtain ⟨g, e1, e2, -⟩ := hl a ha
    rw [e1, e2, ip_rep]
  refine ⟨h1, ?_⟩
  have hspan : Submodule.span ℝ (Set.range fun a : C => ll χ ω a) = ⊤ := hlin.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard, Module.finrank_finsupp_self])
  -- `v = f⁻¹ y' - l_b` is orthogonal to all `l_a`
  let v := F16.CoxeterSystem.geometricRepresentation cs f⁻¹ y' - ll χ ω b
  have hfv : F16.CoxeterSystem.geometricRepresentation cs f v = y' - F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω b) := by
    simp only [v]; rw [map_sub, F16.Glue.geometricRepresentation_apply_inv_apply]
  have hperp : ∀ u : B →₀ ℝ, ip M u v = 0 := by
    intro u
    have hu : u ∈ Submodule.span ℝ (Set.range fun a : C => ll χ ω a) := by rw [hspan]; trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h2 := h1 a a.2
      rw [← ip_rep cs f (ll χ ω a) v, hfv]
      have h3 : ip M (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) (y' - F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω b)) =
          ip M (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) y' - ip M (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω a)) (F16.CoxeterSystem.geometricRepresentation cs f (ll χ ω b)) := by
        unfold ip; rw [map_sub, mul_sub]
      rw [h3, h2, ip_rep, sub_self]
    | zero => unfold ip; rw [map_zero, LinearMap.zero_apply, mul_zero]
    | add x y _ _ hx hy => unfold ip at hx hy ⊢; rw [map_add, LinearMap.add_apply, mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [ip_smul, hx, mul_zero]
  have hv : v = 0 := by
    by_contra hne
    have h2 := F26.Glue.geometricForm_pos cs v hne
    have h3 : 2 * F16.CoxeterMatrix.geometricForm M v v = 0 := hperp v
    have h4 := (mul_eq_zero.1 h3).resolve_left (by norm_num)
    exact absurd h4 (ne_of_gt h2)
  rw [hv, map_zero] at hfv
  exact (sub_eq_zero.1 hfv.symm)

end P8

section P13

open F1 F16 F74 FANPLACE

set_option linter.unusedSectionVars false

/-- **Section 11.3, the corollary `G(z) K(z⁻¹) = 1` for `sh_m`.** Rows and columns are labels; the lift number `l` of the label `i` of `C` is at the time `t_i + lL`, and the lift number `l` of the label
`j` of `D` is at the time `T_j + lL`. `G_ij` and `K_ji` belong to the same pairs of lifts: the lift `l` of `j` and the lift `l + n_ij` of `i`; so `E_ij = T_j + 1 - (t_i + n_ij L)`. `H` has the basis
`a~_(i,l)`, and `b~_(j,l) = ∑_i G_ij a~_(i, l + n_ij)`. If `a~_(i,l) = ∑_j K_ji b~_(j, l - n_ij)` (Proposition 3.12 for `m = 1`, Lemma 11.7(3) for `m ≥ 2`), then `G(z) K(z⁻¹) = 1`, `det(G_ab) ≠ 0`, and
`det G(z) = det(G_ab) z^e` for an integer `e`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: Substitute the expansion of b~ in the expansion of a~ and compare the coefficients of the basis. For each
integer k this gives: the sum of G_(i'j) K_(ji) over the j with n_(i'j) - n_(ij) = k is 1 for i' = i and k = 0, and 0
otherwise. In the product G(z) K(1/z) the entry (i', i) has the exponents t_i - t_i' - kL, so all terms with k
different from 0 vanish, and the product is the identity. So det G(z) is an invertible Laurent polynomial, that is c
z^e with c not 0. For z = 1 we get c = det(G_ab).

Fidelity: The two expansions are hypotheses of the statement. It is an algebraic statement about two bases with a
shift. -/
def LAURENT : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (G K : Matrix B B ℝ) (t T : B → ℤ) (n E : B → B → ℤ) (L : ℤ), (∀ i j, E i j = T j + 1 - (t i + n i j * L)) →
    ∀ bt : B → ℤ → (B × ℤ →₀ ℝ), (∀ j l, bt j l = ∑ i, G i j • Finsupp.single (i, l + n i j) 1) → (∀ i l, Finsupp.single (i, l) (1 : ℝ) = ∑ j, K j i • bt j (l - n i j)) →
      (Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j) : Matrix B B (LaurentPolynomial ℝ)) *
          (Matrix.of fun j i => LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-E i j)) = 1 ∧ G.det ≠ 0 ∧
        ∃ e : ℤ, (Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j) : Matrix B B (LaurentPolynomial ℝ)).det = LaurentPolynomial.C G.det * LaurentPolynomial.T e

/-- **Section 11.3, the coordinates of `Up w` and `Dn w` for `sh_m`** (the lemma of Section 4.3 "holds with the same proof"). (1) Let `D` be a set of places with times in `[s, s + h]` and with
`⟨d_y, l_x⟩ = 0` for different `x`, `y` in `D` with `t_y ≤ t_x`; let `w = ∑ e_b d_b`, and let `u` be the part of the sum with `t_b ≠ s` (`u = Up w`). The coordinates of `u` in frame `s + 1`, at the
places `y` with the times `s + 1` and `s + 2`, are those of `w`, except that the coordinate at `x⁺` is `0` for each `x ∈ D` with `t_x = s`. (2) Let `C` be such a set with times in
`[s - 1 - h, s - 1]`, `w = ∑ g_a d_a`, and let `u` be the part of the sum with `t_a ≠ s - 1` (`u = Dn w`). The coordinates of `u` in frame `s - 1`, at the places with the times `s - 1` and `s`, are
those of `w`, except that the coordinate at `x` is `0` for each `x ∈ C` with `t_x = s - 1`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The coordinate of a vector at a place y is its inner product with l_y. The vector w - u is the sum of the
terms with t_b = s. For a place y at the time s+1 the products with these terms are 0, because the times are
neighbours. For y at the time s+2, y = x'^+ for a place x' at the time s, and <d_b, l_y> = -<d_x', l_b>. For t_b = s
this is 0 unless b = x'. If x' is in D, then it is also 0 for all terms of u, by the hypothesis on D. So the
coordinate of u is 0 there. The second part is the same argument with the times reversed.

Fidelity: The coordinates are written as inner products. The hypotheses on D and C are only the vanishing of the
products for places in the right order. -/
def COORD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), (∀ x ∈ Z, Pl χ x) →
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → y.1 ≤ x.1 → ip M (dd χ y) (ll χ ω x) = 0) →
      ((∀ x ∈ Z, s ≤ x.1 ∧ x.1 ≤ s + χ.order) → ∀ y, Pl χ y → y.1 = s + 1 ∨ y.1 = s + 2 →
        ip M (∑ b ∈ Z.filter fun b => b.1 ≠ s, e b • dd χ b) (ll χ ω y) = if y.1 = s + 2 ∧ (s, y.2) ∈ Z then 0 else ip M (∑ b ∈ Z, e b • dd χ b) (ll χ ω y)) ∧
      ((∀ x ∈ Z, s - 1 - χ.order ≤ x.1 ∧ x.1 ≤ s - 1) → ∀ y, Pl χ y → y.1 = s - 1 ∨ y.1 = s →
        ip M (∑ a ∈ Z.filter fun a => a.1 ≠ s - 1, e a • dd χ a) (ll χ ω y) = if y.1 = s - 1 ∧ y ∈ Z then 0 else ip M (∑ a ∈ Z, e a • dd χ a) (ll χ ω y))

theorem laurent : LAURENT := by
  intro B _ _ G K t T n E L hE bt hb hK
  have hco : ∀ i' i k, (∑ j, if n i' j - n i j = k then G i' j * K j i else 0) = if i' = i ∧ k = 0 then (1 : ℝ) else 0 := by
    intro i' i k
    have h := DFunLike.congr_fun (hK i 0) (i', k)
    rw [Finsupp.finsetSum_apply] at h
    have h1 : ∀ j, (K j i • bt j (0 - n i j)) (i', k) = if n i' j - n i j = k then G i' j * K j i else 0 := by
      intro j
      rw [hb, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single i']
      · rw [Finsupp.smul_apply, Finsupp.single_apply]
        by_cases hk : n i' j - n i j = k
        · have hp : (i', 0 - n i j + n i' j) = (i', k) := by rw [← hk]; congr 1; ring
          rw [ite_eq_left hp, ite_eq_left hk, smul_eq_mul, smul_eq_mul]; ring
        · have hp : ¬ (i', 0 - n i j + n i' j) = (i', k) := fun h => hk (by have := (Prod.mk.inj h).2; omega)
          rw [ite_eq_right hp, ite_eq_right hk, smul_zero, smul_zero]
      · intro x _ hx
        rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right (fun h : (x, 0 - n i j + n x j) = (i', k) => hx (Prod.mk.inj h).1), smul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finsupp.single_apply] at h
    rw [← h]
    by_cases hc : i' = i ∧ k = 0
    · rw [ite_eq_left hc, ite_eq_left (show (i, (0 : ℤ)) = (i', k) by rw [hc.1, hc.2])]
    · rw [ite_eq_right hc, ite_eq_right (fun h : (i, (0 : ℤ)) = (i', k) => hc ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩)]
  have hGK : (Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j) : Matrix B B (LaurentPolynomial ℝ)) *
      (Matrix.of fun j i => LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-E i j)) = 1 := by
    ext1 i' i
    rw [Matrix.mul_apply]
    have h2 : ∀ j, (Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j) : Matrix B B (LaurentPolynomial ℝ)) i' j *
        (Matrix.of fun j i => LaurentPolynomial.C (K j i) * LaurentPolynomial.T (-E i j) : Matrix B B (LaurentPolynomial ℝ)) j i =
        LaurentPolynomial.C (G i' j * K j i) * LaurentPolynomial.T (t i - t i' - (n i' j - n i j) * L) := fun j => by
      rw [show t i - t i' - (n i' j - n i j) * L = E i' j + -E i j by rw [hE, hE]; ring, Matrix.of_apply, Matrix.of_apply, LaurentPolynomial.T_add, map_mul]; ring
    simp only [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image fun j => n i' j - n i j) (g := fun j => n i' j - n i j) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have h3 : ∀ k ∈ Finset.univ.image fun j => n i' j - n i j,
        (∑ j ∈ Finset.univ.filter fun j => n i' j - n i j = k, LaurentPolynomial.C (G i' j * K j i) * LaurentPolynomial.T (t i - t i' - (n i' j - n i j) * L)) =
        if i' = i ∧ k = 0 then (1 : LaurentPolynomial ℝ) else 0 := by
      intro k _
      rw [Finset.sum_congr rfl (g := fun j => LaurentPolynomial.C (G i' j * K j i) * LaurentPolynomial.T (t i - t i' - k * L)) fun j hj => by rw [(Finset.mem_filter.1 hj).2],
        ← Finset.sum_mul, ← map_sum, Finset.sum_filter, hco]
      split_ifs with h
      · rw [h.1, h.2]; simp
      · simp
    rw [Finset.sum_congr rfl h3, Matrix.one_apply]
    by_cases h : i' = i
    · subst h
      simp only [true_and, ite_true, sub_self]
      have : Nonempty B := ⟨i'⟩
      simp
    · simp [h]
  have h := congrArg Matrix.det hGK
  rw [Matrix.det_mul, Matrix.det_one] at h
  obtain ⟨c, e, hc⟩ := FANTWO.laurent_unit h
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)) hc
  rw [RingHom.map_det] at h1
  have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (Matrix.of fun i j => LaurentPolynomial.C (G i j) * LaurentPolynomial.T (E i j) : Matrix B B (LaurentPolynomial ℝ)) = G := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  rw [h2, LaurentPolynomial.eval₂_C_mul_T] at h1
  have h4 : G.det = c := by rw [h1]; simp
  refine ⟨hGK, fun h0 => ?_, e, by rw [hc, h4]⟩
  rw [hc, ← h4, h0, map_zero, zero_mul, zero_mul] at h
  exact zero_ne_one h

theorem coord : COORD := by
  classical
  intro B W _ _ M _ _ cs hM χ ω hω s Z e hZ hc
  obtain ⟨st, hst, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
  obtain ⟨-, hB, -⟩ := mplaces B W M cs hM χ ω hω st hst 1 le_rfl
  have hsum : ∀ (S : Finset (ℤ × B)) (v : B →₀ ℝ), ip M (∑ b ∈ S, e b • dd χ b) v = ∑ b ∈ S, e b * ip M (dd χ b) v := fun S v => by
    unfold ip
    rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  constructor
  · intro ht y hy hy1
    split_ifs with h
    · -- the coordinate at `x⁺`, `x = (s, i) ∈ D`
      have hx : Pl χ (s, y.2) := hZ _ h.2
      have ey : y = (s + 2, y.2) := Prod.ext h.1 rfl
      rw [hsum]
      refine Finset.sum_eq_zero fun b hb => ?_
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have h1 := (hB b (s, y.2) (hZ b hb1) hx).2.2.2.2.2.1
      rw [← ey] at h1
      rw [h1, hc b hb1 _ h.2 (fun h => hb2 (congrArg Prod.fst h)) (ht b hb1).1, neg_zero, mul_zero]
    · rw [hsum, hsum, ← Finset.sum_filter_add_sum_filter_not Z (fun b => b.1 ≠ s), left_eq_add]
      refine Finset.sum_eq_zero fun b hb => ?_
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      rw [not_not] at hb2
      rcases hy1 with hy1 | hy1
      · rw [(hB y b hy (hZ b hb1)).2.2.2.2.1 (by rw [hb2, hy1]; ring), mul_zero]
      · have hy' : Pl χ (s, y.2) := by unfold Pl at hy ⊢; simp only at hy ⊢; rw [hy, hy1]; congr 1; exact propext (by omega)
        have ey : y = (s + 2, y.2) := Prod.ext hy1 rfl
        have h1 := (hB b (s, y.2) (hZ b hb1) hy').2.2.2.2.2.1
        rw [← ey] at h1
        have hne : b ≠ (s, y.2) := fun hbe => h ⟨hy1, by rw [← hbe]; exact hb1⟩
        rw [h1, (hB b (s, y.2) (hZ b hb1) hy').1 hb2, ite_eq_right hne, neg_zero, mul_zero]
  · intro ht y hy hy1
    split_ifs with h
    · rw [hsum]
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      rw [hc y h.2 a ha1 (fun hye => ha2 (by rw [← hye]; exact h.1)) (by rw [h.1]; exact (ht a ha1).2), mul_zero]
    · rw [hsum, hsum, ← Finset.sum_filter_add_sum_filter_not Z (fun a => a.1 ≠ s - 1), left_eq_add]
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      rw [not_not] at ha2
      rcases hy1 with hy1 | hy1
      · have hne : y ≠ a := fun hya => h ⟨hy1, by rw [hya]; exact ha1⟩
        rw [(hB y a hy (hZ a ha1)).1 (by rw [hy1, ha2]), ite_eq_right hne, mul_zero]
      · rw [(hB y a hy (hZ a ha1)).2.2.2.2.1 (by rw [ha2, hy1]; ring), mul_zero]

end P13

section P14

/-- **Question 8.6, `w_0 = -1`.** If an element `z` of `W` acts as `-1` on `V`, then `h` is even and `R^((h+2)/2)` is the action of `z`: it maps the vertex `(a, p)` of `CPF(W)` to `(a, -p)`. `Rx` is
the rotation of the vertices of `CPF(W)`; the statement is the same for its inverse, because `z` is its own inverse.

Source: a step for Question 13.4 of the paper "Cluster parking functions and the doubled cluster fan": the case in
which W contains -1.

Hand proof: Let z act as -1 on V. For odd h a library lemma says: if an element of W has no nonzero fixed vector, then
it sends no nonzero vector to its negative. The element z has no nonzero fixed vector, and it sends every vector to
its negative. This is a contradiction. So h is even. The element z sends each simple root to its negative, so it is
the longest element, and the permutation i -> i* of the nodes is the identity. For even h the library gives
R^((h+2)/2) as the action of the longest element followed by the permutation i -> i* of the labels. So here it is the
action of z. The action of z keeps the label and changes the point p to -p.

Fidelity: The hypothesis is that some z in W acts as -1; this is the condition w_0 = -1. The statement is for the
vertices of the faces of the complex. The rotation of the library may be the inverse of the printed one; the statement
is the same for both, because z = z^(-1). -/
def HALFTURN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ χ : F16.Bicolouring cs,
    ∀ z : W, (∀ x, F16.CoxeterSystem.geometricRepresentation cs z x = -x) →
      Even χ.order ∧ ∀ s ∈ F16.cpf cs χ, ∀ v ∈ s, (F16.Rx χ)^[(χ.order + 2) / 2] v = F16.act cs z v ∧ F16.act cs z v = ⟨v.root, -v.pt⟩

section HalfTurn

open F1 F16 F18 HXRF F16.Glue

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

theorem halfturn : HALFTURN := by
  classical
  intro B W _ _ M _ _ cs hM χ z hz
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hM⟩
  have hw₀ : ∀ x, grp Q z x = -x := hz
  obtain ⟨i0⟩ := Q.irr.1
  have heven : Even Q.chi.order := by
    by_contra h
    have hodd := Nat.not_even_iff_odd.mp h
    have h0 := F9.lemmaEO Q.cs Q.irr (F16.Glue.toF9 Q.chi) hodd z (fun x hx => by
      have h1 : grp Q z x = x := hx
      rw [hw₀] at h1
      have h2 : (2 : ℝ) • x = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel x
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero) (simpleRoot i0) (hw₀ _)
    exact one_ne_zero (Finsupp.single_eq_zero.1 h0)
  have hlong : longest Q.cs Set.univ = z := (U16Aux.longest_of_negative_simples Q z fun i => ⟨i, hw₀ _⟩).symm
  have hopp : ∀ i, U01Aux.oppPerm Q i = i := by
    intro i
    have h := U01Aux.longest_simpleRoot16 Q i
    rw [hlong, hw₀, neg_inj] at h
    exact (Finsupp.single_left_injective one_ne_zero h).symm
  have hp : U01Aux.oppPerm Q = 1 := Equiv.ext hopp
  refine ⟨heven, fun s hs v hv' => ?_⟩
  have hv := F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv'
  refine ⟨?_, ?_⟩
  · have h := U01Aux.Rx_pow_half_succ Q heven hv
    rw [hlong, hp] at h
    have hd : dact (1 : Equiv.Perm Q.B) v = v := by
      rcases v with ⟨r, p⟩
      simp [dact, Finsupp.mapDomain_id]
    rw [hd] at h
    exact h
  · change (⟨v.root, grp Q z v.pt⟩ : CPFVtx Q.B) = _
    rw [hw₀]

end HalfTurn

end P14

section P15

open F1 F16 F74

set_option linter.unusedSectionVars false

/-- **Section 6.1, (6.2): Alexander duality for the complex of a complete simplicial fan.** Let `Φ` be the complex of a complete simplicial fan in the space `E` of dimension `d`, on the rays `ρ`.
(1) `Φ` triangulates `S^(d-1)`: for `d = 0`, `Φ = {∅}`.
(2) Let the vertex set of `Φ` be the disjoint union of `P₁` and `P₂`, and let `Φ_ν` be the subcomplex induced on `P_ν`. Then `H~_i(Φ₁; ℤ) ≅ H~^(d-2-i)(Φ₂; ℤ)` for all `i ∈ ℤ`.
(3) `|Φ₂|` is a (strong) deformation retract of `|Φ| ∖ |Φ₁|`: a homotopy in `|Φ| ∖ |Φ₁|` starts at the identity, ends in `|Φ₂|` and fixes each point of `|Φ₂|`; and `|Φ₂| ⊆ |Φ| ∖ |Φ₁|`.
(4) `H~_(-1)({∅}; ℤ) = ℤ`.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The realization of the complex of a complete simplicial fan is homeomorphic to the sphere, by the central
projection. For d = 0 there is no nonzero vector, so the only face is the empty set. (2) The library lemma on the two
induced subcomplexes of a homology sphere gives the duality. (3) A point of the realization is outside the first
subcomplex if and only if the sum of its coordinates in P_2 is positive. Reduce the coordinates in P_1 linearly to 0
and normalize the sum. The carrier of the point does not grow, so the homotopy stays in the complex, and it fixes the
second subcomplex. (4) is the definition of reduced homology for the complex {empty set}.

Fidelity: The duality is stated for all integers i. The dimension d is the dimension of the space of the fan. -/
def ALEX : Prop :=
  (∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (E : Submodule ℝ U) [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)), IsCompleteFan E ρ Φ →
    Nonempty (↥(P5C511S.Realization Φ) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)) ∧
    (Module.finrank ℝ E = 0 → Φ = {∅}) ∧
    ∀ P₁ P₂ : Finset ι, Disjoint P₁ P₂ → verts Φ = P₁ ∪ P₂ →
      (∀ i : ℤ, Nonempty (homology (induced Φ P₁) i ≃ₗ[ℤ] cohomology (induced Φ P₂) ((Module.finrank ℝ E : ℤ) - 2 - i))) ∧
      P5C511S.Realization (induced Φ P₂) ⊆ P5C511S.Realization Φ \ P5C511S.Realization (induced Φ P₁) ∧
      ∃ H : C(unitInterval × ↥(P5C511S.Realization Φ \ P5C511S.Realization (induced Φ P₁)), ↥(P5C511S.Realization Φ \ P5C511S.Realization (induced Φ P₁))),
        (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : ι → ℝ) ∈ P5C511S.Realization (induced Φ P₂)) ∧
        ∀ t x, x.1 ∈ P5C511S.Realization (induced Φ P₂) → H (t, x) = x) ∧
  Nonempty (homology ({∅} : Finset (Finset ℕ)) (-1) ≃ₗ[ℤ] ℤ)

section Alex

open P5C511S

variable {ι : Type} [LinearOrder ι]

theorem real_sum {Φ : Finset (Finset ι)} {S : Finset ι} (hS : ∀ s ∈ Φ, s ⊆ S) {t : ι → ℝ} (ht : t ∈ Realization Φ) :
    (∀ a ∉ S, t a = 0) ∧ ∑ a ∈ S, t a = 1 := by
  obtain ⟨_, s, hs, h0, h1⟩ := ht
  exact ⟨fun a ha => h0 a fun h => ha (hS s hs h), by rw [← h1]; exact (Finset.sum_subset (hS s hs) fun a _ h => h0 a h).symm⟩

theorem mem_real {Φ : Finset (Finset ι)} {S : Finset ι} (hS : ∀ s ∈ Φ, s ⊆ S) {t : ι → ℝ} (h : ∀ a, 0 ≤ t a) (h1 : ∑ a ∈ S, t a = 1) {s : Finset ι} (hs : s ∈ Φ) (h0 : ∀ a ∉ s, t a = 0) :
    t ∈ Realization Φ :=
  ⟨h, s, hs, h0, by rw [← h1]; exact Finset.sum_subset (hS s hs) fun a _ h => h0 a h⟩

/-- the deformation retraction: move the coordinates in `P₁` to zero and divide by the sum -/
theorem retract {Φ : Finset (Finset ι)} (hc : IsComplex Φ) {P₁ P₂ : Finset ι} (hd : Disjoint P₁ P₂) (hv : ∀ s ∈ Φ, s ⊆ P₁ ∪ P₂) :
    Realization (induced Φ P₂) ⊆ Realization Φ \ Realization (induced Φ P₁) ∧
      ∃ H : C(unitInterval × ↥(Realization Φ \ Realization (induced Φ P₁)), ↥(Realization Φ \ Realization (induced Φ P₁))),
        (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : ι → ℝ) ∈ Realization (induced Φ P₂)) ∧
        ∀ t x, x.1 ∈ Realization (induced Φ P₂) → H (t, x) = x := by
  classical
  have mi : ∀ (P s : Finset ι), s ∈ induced Φ P ↔ s ∈ Φ ∧ s ⊆ P := fun P s => Finset.mem_filter
  -- a point of `|Φ|` is outside `|Φ₁|` exactly when its `P₂`-mass is positive
  have key : ∀ t ∈ Realization Φ, (t ∉ Realization (induced Φ P₁) ↔ 0 < ∑ a ∈ P₂, t a) := by
    intro t ht
    have h2 := (real_sum hv ht)
    obtain ⟨hn, s, hs, h0, h1⟩ := ht
    constructor
    · intro hno
      refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hn a) fun h => hno ?_
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hn a).1 h.symm
      have hs1 : s ∩ P₁ ∈ induced Φ P₁ := (mi _ _).2 ⟨hc.2 s hs _ Finset.inter_subset_left, Finset.inter_subset_right⟩
      have h00 : ∀ a ∉ s ∩ P₁, t a = 0 := fun a ha => by
        by_cases has : a ∈ s
        · rcases Finset.mem_union.1 (hv s hs has) with h' | h'
          · exact absurd (Finset.mem_inter.2 ⟨has, h'⟩) ha
          · exact hz a h'
        · exact h0 a has
      refine ⟨hn, _, hs1, h00, ?_⟩
      rw [← h1]
      exact Finset.sum_subset Finset.inter_subset_left fun a _ h => h00 a h
    · rintro hp ⟨_, s', hs', h0', _⟩
      refine absurd hp (not_lt.2 (Finset.sum_nonpos fun a ha => ?_))
      rw [h0' a fun h => Finset.disjoint_left.1 hd (((mi _ _).1 hs').2 h) ha]
  have pos2 : ∀ t ∈ Realization (induced Φ P₂), t ∈ Realization Φ ∧ (∀ a ∉ P₂, t a = 0) ∧ ∑ a ∈ P₂, t a = 1 := by
    intro t ht
    have h := real_sum (Φ := induced Φ P₂) (S := P₂) (fun s hs => ((mi _ _).1 hs).2) ht
    obtain ⟨hn, s, hs, h0, h1⟩ := ht
    exact ⟨⟨hn, s, ((mi _ _).1 hs).1, h0, h1⟩, h⟩
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨h1, -, h3⟩ := pos2 t ht
    exact ⟨h1, (key t h1).2 (h3 ▸ one_pos)⟩
  let m : unitInterval × ↥(Realization Φ \ Realization (induced Φ P₁)) → ι → ℝ := fun p a => if a ∈ P₂ then p.2.1 a else (1 - (p.1 : ℝ)) * p.2.1 a
  let n : unitInterval × ↥(Realization Φ \ Realization (induced Φ P₁)) → ℝ := fun p => ∑ a ∈ P₁ ∪ P₂, m p a
  have hm0 : ∀ p a, 0 ≤ m p a := by
    intro p a
    have h1 := p.2.2.1.1 a
    have h2 := sub_nonneg.2 p.1.2.2
    change 0 ≤ if a ∈ P₂ then _ else _
    split_ifs
    · exact h1
    · exact mul_nonneg h2 h1
  have hnp : ∀ p, 0 < n p := by
    intro p
    refine lt_of_lt_of_le ((key _ p.2.2.1).1 p.2.2.2) ?_
    calc ∑ a ∈ P₂, p.2.1 a = ∑ a ∈ P₂, m p a := Finset.sum_congr rfl fun a ha => (ite_eq_left ha).symm
      _ ≤ n p := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun a _ _ => hm0 p a
  have hsupp : ∀ p, ∃ s ∈ Φ, (∀ a ∉ s, m p a = 0) := by
    intro p
    obtain ⟨_, s, hs, h0, _⟩ := p.2.2.1
    refine ⟨s, hs, fun a ha => ?_⟩
    change (if a ∈ P₂ then p.2.1 a else (1 - (p.1 : ℝ)) * p.2.1 a) = 0
    rw [h0 a ha, mul_zero, ite_self]
  have hmem : ∀ p, (fun a => (n p)⁻¹ * m p a) ∈ Realization Φ \ Realization (induced Φ P₁) := by
    intro p
    obtain ⟨s, hs, h0⟩ := hsupp p
    have h1 : (fun a => (n p)⁻¹ * m p a) ∈ Realization Φ :=
      mem_real hv (fun a => mul_nonneg (inv_nonneg.2 (hnp p).le) (hm0 p a)) (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (hnp p).ne') hs fun a ha => by rw [h0 a ha, mul_zero]
    refine ⟨h1, (key _ h1).2 ?_⟩
    rw [← Finset.mul_sum]
    refine mul_pos (inv_pos.2 (hnp p)) ?_
    rw [Finset.sum_congr rfl fun a ha => (ite_eq_left ha : m p a = p.2.1 a)]
    exact (key _ p.2.2.1).1 p.2.2.2
  have hcm : ∀ a, Continuous fun p => m p a := by
    intro a
    have h1 : Continuous fun p : unitInterval × ↥(Realization Φ \ Realization (induced Φ P₁)) => p.2.1 a := (continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun p : unitInterval × ↥(Realization Φ \ Realization (induced Φ P₁)) => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    by_cases ha : a ∈ P₂
    · simpa only [m, ite_eq_left ha] using h1
    · have h3 : (fun p => m p a) = fun p => (1 - (p.1 : ℝ)) * p.2.1 a := funext fun p => ite_eq_right ha
      rw [h3]; exact (continuous_const.sub h2).mul h1
  have hcn : Continuous n := continuous_finsetSum _ fun a _ => hcm a
  refine ⟨⟨fun p => ⟨fun a => (n p)⁻¹ * m p a, hmem p⟩, Continuous.subtype_mk (continuous_pi fun a => (hcn.inv₀ fun p => (hnp p).ne').mul (hcm a)) _⟩, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · apply Subtype.ext
    have h1 : m (0, x) = x.1 := by
      ext a
      change (if a ∈ P₂ then x.1 a else (1 - ((0 : unitInterval) : ℝ)) * x.1 a) = _
      rw [Set.Icc.coe_zero, sub_zero, one_mul, ite_self]
    have h2 : n (0, x) = 1 := by change ∑ a ∈ P₁ ∪ P₂, m (0, x) a = 1; rw [h1]; exact (real_sum hv x.2.1).2
    change (fun a => (n (0, x))⁻¹ * m (0, x) a) = x.1
    rw [h2, h1]; ext a; rw [inv_one, one_mul]
  · have hz : ∀ a ∉ P₂, m (1, x) a = 0 := fun a ha => by
      change (if a ∈ P₂ then x.1 a else (1 - ((1 : unitInterval) : ℝ)) * x.1 a) = 0
      rw [ite_eq_right ha, Set.Icc.coe_one, sub_self, zero_mul]
    obtain ⟨h1, s, hs, h0, h2⟩ := (hmem (1, x)).1
    have h00 : ∀ a ∉ s ∩ P₂, (n (1, x))⁻¹ * m (1, x) a = 0 := fun a ha => by
      by_cases has : a ∈ s
      · rw [hz a fun h => ha (Finset.mem_inter.2 ⟨has, h⟩), mul_zero]
      · exact h0 a has
    refine ⟨h1, s ∩ P₂, (mi _ _).2 ⟨hc.2 s hs _ Finset.inter_subset_left, Finset.inter_subset_right⟩, h00, ?_⟩
    rw [← h2]
    exact Finset.sum_subset Finset.inter_subset_left fun a _ h => h00 a h
  · apply Subtype.ext
    obtain ⟨-, h2, h3⟩ := pos2 _ hx
    have h1 : m (t, x) = x.1 := by
      ext a
      change (if a ∈ P₂ then x.1 a else (1 - (t : ℝ)) * x.1 a) = _
      split_ifs with h
      · rfl
      · rw [h2 a h, mul_zero]
    have h4 : n (t, x) = 1 := by change ∑ a ∈ P₁ ∪ P₂, m (t, x) a = 1; rw [h1]; exact (real_sum hv x.2.1).2
    change (fun a => (n (t, x))⁻¹ * m (t, x) a) = x.1
    rw [h4, h1]; ext a; rw [inv_one, one_mul]

end Alex

theorem alex : ALEX := by
  classical
  refine ⟨?_, ?_⟩
  · intro U ι _ _ _ E _ ρ Φ hF
    have hS := F74.fanSphere U ι E ρ Φ hF
    have hsub : ∀ s ∈ Φ, s ⊆ F11.verts Φ := F11.Iso.subset_verts_of_isComplex Φ hF.1
    have hind : ∀ P : Finset ι, IsComplex (induced Φ P) := fun P => F1.Sphere.isComplex_induced Φ P hF.1
    refine ⟨(FANSPHERE.unitProof_FANSPHERE.2.1 U ι E ρ Φ hF).2, fun h0 => ?_, fun P₁ P₂ hd hv => ⟨fun i => ?_, retract hF.1 hd fun s hs => (hsub s hs).trans hv.le⟩⟩
    · ext s
      rw [Finset.mem_singleton]
      refine ⟨fun hs => ?_, fun h => h ▸ hF.1.1⟩
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have h1 : E = ⊥ := Submodule.finrank_eq_zero.1 h0
      have h2 := (hF.2.2.1 s hs).ne_zero (⟨a, ha⟩ : s)
      exact h2 ((Submodule.mem_bot ℝ).1 (h1 ▸ hF.2.1 s hs a ha))
    · have h := FANIND.dual_halves Φ _ hS P₁ P₂ hv.le hd _ _ (F11.simpIso_refl _ (hind P₁)) (F11.simpIso_refl _ (hind P₂)) i
      rwa [show (Module.finrank ℝ E : ℤ) - 1 - 1 - i = (Module.finrank ℝ E : ℤ) - 2 - i by ring] at h
  · exact F1.Sphere.homology_empty_neg1

end P15

section P16

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder

/-- (So for `k ≥ 0` it is path connected and `π_j(X, x) = 0` for `1 ≤ j ≤ k`.) For `k ≤ -2` there is no condition. -/
def IsConn (X : Type) [TopologicalSpace X] (k : ℤ) : Prop :=
  (-1 ≤ k → Nonempty X) ∧ ∀ j : ℕ, (j : ℤ) ≤ k → ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), X), f.Nullhomotopic

/-- for each face `s`, the empty face included, the geometric realization of the link of `s` is `(dim lk s - 1)`-connected. -/
def IsHCM {V : Type} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  IsComplex K ∧ ∀ s ∈ K, IsConn ↥(P5C511S.Realization (link K s)) (dim (link K s) - 1)

/-- **Section 7.1, the remark after Theorem 7.1: for `Y = V` the complex is even homotopy Cohen-Macaulay.** For every finite irreducible Coxeter system and both colourings, `CPF(W)` is pure of
dimension `n - 1` and homotopy Cohen-Macaulay.

Source: the running text of the paper "Cluster parking functions and the doubled cluster fan", or of an earlier
version of it; a step, not a numbered statement. The section numbers above are those of the earlier version.

Hand proof: The complex CPF(W) is shellable, by the library theorem. Let F_1, ..., F_N be a shelling, let s be a face,
and add to its link the faces that come from F_1, ..., F_N one after the other. A step adds nothing, or it adds all
faces between a set I and the simplex A = F_j without s. The first step with new faces gives a full simplex, which is
contractible. In a later step I is not empty. A map from a sphere of dimension at most dim(link) - 1 can be moved off
the barycentre of I: if I is not A, by a small push into A; if I = A, by general position, because the dimension of
the sphere is less than the dimension of A. Then it can be pushed into the old part, where it is null-homotopic by
induction. So each link is as connected as its dimension minus 1 requires.

Fidelity: Homotopy Cohen-Macaulay is stated for all links, with the link of the empty face, by maps of spheres that
are null-homotopic. m = 1 and Y = V. -/
def HCM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    IsPure (cpf cs χ) ∧ dim (cpf cs χ) + 1 = (Fintype.card B : ℤ) ∧ IsHCM (cpf cs χ)

section Hcm

open P5C511S Metric

set_option linter.unusedSectionVars false

variable {V : Type} [LinearOrder V]

/-- two maps to `|L|` whose values at each point lie in a common closed simplex are homotopic (the straight line homotopy) -/
theorem homotopic_of_face {S : Type} [TopologicalSpace S] {L : Finset (Finset V)} (f g : C(S, ↥(Realization L)))
    (h : ∀ x, ∃ s ∈ L, (∀ a ∉ s, (f x).1 a = 0) ∧ ∀ a ∉ s, (g x).1 a = 0) : f.Homotopic g := by
  have hs : ∀ {t : V → ℝ}, t ∈ Realization L → ∀ {s : Finset V}, (∀ a ∉ s, t a = 0) → ∑ a ∈ s, t a = 1 := by
    rintro t ⟨-, s', -, h0', h1'⟩ s h0
    classical
    rw [← h1']
    exact (Finset.sum_subset (Finset.subset_union_left (s₂ := s')) fun a _ ha => h0 a ha).trans (Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun a _ ha => h0' a ha).symm
  refine ⟨⟨⟨fun p => ⟨fun a => (1 - (p.1 : ℝ)) * (f p.2).1 a + (p.1 : ℝ) * (g p.2).1 a, ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨s, hs', h1, h2⟩ := h p.2
    refine ⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) ((f p.2).2.1 a)) (mul_nonneg p.1.2.1 ((g p.2).2.1 a)), s, hs', fun a ha => by change (1 - (p.1 : ℝ)) * (f p.2).1 a + (p.1 : ℝ) * (g p.2).1 a = 0; rw [h1 a ha, h2 a ha]; ring, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs (f p.2).2 h1, hs (g p.2).2 h2]; ring
  · refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    have h1 : Continuous fun p : unitInterval × S => (f p.2).1 a := (continuous_apply a).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have h2 : Continuous fun p : unitInterval × S => (g p.2).1 a := (continuous_apply a).comp (continuous_subtype_val.comp (g.continuous.comp continuous_snd))
    have h3 : Continuous fun p : unitInterval × S => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  · apply Subtype.ext; ext a
    change (1 - ((0 : unitInterval) : ℝ)) * (f x).1 a + ((0 : unitInterval) : ℝ) * (g x).1 a = (f x).1 a
    rw [Set.Icc.coe_zero]; ring
  · apply Subtype.ext; ext a
    change (1 - ((1 : unitInterval) : ℝ)) * (f x).1 a + ((1 : unitInterval) : ℝ) * (g x).1 a = (g x).1 a
    rw [Set.Icc.coe_one]; ring

/-- A continuous map from `S^j` to `ℝ^T`, `j < |T|`, is as near as we want to a continuous map that misses a given point. -/
theorem miss {j : ℕ} {T : Type} [Fintype T] (hj : j < Fintype.card T) (φ : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), T → ℝ)) (c : T → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), T → ℝ), (∀ x, dist (g x) (φ x) < ε) ∧ ∀ x, g x ≠ c := by
  let E := EuclideanSpace ℝ (Fin (j + 1))
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (0 : E)) (ε := 1)) φ
  obtain ⟨G, hG, hd, -⟩ := F.continuous.exists_contDiff_approx (n := 1) (ε := fun _ => ε / 2) continuous_const fun _ => half_pos hε
  let v : E := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hr : Module.finrank ℝ ↥(Submodule.span ℝ {v})ᗮ = j := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton (by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv), finrank_euclideanSpace_fin] at h1
    omega
  let q : ↥(Submodule.span ℝ {v})ᗮ → T → ℝ := fun w => G (stereoInvFunAux v (w : E))
  have hq : Differentiable ℝ q := by
    have h1 : ContDiff ℝ 1 q := hG.comp ((contDiff_stereoInvFunAux (m := 1) (v := v)).comp (Submodule.subtypeL (Submodule.span ℝ {v})ᗮ).contDiff)
    exact h1.differentiable (by norm_num)
  have hden : Dense (Set.range q)ᶜ := hq.dense_compl_range_of_finrank_lt_finrank (by rw [hr, Module.finrank_fintype_fun_eq_card]; exact hj)
  have hden2 : Dense ((Set.range q)ᶜ ∩ {G v}ᶜ) := by
    have : Nontrivial (T → ℝ) := by
      have : Nonempty T := Fintype.card_pos_iff.1 (by omega)
      infer_instance
    exact hden.inter_of_isOpen_right (dense_compl_singleton _) isOpen_compl_singleton
  obtain ⟨c', hc', hc''⟩ := Metric.dense_iff.1 hden2 c (ε / 2) (half_pos hε)
  refine ⟨⟨fun x => G x + (c - c'), (hG.continuous.comp continuous_subtype_val).add continuous_const⟩, fun x => ?_, fun x hx => ?_⟩
  · have h1 := hd x.1
    have h2 : F x.1 = φ x := congrArg (fun k => k x) hF
    rw [h2] at h1
    calc dist (G x.1 + (c - c')) (φ x) ≤ dist (G x.1 + (c - c')) (G x.1) + dist (G x.1) (φ x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add ?_ h1
          rw [dist_self_add_left, ← dist_eq_norm, dist_comm]; exact hc'
      _ = ε := add_halves ε
  · have h1 : G x.1 = c' := by
      have : G x.1 + (c - c') = c := hx
      have h3 := eq_sub_of_add_eq this
      rwa [sub_sub_cancel] at h3
    by_cases hxv : (x : E) = v
    · exact hc''.2 (by rw [← h1, hxv]; rfl)
    · refine hc''.1 ⟨stereoToFun v x, ?_⟩
      rw [← h1]
      exact congrArg G (congrArg Subtype.val (stereo_left_inv hv hxv))

/-- the support of a point of `|L|` is a face -/
theorem supp_face {L : Finset (Finset V)} (hL : ∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) {x : V → ℝ} (hx : x ∈ Realization L) :
    ∃ s ∈ L, (∀ a, a ∈ s ↔ 0 < x a) ∧ ∑ a ∈ s, x a = 1 := by
  classical
  obtain ⟨hn, s, hs, h0, h1⟩ := hx
  have hiff : ∀ a, a ∈ s.filter (fun a => 0 < x a) ↔ 0 < x a := fun a => by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨by by_contra ha; exact h.ne' (h0 a ha), h⟩⟩
  refine ⟨_, hL s hs _ (Finset.filter_subset (fun a => 0 < x a) s), hiff, ?_⟩
  rw [← h1]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
  exact le_antisymm (not_lt.1 fun h => ha ((hiff a).2 h)) (hn a)

/-- the smallest coordinate of `x` on `I` -/
noncomputable def lo (I : Finset V) (hI : I.Nonempty) (x : V → ℝ) : ℝ := I.inf' hI x

theorem lo_le {I : Finset V} (hI : I.Nonempty) (x : V → ℝ) {a : V} (ha : a ∈ I) : lo I hI x ≤ x a := Finset.inf'_le _ ha

theorem lo_eq {I : Finset V} (hI : I.Nonempty) (x : V → ℝ) : ∃ a ∈ I, lo I hI x = x a := Finset.exists_mem_eq_inf' hI x

theorem lo_nonneg {I : Finset V} (hI : I.Nonempty) {x : V → ℝ} (hx : ∀ a, 0 ≤ x a) : 0 ≤ lo I hI x := by
  obtain ⟨a, _, h⟩ := lo_eq hI x; exact h ▸ hx a

theorem lo_continuous {I : Finset V} (hI : I.Nonempty) : Continuous (lo I hI) :=
  Continuous.finset_inf'_apply hI fun a _ => continuous_apply a

section Step

variable {L L' : Finset (Finset V)} (hL : ∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) (hL' : ∀ s ∈ L', ∀ t, t ⊆ s → t ∈ L') (hsub : L' ⊆ L) {I A : Finset V} (hI : I.Nonempty) (hIA : I ⊆ A) (hA : A ∈ L)
  (hfr : ∀ t ∈ L, (t ∉ L' ↔ I ⊆ t ∧ t ⊆ A))
include hL hL' hIA hA hfr

/-- a point of `|L|` with all coordinates in `I` positive lies in the closed simplex of `A` -/
theorem supp_A {x : V → ℝ} (hx : x ∈ Realization L) (h : 0 < lo I hI x) : (∀ a ∉ A, x a = 0) ∧ ∑ a ∈ A, x a = 1 := by
  obtain ⟨s, hs, h1, h2⟩ := supp_face hL hx
  have hIs : I ⊆ s := fun a ha => (h1 a).2 (h.trans_le (lo_le hI x ha))
  have hsA : s ⊆ A := by
    by_contra hno
    have h3 : s ∈ L' := by
      by_contra h4; exact hno ((hfr s hs).1 h4).2
    exact (hfr I (hL A hA I hIA)).2 ⟨subset_rfl, hIA⟩ (hL' s h3 I hIs)
  have h0 : ∀ a ∉ s, x a = 0 := fun a ha => le_antisymm (not_lt.1 fun h => ha ((h1 a).2 h)) (hx.1 a)
  refine ⟨fun a ha => h0 a fun h => ha (hsA h), ?_⟩
  rw [← h2]; exact (Finset.sum_subset hsA fun a _ ha => h0 a ha).symm

include hsub in
/-- A map to `|L|` that misses the barycentre of `I` is homotopic to a constant, if each map to `|L'|` is. -/
theorem null_of_miss {S : Type} [TopologicalSpace S] (h' : ∀ f : C(S, ↥(Realization L')), f.Nullhomotopic) (f : C(S, ↥(Realization L)))
    (hm : ∀ y, (I.card : ℝ) * lo I hI (f y).1 < 1) : f.Nullhomotopic := by
  classical
  let m : S → ℝ := fun y => lo I hI (f y).1
  have hmc : Continuous m := (lo_continuous hI).comp (continuous_subtype_val.comp f.continuous)
  let r : S → V → ℝ := fun y a => (1 - (I.card : ℝ) * m y)⁻¹ * ((f y).1 a - if a ∈ I then m y else 0)
  have hpos : ∀ y, 0 < 1 - (I.card : ℝ) * m y := fun y => sub_pos.2 (hm y)
  have h0m : ∀ y, 0 ≤ m y := fun y => lo_nonneg hI (f y).2.1
  have hr : ∀ y, r y ∈ Realization L' ∧ ∃ s ∈ L, (∀ a ∉ s, (f y).1 a = 0) ∧ ∀ a ∉ s, r y a = 0 := by
    intro y
    obtain ⟨s, hs, h1, h2⟩ := supp_face hL (f y).2
    obtain ⟨i, hi, hlo⟩ := lo_eq hI (f y).1
    have hf0 : ∀ a ∉ s, (f y).1 a = 0 := fun a ha => le_antisymm (not_lt.1 fun h => ha ((h1 a).2 h)) ((f y).2.1 a)
    have hr0 : ∀ a ∉ s, r y a = 0 := fun a ha => by
      have : (if a ∈ I then m y else 0) = 0 := by
        split_ifs with h
        · exact le_antisymm ((lo_le hI _ h).trans (hf0 a ha).le) (h0m y)
        · rfl
      change _ * ((f y).1 a - _) = 0
      rw [this, hf0 a ha, sub_zero, mul_zero]
    have hri : r y i = 0 := by
      change _ * ((f y).1 i - if i ∈ I then m y else 0) = 0
      rw [ite_eq_left hi, ← hlo]; change _ * (m y - m y) = 0; rw [sub_self, mul_zero]
    have he : s.erase i ∈ L := hL s hs _ (Finset.erase_subset _ _)
    have he' : s.erase i ∈ L' := by
      by_contra h; exact Finset.notMem_erase i s (((hfr _ he).1 h).1 hi)
    have hr0' : ∀ a ∉ s.erase i, r y a = 0 := fun a ha => by
      by_cases h : a = i
      · rw [h, hri]
      · exact hr0 a fun h' => ha (Finset.mem_erase.2 ⟨h, h'⟩)
    refine ⟨⟨fun a => mul_nonneg (inv_nonneg.2 (hpos y).le) ?_, _, he', hr0', ?_⟩, s, hs, hf0, hr0⟩
    · split_ifs with h
      · exact sub_nonneg.2 (lo_le hI _ h)
      · rw [sub_zero]; exact (f y).2.1 a
    · have h3 : ∑ a ∈ s.erase i, r y a = ∑ a ∈ s, r y a := Finset.sum_subset (Finset.erase_subset _ _) fun a _ ha => hr0' a ha
      have h4 : ∑ a ∈ s, (if a ∈ I then m y else 0) = (I.card : ℝ) * m y := by
        rcases (h0m y).eq_or_lt with h | h
        · rw [← h]; simp
        · have hIs : I ⊆ s := fun a ha => (h1 a).2 (h.trans_le (lo_le hI _ ha))
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hIs, Finset.sum_const, nsmul_eq_mul]
      rw [h3]
      change ∑ a ∈ s, (1 - (I.card : ℝ) * m y)⁻¹ * ((f y).1 a - if a ∈ I then m y else 0) = 1
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h2, h4]
      exact inv_mul_cancel₀ (hpos y).ne'
  let g : C(S, ↥(Realization L')) := ⟨fun y => ⟨r y, (hr y).1⟩, Continuous.subtype_mk (continuous_pi fun a => by
    have h1 : Continuous fun y => (f y).1 a := (continuous_apply a).comp (continuous_subtype_val.comp f.continuous)
    have h2 : Continuous fun y => if a ∈ I then m y else 0 := by
      split_ifs
      · exact hmc
      · exact continuous_const
    exact ((continuous_const.sub (continuous_const.mul hmc)).inv₀ fun y => (hpos y).ne').mul (h1.sub h2)) _⟩
  let inc : C(↥(Realization L'), ↥(Realization L)) := ⟨fun x => ⟨x.1, x.2.1, x.2.2.choose, hsub x.2.2.choose_spec.1, x.2.2.choose_spec.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have h1 : f.Homotopic (inc.comp g) := homotopic_of_face f _ fun y => (hr y).2
  obtain ⟨p, hp⟩ := (h' g).comp_right inc
  exact ⟨p, h1.trans hp⟩

/-- if `I ≠ A`, a small push into the open simplex of `A` misses the barycentre of `I` -/
theorem avoid_small (hne : I ≠ A) {S : Type} [TopologicalSpace S] (f : C(S, ↥(Realization L))) :
    ∃ g : C(S, ↥(Realization L)), f.Homotopic g ∧ ∀ y, (I.card : ℝ) * lo I hI (g y).1 < 1 := by
  classical
  obtain ⟨e, heA, heI⟩ := Finset.exists_of_ssubset (hIA.ssubset_of_ne hne)
  have hn : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨e, heA⟩)
  let m : S → ℝ := fun y => lo I hI (f y).1
  have hmc : Continuous m := (lo_continuous hI).comp (continuous_subtype_val.comp f.continuous)
  have h0m : ∀ y, 0 ≤ m y := fun y => lo_nonneg hI (f y).2.1
  have hm1 : ∀ y, m y ≤ 1 := fun y => by
    rcases (h0m y).eq_or_lt with h | h
    · rw [← h]; exact zero_le_one
    · obtain ⟨a, ha⟩ := hI
      have h2 := (supp_A hL hL' ⟨a, ha⟩ hIA hA hfr (f y).2 h).2
      exact (lo_le _ _ ha).trans (h2 ▸ Finset.single_le_sum (fun b _ => (f y).2.1 b) (hIA ha))
  let g0 : S → V → ℝ := fun y a => (1 - m y) * (f y).1 a + m y * if a ∈ A then (A.card : ℝ)⁻¹ else 0
  have hb : ∑ a ∈ A, (if a ∈ A then (A.card : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_congr rfl fun a ha => ite_eq_left ha, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hg : ∀ y, g0 y ∈ Realization L ∧ (∃ s ∈ L, (∀ a ∉ s, (f y).1 a = 0) ∧ ∀ a ∉ s, g0 y a = 0) ∧ (I.card : ℝ) * lo I hI (g0 y) < 1 := by
    intro y
    rcases (h0m y).eq_or_lt with h | h
    · have hgy : g0 y = (f y).1 := by
        ext a; change (1 - m y) * (f y).1 a + m y * _ = _; rw [← h]; ring
      obtain ⟨-, s, hs, h0, -⟩ := (f y).2
      rw [hgy]
      refine ⟨(f y).2, ⟨s, hs, h0, h0⟩, ?_⟩
      change (I.card : ℝ) * m y < 1
      rw [← h, mul_zero]; exact zero_lt_one
    · obtain ⟨h0, h1⟩ := supp_A hL hL' hI hIA hA hfr (f y).2 h
      have hz : ∀ a ∉ A, g0 y a = 0 := fun a ha => by change (1 - m y) * (f y).1 a + m y * _ = 0; rw [h0 a ha, ite_eq_right ha]; ring
      have hnn : ∀ a, 0 ≤ g0 y a := fun a => add_nonneg (mul_nonneg (sub_nonneg.2 (hm1 y)) ((f y).2.1 a)) (mul_nonneg h.le (by split_ifs <;> positivity))
      have hsum : ∑ a ∈ A, g0 y a = 1 := by
        change ∑ a ∈ A, ((1 - m y) * (f y).1 a + m y * if a ∈ A then (A.card : ℝ)⁻¹ else 0) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hb]; ring
      refine ⟨⟨hnn, A, hA, hz, hsum⟩, ⟨A, hA, h0, hz⟩, ?_⟩
      have h2 : (I.card : ℝ) * lo I hI (g0 y) ≤ ∑ a ∈ I, g0 y a := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun a ha => lo_le hI _ ha
      have h3 : 0 < g0 y e := by
        change 0 < (1 - m y) * (f y).1 e + m y * _
        rw [ite_eq_left heA]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hm1 y)) ((f y).2.1 e)) (mul_pos h (inv_pos.2 hn))
      have h4 : ∑ a ∈ I, g0 y a + g0 y e ≤ 1 := by
        rw [← hsum, add_comm, ← Finset.sum_insert heI]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset heA hIA) fun a _ _ => hnn a
      linarith
  refine ⟨⟨fun y => ⟨g0 y, (hg y).1⟩, Continuous.subtype_mk (continuous_pi fun a => ?_) _⟩, homotopic_of_face _ _ fun y => (hg y).2.1, fun y => (hg y).2.2⟩
  have h1 : Continuous fun y => (f y).1 a := (continuous_apply a).comp (continuous_subtype_val.comp f.continuous)
  exact ((continuous_const.sub hmc).mul h1).add (hmc.mul continuous_const)

end Step

/-- if the whole boundary of `A` is old (`I = A`), general position moves a map of `S^j`, `j < dim A`, off the barycentre of `A` -/
theorem avoid_big {L L' : Finset (Finset V)} (hL : ∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) (hL' : ∀ s ∈ L', ∀ t, t ⊆ s → t ∈ L') {A : Finset V} (hI : A.Nonempty) (hA : A ∈ L)
    (hfr : ∀ t ∈ L, (t ∉ L' ↔ A ⊆ t ∧ t ⊆ A)) {j : ℕ} (hj : j + 2 ≤ A.card) (f : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), ↥(Realization L))) :
    ∃ g : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), ↥(Realization L)), f.Homotopic g ∧ ∀ y, (A.card : ℝ) * lo A hI (g y).1 < 1 := by
  classical
  obtain ⟨a0, ha0⟩ := id hI
  have hn : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hI)
  let N : ℝ := A.card
  let T := {a // a ∈ A.erase a0}
  have hT : Fintype.card T = A.card - 1 := by rw [Fintype.card_coe, Finset.card_erase_of_mem ha0]
  have hTN : (Fintype.card T : ℝ) = N - 1 := by rw [hT, Nat.cast_sub (by omega), Nat.cast_one]
  let φ : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), T → ℝ) := ⟨fun y a => (f y).1 a.1, continuous_pi fun a => (continuous_apply a.1).comp (continuous_subtype_val.comp f.continuous)⟩
  have hε : 0 < (4 * N ^ 2)⁻¹ := by positivity
  obtain ⟨g, hg, hgc⟩ := miss (by rw [hT]; omega) φ (fun _ => N⁻¹) hε
  let m : ↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) → ℝ := fun y => lo A hI (f y).1
  have hmc : Continuous m := (lo_continuous hI).comp (continuous_subtype_val.comp f.continuous)
  let χ : ↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) → ℝ := fun y => max 0 (min 1 (4 * N * m y - 1))
  have hχc : Continuous χ := continuous_const.max (continuous_const.min ((continuous_const.mul hmc).sub continuous_const))
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => le_max_left _ _
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  let q : ↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) → V → ℝ := fun y a => if h : a ∈ A.erase a0 then g y ⟨a, h⟩ else if a = a0 then 1 - ∑ b : T, g y b else 0
  have hqc : ∀ a, Continuous fun y => q y a := by
    intro a
    have hgb : ∀ b : T, Continuous fun y => g y b := fun b => (continuous_apply b).comp g.continuous
    by_cases h : a ∈ A.erase a0
    · have : (fun y => q y a) = fun y => g y ⟨a, h⟩ := funext fun y => dite_eq_left h
      rw [this]; exact hgb _
    · by_cases h' : a = a0
      · have : (fun y => q y a) = fun y => 1 - ∑ b : T, g y b := funext fun y => by change dite _ _ _ = _; rw [dite_eq_right h, ite_eq_left h']
        rw [this]; exact continuous_const.sub (continuous_finsetSum _ fun b _ => hgb b)
      · have : (fun y => q y a) = fun _ => 0 := funext fun y => by change dite _ _ _ = _; rw [dite_eq_right h, ite_eq_right h']
        rw [this]; exact continuous_const
  have hqT : ∀ y (b : T), q y b.1 = g y b := fun y b => dite_eq_left b.2
  have hsT : ∀ u : V → ℝ, ∑ a ∈ A, u a = u a0 + ∑ b : T, u b.1 := fun u => by
    rw [← Finset.add_sum_erase A u ha0, ← Finset.sum_coe_sort (A.erase a0) u]
  have hq0 : ∀ y, q y a0 = 1 - ∑ b : T, g y b := fun y => by change dite _ _ _ = _; rw [dite_eq_right (Finset.notMem_erase a0 A), ite_eq_left rfl]
  have hqs : ∀ y, ∑ a ∈ A, q y a = 1 := fun y => by
    rw [hsT, hq0, Finset.sum_congr rfl fun b _ => hqT y b]; ring
  have hqz : ∀ y, ∀ a ∉ A, q y a = 0 := fun y a ha => by
    change dite _ _ _ = _
    rw [dite_eq_right fun h => ha (Finset.mem_of_mem_erase h), ite_eq_right (fun h : a = a0 => ha (h ▸ ha0))]
  -- where the cut-off is positive, the point is deep in the simplex and `q` is near
  have hdeep : ∀ y, 0 < χ y → (4 * N)⁻¹ < m y ∧ (∀ a ∉ A, (f y).1 a = 0) ∧ ∑ a ∈ A, (f y).1 a = 1 ∧ ∀ a, |q y a - (f y).1 a| ≤ (4 * N)⁻¹ := by
    intro y hy
    have h1 : (4 * N)⁻¹ < m y := by
      by_contra h
      have h2 : 4 * N * m y - 1 ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (not_lt.1 h) (by positivity : 0 ≤ 4 * N)
        rw [mul_inv_cancel₀ (by positivity)] at this; linarith
      have h3 : χ y ≤ 0 := max_le le_rfl ((min_le_right _ _).trans h2)
      linarith
    obtain ⟨h2, h3⟩ := supp_A hL hL' hI subset_rfl hA hfr (f y).2 ((by positivity : (0 : ℝ) < (4 * N)⁻¹).trans h1)
    have hb : ∀ b : T, |g y b - (f y).1 b.1| ≤ (4 * N ^ 2)⁻¹ := fun b => by
      have := (dist_le_pi_dist (g y) (φ y) b).trans (hg y).le
      rwa [Real.dist_eq] at this
    have hN1 : 1 ≤ N := Nat.one_le_cast.2 (Finset.card_pos.2 hI)
    have h5 : N * (4 * N ^ 2)⁻¹ = (4 * N)⁻¹ := by field_simp
    refine ⟨h1, h2, h3, fun a => ?_⟩
    by_cases h : a ∈ A.erase a0
    · have h4 := hb ⟨a, h⟩
      rw [← hqT y ⟨a, h⟩] at h4
      refine h4.trans ?_
      rw [← h5]; exact le_mul_of_one_le_left hε.le hN1
    · by_cases h' : a = a0
      · subst h'
        rw [hsT] at h3
        have h6 : q y a - (f y).1 a = -∑ b : T, (g y b - (f y).1 b.1) := by rw [hq0, Finset.sum_sub_distrib]; linarith
        rw [h6, abs_neg]
        calc |∑ b : T, (g y b - (f y).1 b.1)| ≤ ∑ b : T, |g y b - (f y).1 b.1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : T, (4 * N ^ 2)⁻¹ := Finset.sum_le_sum fun b _ => hb b
          _ = (N - 1) * (4 * N ^ 2)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hTN]
          _ ≤ N * (4 * N ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hε.le
          _ = _ := h5
      · have h7 : a ∉ A := fun h8 => h (Finset.mem_erase.2 ⟨h', h8⟩)
        rw [hqz y a h7, h2 a h7, sub_zero, abs_zero]; positivity
  let g0 : ↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1) → V → ℝ := fun y a => (f y).1 a + χ y * (q y a - (f y).1 a)
  have key : ∀ y, g0 y ∈ Realization L ∧ (∃ s ∈ L, (∀ a ∉ s, (f y).1 a = 0) ∧ ∀ a ∉ s, g0 y a = 0) ∧ (A.card : ℝ) * lo A hI (g0 y) < 1 := by
    intro y
    rcases (hχ0 y).eq_or_lt with h | h
    · have hgy : g0 y = (f y).1 := by ext a; change (f y).1 a + χ y * _ = _; rw [← h]; ring
      obtain ⟨-, s, hs, h0, -⟩ := (f y).2
      rw [hgy]
      refine ⟨(f y).2, ⟨s, hs, h0, h0⟩, ?_⟩
      change N * m y < 1
      have h1 : min 1 (4 * N * m y - 1) ≤ 0 := h ▸ le_max_right _ _
      have h2 : 4 * N * m y - 1 ≤ 0 := (min_le_iff.1 h1).resolve_left (by norm_num)
      nlinarith
    · obtain ⟨h1, h2, h3, h4⟩ := hdeep y h
      have hz : ∀ a ∉ A, g0 y a = 0 := fun a ha => by change (f y).1 a + χ y * (q y a - (f y).1 a) = 0; rw [h2 a ha, hqz y a ha]; ring
      have hd : ∀ a, |χ y * (q y a - (f y).1 a)| ≤ (4 * N)⁻¹ := fun a => by
        rw [abs_mul, abs_of_pos h]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 y)).trans (h4 a)
      have hnn : ∀ a, 0 ≤ g0 y a := fun a => by
        by_cases ha : a ∈ A
        · have h5 := h1.trans_le (lo_le hI (f y).1 ha)
          have h6 := (abs_le.1 (hd a)).1
          change 0 ≤ (f y).1 a + _
          linarith
        · exact (hz a ha).ge
      have hsum : ∑ a ∈ A, g0 y a = 1 := by
        change ∑ a ∈ A, ((f y).1 a + χ y * (q y a - (f y).1 a)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h3, hqs]; ring
      refine ⟨⟨hnn, A, hA, hz, hsum⟩, ⟨A, hA, h2, hz⟩, ?_⟩
      by_contra hno
      have h5 : N⁻¹ ≤ lo A hI (g0 y) := by
        rw [inv_le_iff_one_le_mul₀ hn, mul_comm]; exact not_lt.1 hno
      have h6 : ∀ a ∈ A, N⁻¹ ≤ g0 y a := fun a ha => h5.trans (lo_le hI _ ha)
      have h7 : ∀ a ∈ A, g0 y a = N⁻¹ := by
        have h8 : ∑ a ∈ A, N⁻¹ = ∑ a ∈ A, g0 y a := by rw [hsum, Finset.sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne'
        exact fun a ha => ((Finset.sum_eq_sum_iff_of_le h6).1 h8 a ha).symm
      rcases (hχ1 y).eq_or_lt with h8 | h8
      · refine hgc y (funext fun b => ?_)
        have h9 := h7 b.1 (Finset.mem_of_mem_erase b.2)
        change (f y).1 b.1 + χ y * (q y b.1 - (f y).1 b.1) = N⁻¹ at h9
        rw [h8, hqT] at h9; linarith
      · obtain ⟨i, hi, hlo⟩ := lo_eq hI (f y).1
        have h9 : 4 * N * m y - 1 < 1 := by
          have h10 : min 1 (4 * N * m y - 1) < 1 := (le_max_right _ _).trans_lt h8
          exact (min_lt_iff.1 h10).resolve_left (lt_irrefl 1)
        have h10 : (f y).1 i < 2 * (4 * N)⁻¹ := by
          rw [← hlo]; change m y < _
          rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
        have h11 := (abs_le.1 (hd i)).2
        have h12 : (f y).1 i + χ y * (q y i - (f y).1 i) = N⁻¹ := h7 i hi
        have h13 : N⁻¹ = 4 * (4 * N)⁻¹ := by field_simp
        have h14 : 0 < (4 * N)⁻¹ := by positivity
        linarith
  refine ⟨⟨fun y => ⟨g0 y, (key y).1⟩, Continuous.subtype_mk (continuous_pi fun a => ?_) _⟩, homotopic_of_face _ _ fun y => (key y).2.1, fun y => (key y).2.2⟩
  have h1 : Continuous fun y => (f y).1 a := (continuous_apply a).comp (continuous_subtype_val.comp f.continuous)
  exact h1.add (hχc.mul ((hqc a).sub h1))

/-- the new faces are the interval `[I, A]` with `I ≠ ∅`. -/
theorem step {L L' : Finset (Finset V)} (hL : ∀ s ∈ L, ∀ t, t ⊆ s → t ∈ L) (hL' : ∀ s ∈ L', ∀ t, t ⊆ s → t ∈ L') (hsub : L' ⊆ L) {I A : Finset V} (hI : I.Nonempty) (hIA : I ⊆ A) (hA : A ∈ L)
    (hfr : ∀ t ∈ L, (t ∉ L' ↔ I ⊆ t ∧ t ⊆ A)) {k : ℤ} (hk : k + 2 ≤ A.card) (h : IsConn ↥(Realization L') k) : IsConn ↥(Realization L) k := by
  refine ⟨fun hk' => ?_, fun j hj f => ?_⟩
  · obtain ⟨x⟩ := h.1 hk'
    exact ⟨⟨x.1, x.2.1, x.2.2.choose, hsub x.2.2.choose_spec.1, x.2.2.choose_spec.2⟩⟩
  · obtain ⟨g, h1, h2⟩ : ∃ g : C(↥(sphere (0 : EuclideanSpace ℝ (Fin (j + 1))) 1), ↥(Realization L)), f.Homotopic g ∧ ∀ y, (I.card : ℝ) * lo I hI (g y).1 < 1 := by
      by_cases hne : I = A
      · subst hne; exact avoid_big hL hL' hI hA hfr (by omega) f
      · exact avoid_small hL hL' hI hIA hA hfr hne f
    obtain ⟨p, hp⟩ := null_of_miss hL hL' hsub hI hIA hA hfr (h.2 j hj) g h2
    exact ⟨p, h1.trans hp⟩

/-- a full simplex is `k`-connected for each `k` -/
theorem simplex_conn {L : Finset (Finset V)} {A : Finset V} (hA : A ∈ L) (hs : ∀ s ∈ L, s ⊆ A) (hne : A.Nonempty) (k : ℤ) : IsConn ↥(Realization L) k := by
  classical
  obtain ⟨a0, ha0⟩ := hne
  have hp : (fun a => if a = a0 then (1 : ℝ) else 0) ∈ Realization L := ⟨fun a => by change (0 : ℝ) ≤ if a = a0 then 1 else 0; split_ifs <;> norm_num, A, hA, fun a ha => ite_eq_right (fun h : a = a0 => ha (h ▸ ha0)), by
    rw [Finset.sum_ite_eq' A a0, ite_eq_left ha0]⟩
  refine ⟨fun _ => ⟨⟨_, hp⟩⟩, fun j _ f => ⟨⟨_, hp⟩, homotopic_of_face f _ fun y => ⟨A, hA, fun a ha => ?_, fun a ha => ite_eq_right (fun h : a = a0 => ha (h ▸ ha0))⟩⟩⟩
  obtain ⟨-, s, hs', h0, -⟩ := (f y).2
  exact h0 a fun h => ha (hs s hs' h)

/-- the restriction of the facet `F j` in a shelling -/
noncomputable def restr (F : ℕ → Finset V) (j : ℕ) : Finset V := by
  classical
  exact (F j).filter fun x => ∃ k ∈ Finset.range j, (F j).erase x ⊆ F k

theorem restr_iff {K : Finset (Finset V)} {N : ℕ} {F : ℕ → Finset V} (h : SHL.IsShelling K N F) {j : ℕ} (hj : j < N) {t : Finset V} (ht : t ⊆ F j) :
    (¬ ∃ k < j, t ⊆ F k) ↔ restr F j ⊆ t := by
  classical
  constructor
  · intro hf x hx
    obtain ⟨_, k, hk, he⟩ := Finset.mem_filter.mp hx
    by_contra hxt
    exact hf ⟨k, Finset.mem_range.mp hk, fun y hy => he (Finset.mem_erase.mpr ⟨fun eq => hxt (eq ▸ hy), ht hy⟩)⟩
  · rintro hR ⟨i, hi, hti⟩
    obtain ⟨_, k, hk, hijk, x, hx, he⟩ := h.2.2.2 i j hi hj
    have hxr : x ∈ restr F j := Finset.mem_filter.mpr ⟨hx, k, Finset.mem_range.mpr hk, by rw [← he]; exact Finset.inter_subset_left⟩
    have hxt := hR hxr
    have hmem : x ∈ F k ∩ F j := Finset.mem_inter.mpr ⟨hijk (Finset.mem_inter.mpr ⟨hti hxt, ht hxt⟩), hx⟩
    exact Finset.notMem_erase x (F j) (he ▸ hmem)

/-- **A pure shellable complex is homotopy Cohen-Macaulay.** -/
theorem shellable_hcm (K : Finset (Finset V)) (hK : SHL.Shellable K) : IsHCM K := by
  classical
  obtain ⟨N, F, h⟩ := hK
  have cx := HXSHCMAux.complex_of_shelling h
  refine ⟨cx, fun s hs => ?_⟩
  let L := link K s
  have hml : ∀ t, t ∈ L ↔ t ∈ K ∧ Disjoint t s ∧ t ∪ s ∈ K := fun t => Finset.mem_filter
  let S (j : ℕ) := L.filter fun t => ∃ i < j, t ∪ s ⊆ F i
  have memS (j : ℕ) (t : Finset V) : t ∈ S j ↔ t ∈ L ∧ ∃ i < j, t ∪ s ⊆ F i := Finset.mem_filter
  have downL : ∀ t ∈ L, ∀ u, u ⊆ t → u ∈ L := fun t ht u hu => by
    obtain ⟨ht, hd, hts⟩ := (hml t).1 ht
    exact (hml u).2 ⟨cx.2 _ ht _ hu, hd.mono_left hu, cx.2 _ hts _ (Finset.union_subset_union hu subset_rfl)⟩
  have downS : ∀ j, ∀ t ∈ S j, ∀ u, u ⊆ t → u ∈ S j := fun j t ht u hu => by
    obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
    exact (memS _ _).2 ⟨downL t ht u hu, i, hi, (Finset.union_subset_union hu subset_rfl).trans hf⟩
  have monoS : ∀ j, S j ⊆ S (j + 1) := fun j t ht => by
    obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
    exact (memS _ _).2 ⟨ht, i, by omega, hf⟩
  have fresh : ∀ j, ∀ t ∈ S (j + 1), (t ∉ S j ↔ t ∪ s ⊆ F j ∧ ¬ ∃ i < j, t ∪ s ⊆ F i) := fun j t ht => by
    obtain ⟨ht, i, hi, hf⟩ := (memS _ _).1 ht
    constructor
    · intro ho
      have hex : ¬ ∃ i < j, t ∪ s ⊆ F i := fun hex => ho ((memS _ _).2 ⟨ht, hex⟩)
      have he : i = j := by
        by_contra hne; exact hex ⟨i, by omega, hf⟩
      exact ⟨he ▸ hf, hex⟩
    · rintro ⟨-, ho⟩ h'
      exact ho ((memS _ _).1 h').2
  have claim : ∀ j ≤ N, S j = ∅ ∨ IsConn ↥(Realization (S j)) (dim L - 1) := by
    intro j
    induction j with
    | zero => exact fun _ => Or.inl (Finset.eq_empty_iff_forall_notMem.2 fun t ht => by obtain ⟨-, i, hi, -⟩ := (memS _ _).1 ht; omega)
    | succ j ih =>
      intro hj
      by_cases hsj : s ⊆ F j
      · let A := F j \ s
        let I := restr F j \ s
        have hf : F j ∈ K := (h.2.1 _).2 ⟨j, hj, subset_rfl⟩
        have hAs : A ∪ s = F j := Finset.sdiff_union_of_subset hsj
        have hAL : A ∈ L := (hml A).2 ⟨cx.2 _ hf _ Finset.sdiff_subset, Finset.sdiff_disjoint, hAs.symm ▸ hf⟩
        have hAS : A ∈ S (j + 1) := (memS _ _).2 ⟨hAL, j, by omega, hAs.le⟩
        have hIA : I ⊆ A := Finset.sdiff_subset_sdiff (by unfold restr; exact Finset.filter_subset _ _) subset_rfl
        have hfr : ∀ t ∈ S (j + 1), (t ∉ S j ↔ I ⊆ t ∧ t ⊆ A) := by
          intro t ht
          have hd := ((hml t).1 ((memS _ _).1 ht).1).2.1
          rw [fresh j t ht]
          constructor
          · rintro ⟨hts, hold⟩
            have hr := (restr_iff h hj hts).1 hold
            exact ⟨fun x hx => (Finset.mem_union.mp (hr (Finset.mem_sdiff.mp hx).1)).resolve_right (Finset.mem_sdiff.mp hx).2,
              Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hts, hd⟩⟩
          · rintro ⟨h1, h2⟩
            have hts := Finset.union_subset (Finset.subset_sdiff.mp h2).1 hsj
            refine ⟨hts, (restr_iff h hj hts).2 fun x hx => ?_⟩
            by_cases hxs : x ∈ s
            · exact Finset.mem_union_right _ hxs
            · exact Finset.mem_union_left _ (h1 (Finset.mem_sdiff.mpr ⟨hx, hxs⟩))
        have hcard : dim L - 1 + 2 ≤ (A.card : ℤ) := by
          have h1 : L.sup Finset.card ≤ A.card := Finset.sup_le fun t ht => by
            obtain ⟨_, hd, hu⟩ := (hml t).1 ht
            obtain ⟨i, hi, hfi⟩ := (h.2.1 _).1 hu
            have hc := Finset.card_le_card hfi
            rw [Finset.card_union_of_disjoint hd] at hc
            have ha := Finset.card_sdiff_add_card_eq_card hsj
            have hcj := h.2.2.1 j hj
            have hci := h.2.2.1 i hi
            change t.card ≤ (F j \ s).card
            omega
          unfold dim; omega
        right
        rcases I.eq_empty_or_nonempty with hI | hI
        · -- the first face of the link: a full simplex
          have h0 : ∀ t ∈ S (j + 1), t ⊆ A := by
            intro t ht
            by_cases h' : t ∈ S j
            · exact absurd (downS j t h' ∅ (Finset.empty_subset _)) ((hfr ∅ (downS _ t ht ∅ (Finset.empty_subset _))).2 ⟨hI.le, Finset.empty_subset _⟩)
            · exact ((hfr t ht).1 h').2
          rcases A.eq_empty_or_nonempty with hA0 | hA0
          · have hk : dim L - 1 + 2 ≤ 0 := by rw [hA0] at hcard; simpa using hcard
            exact ⟨fun h1 => absurd h1 (by omega), fun i hi => absurd hi (by omega)⟩
          · exact simplex_conn hAS h0 hA0 _
        · have h0 : ∅ ∈ S j := by
            by_contra h'
            have := ((hfr ∅ (downS _ A hAS ∅ (Finset.empty_subset _))).1 h').1
            exact hI.ne_empty (Finset.subset_empty.1 this)
          rcases ih (by omega) with h1 | h1
          · rw [h1] at h0; exact absurd h0 (Finset.notMem_empty _)
          · exact step (downS _) (downS _) (monoS j) hI hIA hAS hfr hcard h1
      · have he : S (j + 1) = S j := by
          refine Finset.Subset.antisymm (fun t ht => ?_) (monoS j)
          by_contra h'
          exact hsj (Finset.subset_union_right.trans ((fresh j t ht).1 h').1)
        rw [he]; exact ih (by omega)
  have hSN : S N = L := Finset.ext fun t => by
    rw [memS]; exact ⟨And.left, fun ht => ⟨ht, (h.2.1 _).1 ((hml t).1 ht).2.2⟩⟩
  have h0 : ∅ ∈ L := (hml ∅).2 ⟨cx.1, Finset.disjoint_empty_left _, by rwa [Finset.empty_union]⟩
  rcases claim N le_rfl with h1 | h1
  · rw [hSN] at h1; rw [h1] at h0; exact absurd h0 (Finset.notMem_empty _)
  · rwa [hSN] at h1

theorem shellable_pure (K : Finset (Finset V)) (hK : SHL.Shellable K) : IsPure K := by
  obtain ⟨N, F, h⟩ := hK
  intro s hs
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  obtain ⟨i, hi, hsi⟩ := (h.2.1 s).1 h1
  rw [h2 _ ((h.2.1 _).2 ⟨i, hi, subset_rfl⟩) hsi, h.2.2.1 i hi]; ring

end Hcm

theorem hcm : HCM := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨h1, h2⟩ := CPFS.unitProof_CPFS.1 B W M cs hM χ
  exact ⟨shellable_pure _ h1, h2, shellable_hcm _ h1⟩

end P16

section P17

open F1 F16 F18

attribute [local instance] FUSS.FussVtx.linearOrder

/-- the label (root, colour) of a vertex of `CPF^(m)(W)`: the projection `p` of [JosuatVerges2026, Theorem 1.2] -/
def fLab {B : Type} (v : FUSS.FussVtx B) : (B →₀ ℝ) × ℕ := (v.root, v.colour)

/-- a permutation `T` of the vertices is an automorphism of the complex `K`: a set of vertices is a face if and only if its image is a face -/
def IsAutV {V : Type*} [LinearOrder V] (K : Finset (Finset V)) (T : Equiv.Perm {v // v ∈ verts K}) : Prop :=
  ∀ f : Finset {v // v ∈ verts K}, f.image (fun v => (T v).1) ∈ K ↔ f.image (fun v => v.1) ∈ K

/-- `T` commutes with the action of `W` -/
def ComW {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Finset (FUSS.FussVtx B)) (T : Equiv.Perm {v // v ∈ X}) : Prop :=
  ∀ (w : W) (v : {v // v ∈ X}) (h : R3EVEN.fuAct cs w v.1 ∈ X), (T ⟨R3EVEN.fuAct cs w v.1, h⟩).1 = R3EVEN.fuAct cs w (T v).1

/-- **Section 9.2, text on the automorphisms of Josuat-Vergès.** `m ≥ 1`, `L = mh + 2`, `ζ = exp(πi/L)`. `R' = R⁻¹` and `S' = R^(-m) S₁` are the two maps `fuR`, `fuS` of [JosuatVerges2026] on the vertices, and `R'^(mh+2) = S'² = (R'S')² = 1`. If the rank is at
least 2, two automorphisms that commute with `W` and have the same effect on the labels differ by the action of a central element of `W`; so each pair of automorphisms that commute
with `W` and act on the labels as `R'` and `S'` is `R'`, `S'` up to the action of central elements of `W`.

Source: the paper "Cluster parking functions and the doubled cluster fan", Remark 5.15, the comparison with the
automorphisms of the cited paper.

Hand proof: The relations are the rules for the rays. For the uniqueness let U be an automorphism that commutes with W
and fixes the labels. It changes the point of each vertex by a sign, and this sign is the same for all vertices. So U
is 1 or the action of an element of W that is -1 on V, and such an element is central. The details are written at the
statement that joins all clauses, at the end of this file. If two automorphisms T and T' have the same effect on the
labels, apply this to T' T^(-1).

Fidelity: The statement is for each m >= 1; the remark is for m = 1. The uniqueness needs rank at least 2. The labels
are the roots with their colours. -/
def UNIQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∃ R S₁ : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)},
      (∀ v b, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ m b v.1)) = FUSSRAY.ray χ m b (R v).1) ∧
      (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m false v.1) = FUSSRAY.ray χ m false (S₁ v).1) ∧ (∀ v, FUSSRAY.cj (FUSSRAY.ray χ m true v.1) = FUSSRAY.ray χ m true ((R⁻¹ * S₁) v).1) ∧
      IsAutV (P1OF.cpfL cs χ m) R ∧ IsAutV (P1OF.cpfL cs χ m) S₁ ∧ ComW cs _ R ∧ ComW cs _ S₁ ∧
      (∀ v, (R⁻¹ v).1 = R3EVEN.fuR χ m v.1) ∧ (∀ v, (((R ^ m)⁻¹ * S₁) v).1 = R3EVEN.fuS χ m v.1) ∧
      R⁻¹ ^ (m * χ.order + 2) = 1 ∧ ((R ^ m)⁻¹ * S₁) ^ 2 = 1 ∧ (R⁻¹ * ((R ^ m)⁻¹ * S₁)) ^ 2 = 1 ∧
      (2 ≤ Fintype.card B →
        (∀ T T' : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}, IsAutV (P1OF.cpfL cs χ m) T → IsAutV (P1OF.cpfL cs χ m) T' → ComW cs _ T → ComW cs _ T' →
          (∀ v, fLab (T' v).1 = fLab (T v).1) → ∃ z ∈ Subgroup.center W, ∀ v, (T' v).1 = R3EVEN.fuAct cs z (T v).1) ∧
        ∀ R' S' : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}, IsAutV (P1OF.cpfL cs χ m) R' → IsAutV (P1OF.cpfL cs χ m) S' → ComW cs _ R' → ComW cs _ S' →
          (∀ v, fLab (R' v).1 = fLab (R3EVEN.fuR χ m v.1)) → (∀ v, fLab (S' v).1 = fLab (R3EVEN.fuS χ m v.1)) →
          ∃ z ∈ Subgroup.center W, ∃ z' ∈ Subgroup.center W, (∀ v, (R' v).1 = R3EVEN.fuAct cs z (R3EVEN.fuR χ m v.1)) ∧ ∀ v, (S' v).1 = R3EVEN.fuAct cs z' (R3EVEN.fuS χ m v.1))

section Aut
variable {V : Type*} [LinearOrder V] {K : Finset (Finset V)}

theorem autV_mul {T T' : Equiv.Perm {v // v ∈ verts K}} (h : IsAutV K T) (h' : IsAutV K T') : IsAutV K (T * T') := by
  intro f
  rw [← h' f]
  have := h (f.image T')
  rw [Finset.image_image, Finset.image_image] at this
  exact this

theorem autV_inv {T : Equiv.Perm {v // v ∈ verts K}} (h : IsAutV K T) : IsAutV K T⁻¹ := by
  intro f
  have := h (f.image (T⁻¹ : Equiv.Perm _))
  rw [Finset.image_image, Finset.image_image] at this
  have e : ((fun v => (T v).1) ∘ (T⁻¹ : Equiv.Perm {v // v ∈ verts K})) = fun v => v.1 := by
    funext v; exact congrArg Subtype.val (Equiv.apply_symm_apply T v)
  rw [e] at this
  exact this.symm

/-- a permutation of finite order that maps faces to faces is an automorphism -/
theorem autV_of {T : Equiv.Perm {v // v ∈ verts K}} {n : ℕ} (hn : 0 < n) (hT : T ^ n = 1) (h : ∀ f : Finset {v // v ∈ verts K}, f.image (fun v => v.1) ∈ K → f.image (fun v => (T v).1) ∈ K) :
    IsAutV K T := by
  have it : ∀ (k : ℕ) (f : Finset {v // v ∈ verts K}), f.image (fun v => v.1) ∈ K → f.image (fun v => ((T ^ k) v).1) ∈ K := by
    intro k; induction k with
    | zero => intro f hf; simpa using hf
    | succ k ih =>
      intro f hf
      have h1 := h (f.image (T ^ k : Equiv.Perm _)) (by rw [Finset.image_image]; exact ih f hf)
      rw [Finset.image_image] at h1
      rw [pow_succ']; exact h1
  intro f
  refine ⟨fun hf => ?_, h f⟩
  have h1 := it (n - 1) (f.image T) (by rw [Finset.image_image]; exact hf)
  rw [Finset.image_image] at h1
  have e : ((fun v => ((T ^ (n - 1)) v).1) ∘ T) = fun v => v.1 := by
    funext v
    simp only [Function.comp_apply]
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hn, hT]; rfl
  rw [e] at h1
  exact h1

end Aut

section Wt
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem uq_mul (a b : W) (u : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs (a * b) u = F16.CoxeterSystem.geometricRepresentation cs a (F16.CoxeterSystem.geometricRepresentation cs b u) := by
  rw [map_mul]; rfl

include cs in
theorem uq_pair (i : B) (y : B →₀ ℝ) : 2 * F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) y = y i := HXE1Aux.weight_pair cs i y

include cs in
theorem uq_pair' (i : B) (y : B →₀ ℝ) : 2 * F16.CoxeterMatrix.geometricForm M y (TWM.fundW M i) = y i := by
  rw [F16.Glue.geometricForm_comm]; exact uq_pair cs i y

include cs in
/-- the pairings of the fundamental weights are positive -/
theorem uq_pos (hM : IsIrreducible M) (i j : B) : 0 < F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) (TWM.fundW M j) := by
  have hω : F24.IsFundamentalWeights M (fun i => (2 : ℝ) • TWM.fundW M i) := by
    intro i j
    have h := uq_pair' cs i (simpleRoot j)
    have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) ((2 : ℝ) • TWM.fundW M i) = if j = i then 1 else 0 := by
      rw [map_smul, smul_eq_mul, h]
      simp only [simpleRoot, Finsupp.single_apply]
    exact h1
  have h : 0 < F16.CoxeterMatrix.geometricForm M ((2 : ℝ) • TWM.fundW M i) ((2 : ℝ) • TWM.fundW M j) := F24.PosW.geometricForm_fundamentalWeights_pos cs hM hω i j
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- a vector that all simple reflections `s_j`, `j ≠ i`, fix is a multiple of `ω_i` -/
theorem uq_line (i : B) {q : B →₀ ℝ} (h : ∀ j, j ≠ i → F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) q = q) : ∃ c : ℝ, q = c • TWM.fundW M i := by
  refine ⟨2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) q, ?_⟩
  set c := 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) q
  by_contra hne
  have h1 : q - c • TWM.fundW M i ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have h2 : ∀ j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (q - c • TWM.fundW M i) = 0 := by
    intro j
    have hp := uq_pair' cs i (simpleRoot j)
    rw [map_sub, map_smul, smul_eq_mul]
    by_cases hj : j = i
    · subst hj
      rw [show (simpleRoot j : B →₀ ℝ) j = 1 by simp [simpleRoot]] at hp
      simp only [c]
      linear_combination (-(F16.CoxeterMatrix.geometricForm M (simpleRoot j) q)) * hp
    · have h3 := h j hj
      rw [F16.Glue.geometricRepresentation_simple_apply, sub_eq_self, smul_eq_zero] at h3
      have h4 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) q = 0 := by
        rcases h3 with h3 | h3
        · linarith
        · exact absurd h3 (by simp [simpleRoot])
      have h5 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M i) = 0 := by
        rw [show (simpleRoot j : B →₀ ℝ) i = 0 by simp [simpleRoot, Finsupp.single_apply, hj]] at hp
        linarith
      rw [h4, h5]; ring
  have h3 := F16.Glue.geometricForm_pos cs _ h1
  have h4 : ∀ y : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M y (q - c • TWM.fundW M i) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single j a =>
      have : (Finsupp.single j a : B →₀ ℝ) = a • simpleRoot j := by simp [simpleRoot]
      rw [this, map_smul, LinearMap.smul_apply, h2, smul_zero]
  rw [h4] at h3
  exact lt_irrefl _ h3

/-- an element that is `-1` on the fundamental weights is `-1`, so it is central -/
theorem uq_neg {g : W} (h : ∀ i, F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW M i) = -TWM.fundW M i) :
    g ∈ Subgroup.center W ∧ ∀ y, F16.CoxeterSystem.geometricRepresentation cs g y = -y := by
  have h1 : ∀ y, F16.CoxeterSystem.geometricRepresentation cs g y = -y := by
    intro y
    ext i
    have h2 := uq_pair' cs i (F16.CoxeterSystem.geometricRepresentation cs g y)
    have h3 := F16.Glue.geometricForm_geometricRepresentation cs g y (TWM.fundW M i)
    have h4 := uq_pair' cs i y
    rw [h i, map_neg] at h3
    rw [Finsupp.neg_apply]
    linarith
  refine ⟨Subgroup.mem_center_iff.2 fun w => F16.Glue.geometricRepresentation_injective cs ?_, h1⟩
  refine LinearMap.ext fun y => ?_
  rw [uq_mul, uq_mul, h1, h1, map_neg]

/-- both colours occur in rank at least 2 -/
theorem uq_col (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) (e : Bool) : ∃ i, χ.colour i = e := by
  obtain ⟨j, k, hjk⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card B)
  have : ∃ p q, (coxeterGraph M).Adj p q := by
    obtain ⟨w⟩ := hM.2.preconnected j k
    cases w with
    | nil => exact absurd rfl hjk
    | cons h _ => exact ⟨_, _, h⟩
  obtain ⟨p, q, h⟩ := this
  have hne := F16.Glue.colour_ne_of_adj χ h
  by_cases hp : χ.colour p = e
  · exact ⟨p, hp⟩
  · exact ⟨q, by revert hne hp; cases χ.colour p <;> cases χ.colour q <;> cases e <;> simp⟩

variable (χ : Bicolouring cs)

theorem uq_prod (b : Bool) : χ.prod b * χ.prod b = 1 := by
  exact mul_eq_one_iff_inv_eq.2 (F48.EdgeAux.prod_inv16 cs χ b)

theorem uq_K {i : B} (h : χ.colour i = true) : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (TWM.fundW M i) = TWM.fundW M i := by
  have := HXP6I3Aux.prod_other_colour_fundW χ i
  rwa [h] at this

theorem uq_J {i : B} (h : χ.colour i = false) : F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) (TWM.fundW M i) = TWM.fundW M i := by
  have := HXP6I3Aux.prod_other_colour_fundW χ i
  rwa [h] at this

theorem uq_Fw_succ (t : ℤ) : FUSSPL.Fw χ (t + 1) = FUSSPL.Fw χ t * χ.prod (decide (t % 2 = 1)) := by
  unfold FUSSPL.Fw
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) / 2 = t / 2 by omega, ite_eq_right (by omega), ite_eq_left h, decide_eq_false (by omega), mul_one]
  · rw [show (t + 1) / 2 = t / 2 + 1 by omega, ite_eq_left (by omega), ite_eq_right (by omega), decide_eq_true h, zpow_add_one, mul_one, mul_assoc]

/-- the reflection of the time: `c_K l_(-t,i) = γ l_(t,i)` -/
theorem uq_refl {x : ℤ × B} (hx : FUSSPL.IsPl χ x) : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FUSSPL.lv χ (-x.1, x.2)) =
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (FUSSPL.lv χ x) := by
  obtain ⟨t, i⟩ := x
  have hK := uq_prod cs χ false
  have hJ := uq_prod cs χ true
  have hKi : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_left hK
  have hJi : (χ.prod true)⁻¹ = χ.prod true := inv_eq_of_mul_eq_one_left hJ
  have hc : ∀ k : ℤ, χ.prod false * (χ.prod false * χ.prod true) ^ (-k) = (χ.prod false * χ.prod true) ^ k * χ.prod false := by
    intro k
    have h1 : χ.prod false * (χ.prod false * χ.prod true)⁻¹ * (χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
      rw [mul_inv_rev, hKi, hJi, mul_assoc, mul_assoc, hK, mul_one]
    have h2 : χ.prod false * ((χ.prod false * χ.prod true)⁻¹) ^ k * (χ.prod false)⁻¹ = (χ.prod false * χ.prod true) ^ k := by
      rw [← conj_zpow, h1]
    rw [zpow_neg, ← inv_zpow, ← h2]; group
  unfold FUSSPL.IsPl at hx
  simp only at hx
  unfold FUSSPL.lv FUSSPL.Fw
  simp only
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [decide_eq_false (by omega)] at hx
    rw [show -(2 * k) / 2 = -k by omega, show 2 * k / 2 = k by omega, ite_eq_left (by omega), ite_eq_left (by omega), mul_one, mul_one, ← uq_mul, hc, uq_mul, ← uq_mul cs (χ.prod false * χ.prod true),
      ← zpow_one_add, add_comm, zpow_add_one, uq_mul cs _ (χ.prod false * χ.prod true), uq_mul cs (χ.prod false) (χ.prod true), uq_J cs χ hx]
  · rw [decide_eq_true (by omega)] at hx
    rw [show -(2 * k + 1) / 2 = -(k + 1) by omega, show (2 * k + 1) / 2 = k by omega, ite_eq_right (by omega), ite_eq_right (by omega), ← uq_mul, ← mul_assoc, hc, mul_assoc, hK, mul_one, ← uq_mul,
      ← mul_assoc, ← zpow_one_add, uq_mul cs _ (χ.prod false), uq_K cs χ hx, add_comm]

end Wt

section Faces
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
/-- `R' = fuR` maps faces to faces -/
theorem uq_face_R {f : Finset (FUSS.FussVtx B)} (hf : f ∈ P1OF.cpfL cs χ m) : f.image (R3EVEN.fuR χ m) ∈ P1OF.cpfL cs χ m := by
  classical
  obtain ⟨st, V, h0, h1, -, -, -, h5, h6, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
  refine (h6 (χ.order : ℤ) _).2 ⟨C.image (FUSSPL.up χ st), g, ⟨fun y hy => ?_, fun y hy y' hy' hne hle => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, b, c⟩ := hC.1 x hx
    exact ⟨(h1 x a).1.1, by simp only [FUSSPL.up]; omega, by simp only [FUSSPL.up]; omega⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    rw [(h1 x (hC.1 x hx).1).1.2.1, (h1 x' (hC.1 x' hx').1).1.2.2, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact hC.2 x hx x' hx' (fun h => hne (by rw [h])) (by simp only [FUSSPL.up] at hle; omega)
  · ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.1, (h1 x (hC.1 x hx).1).1.2.2, map_neg]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.1, (h1 x (hC.1 x hx).1).1.2.2, map_neg]

include hM hm in
/-- `S₁ = R'^(L-m) S'` maps faces to faces: it changes the sign of the times -/
theorem uq_face_S {f : Finset (FUSS.FussVtx B)} (hf : f ∈ P1OF.cpfL cs χ m) :
    f.image (fun v => (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)) ∈ P1OF.cpfL cs χ m := by
  classical
  obtain ⟨st, V, h0, h1, h2, -, -, h5, h6, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
  have hpl : ∀ x : ℤ × B, FUSSPL.IsPl χ x → FUSSPL.IsPl χ (-x.1, x.2) := by
    intro x hx
    unfold FUSSPL.IsPl at hx ⊢
    simp only
    rw [hx]; congr 1; exact propext (by omega)
  have hl := fun (x : ℤ × B) hx => uq_refl cs χ (x := x) hx
  -- `l_(-t) = c_K γ l_t`, `d_(-t) = -c_K d_t`
  have hK := uq_prod cs χ false
  have hl' : ∀ x : ℤ × B, FUSSPL.IsPl χ x → FUSSPL.lv χ (-x.1, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (FUSSPL.lv χ x)) := by
    intro x hx
    rw [← hl x hx, ← uq_mul, hK, map_one]; rfl
  have hd' : ∀ x : ℤ × B, FUSSPL.IsPl χ x → F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (FUSSPL.dv χ (-x.1, x.2)) = -FUSSPL.dv χ x := by
    intro x hx
    rw [(h1 _ (hpl x hx)).2.1.2.2, (h1 x hx).2.1.2.2, map_sub, hl x hx, hl' x hx]
    rw [← uq_mul cs (χ.prod false * χ.prod true) (χ.prod false), ← uq_mul cs (χ.prod false)]
    rw [← uq_mul cs (χ.prod false * (χ.prod false * χ.prod true * χ.prod false))]
    rw [show χ.prod false * (χ.prod false * χ.prod true * χ.prod false) * (χ.prod false * χ.prod true) = 1 by
      calc _ = (χ.prod false * χ.prod false) * χ.prod true * (χ.prod false * χ.prod false) * χ.prod true := by simp only [mul_assoc]
        _ = 1 := by rw [hK, one_mul, mul_one, uq_prod], map_one]
    change _ - FUSSPL.lv χ x = _
    abel
  refine (h6 (-((m : ℤ) * χ.order + 1)) _).2 ⟨C.image (fun x => (-x.1, x.2)), g * (χ.prod false * χ.prod true)⁻¹ * χ.prod false, ⟨fun y hy => ?_, fun y hy y' hy' hne hle => ?_⟩, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨a, b, c⟩ := hC.1 x hx
    exact ⟨hpl x a, by simp only; omega, by simp only; omega⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have a := (hC.1 x hx).1
    have a' := (hC.1 x' hx').1
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false), hd' x a, hl x' a', map_neg, LinearMap.neg_apply, h2 x' x a' a, neg_neg]
    exact hC.2 x' hx' x hx (fun h => hne (by rw [h])) (by simp only at hle; omega)
  · have key : ∀ x ∈ C, (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (V x (F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x)))) =
        V (-x.1, x.2) (F16.CoxeterSystem.geometricRepresentation cs (g * (χ.prod false * χ.prod true)⁻¹ * χ.prod false) (FUSSPL.lv χ (-x.1, x.2))) := by
      intro x hx
      rw [(h5 x (hC.1 x hx).1 g _ rfl).2.2, uq_mul, hl x (hC.1 x hx).1, ← uq_mul, inv_mul_cancel_right]
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (key x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, key x hx⟩

end Faces

section Uniq
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

/-- the place of the node `i` in the cluster at the times `s`, `s + 1` -/
def uqPl (s : ℤ) (i : B) : ℤ × B := if χ.colour i = decide (s % 2 = 1) then (s, i) else (s + 1, i)

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem uqPl_pl (s : ℤ) (i : B) : FUSSPL.IsPl χ (uqPl cs χ s i) := by
  unfold uqPl FUSSPL.IsPl
  split_ifs with h
  · exact h
  · simp only
    rcases Int.emod_two_eq_zero_or_one s with h1 | h1
    · rw [decide_eq_false (by omega)] at h; rw [decide_eq_true (by omega)]; simpa using h
    · rw [decide_eq_true h1] at h; rw [decide_eq_false (by omega)]; simpa using h

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem uqPl_time (s : ℤ) (i : B) : s ≤ (uqPl cs χ s i).1 ∧ (uqPl cs χ s i).1 ≤ s + 1 := by
  unfold uqPl; split_ifs <;> constructor <;> simp

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem uqPl_snd (s : ℤ) (i : B) : (uqPl cs χ s i).2 = i := by
  unfold uqPl; split_ifs <;> rfl

/-- the vectors of this cluster are `F_s ω_i` -/
theorem uqPl_lv (s : ℤ) (i : B) : FUSSPL.lv χ (uqPl cs χ s i) = F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ s) (TWM.fundW M i) := by
  unfold uqPl FUSSPL.lv
  split_ifs with h
  · rfl
  · simp only
    rw [uq_Fw_succ, uq_mul]
    congr 1
    cases hc : decide (s % 2 = 1)
    · rw [hc] at h; exact uq_K cs χ (by simpa using h)
    · rw [hc] at h; exact uq_J cs χ (by simpa using h)

theorem uqPl_cmp (s : ℤ) : FUSSPL.Cmp χ m s (Finset.univ.image (uqPl cs χ s)) := by
  have hh : (0 : ℤ) ≤ (m : ℤ) * χ.order := by positivity
  refine ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have := uqPl_time cs χ s i
    exact ⟨uqPl_pl cs χ s i, this.1, by omega⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have hij : i ≠ j := fun h => hne (by rw [h])
    have h0 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWM.fundW M j) = 0 := by
      have := uq_pair' cs j (simpleRoot i)
      rw [show (simpleRoot i : B →₀ ℝ) j = 0 by simp [simpleRoot, hij]] at this
      linarith
    by_cases h : (uqPl cs χ s i).1 = (uqPl cs χ s j).1
    · unfold FUSSPL.dv FUSSPL.lv
      rw [h, F16.Glue.geometricForm_geometricRepresentation, uqPl_snd, uqPl_snd, h0]
    · have h1 := uqPl_time cs χ s i
      have h2 := uqPl_time cs χ s j
      have h3 : (uqPl cs χ s i).1 = s := by omega
      rw [uqPl_lv]
      unfold FUSSPL.dv
      rw [h3, F16.Glue.geometricForm_geometricRepresentation, uqPl_snd, h0]

include hM hm in
/-- **The uniqueness.** Rank at least 2: an automorphism that commutes with `W` and fixes the labels is the action of a central element. -/
theorem uq_main (h2 : 2 ≤ Fintype.card B) (U : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}) (hU : IsAutV (P1OF.cpfL cs χ m) U) (hW : ComW cs _ U)
    (hL : ∀ v, fLab (U v).1 = fLab v.1) : ∃ z ∈ Subgroup.center W, ∀ v, (U v).1 = R3EVEN.fuAct cs z v.1 := by
  obtain ⟨st, V, h0, h1, -, ⟨hV1, hV2, -⟩, h4, h5, h6, -⟩ := FUSSPL.unitProof_FUSSPL B W M cs hM χ m hm
  have hho : (0 : ℤ) < χ.order := by exact_mod_cast orderOf_pos _
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hmh : (1 : ℤ) ≤ (m : ℤ) * χ.order := by nlinarith
  -- on each face `U` is the action of an element of `W`
  have key1 : ∀ f ∈ P1OF.cpfL cs χ m, ∃ g : W, ∀ v ∈ f, ∀ h : v ∈ verts (P1OF.cpfL cs χ m), (U ⟨v, h⟩).1 = R3EVEN.fuAct cs g v := by
    classical
    intro f hf
    have hsub : ∀ v ∈ f, v ∈ verts (P1OF.cpfL cs χ m) := by
      intro v hv
      obtain ⟨C, g, hC, rfl⟩ := (h6 0 f).1 hf
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact (hV1 x (hC.1 x hx).1 g).1
    have h7 := (hU (f.subtype _)).2 (by
      have : (f.subtype (· ∈ verts (P1OF.cpfL cs χ m))).image (fun v => v.1) = f := by
        ext v
        simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
        exact ⟨fun h => h.1, fun h => ⟨h, hsub v h⟩⟩
      rw [this]; exact hf)
    have hpf : ∀ t ∈ P1OF.cpfL cs χ m, ∃ z : W, ∀ v ∈ t, v.pt = F16.CoxeterSystem.geometricRepresentation cs z (TWU.lamV χ v.root) := by
      intro t ht
      unfold P1OF.cpfL at ht
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ht
      refine ⟨p.2, fun v hv => ?_⟩
      unfold P1OF.pf at hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
      rfl
    obtain ⟨z, hz⟩ := hpf f hf
    obtain ⟨z', hz'⟩ := hpf _ h7
    refine ⟨z' * z⁻¹, fun v hv h => ?_⟩
    have h8 := hz' (U ⟨v, h⟩).1 (Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_subtype.2 hv, rfl⟩)
    have h9 := hL ⟨v, h⟩
    unfold fLab at h9
    obtain ⟨h10, h11⟩ := Prod.ext_iff.1 h9
    simp only at h10 h11
    rw [h10] at h8
    unfold R3EVEN.fuAct
    rw [hz v hv, uq_mul, ← uq_mul cs z⁻¹ z, inv_mul_cancel, map_one]
    change _ = FUSS.FussVtx.mk v.root v.colour (F16.CoxeterSystem.geometricRepresentation cs z' (TWU.lamV χ v.root))
    rw [← h8, ← h10, ← h11]
  -- the point of a vertex
  have hpt : ∀ x : ℤ × B, FUSSPL.IsPl χ x → 0 ≤ x.1 → x.1 ≤ (m : ℤ) * χ.order + 1 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ g : W, (V x (F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x))).pt = σ • F16.CoxeterSystem.geometricRepresentation cs g (FUSSPL.lv χ x) := by
    intro x hx a b
    have hs : ∀ n : ℤ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ y : B →₀ ℝ, FUSSPL.sgv n y = σ • y := by
      intro n
      by_cases h : Even n
      · exact ⟨1, Or.inl rfl, fun y => by unfold FUSSPL.sgv; rw [ite_eq_left h, one_smul]⟩
      · exact ⟨-1, Or.inr rfl, fun y => by unfold FUSSPL.sgv; rw [ite_eq_right h, neg_smul, one_smul]⟩
    rcases eq_or_ne x.1 0 with h | h
    · exact ⟨1, Or.inl rfl, fun g => by rw [(h4 x hx g _ rfl).1 h, one_smul]⟩
    rcases eq_or_ne x.1 ((m : ℤ) * χ.order + 1) with h' | h'
    · obtain ⟨σ, s1, s2⟩ := hs ((m : ℤ) - 1)
      exact ⟨σ, s1, fun g => by rw [(h4 x hx g _ rfl).2.2 h']; exact s2 _⟩
    · have hq0 : 0 ≤ (x.1 - 1) / (χ.order : ℤ) := Int.ediv_nonneg (by omega) hho.le
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hq0
      have e1 := Int.emod_add_mul_ediv (x.1 - 1) (χ.order : ℤ)
      have e2 := Int.emod_nonneg (x.1 - 1) hho.ne'
      have e3 := Int.emod_lt_of_pos (x.1 - 1) hho
      rw [hn] at e1
      have hnm : (n : ℤ) < m := by
        by_contra hc
        have : (m : ℤ) * χ.order ≤ n * χ.order := mul_le_mul_of_nonneg_right (by omega) hho.le
        have e4 : (χ.order : ℤ) * n = n * χ.order := mul_comm _ _
        omega
      obtain ⟨σ, s1, s2⟩ := hs (((n + 1 : ℕ) : ℤ) - 1)
      refine ⟨σ, s1, fun g => ?_⟩
      rw [(h4 x hx g _ rfl).2.1 (n + 1) (by omega) (by omega) (by push_cast; nlinarith) (by push_cast; nlinarith)]
      exact s2 _
  -- `U` changes the point of each vertex by a sign
  have key2 : ∀ v, ∃ r : ℝ, ∀ h : v ∈ verts (P1OF.cpfL cs χ m), (r = 1 ∨ r = -1) ∧ (U ⟨v, h⟩).1 = ⟨v.root, v.colour, r • v.pt⟩ ∧ v.pt ≠ 0 := by
    intro v
    by_cases h : v ∈ verts (P1OF.cpfL cs χ m)
    swap
    · exact ⟨1, fun h' => (h h').elim⟩
    obtain ⟨x, g, hx, a, b, hvx⟩ := hV2 v h
    obtain ⟨σ, s1, s2⟩ := hpt x hx a b
    have hσ : σ * σ = 1 := by rcases s1 with rfl | rfl <;> norm_num
    have hv : v.pt = σ • F16.CoxeterSystem.geometricRepresentation cs (g * FUSSPL.Fw χ x.1) (TWM.fundW M x.2) := by rw [hvx, s2, uq_mul]; rfl
    set k := g * FUSSPL.Fw χ x.1
    have hsing : ∃ f ∈ P1OF.cpfL cs χ m, v ∈ f := by
      refine ⟨_, (h6 x.1 _).2 ⟨{x}, g, ⟨fun y hy => ?_, fun y hy y' hy' hne => ?_⟩, rfl⟩, ?_⟩
      · rw [Finset.mem_singleton.1 hy]; exact ⟨hx, le_rfl, by omega⟩
      · exact (hne ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hy').symm)).elim
      · rw [Finset.image_singleton, ← hvx]; exact Finset.mem_singleton_self _
    obtain ⟨f, hf, hvf⟩ := hsing
    obtain ⟨g', hg'⟩ := key1 f hf
    have hg := hg' v hvf h
    have hpos := uq_pos cs hM x.2 x.2
    have hline : ∀ j, j ≠ x.2 → F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (F16.CoxeterSystem.geometricRepresentation cs k⁻¹ (U ⟨v, h⟩).1.pt) =
        F16.CoxeterSystem.geometricRepresentation cs k⁻¹ (U ⟨v, h⟩).1.pt := by
      intro j hj
      have hfix : F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) (TWM.fundW M x.2) = TWM.fundW M x.2 := by
        have := uq_pair' cs x.2 (simpleRoot j)
        rw [show (simpleRoot j : B →₀ ℝ) x.2 = 0 by simp [simpleRoot, hj]] at this
        rw [F16.Glue.geometricRepresentation_simple_apply, this, zero_smul, sub_zero]
      have hw : R3EVEN.fuAct cs (k * cs.simple j * k⁻¹) v = v := by
        unfold R3EVEN.fuAct
        have : F16.CoxeterSystem.geometricRepresentation cs (k * cs.simple j * k⁻¹) v.pt = v.pt := by
          rw [hv, map_smul, ← uq_mul, inv_mul_cancel_right, uq_mul, hfix]
        rw [this]
      have hd : ∀ v' (h' : v' ∈ verts (P1OF.cpfL cs χ m)), v' = v → (U ⟨v', h'⟩).1 = (U ⟨v, h⟩).1 := by rintro _ _ rfl; rfl
      have h7 := hW (k * cs.simple j * k⁻¹) ⟨v, h⟩ (by rw [hw]; exact h)
      rw [hd _ _ hw] at h7
      have h8 : (U ⟨v, h⟩).1.pt = F16.CoxeterSystem.geometricRepresentation cs (k * cs.simple j * k⁻¹) (U ⟨v, h⟩).1.pt := congrArg FUSS.FussVtx.pt h7
      conv_rhs => rw [h8]
      rw [← uq_mul, ← uq_mul]; congr 2; group
    obtain ⟨c, hc⟩ := uq_line cs x.2 hline
    have hp : (U ⟨v, h⟩).1.pt = c • F16.CoxeterSystem.geometricRepresentation cs k (TWM.fundW M x.2) := by
      rw [← map_smul, ← hc, ← uq_mul, mul_inv_cancel, map_one]; rfl
    have hn1 : F16.CoxeterMatrix.geometricForm M (U ⟨v, h⟩).1.pt (U ⟨v, h⟩).1.pt = F16.CoxeterMatrix.geometricForm M v.pt v.pt := by
      rw [hg]; exact F16.Glue.geometricForm_geometricRepresentation cs g' _ _
    rw [hp, hv] at hn1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_geometricRepresentation] at hn1
    have hcc : c * c = 1 := by
      have : (c * c - 1) * F16.CoxeterMatrix.geometricForm M (TWM.fundW M x.2) (TWM.fundW M x.2) = 0 := by linear_combination hn1 + (F16.CoxeterMatrix.geometricForm M (TWM.fundW M x.2) (TWM.fundW M x.2)) * hσ
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hpos.ne'
    refine ⟨c * σ, fun _ => ⟨?_, ?_, fun hz => ?_⟩⟩
    · exact mul_self_eq_one_iff.1 (by linear_combination hcc * (σ * σ) + hσ)
    · have h9 := hL ⟨v, h⟩
      unfold fLab at h9
      obtain ⟨h10, h11⟩ := Prod.ext_iff.1 h9
      simp only at h10 h11
      rw [← h10, ← h11, hv, smul_smul, mul_assoc, hσ, mul_one, ← hp]
    · have h12 : F16.CoxeterMatrix.geometricForm M v.pt v.pt = 0 := by rw [hz, map_zero]
      rw [hv] at h12
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_geometricRepresentation] at h12
      rw [← mul_assoc, hσ, one_mul] at h12
      exact hpos.ne' h12
  choose r hr using key2
  -- the sign does not change under `W`
  have key3 : ∀ (w : W) (v), v ∈ verts (P1OF.cpfL cs χ m) → ∀ hw : R3EVEN.fuAct cs w v ∈ verts (P1OF.cpfL cs χ m), r (R3EVEN.fuAct cs w v) = r v := by
    intro w v h hw
    have a1 := (hr _ hw).2.1
    have a2 := (hr _ h).2.1
    have a3 := hW w ⟨v, h⟩ hw
    rw [a1, a2] at a3
    have a4 : r (R3EVEN.fuAct cs w v) • F16.CoxeterSystem.geometricRepresentation cs w v.pt = F16.CoxeterSystem.geometricRepresentation cs w (r v • v.pt) := congrArg FUSS.FussVtx.pt a3
    rw [map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at a4
    rcases a4 with a4 | a4
    · exact sub_eq_zero.1 a4
    · exact absurd a4 (hr _ hw).2.2
  -- the sign is constant on a cluster
  have hvert : ∀ x : ℤ × B, FUSSPL.IsPl χ x → V x (FUSSPL.lv χ x) ∈ verts (P1OF.cpfL cs χ m) := by
    intro x hx
    have := (hV1 x hx 1).1
    rwa [map_one] at this
  have hpt' : ∀ x : ℤ × B, FUSSPL.IsPl χ x → 0 ≤ x.1 → x.1 ≤ (m : ℤ) * χ.order + 1 → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (V x (FUSSPL.lv χ x)).pt = σ • FUSSPL.lv χ x := by
    intro x hx a b
    obtain ⟨σ, s1, s2⟩ := hpt x hx a b
    have := s2 1
    rw [map_one] at this
    exact ⟨σ, s1, this⟩
  have hclu : ∀ s : ℤ, ∃ f ∈ P1OF.cpfL cs χ m, ∀ i, V (uqPl cs χ s i) (FUSSPL.lv χ (uqPl cs χ s i)) ∈ f := by
    intro s
    refine ⟨_, (h6 s _).2 ⟨_, 1, uqPl_cmp cs χ s, rfl⟩, fun i => ?_⟩
    refine Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [map_one]; rfl
  have key4 : ∀ s : ℤ, 0 ≤ s → s ≤ (m : ℤ) * χ.order → ∀ i j, r (V (uqPl cs χ s i) (FUSSPL.lv χ (uqPl cs χ s i))) = r (V (uqPl cs χ s j) (FUSSPL.lv χ (uqPl cs χ s j))) := by
    intro s hs1 hs2 i j
    obtain ⟨f, hf, hfv⟩ := hclu s
    obtain ⟨g, hg⟩ := key1 f hf
    have ti := uqPl_time cs χ s i
    have tj := uqPl_time cs χ s j
    obtain ⟨σ, s1, s2⟩ := hpt' _ (uqPl_pl cs χ s i) (by omega) (by omega)
    obtain ⟨σ', s1', s2'⟩ := hpt' _ (uqPl_pl cs χ s j) (by omega) (by omega)
    have b1 := hvert _ (uqPl_pl cs χ s i)
    have b2 := hvert _ (uqPl_pl cs χ s j)
    have c1 := hg _ (hfv i) b1
    have c2 := hg _ (hfv j) b2
    obtain ⟨d1, d2, -⟩ := hr _ b1
    obtain ⟨e1, e2, -⟩ := hr _ b2
    rw [d2] at c1
    rw [e2] at c2
    have c1' := congrArg FUSS.FussVtx.pt c1
    have c2' := congrArg FUSS.FussVtx.pt c2
    unfold R3EVEN.fuAct at c1' c2'
    simp only at c1' c2'
    set ri := r (V (uqPl cs χ s i) (FUSSPL.lv χ (uqPl cs χ s i)))
    set rj := r (V (uqPl cs χ s j) (FUSSPL.lv χ (uqPl cs χ s j)))
    have hF := F16.Glue.geometricForm_geometricRepresentation cs g (V (uqPl cs χ s i) (FUSSPL.lv χ (uqPl cs χ s i))).pt (V (uqPl cs χ s j) (FUSSPL.lv χ (uqPl cs χ s j))).pt
    rw [← c1', ← c2', s2, s2', uqPl_lv, uqPl_lv] at hF
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_geometricRepresentation] at hF
    have hpos := (uq_pos cs hM i j).ne'
    have hne : σ * σ' * F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) (TWM.fundW M j) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) hpos
      · rcases s1 with rfl | rfl <;> norm_num
      · rcases s1' with rfl | rfl <;> norm_num
    have h7 : ri * rj = 1 := by
      have : (ri * rj - 1) * (σ * σ' * F16.CoxeterMatrix.geometricForm M (TWM.fundW M i) (TWM.fundW M j)) = 0 := by linear_combination hF
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hne
    rcases d1 with h | h <;> rcases e1 with h' | h' <;> rw [h, h'] at h7 ⊢ <;> norm_num at h7
  -- neighbouring clusters share a vertex
  obtain ⟨i₀⟩ := hM.1
  set e := r (V (uqPl cs χ 0 i₀) (FUSSPL.lv χ (uqPl cs χ 0 i₀))) with he
  have key5 : ∀ n : ℕ, (n : ℤ) ≤ (m : ℤ) * χ.order → ∀ i, r (V (uqPl cs χ n i) (FUSSPL.lv χ (uqPl cs χ n i))) = e := by
    intro n; induction n with
    | zero => exact fun _ i => key4 0 le_rfl (by omega) i i₀
    | succ n ih =>
      intro hn i
      push_cast at hn ⊢
      obtain ⟨j, hj⟩ := uq_col cs hM h2 χ (!decide ((n : ℤ) % 2 = 1))
      have a1 : uqPl cs χ n j = ((n : ℤ) + 1, j) := by
        unfold uqPl
        rw [ite_eq_right (by rw [hj]; cases decide ((n : ℤ) % 2 = 1) <;> simp)]
      have a2 : uqPl cs χ ((n : ℤ) + 1) j = ((n : ℤ) + 1, j) := by
        unfold uqPl
        rw [ite_eq_left]
        rw [hj]
        rcases Int.emod_two_eq_zero_or_one (n : ℤ) with h | h
        · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        · rw [decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
      rw [key4 _ (by omega) hn i j, a2, ← a1]
      exact ih (by omega) j
  have key6 : ∀ v (h : v ∈ verts (P1OF.cpfL cs χ m)), r v = e := by
    intro v h
    obtain ⟨x, g, hx, a, b, hvx⟩ := hV2 v h
    have a1 : v = R3EVEN.fuAct cs g (V x (FUSSPL.lv χ x)) := by
      have := (h5 x hx 1 (FUSSPL.lv χ x) (by rw [map_one]; rfl)).1 g
      rw [this]; exact hvx
    have a2 := key3 g _ (hvert x hx) (a1 ▸ h)
    rw [← a1] at a2
    rw [a2]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le a
    by_cases hc : x.1 ≤ (m : ℤ) * χ.order
    · have a3 : uqPl cs χ n x.2 = x := by
        unfold uqPl
        rw [ite_eq_left (by rw [← hn]; exact hx), ← hn]
      have := key5 n (by omega) x.2
      rwa [a3] at this
    · have a3 : uqPl cs χ ((m * χ.order : ℕ) : ℤ) x.2 = x := by
        have hx' := hx
        unfold FUSSPL.IsPl at hx'
        have e1 : x.1 = ((m * χ.order : ℕ) : ℤ) + 1 := by push_cast; omega
        unfold uqPl
        rw [ite_eq_right, ← e1]
        rw [hx', e1]
        rcases Int.emod_two_eq_zero_or_one ((m * χ.order : ℕ) : ℤ) with h | h
        · rw [decide_eq_false (show ¬ ((m * χ.order : ℕ) : ℤ) % 2 = 1 by omega), decide_eq_true (by omega)]; simp
        · rw [decide_eq_true h, decide_eq_false (by omega)]; simp
      have := key5 (m * χ.order) (by push_cast; exact le_rfl) x.2
      rwa [a3] at this
  -- the central element
  have he1 : e = 1 ∨ e = -1 := (hr _ (hvert _ (uqPl_pl cs χ 0 i₀))).1
  rcases he1 with h | h
  · refine ⟨1, Subgroup.one_mem _, fun v => ?_⟩
    rw [(hr v.1 v.2).2.1, key6 v.1 v.2, h, one_smul]
    unfold R3EVEN.fuAct
    rw [map_one]; rfl
  · obtain ⟨f, hf, hfv⟩ := hclu 0
    obtain ⟨g, hg⟩ := key1 f hf
    have h7 : ∀ i, F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW M i) = -TWM.fundW M i := by
      intro i
      have b1 := hvert _ (uqPl_pl cs χ 0 i)
      have ti := uqPl_time cs χ 0 i
      obtain ⟨σ, s1, s2⟩ := hpt' _ (uqPl_pl cs χ 0 i) (by omega) (by omega)
      have hσ : σ ≠ 0 := by rcases s1 with rfl | rfl <;> norm_num
      have c1 := hg _ (hfv i) b1
      rw [(hr _ b1).2.1, key6 _ b1, h] at c1
      have c2 := congrArg FUSS.FussVtx.pt c1
      unfold R3EVEN.fuAct at c2
      simp only at c2
      have hF0 : FUSSPL.Fw χ 0 = 1 := by unfold FUSSPL.Fw; simp
      rw [s2, uqPl_lv, hF0, map_one, map_smul, smul_comm] at c2
      have c3 := smul_right_injective _ hσ c2
      rw [neg_smul, one_smul] at c3
      exact c3.symm
    obtain ⟨hz, hz'⟩ := uq_neg cs h7
    refine ⟨g, hz, fun v => ?_⟩
    rw [(hr v.1 v.2).2.1, key6 v.1 v.2, h]
    unfold R3EVEN.fuAct
    rw [hz', neg_smul, one_smul]

end Uniq

theorem uniq : UNIQ := by
  intro B W _ _ M _ _ cs hM χ m hm
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have hv := U.1
  have hg := U.2.2.2.1
  have hm1 : ∀ v ∈ verts (P1OF.cpfL cs χ m), R3EVEN.fuR χ m v ∈ verts (P1OF.cpfL cs χ m) := fun v h => (hv v h).2.1
  have hit : ∀ n, ∀ v ∈ verts (P1OF.cpfL cs χ m), (R3EVEN.fuR χ m)^[n] v ∈ verts (P1OF.cpfL cs χ m) := by
    intro n; induction n with
    | zero => exact fun v h => h
    | succ n ih => exact fun v h => ih _ (hm1 v h)
  obtain ⟨P, hP⟩ := exists_perm (verts (P1OF.cpfL cs χ m)) (R3EVEN.fuR χ m) ((R3EVEN.fuR χ m)^[m * χ.order + 1]) hm1 (hit _)
    (fun v h => by rw [← Function.iterate_succ_apply]; exact (hg v h).1) (fun v h => by rw [← Function.iterate_succ_apply' (R3EVEN.fuR χ m)]; exact (hg v h).1)
  obtain ⟨S, hS⟩ := exists_perm (verts (P1OF.cpfL cs χ m)) (R3EVEN.fuS χ m) (R3EVEN.fuS χ m) (fun v h => (hv v h).2.2.1) (fun v h => (hv v h).2.2.1)
    (fun v h => (hg v h).2.2.1) (fun v h => (hg v h).2.2.1)
  have hpos : 0 < χ.order := orderOf_pos _
  have hmL : m ≤ m * χ.order + 2 := by nlinarith
  have hPL : P ^ (m * χ.order + 2) = 1 := by
    ext1 v; exact Subtype.ext (by rw [perm_pow hP]; exact (hg _ v.2).1)
  have hSS : S * S = 1 := by ext1 v; exact Subtype.ext (by rw [Equiv.Perm.mul_apply, hS, hS]; exact (hg _ v.2).2.2.1)
  have h4 : S * P * (S * P) = 1 := by
    ext1 v; exact Subtype.ext (by simp only [Equiv.Perm.mul_apply, hP, hS]; exact (hg _ v.2).2.2.2)
  have hPSP : P * S * P = S := by
    have : S * (P * S * P) = 1 := by rw [← h4]; group
    calc P * S * P = S * S * (P * S * P) := by rw [hSS, one_mul]
      _ = S := by rw [mul_assoc, this, mul_one]
  have hPS2 : P * S * (P * S) = 1 := by rw [← mul_assoc, hPSP, hSS]
  set e := m * χ.order + 2 - m with he
  have hTT : P ^ e * S * (P ^ e * S) = 1 := by rw [← mul_assoc, JV134.pow_conj hPSP e, hSS]
  have hT1 : ∀ v, ((P ^ e * S) v).1 = (R3EVEN.fuR χ m)^[e] (R3EVEN.fuS χ m v.1) := fun v => by rw [Equiv.Perm.mul_apply, perm_pow hP, hS]
  have hPm : (P⁻¹ ^ m)⁻¹ * (P ^ e * S) = S := by
    rw [inv_pow, inv_inv, ← mul_assoc, ← pow_add, show m + e = m * χ.order + 2 by omega, hPL, one_mul]
  have hPaut : IsAutV (P1OF.cpfL cs χ m) P := by
    refine autV_of (n := m * χ.order + 2) (by omega) hPL fun f hf => ?_
    have := uq_face_R cs hM χ hm hf
    rw [Finset.image_image] at this
    have e1 : (fun v : {v // v ∈ verts (P1OF.cpfL cs χ m)} => (P v).1) = R3EVEN.fuR χ m ∘ fun v => v.1 := funext hP
    rw [e1]; exact this
  have hTaut : IsAutV (P1OF.cpfL cs χ m) (P ^ e * S) := by
    refine autV_of (n := 2) (by omega) (by rw [pow_two]; exact hTT) fun f hf => ?_
    have := uq_face_S cs hM χ hm hf
    rw [Finset.image_image] at this
    have e1 : (fun v : {v // v ∈ verts (P1OF.cpfL cs χ m)} => ((P ^ e * S) v).1) = (fun v => (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)) ∘ fun v => v.1 := funext hT1
    rw [e1]; exact this
  have hcP : ComW cs _ P := fun w v h => by rw [hP, hP]; exact (fu_comm cs hM χ hm w v.1 v.2).1
  have hcT : ComW cs _ (P ^ e * S) := fun w v h => by rw [hT1, hT1]; exact (fu_comm cs hM χ hm w v.1 v.2).2
  have cinv : ∀ {T : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}}, ComW cs _ T → ComW cs _ T⁻¹ := by
    intro T hT w v h
    have h1 : R3EVEN.fuAct cs w (T⁻¹ v).1 ∈ verts (P1OF.cpfL cs χ m) := ((hv _ (T⁻¹ v).2).1 w).1
    have h2 := hT w (T⁻¹ v) h1
    have h3 : T (T⁻¹ v) = v := Equiv.apply_symm_apply T v
    rw [h3] at h2
    have h4 : T ⟨_, h1⟩ = ⟨_, h⟩ := Subtype.ext h2
    rw [← h4]
    exact congrArg Subtype.val (Equiv.symm_apply_apply T _)
  have cmul : ∀ {T T' : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}}, ComW cs _ T → ComW cs _ T' → ComW cs _ (T * T') := by
    intro T T' hT hT' w v h
    have h1 : R3EVEN.fuAct cs w (T' v).1 ∈ verts (P1OF.cpfL cs χ m) := ((hv _ (T' v).2).1 w).1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hT w (T' v) h1]
    exact congrArg (fun u => (T u).1) (Subtype.ext (hT' w v h))
  have hray : ∀ v : {v // v ∈ verts (P1OF.cpfL cs χ m)}, ROTCM.rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (FUSSRAY.ray χ m true v.1) = FUSSRAY.ray χ m false (P⁻¹ v).1 := fun v => by
    have := (hv _ (P⁻¹ v).2).2.2.2.2.1
    rwa [← hP, show P (P⁻¹ v) = v from Equiv.apply_symm_apply P v] at this
  have gen : 2 ≤ Fintype.card B → ∀ T T' : Equiv.Perm {v // v ∈ verts (P1OF.cpfL cs χ m)}, IsAutV (P1OF.cpfL cs χ m) T → IsAutV (P1OF.cpfL cs χ m) T' → ComW cs _ T → ComW cs _ T' →
      (∀ v, fLab (T' v).1 = fLab (T v).1) → ∃ z ∈ Subgroup.center W, ∀ v, (T' v).1 = R3EVEN.fuAct cs z (T v).1 := by
    intro h2 T T' hT hT' cT cT' hl
    obtain ⟨z, hz, h⟩ := uq_main cs hM χ hm h2 (T' * T⁻¹) (autV_mul hT' (autV_inv hT)) (cmul cT' (cinv cT)) fun v => by
      rw [Equiv.Perm.mul_apply, hl, show T (T⁻¹ v) = v from Equiv.apply_symm_apply T v]
    refine ⟨z, hz, fun v => ?_⟩
    rw [← h (T v), Equiv.Perm.mul_apply, show T⁻¹ (T v) = v from Equiv.symm_apply_apply T v]
  refine ⟨P⁻¹, P ^ e * S, fun v b => ?_, fun v => ?_, fun v => ?_, autV_inv hPaut, hTaut, cinv hcP, hcT, fun v => by rw [inv_inv, hP], fun v => by rw [hPm, hS], by rw [inv_inv, hPL], by rw [hPm, pow_two, hSS],
    by rw [hPm, inv_inv, pow_two, hPS2], fun h2 => ⟨gen h2, fun R' S' aR aS cR cS lR lS => ?_⟩⟩
  · cases b
    · rw [(hv _ v.2).2.2.2.1, hray]
    · rw [hray, (hv _ (P⁻¹ v).2).2.2.2.1]
  · rw [hT1]; exact (hv _ v.2).2.2.2.2.2.1
  · rw [inv_inv, Equiv.Perm.mul_apply, hP, hT1, ← Function.iterate_succ_apply' (R3EVEN.fuR χ m)]; exact (hv _ v.2).2.2.2.2.2.2
  · have hSaut : IsAutV (P1OF.cpfL cs χ m) S := by
      rw [← hPm, inv_pow, inv_inv]
      have : ∀ k : ℕ, IsAutV (P1OF.cpfL cs χ m) (P ^ k) := by
        intro k; induction k with
        | zero => rw [pow_zero]; exact fun f => Iff.rfl
        | succ k ih => rw [pow_succ]; exact autV_mul ih hPaut
      exact autV_mul (this m) hTaut
    have hcS : ComW cs _ S := by
      rw [← hPm, inv_pow, inv_inv]
      have : ∀ k : ℕ, ComW cs _ (P ^ k) := by
        intro k; induction k with
        | zero => rw [pow_zero]; exact fun w v h => rfl
        | succ k ih => rw [pow_succ]; exact cmul ih hcP
      exact cmul (this m) hcT
    obtain ⟨z, hz, h⟩ := gen h2 P R' hPaut aR hcP cR fun v => by rw [lR, hP]
    obtain ⟨z', hz', h'⟩ := gen h2 S S' hSaut aS hcS cS fun v => by rw [lS, hS]
    exact ⟨z, hz, z', hz', fun v => by rw [h, hP], fun v => by rw [h', hS]⟩

end P17

section P18

open F1 F16 F18

/-- For each `w ∈ W` the space `ker(w - 1)` is a flat: it is the intersection of the reflection hyperplanes (the fixed spaces of the reflections `t`, that is `⟨r, x⟩ = 0`
for a root `r`) that contain it. Any finite Coxeter system.

Source: a step for Question 13.4 of the paper "Cluster parking functions and the doubled cluster fan": the fixed space
of an element of W is a flat.

Hand proof: Let Y = ker(w-1). The elements of W that fix Y pointwise form a group that is generated by reflections, by
the theorem on the stabilisers of a finite reflection group. The element w is in this group. So w is a product of
reflections that fix Y pointwise. If all these reflections fix x, then w x = x, so x is in Y. Hence Y is the
intersection of the fixed hyperplanes of the reflections that fix Y. For the second form take the roots of these
reflections: the reflection in the root r fixes x if and only if <r, x> = 0.

Fidelity: The statement is for every finite Coxeter system. It does not need W to be irreducible. -/
def FLATW : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (w : W),
    (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) : Set (B →₀ ℝ)) =
        {x | ∀ t : W, (∃ r, F9.IsPosRootOf cs t r) → (∀ y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1), F16.CoxeterSystem.geometricRepresentation cs t y = y) →
          F16.CoxeterSystem.geometricRepresentation cs t x = x} ∧
      ∃ A ⊆ F16.roots cs, (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) : Set (B →₀ ℝ)) = {x | ∀ r ∈ A, F16.CoxeterMatrix.geometricForm M r x = 0}

theorem cl_fix {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) {S : Set W} {x : B →₀ ℝ}
    (hx : ∀ t ∈ S, F16.CoxeterSystem.geometricRepresentation cs t x = x) : ∀ g ∈ Subgroup.closure S, F16.CoxeterSystem.geometricRepresentation cs g x = x := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem t ht => exact hx t ht
  | one => rw [map_one]; rfl
  | mul a b _ _ ha hb => rw [map_mul]; change F16.CoxeterSystem.geometricRepresentation cs a (F16.CoxeterSystem.geometricRepresentation cs b x) = x; rw [hb, ha]
  | inv a _ ha =>
    have : F16.CoxeterSystem.geometricRepresentation cs a⁻¹ (F16.CoxeterSystem.geometricRepresentation cs a x) = x := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
    rwa [ha] at this

theorem flatw : FLATW := by
  intro B W _ M _ _ cs w
  have hk : ∀ y, y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) ↔ F16.CoxeterSystem.geometricRepresentation cs w y = y := fun y => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have h1 : (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) : Set (B →₀ ℝ)) =
        {x | ∀ t : W, (∃ r, F9.IsPosRootOf cs t r) → (∀ y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1), F16.CoxeterSystem.geometricRepresentation cs t y = y) →
          F16.CoxeterSystem.geometricRepresentation cs t x = x} := by
    ext x
    refine ⟨fun hx t _ h => h x hx, fun hx => ?_⟩
    have h := stab_gen cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) : Set (B →₀ ℝ))
    have hw : w ∈ Subgroup.closure {t : W | (∃ r, F9.IsPosRootOf cs t r) ∧ ∀ x ∈ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1) : Set (B →₀ ℝ)),
        F16.CoxeterSystem.geometricRepresentation cs t x = x} := by
      rw [← SetLike.mem_coe, ← h]; exact fun y hy => (hk y).1 hy
    rw [SetLike.mem_coe, hk]
    refine cl_fix cs ?_ w hw
    exact fun t ht => hx t ht.1 ht.2
  refine ⟨h1, {r | r ∈ F16.roots cs ∧ ∀ y ∈ LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs w - 1), F16.CoxeterMatrix.geometricForm M r y = 0}, fun r hr => hr.1, ?_⟩
  obtain ⟨act1, -⟩ := W2.unitProof_W2 B W M cs
  ext x
  refine ⟨fun hx r hr => hr.2 x hx, fun hx => ?_⟩
  rw [h1]
  rintro t ⟨r, hr⟩ ht
  have e := act1 r t hr.1.1 hr.2
  have h0 : F16.CoxeterMatrix.geometricForm M r x = 0 := by
    refine hx r ⟨hr.1.1, fun y hy => ?_⟩
    have h2 := ht y hy
    rw [e y] at h2
    have h3 := (smul_eq_zero.mp (sub_eq_self.mp h2)).resolve_right (F16.Glue.root_ne_zero cs hr.1.1)
    unfold W2.formP at h3
    linarith
  rw [e x]
  unfold W2.formP
  rw [h0, mul_zero, zero_smul, sub_zero]

end P18

/-- 30 clauses in the order of the print, and four further clauses.

**The statements of the running text, joined.** The clause for Remark 5.15 is UNIQ.

Source: the paper "Cluster parking functions and the doubled cluster fan", Remark 5.15 (the comparison with the
automorphisms of Josuat-Verges), together with other statements of the running text.

Hand proof: The statement joins its clauses, and each clause has its own theorem in this file. For Remark 5.15 the
argument is as follows. The maps R' = R^(-1) and S' = R^(-m) S_1 satisfy R'^(mh+2) = S'^2 = (R' S')^2 = 1 by the rules
for the rays.

Let the rank be at least 2, and let U be an automorphism of the complex that commutes with W and fixes the labels. On
one face U is the action of an element of W, because the image of a face is a face over the same labels. Let v be a
vertex, with its point on the line of g omega_i. The elements g s_j g^(-1), for j different from i, fix v, so they fix
U(v). So the point of U(v) is a multiple of g omega_i, and, as the length is kept, it is the point of v times a sign.
The sign does not change under W. On a cluster of places at two consecutive times it is constant, because U acts there
as an element of W, which keeps inner products, and two fundamental weights have a positive inner product. Two
neighbouring clusters of this kind have a common vertex, because there are nodes of both colours. So the sign is the
same for all vertices. If it is 1, then U = 1. If it is -1, then U is the action of an element of W that is -1 on V,
and this element is central. So two automorphisms that commute with W and have the same effect on the labels differ by
a central element of W.

Fidelity: The clause UNIQ is for every m >= 1; the remark is for m = 1. The uniqueness needs rank at least 2. The maps
of the cited paper enter by their formulas on the labels and the points. The other clauses belong to other places of
the text, and some of them to an earlier version; the text before each clause says what it states. -/
def UNIT_REM8 : Prop :=
  LABELS ∧ WINLIFT ∧ FANTEXT ∧ LINKFAN ∧ CSEQ ∧ BRACKET ∧ NUMF ∧ DIH1 ∧ FLATFIX ∧ FACES ∧ PERMREM ∧ GAUGE ∧ HALFTURN ∧ OCTAGON ∧ TYPEA3 ∧ REALROOT ∧ COORDS ∧ HEIGHT ∧ BIPART ∧ DIHM ∧ MPLACES ∧ FELTS ∧ LINKS ∧ DETER ∧ CUTSPACES ∧ LAURENT ∧ COORD ∧ TWOWEIGHTS ∧ MINIMA ∧ TSTAR ∧ ALEX ∧ HCM ∧ FLATW ∧ UNIQ

theorem unitProof_REM8 : UNIT_REM8 :=
  ⟨labels, winlift, fantext, linkfan, cseq, bracket, numf, dih1, flatfix, faces, permrem, gauge_unit, halfturn, octagon, TA3.typeA3, realroot, coords, height, bipart, dihm, mplaces, felts, links, deter, cutspaces, laurent, coord, twoweights, minima, tstar, alex, hcm, flatw, uniq⟩

end REM8
