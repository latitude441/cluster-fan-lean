/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.DoubledFan
public import Library.Steps.Fussnp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The fan of the faces and the normal fan: from the maximal cones to all cones

The theorem `Classification` of `Separate.lean` says "fan of the faces" and "normal fan" with the maximal cones only (`FUSSNP.IsFaceFan`,
`FUSSNP.IsNormalFan`). The printed Theorem A of the geometry paper says that two sets of cones are equal. This file proves that for a complete
simplicial fan the first form gives the second.

=== HAND PROOF
Let `Φ` be a complete simplicial fan with rays `r`, and let `P` be the convex hull of a finite set `S`.

`face_full`. For each maximal cone `c` there is a linear function `L_c` with `L_c ≤ 1` on `P`, such that `c` is the set of the nonnegative multiples of the
points of `P` with `L_c = 1`. (1) Let `c'` be a cone of the fan. It is a face of a maximal cone `c`, so there is a linear function `l`, `l ≥ 0` on `c`, with
`c' = {z ∈ c : l z = 0}`. As `S` is finite, for a small `ε > 0` each `s ∈ S` with `L_c s < 1` still has `L_c s - ε l s < 1`. If `L_c s = 1`, then `s` is in `c`
and `l s ≥ 0`. So for `L = L_c - ε l` we have `L ≤ 1` on `S` and thus on `P`, and a point `p` of `P` has `L p = 1` if and only if `L_c p = 1` and `l p = 0`.
So `c'` is the cone over this face of `P`. (2) Conversely let `L ≤ 1` on `P`. We claim that the points of `P` with `L = 1` lie in one maximal cone. If not, choose for each
maximal cone `d` a point `q_d` of `P` with `L q_d = 1` that is not in `d`. The sum of these points lies in a maximal cone `d_0`, so it is `t p` with `p ∈ P`, `L_{d_0} p = 1`, `t ≥ 0`.
Let `N` be the number of the maximal cones. Then `N = L(t p) ≤ t`, and `t = L_{d_0}(t p)` is the sum of the `L_{d_0} q_d ≤ 1`, so `t ≤ N`. So all these inequalities
are equalities, and `L_{d_0} q_{d_0} = 1`, that is, `q_{d_0}` is in `d_0`. This is a contradiction. So let all points of `P` with `L = 1` be in the maximal cone `d`.
The linear function `L_d - L` is not negative on `d`, and the points of `d` where it is 0 are the cone over the points of `P` with `L = 1`. So this cone is a face of `d`, and it
belongs to the fan.

`normal_full`. Here `P` is a polytope of linear functions, and each maximal cone `d` is the set of the `z` at which some `p_d ∈ P` has the largest value on `P`.
(1) Let `c'` be a cone of the fan, and let `p'` be the mean of the `p_d` for the maximal cones `d` that contain `c'`. Then `p'` is in `P`, and at each point of `c'` it has the largest value.
Conversely, if `p'` has the largest value at `z`, then each of these `p_d` has it, so `z` is in each maximal cone that contains `c'`. The intersection of these cones is `c'` (`facet_avoid`):
let `a` be a ray of a cone `c` of the fan that contains `c'`, and let `a` not be in `c'`. The points `x - r_a/(n+1)`, where `x` is the sum of the rays of `c'`, lie for infinitely many `n` in the same maximal cone `d`, because there are only finitely many. This cone is
closed, so it contains `x`, and thus `c'` is a face of `d`. If `a` were a ray of `d`, the coefficient of `a` in such a point would be `-1/(n+1)`, a negative number; this is not possible. So `d` contains `c'` and not `a`.
(2) Conversely let `p ∈ P`. As in the first proof, the cone of the `z` at which `p` has the largest value lies in one maximal cone `d`: if not, choose points `y_d` of it outside each `d`; the sum lies in some
`d_0`, and comparing the values of `p` and `p_{d_0}` at the sum gives that `y_{d_0}` lies in `d_0`. In `d` it is the set where `p_d - p`, which is not negative on `d`, is 0. So it is a face of `d` and
belongs to the fan.

=== FIDELITY
`face_full` and `normal_full` are not numbered statements of the paper; the paper uses the two notions for sets of cones and does not separate the two forms. The hypotheses are that
`Φ` is a complete simplicial fan and that `P` is the convex hull of a finite set. That `0` is in the interior of `P` is not needed.
-/

namespace ClusterFan.MainTheorems

open F1 F74 ClusterFan.Challenge

section
variable {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {r : ι → U} {Φ : Finset (Finset ι)}

theorem facet_of {c : Finset ι} (hc : c ∈ Φ) : ∃ d ∈ facets Φ, c ⊆ d := by
  obtain ⟨d, hd, hm⟩ := Φ.exists_le_maximal hc
  exact ⟨d, Finset.mem_filter.2 ⟨hm.prop, fun t ht hdt => hdt.antisymm (hm.le_of_ge ht hdt)⟩, hd⟩

theorem cone_mono (h : IsCompleteFan ⊤ r Φ) {c d : Finset ι} (hcd : c ⊆ d) (hd : d ∈ Φ) : coneOf r c ⊆ coneOf r d := by
  obtain ⟨l, -, hl⟩ := (face_cone h hd _).2 ⟨c, hcd, rfl⟩
  rw [hl]; exact fun z hz => hz.1

theorem in_facet (h : IsCompleteFan ⊤ r Φ) (z : U) : ∃ d ∈ facets Φ, z ∈ coneOf r d := by
  obtain ⟨c, hc, hz⟩ := h.2.2.2.2 z Submodule.mem_top
  obtain ⟨d, hd, hcd⟩ := facet_of hc
  exact ⟨d, hd, cone_mono h hcd (Finset.mem_filter.1 hd).1 hz⟩

theorem mem_hull_smul {F : Set U} {p : U} (hp : p ∈ F) {t : ℝ} (ht : 0 ≤ t) : t • p ∈ hull F :=
  Submodule.smul_mem (Submodule.span NNReal F) (⟨t, ht⟩ : NNReal) (Submodule.subset_span hp)

theorem face_full {P : Set U} (h : IsCompleteFan ⊤ r Φ) (hP : IsPolytope P) (hF : FUSSNP.IsFaceFan r Φ P) :
    {K | ∃ c ∈ Φ, K = coneOf r c} = faceFan P := by
  classical
  obtain ⟨S, hS, rfl⟩ := hP
  have hF' : ∀ c ∈ facets Φ, ∃ L : U →ₗ[ℝ] ℝ, (∀ p ∈ convexHull ℝ S, L p ≤ 1) ∧
    coneOf r c = {z | ∃ t : ℝ, 0 ≤ t ∧ ∃ p ∈ convexHull ℝ S, L p = 1 ∧ z = t • p} := hF
  choose! Lc hL1 hL2 using hF'
  ext K; constructor
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c, hc, hcc⟩ := facet_of hc'
    have hcΦ := (Finset.mem_filter.1 hc).1
    obtain ⟨l, hl, hz⟩ := (face_cone h hcΦ _).2 ⟨c', hcc, rfl⟩
    have hin : ∀ p ∈ convexHull ℝ S, Lc c p = 1 → p ∈ coneOf r c := fun p hp e => by
      rw [hL2 c hc]; exact ⟨1, zero_le_one, p, hp, e, (one_smul _ _).symm⟩
    obtain ⟨ε, hεS, hε⟩ : ∃ ε : ℝ, (∀ s ∈ S, Lc c s < 1 → Lc c s - ε * l s < 1) ∧ 0 < ε := by
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ s ∈ S, Lc c s < 1 → Lc c s - ε * l s < 1 := by
        refine (Filter.eventually_all_finite hS).2 fun s _ => ?_
        by_cases hs : Lc c s < 1
        · have h2 : Continuous fun ε : ℝ => Lc c s - ε * l s := by fun_prop
          have h3 := (h2.tendsto' 0 (Lc c s) (by simp)).eventually (gt_mem_nhds hs)
          exact (h3.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => hε
        · exact Filter.Eventually.of_forall fun ε h' => absurd h' hs
      exact (h1.and self_mem_nhdsWithin).exists
    have key : ∀ p ∈ convexHull ℝ S, p ∈ {p | Lc c p - ε * l p < 1 ∨ Lc c p = 1 ∧ l p = 0} := by
      refine convexHull_min (fun s hs => ?_) ?_
      · have hs' := subset_convexHull ℝ S hs
        rcases (hL1 c hc s hs').lt_or_eq with h1 | h1
        · exact Or.inl (hεS s hs h1)
        · have h2 := hl s (hin s hs' h1)
          rcases h2.eq_or_lt with h3 | h3
          · exact Or.inr ⟨h1, h3.symm⟩
          · left; have := mul_pos hε h3; linarith
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
        rcases ha.eq_or_lt with rfl | ha
        · obtain rfl : b = 1 := by linarith
          simpa using hy
        rcases hb.eq_or_lt with rfl | hb
        · obtain rfl : a = 1 := by linarith
          simpa using hx
        rcases hx with hx | ⟨hx, hx'⟩ <;> rcases hy with hy | ⟨hy, hy'⟩
        · left; nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hy hb]
        · left; rw [hy, hy']; nlinarith [mul_lt_mul_of_pos_left hx ha]
        · left; rw [hx, hx']; nlinarith [mul_lt_mul_of_pos_left hy hb]
        · right; rw [hx, hx', hy, hy']; constructor <;> linarith
    refine ⟨Lc c - ε • l, fun p hp => ?_, Set.Subset.antisymm ?_ ?_⟩
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases key p hp with h1 | ⟨h1, h2⟩
      · exact h1.le
      · rw [h1, h2]; simp
    · intro z hz'
      rw [hz] at hz'
      obtain ⟨h1, h2⟩ := hz'
      rw [hL2 c hc] at h1
      obtain ⟨t, ht, p, hp, e1, rfl⟩ := h1
      rw [map_smul, smul_eq_mul] at h2
      rcases mul_eq_zero.1 h2 with rfl | h3
      · rw [zero_smul]; exact Submodule.zero_mem _
      · exact mem_hull_smul (F := {p | p ∈ convexHull ℝ S ∧ (Lc c - ε • l) p = 1}) ⟨hp, by simp [e1, h3]⟩ ht
    · rw [← hull_cone]
      refine Submodule.span_le.2 fun p hp => ?_
      obtain ⟨hp, e⟩ := hp
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at e
      rcases key p hp with h1 | ⟨h1, h2⟩
      · exact absurd e h1.ne
      · have : p ∈ coneOf r c' := by rw [hz]; exact ⟨hin p hp h1, h2⟩
        rw [← hull_cone] at this; exact this
  · rintro ⟨L, hL, rfl⟩
    have hone : ∀ d ∈ facets Φ, ∀ p ∈ convexHull ℝ S, L p = 1 → p ∈ coneOf r d → Lc d p = 1 := fun d hd p hp e h1 => by
      rw [hL2 d hd] at h1
      obtain ⟨t, ht, p', hp', e1, rfl⟩ := h1
      have h2 := hL1 d hd _ hp
      rw [map_smul, smul_eq_mul, e1, mul_one] at h2 ⊢
      rw [map_smul, smul_eq_mul] at e
      nlinarith [hL p' hp', mul_le_mul_of_nonneg_left (hL p' hp') ht]
    obtain ⟨d, hd, hsub⟩ : ∃ d ∈ facets Φ, ∀ p ∈ convexHull ℝ S, L p = 1 → p ∈ coneOf r d := by
      by_contra hcon
      push Not at hcon
      choose! q hq1 hq2 hq3 using hcon
      obtain ⟨d0, hd0, hz⟩ := in_facet h (∑ d ∈ facets Φ, q d)
      rw [hL2 d0 hd0] at hz
      obtain ⟨t, ht, p, hp, e1, e2⟩ := hz
      have a1 : ∑ d ∈ facets Φ, (1 : ℝ) = t * L p := by
        rw [← smul_eq_mul, ← map_smul, ← e2, map_sum]; exact Finset.sum_congr rfl fun d hd => (hq2 d hd).symm
      have a2 : ∑ d ∈ facets Φ, Lc d0 (q d) = t := by rw [← map_sum, e2, map_smul, e1, smul_eq_mul, mul_one]
      have a3 : ∀ d ∈ facets Φ, Lc d0 (q d) ≤ 1 := fun d hd => hL1 d0 hd0 _ (hq1 d hd)
      have a4 := Finset.sum_le_sum a3
      have a5 := mul_le_mul_of_nonneg_left (hL p hp) ht
      have a6 := (Finset.sum_eq_sum_iff_of_le a3).1 (by linarith) d0 hd0
      exact hq3 d0 hd0 (by rw [hL2 d0 hd0]; exact ⟨1, zero_le_one, _, hq1 d0 hd0, a6, (one_smul _ _).symm⟩)
    have hdΦ := (Finset.mem_filter.1 hd).1
    have hface : VIII11M.IsFaceOf (hull {p | p ∈ convexHull ℝ S ∧ L p = 1}) (coneOf r d) := by
      refine ⟨Lc d - L, fun z hz => ?_, Set.Subset.antisymm (fun z hz => ⟨?_, ?_⟩) ?_⟩
      · rw [hL2 d hd] at hz
        obtain ⟨t, ht, p, hp, e1, rfl⟩ := hz
        simp only [LinearMap.sub_apply, map_smul, smul_eq_mul, e1]
        nlinarith [mul_le_mul_of_nonneg_left (hL p hp) ht]
      · rw [← hull_cone]
        refine Submodule.span_le.2 (fun p hp => ?_) hz
        have := hsub p hp.1 hp.2
        rw [← hull_cone] at this; exact this
      · refine Submodule.span_induction (p := fun z _ => (Lc d - L) z = 0) ?_ (map_zero _) ?_ ?_ hz
        · rintro p ⟨hp, e⟩
          rw [LinearMap.sub_apply, hone d hd p hp e (hsub p hp e), e, sub_self]
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro a x _ hx
          have : a • x = (a : ℝ) • x := rfl
          rw [this, map_smul, hx, smul_zero]
      · rintro z ⟨hz, e⟩
        rw [hL2 d hd] at hz
        obtain ⟨t, ht, p, hp, e1, rfl⟩ := hz
        simp only [LinearMap.sub_apply, map_smul, smul_eq_mul, e1] at e
        have : t * (1 - L p) = 0 := by linarith
        rcases mul_eq_zero.1 this with rfl | h3
        · rw [zero_smul]; exact Submodule.zero_mem _
        · exact mem_hull_smul (F := {p | p ∈ convexHull ℝ S ∧ L p = 1}) ⟨hp, by linarith⟩ ht
    obtain ⟨c', hc', e⟩ := (face_cone h hdΦ _).1 hface
    exact ⟨c', h.1.2 d hdΦ c' hc', e⟩

theorem coef_eq (h : IsCompleteFan ⊤ r Φ) {d : Finset ι} (hd : d ∈ Φ) {f g : ι → ℝ} (e : ∑ b ∈ d, f b • r b = ∑ b ∈ d, g b • r b) :
    ∀ b ∈ d, f b = g b := by
  have hli : LinearIndepOn ℝ r (d : Set ι) := h.2.2.1 d hd
  have h1 := linearIndepOn_finset_iff.1 hli (fun b => f b - g b) (by simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self])
  exact fun b hb => sub_eq_zero.1 (h1 b hb)

variable {P : Set (U →ₗ[ℝ] ℝ)}

/-- a face is the intersection of the facets that contain it, for a fan that is the normal fan of a set of linear functions -/
theorem facet_avoid (h : IsCompleteFan ⊤ r Φ) {pc : Finset ι → U →ₗ[ℝ] ℝ} (hN : ∀ d ∈ facets Φ, coneOf r d = {z | ∀ q ∈ P, q z ≤ pc d z})
    {c' c : Finset ι} (hc' : c' ∈ Φ) (hc : c ∈ Φ) (hcc : c' ⊆ c) {a : ι} (ha : a ∈ c) (ha' : a ∉ c') : ∃ d ∈ facets Φ, c' ⊆ d ∧ a ∉ d := by
  classical
  choose dn hdn1 hdn2 using fun n : ℕ => in_facet h (∑ b ∈ c', r b - (1 / ((n : ℝ) + 1)) • r a)
  obtain ⟨⟨d, hd⟩, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (⟨dn n, hdn1 n⟩ : {d // d ∈ facets Φ}))
  have hmem : ∀ n ∈ (fun n : ℕ => (⟨dn n, hdn1 n⟩ : {d // d ∈ facets Φ})) ⁻¹' {⟨d, hd⟩}, ∑ b ∈ c', r b - (1 / ((n : ℝ) + 1)) • r a ∈ coneOf r d := by
    intro n hn
    have : dn n = d := congrArg Subtype.val hn
    exact this ▸ hdn2 n
  have hinf' := Set.infinite_coe_iff.1 hinf
  have hdΦ := (Finset.mem_filter.1 hd).1
  have hz0 : ∑ b ∈ c', r b ∈ coneOf r d := by
    rw [hN d hd]
    intro q hq
    by_contra hlt
    push Not at hlt
    set δ := q (∑ b ∈ c', r b) - pc d (∑ b ∈ c', r b) with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨N, hN'⟩ := exists_nat_gt ((q (r a) - pc d (r a)) / δ)
    obtain ⟨n, hn, hNn⟩ := hinf'.exists_gt N
    have h1 := hmem n hn
    rw [hN d hd] at h1
    have h2 := h1 q hq
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    have h3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : δ ≤ 1 / ((n : ℝ) + 1) * (q (r a) - pc d (r a)) := by rw [hδ]; linarith
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ h3] at h4
    rw [div_lt_iff₀ hδ0] at hN'
    have h5 : (N : ℝ) < (n : ℝ) := by exact_mod_cast hNn
    nlinarith
  have hsub : c' ⊆ d := by
    have h1 : ∑ b ∈ c', r b ∈ coneOf r c' ∩ coneOf r d := ⟨⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩, hz0⟩
    rw [h.2.2.2.1 c' hc' d hdΦ] at h1
    obtain ⟨l, hl, e⟩ := h1
    have e2 : ∑ b ∈ c', (fun _ => (1 : ℝ)) b • r b = ∑ b ∈ c', (fun b => if b ∈ d then l b else 0) b • r b := by
      simp only [one_smul, ite_smul, zero_smul]
      rw [e, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
    intro b hb
    have h2 := coef_eq h hc' e2 b hb
    by_contra hbd
    simp [hbd] at h2
  refine ⟨d, hd, hsub, fun had => ?_⟩
  obtain ⟨n, hn⟩ := hinf'.nonempty
  obtain ⟨l, hl, e⟩ := hmem n hn
  have e2 : ∑ b ∈ d, (fun b => if b ∈ c' then (1 : ℝ) else if b = a then -(1 / ((n : ℝ) + 1)) else 0) b • r b = ∑ b ∈ d, l b • r b := by
    rw [← e, sub_eq_add_neg, ← neg_smul]
    have h1 : ∑ b ∈ c', r b = ∑ b ∈ d, (if b ∈ c' then (1 : ℝ) else 0) • r b := by
      simp only [ite_smul, one_smul, zero_smul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
    have h2 : (-(1 / ((n : ℝ) + 1))) • r a = ∑ b ∈ d, (if b = a then -(1 / ((n : ℝ) + 1)) else 0) • r b := by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd had h)]; simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← add_smul]
    congr 1
    by_cases hb : b ∈ c'
    · have : b ≠ a := fun e => ha' (e ▸ hb)
      simp [hb, this]
    · simp [hb]
  have h3 := coef_eq h hdΦ e2 a had
  simp only [ha', if_false, if_true] at h3
  have h4 := hl a had
  have h5 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem normal_full (h : IsCompleteFan ⊤ r Φ) (hP : IsPolytope P) (hF : FUSSNP.IsNormalFan r Φ P) :
    {K | ∃ c ∈ Φ, K = coneOf r c} = normalFan P := by
  classical
  have hcv : Convex ℝ P := by obtain ⟨S, -, rfl⟩ := hP; exact convex_convexHull ℝ S
  have hF' : ∀ c ∈ facets Φ, ∃ p ∈ P, coneOf r c = {z | ∀ q ∈ P, q z ≤ p z} := hF
  choose! pc hpc hN using hF'
  ext K; constructor
  · rintro ⟨c', hc', rfl⟩
    set D := (facets Φ).filter fun d => c' ⊆ d with hD
    have hDf : ∀ {d}, d ∈ D → d ∈ facets Φ ∧ c' ⊆ d := fun h => Finset.mem_filter.1 h
    have hne : D.Nonempty := by
      obtain ⟨d, hd, hcd⟩ := facet_of hc'; exact ⟨d, Finset.mem_filter.2 ⟨hd, hcd⟩⟩
    have hn : (0 : ℝ) < D.card := by exact_mod_cast hne.card_pos
    set p' : U →ₗ[ℝ] ℝ := ∑ d ∈ D, ((D.card : ℝ)⁻¹) • pc d with hp'
    have hp'P : p' ∈ P := hcv.sum_mem (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) fun d hd => hpc d (hDf hd).1
    have hval : ∀ z, (D.card : ℝ) * p' z = ∑ d ∈ D, pc d z := fun z => by
      rw [hp', LinearMap.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]; field_simp
    refine ⟨p', hp'P, Set.Subset.antisymm (fun z hz q hq => ?_) fun z hz => ?_⟩
    · have h1 : ∀ d ∈ D, q z ≤ pc d z := fun d hd => by
        have := cone_mono h (hDf hd).2 (Finset.mem_filter.1 (hDf hd).1).1 hz
        rw [hN d (hDf hd).1] at this; exact this q hq
      have h2 := Finset.card_nsmul_le_sum D (fun d => pc d z) (q z) h1
      rw [← hval, nsmul_eq_mul] at h2
      exact le_of_mul_le_mul_left h2 hn
    · have h1 : ∀ d ∈ D, pc d z ≤ p' z := fun d hd => hz _ (hpc d (hDf hd).1)
      have h2 : ∀ d ∈ D, pc d z = p' z := (Finset.sum_eq_sum_iff_of_le h1).1 (by rw [← hval, Finset.sum_const, nsmul_eq_mul])
      have h3 : ∀ d ∈ facets Φ, c' ⊆ d → z ∈ coneOf r d := fun d hd hcd => by
        rw [hN d hd]; intro q hq
        rw [h2 d (Finset.mem_filter.2 ⟨hd, hcd⟩)]; exact hz q hq
      obtain ⟨c, hc, hcc⟩ := facet_of hc'
      have hcΦ := (Finset.mem_filter.1 hc).1
      obtain ⟨l, hl, e⟩ := h3 c hc hcc
      have h4 : ∀ a ∈ c, a ∉ c' → l a = 0 := fun a ha ha' => by
        obtain ⟨d, hd, hcd, had⟩ := facet_avoid h hN hc' hcΦ hcc ha ha'
        have h5 : z ∈ coneOf r c ∩ coneOf r d := ⟨⟨l, hl, e⟩, h3 d hd hcd⟩
        rw [h.2.2.2.1 c hcΦ d (Finset.mem_filter.1 hd).1] at h5
        obtain ⟨l', hl', e'⟩ := h5
        have e2 : ∑ b ∈ c, l b • r b = ∑ b ∈ c, (fun b => if b ∈ d then l' b else 0) b • r b := by
          simp only [ite_smul, zero_smul]
          rw [← e, e', ← Finset.sum_filter, Finset.filter_mem_eq_inter]
        have := coef_eq h hcΦ e2 a ha
        simpa [had] using this
      refine ⟨l, fun a ha => hl a (hcc ha), ?_⟩
      rw [e]
      exact (Finset.sum_subset hcc fun a ha ha' => by rw [h4 a ha ha', zero_smul]).symm
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨d, hd, hsub⟩ : ∃ d ∈ facets Φ, ∀ z : U, (∀ q ∈ P, q z ≤ p z) → z ∈ coneOf r d := by
      by_contra hcon
      push Not at hcon
      choose! y hy1 hy2 using hcon
      obtain ⟨d0, hd0, hz⟩ := in_facet h (∑ d ∈ facets Φ, y d)
      rw [hN d0 hd0] at hz
      have h1 := hz p hp
      rw [map_sum, map_sum] at h1
      have h2 : ∀ d ∈ facets Φ, pc d0 (y d) ≤ p (y d) := fun d hd => hy1 d hd _ (hpc d0 hd0)
      have h3 := (Finset.sum_eq_sum_iff_of_le h2).1 (le_antisymm (Finset.sum_le_sum h2) h1) d0 hd0
      refine hy2 d0 hd0 ?_
      rw [hN d0 hd0]; intro q hq; rw [h3]; exact hy1 d0 hd0 q hq
    have hdΦ := (Finset.mem_filter.1 hd).1
    have hface : VIII11M.IsFaceOf {z | ∀ q ∈ P, q z ≤ p z} (coneOf r d) := by
      refine ⟨pc d - p, fun z hz => ?_, Set.Subset.antisymm (fun z hz => ⟨hsub z hz, ?_⟩) ?_⟩
      · rw [hN d hd] at hz; rw [LinearMap.sub_apply]; linarith [hz p hp]
      · have h1 := hsub z hz
        rw [hN d hd] at h1
        rw [LinearMap.sub_apply]; linarith [h1 p hp, hz _ (hpc d hd)]
      · rintro z ⟨hz, e⟩ q hq
        rw [hN d hd] at hz
        rw [LinearMap.sub_apply] at e
        linarith [hz q hq]
    obtain ⟨c', hc', e⟩ := (face_cone h hdΦ _).1 hface
    exact ⟨c', h.1.2 d hdΦ c' hc', e⟩
end

end ClusterFan.MainTheorems
