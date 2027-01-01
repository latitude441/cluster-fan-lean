/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Geoconv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The wall test (C1) for strict convexity, with the printed proof

Source: the paper on the geometry of the doubled cluster fan, Section 5.1, fact (C1). The file `Library/Steps/Geoconv.lean` has another proof of the same statement. The proof here is the printed one: it follows the segment from a point of a maximal cone to
the point `z` through the walls. The hand proof and the comparison with the text are in the comments of `C1_walk` and `C1_walk_one_order`.
-/

namespace WALLWALK
open F1 F16 F74 FUSSNP FANGAP

section Convex
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]
variable {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ}

omit [FiniteDimensional ℝ X] in
/-- The rays off a common wall are on opposite sides of it: if `v` is the ray of `τ` off the wall and `v'` the ray of `τ'` off the wall, then `r v'` has a negative coordinate at `v` in the basis of `τ`. -/
theorem opposite (S : Heights r Φ H f) {τ τ' : Finset ι} (hτ : τ ∈ facets Φ) (hτ' : τ' ∈ facets Φ) {v v' : ι} (hv : v ∈ τ) (hv' : v' ∈ τ') (hvn : v ∉ τ') (hvn' : v' ∉ τ)
    (e1 : τ.erase v = τ ∩ τ') (e2 : τ'.erase v' = τ ∩ τ') {a : ι → ℝ} (ha : r v' = ∑ u ∈ τ, a u • r u) : a v < 0 := by
  classical
  have hne1 : ∀ u ∈ τ ∩ τ', u ≠ v := fun u hu e => hvn (by rw [← e]; exact (Finset.mem_inter.1 hu).2)
  have hne2 : ∀ u ∈ τ ∩ τ', u ≠ v' := fun u hu e => hvn' (by rw [← e]; exact (Finset.mem_inter.1 hu).1)
  have hsplit : r v' = a v • r v + ∑ u ∈ τ ∩ τ', a u • r u := by rw [ha, ← e1, Finset.add_sum_erase τ (fun u => a u • r u) hv]
  by_contra hn
  have hn := not_lt.1 hn
  let t : ℝ := ∑ u ∈ τ, |a u|
  have ht : ∀ u ∈ τ, 0 ≤ t + a u := fun u hu => by
    have h1 := Finset.single_le_sum (f := fun u => |a u|) (fun u _ => abs_nonneg (a u)) hu
    have h2 := neg_abs_le (a u)
    have h3 : |a u| ≤ t := h1
    linarith
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun u _ => abs_nonneg _
  let p : X := r v' + ∑ u ∈ τ ∩ τ', t • r u
  have p1 : p ∈ coneOf r τ := by
    refine ⟨fun u => if u = v then a v else t + a u, fun u hu => by dsimp only; split_ifs; exacts [hn, ht u hu], ?_⟩
    rw [← Finset.add_sum_erase τ _ hv, e1]
    have : ∑ u ∈ τ ∩ τ', (if u = v then a v else t + a u) • r u = ∑ u ∈ τ ∩ τ', (t • r u + a u • r u) := Finset.sum_congr rfl fun u hu => by
      rw [ite_eq_right (hne1 u hu), add_smul]
    rw [this, Finset.sum_add_distrib]
    simp only [ite_true]
    show r v' + _ = _
    rw [hsplit]; abel
  have p2' : p = ∑ u ∈ τ', (if u = v' then (1 : ℝ) else t) • r u := by
    rw [← Finset.add_sum_erase τ' _ hv', e2]
    have : ∑ u ∈ τ ∩ τ', (if u = v' then (1 : ℝ) else t) • r u = ∑ u ∈ τ ∩ τ', t • r u := Finset.sum_congr rfl fun u hu => by
      rw [ite_eq_right (hne2 u hu)]
    rw [this]; simp only [ite_true, one_smul]; rfl
  have p2 : p ∈ coneOf r τ' := ⟨_, fun u _ => by split_ifs; exacts [zero_le_one, ht0], p2'⟩
  have p3 : p ∈ coneOf r τ ∩ coneOf r τ' := ⟨p1, p2⟩
  rw [S.fan.2.2.2.1 τ (fmem hτ) τ' (fmem hτ')] at p3
  obtain ⟨b, -, hb⟩ := p3
  have h4 : ∑ u ∈ τ', ((if u = v' then (1 : ℝ) else t) - if u = v' then 0 else b u) • r u = 0 := by
    have : ∑ u ∈ τ', (if u = v' then 0 else b u) • r u = ∑ u ∈ τ ∩ τ', b u • r u := by
      rw [← Finset.add_sum_erase τ' _ hv', e2]
      simp only [ite_true, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun u hu => by rw [ite_eq_right (hne2 u hu)]
    simp only [sub_smul]
    rw [Finset.sum_sub_distrib, ← p2', this, ← hb, sub_self]
  have := ROTCM.eq_zero_of (S.fan.2.2.1 τ' (fmem hτ')) h4 hv'
  simp at this

omit [LinearOrder ι] in
/-- finitely many positive numbers stay nonnegative after a small move -/
theorem small (s : Finset ι) (c d : ι → ℝ) (hc : ∀ u ∈ s, 0 < c u) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ u ∈ s, 0 ≤ (1 - ε) * c u + ε * d u := by
  have h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ u ∈ s, 0 < (1 - ε) * c u + ε * d u := by
    refine (Filter.eventually_all_finset s).2 fun u hu => ?_
    have hcont : Filter.Tendsto (fun ε : ℝ => (1 - ε) * c u + ε * d u) (nhds 0) (nhds ((1 - 0) * c u + 0 * d u)) := by
      apply Continuous.tendsto; fun_prop
    have h0 : (1 - (0 : ℝ)) * c u + 0 * d u = c u := by ring
    rw [h0] at hcont
    exact (hcont.eventually_const_lt (hc u hu)).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, h2, h3⟩ := (h.and h1).exists
  exact ⟨ε, h3.1, h3.2, fun u hu => (h2 u hu).le⟩

/-- **One step of the walk.** The segment from `w` to `z` meets no cone with at most `dim X - 2` rays before `z`. If a point of it before `z` is in the maximal cone `σ` and `z` is not in `σ`, then the segment leaves `σ`
through a wall into a maximal cone `σ'`, before it reaches `z`, and `λ_σ(z) < λ_σ'(z)`. -/
theorem step (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') {L : Finset ι → X →ₗ[ℝ] ℝ}
    (hL : ∀ c ∈ Φ, (∀ z ∈ coneOf r c, f z = L c z) ∧ ∀ v ∈ c, L c (r v) = H v) {z w : X} {σ : Finset ι} (hσ : σ ∈ facets Φ)
    (hgen : ∀ c ∈ Φ, c.card + 2 ≤ Module.finrank ℝ X → ∀ s : ℝ, 0 ≤ s → s < 1 → w + s • (z - w) ∉ coneOf r c)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (hp : w + s • (z - w) ∈ coneOf r σ) (hz : z ∉ coneOf r σ) :
    ∃ σ' ∈ facets Φ, CommonWall X σ σ' ∧ L σ z < L σ' z ∧ ∃ s', s < s' ∧ s' < 1 ∧ w + s' • (z - w) ∈ coneOf r σ' := by
  classical
  obtain ⟨b, hb0, hb⟩ := hp
  obtain ⟨q, hq⟩ := S.coord hσ z
  have hcard := FANUNIQ.fan_card S.fan hσ
  -- the rays of `σ` at which `z` has a negative coordinate
  have hN : (σ.filter fun u => q u < 0).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hn
    exact hz ⟨q, fun u hu => not_lt.1 (hn hu), hq⟩
  obtain ⟨v, hvN, hmin⟩ := (σ.filter fun u => q u < 0).exists_min_image (fun u => b u / (b u - q u)) hN
  obtain ⟨hv, hqv⟩ := Finset.mem_filter.1 hvN
  have hbv := hb0 v hv
  have hd : 0 < b v - q v := by linarith
  -- the point where the segment leaves `σ`
  set t : ℝ := b v / (b v - q v) with ht
  have ht0 : 0 ≤ t := div_nonneg hbv hd.le
  have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
  have htv : (1 - t) * b v + t * q v = 0 := by rw [ht]; field_simp; ring
  let c : ι → ℝ := fun u => (1 - t) * b u + t * q u
  have hc0 : ∀ u ∈ σ, 0 ≤ c u := fun u hu => by
    by_cases hqu : q u < 0
    · have h1 : t ≤ b u / (b u - q u) := hmin u (Finset.mem_filter.2 ⟨hu, hqu⟩)
      have h2 : 0 < b u - q u := by have := hb0 u hu; linarith
      rw [le_div_iff₀ h2] at h1
      show 0 ≤ (1 - t) * b u + t * q u
      nlinarith
    · exact add_nonneg (mul_nonneg (by linarith) (hb0 u hu)) (mul_nonneg ht0 (not_lt.1 hqu))
  have hseg : ∀ x : ℝ, w + (s + x * (1 - s)) • (z - w) = (1 - x) • (w + s • (z - w)) + x • z := fun x => by module
  have hp1 : w + (s + t * (1 - s)) • (z - w) = ∑ u ∈ σ, c u • r u := by
    rw [hseg, hb]
    conv_lhs => rw [hq]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [c]; module
  have hs1 : s + t * (1 - s) < 1 := by nlinarith
  have hcpos : ∀ u ∈ σ, u ≠ v → 0 < c u := fun u hu huv => by
    refine lt_of_le_of_ne (hc0 u hu) fun h0 => ?_
    have hu' : u ∈ σ.erase v := Finset.mem_erase.2 ⟨huv, hu⟩
    refine hgen ((σ.erase v).erase u) (S.fan.1.2 _ (fmem hσ) _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) ?_ (s + t * (1 - s)) (by nlinarith) hs1
      ⟨c, fun x hx => hc0 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)), ?_⟩
    · have h1 := Finset.card_erase_of_mem hu'
      have h2 := Finset.card_erase_of_mem hv
      have h3 := Finset.card_pos.2 ⟨u, hu'⟩
      omega
    · rw [hp1, ← Finset.add_sum_erase σ _ hv, ← Finset.add_sum_erase (σ.erase v) _ hu', ← h0, show c v = 0 from htv, zero_smul, zero_smul, zero_add, zero_add]
  -- the maximal cone on the other side of the wall
  obtain ⟨σ', hσ', k1, k2⟩ := FANTIGHT.wall S.fan hσ hv
  have hcard' := FANUNIQ.fan_card S.fan hσ'
  have hpos := Finset.card_pos.2 ⟨v, hv⟩
  have e1 : σ.erase v = σ ∩ σ' := by
    ext u
    rw [Finset.mem_erase, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2, k1 u h.2 h.1⟩, fun h => ⟨fun e => k2 (e ▸ h.2), h.1⟩⟩
  have hw : CommonWall X σ σ' := by unfold CommonWall; rw [← e1, Finset.card_erase_of_mem hv]; omega
  obtain ⟨v', hv', hvn'⟩ : ∃ v' ∈ σ', v' ∉ σ := by
    by_contra hn
    push Not at hn
    unfold CommonWall at hw
    rw [Finset.inter_eq_right.2 hn] at hw; omega
  have e2 : σ'.erase v' = σ ∩ σ' := by
    unfold CommonWall at hw
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · have := Finset.mem_inter.1 hu
      exact Finset.mem_erase.2 ⟨fun e => hvn' (e ▸ this.1), this.2⟩
    · rw [Finset.card_erase_of_mem hv']; omega
  have hne2 : ∀ u ∈ σ ∩ σ', u ≠ v' := fun u hu e => hvn' (by rw [← e]; exact (Finset.mem_inter.1 hu).1)
  obtain ⟨a, ha⟩ := S.coord hσ (r v')
  have hav := opposite S hσ hσ' hv hv' k2 hvn' e1 e2 ha
  -- `z` is strictly on the side of `σ'`
  let κ : ℝ := q v / a v
  have hκ : 0 < κ := div_pos_of_neg_of_neg hqv hav
  have hκa : κ * a v = q v := div_mul_cancel₀ _ hav.ne
  let d : ι → ℝ := fun u => q u - κ * a u
  have hz' : z = κ • r v' + ∑ u ∈ σ ∩ σ', d u • r u := by
    conv_lhs => rw [hq]
    rw [ha, ← Finset.add_sum_erase σ (fun u => a u • r u) hv, ← Finset.add_sum_erase σ (fun u => q u • r u) hv, e1, smul_add, smul_smul, hκa, Finset.smul_sum, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by simp only [d]; module
  have hlt : L σ z < L σ' z := by
    have h1 := h σ hσ σ' hσ' hw (L σ) (hL σ (fmem hσ)).1 v' hv' hvn'
    have h2 : L σ' z - L σ z = κ * (H v' - L σ (r v')) := by
      conv_lhs => rw [hz']
      rw [map_add, map_add, map_smul, map_smul, map_sum, map_sum, (hL σ' (fmem hσ')).2 v' hv',
        Finset.sum_congr rfl fun u hu => (show L σ' (d u • r u) = L σ (d u • r u) by
          rw [map_smul, map_smul, (hL σ' (fmem hσ')).2 u (Finset.mem_inter.1 hu).2, (hL σ (fmem hσ)).2 u (Finset.mem_inter.1 hu).1])]
      simp only [smul_eq_mul]; ring
    have h3 := mul_pos hκ (sub_pos.2 h1)
    linarith
  -- a point of the segment behind the wall
  obtain ⟨ε, hε0, hε1, hε⟩ := small (σ ∩ σ') c d fun u hu => hcpos u (Finset.mem_inter.1 hu).1 (Finset.mem_erase.1 (by rw [e1]; exact hu)).1
  have hs2 : 0 < 1 - (s + t * (1 - s)) := by linarith
  refine ⟨σ', hσ', hw, hlt, (s + t * (1 - s)) + ε * (1 - (s + t * (1 - s))), by nlinarith, by nlinarith, fun u => if u = v' then ε * κ else (1 - ε) * c u + ε * d u, fun u hu => ?_, ?_⟩
  · dsimp only
    split_ifs with hu'
    · exact (mul_pos hε0 hκ).le
    · exact hε u (by rw [← e2]; exact Finset.mem_erase.2 ⟨hu', hu⟩)
  · have hseg2 : w + ((s + t * (1 - s)) + ε * (1 - (s + t * (1 - s)))) • (z - w) = (1 - ε) • (w + (s + t * (1 - s)) • (z - w)) + ε • z := by module
    have hcv : ∑ u ∈ σ, c u • r u = ∑ u ∈ σ ∩ σ', c u • r u := by
      rw [← Finset.add_sum_erase σ _ hv, e1, show c v = 0 from htv, zero_smul, zero_add]
    rw [hseg2, hp1, hcv, ← Finset.add_sum_erase σ' _ hv', e2]
    conv_lhs => rw [hz']
    simp only [ite_true]
    rw [Finset.sum_congr rfl fun u hu => (show (if u = v' then ε * κ else (1 - ε) * c u + ε * d u) • r u = (1 - ε) • c u • r u + ε • d u • r u by
      rw [ite_eq_right (hne2 u hu)]; module), Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_smul, Finset.smul_sum]
    abel

/-- **The choice of the first point.** In the interior of a maximal cone there is a point `w` such that the segment from `w` to `z` meets no cone with at most `dim X - 2` rays, except perhaps at `z`: the other points lie in finitely many proper subspaces. -/
theorem generic (S : Heights r Φ H f) {τ : Finset ι} (hτ : τ ∈ facets Φ) (z : X) :
    ∃ w, (∃ b : ι → ℝ, (∀ u ∈ τ, 0 < b u) ∧ w = ∑ u ∈ τ, b u • r u) ∧
      ∀ c ∈ Φ, c.card + 2 ≤ Module.finrank ℝ X → ∀ s : ℝ, 0 ≤ s → s < 1 → w + s • (z - w) ∉ coneOf r c := by
  classical
  let E : Finset ι → Submodule ℝ X := fun c => Submodule.span ℝ ((insert z (c.image r) : Finset X) : Set X)
  let F : Finset (Submodule ℝ X) := (Φ.filter fun c => c.card + 2 ≤ Module.finrank ℝ X).image E
  have hF : (⊤ : Submodule ℝ X) ∉ F := fun h => by
    obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h
    have h1 := (Finset.mem_filter.1 hc).2
    have h2 := finrank_span_finset_le_card (R := ℝ) (insert z (c.image r))
    have h3 : Module.finrank ℝ (E c) = Module.finrank ℝ X := by rw [he]; exact finrank_top ℝ X
    have h4 := (Finset.card_insert_le z (c.image r)).trans (Nat.succ_le_succ Finset.card_image_le)
    have h5 : Module.finrank ℝ (E c) ≤ (insert z (c.image r)).card := h2
    omega
  -- a vector outside all these subspaces
  obtain ⟨u0, hu0⟩ : ∃ u : X, ∀ p ∈ F, u ∉ p := by
    by_contra hn
    push Not at hn
    refine Subspace.biUnion_ne_univ_of_top_notMem hF (Set.eq_univ_of_forall fun u => ?_)
    obtain ⟨p, hp, hu⟩ := hn u
    exact Set.mem_iUnion₂.2 ⟨p, hp, hu⟩
  obtain ⟨a, ha⟩ := S.coord hτ u0
  let w0 : X := ∑ u ∈ τ, (1 : ℝ) • r u
  -- each subspace contains `w0 + ε u0` for at most one `ε`
  have hone : ∀ p ∈ F, {ε : ℝ | w0 + ε • u0 ∈ p}.Subsingleton := fun p hp ε hε ε' hε' => by
    by_contra hne
    have h1 : (ε - ε') • u0 ∈ p := by
      have := p.sub_mem hε hε'
      rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
    have h2 := p.smul_mem (ε - ε')⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h2
    exact hu0 p hp h2
  have hfin : (⋃ p ∈ F, {ε : ℝ | w0 + ε • u0 ∈ p}).Finite := F.finite_toSet.biUnion fun p hp => (hone p hp).finite
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ u ∈ τ, 0 < 1 + ε * a u := by
    refine (Filter.eventually_all_finset τ).2 fun u _ => ?_
    have hcont : Filter.Tendsto (fun ε : ℝ => 1 + ε * a u) (nhds 0) (nhds (1 + 0 * a u)) := by apply Continuous.tendsto; fun_prop
    rw [zero_mul, add_zero] at hcont
    exact (hcont.eventually_const_lt one_pos).filter_mono nhdsWithin_le_nhds
  have hinf : ∃ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∉ ⋃ p ∈ F, {ε : ℝ | w0 + ε • u0 ∈ p} := by
    intro hev
    have h1 : (⋃ p ∈ F, {ε : ℝ | w0 + ε • u0 ∈ p}) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      filter_upwards [hev] with ε hε; exact not_not.1 hε
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    exact (Set.Ioo_infinite hδ) (hfin.subset hsub)
  obtain ⟨ε, h1, h2⟩ := (hinf.and_eventually hpos).exists
  refine ⟨w0 + ε • u0, ⟨fun u => 1 + ε * a u, h2, ?_⟩, fun c hc hcd s hs0 hs hmem => ?_⟩
  · conv_lhs => rw [ha]
    simp only [w0]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by module
  · refine h1 (Set.mem_iUnion₂.2 ⟨E c, Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hcd⟩, rfl⟩, ?_⟩)
    show w0 + ε • u0 ∈ E c
    obtain ⟨l, -, hl⟩ := hmem
    have h3 : (∑ u ∈ c, l u • r u) ∈ E c := Submodule.sum_mem _ fun u hu =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hu))))
    have h4 : z ∈ E c := Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have h5 : (1 - s) • (w0 + ε • u0) ∈ E c := by
      have h6 : (1 - s) • (w0 + ε • u0) = (∑ u ∈ c, l u • r u) - s • z := by rw [← hl]; module
      rw [h6]; exact Submodule.sub_mem _ h3 (Submodule.smul_mem _ _ h4)
    have h7 := Submodule.smul_mem _ (1 - s)⁻¹ h5
    rwa [smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at h7

/-- **The walk.** Along the segment the numbers `λ_σ(z)` increase, so the walk ends, and it ends at a maximal cone that contains `z`. -/
theorem walk (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') {L : Finset ι → X →ₗ[ℝ] ℝ}
    (hL : ∀ c ∈ Φ, (∀ z ∈ coneOf r c, f z = L c z) ∧ ∀ v ∈ c, L c (r v) = H v) {z w : X}
    (hgen : ∀ c ∈ Φ, c.card + 2 ≤ Module.finrank ℝ X → ∀ s : ℝ, 0 ≤ s → s < 1 → w + s • (z - w) ∉ coneOf r c) (n : ℕ) :
    ∀ σ ∈ facets Φ, ((facets Φ).filter fun d => L σ z < L d z).card ≤ n → ∀ s : ℝ, 0 ≤ s → s < 1 → w + s • (z - w) ∈ coneOf r σ →
      L σ z ≤ f z ∧ (z ∉ coneOf r σ → L σ z < f z) := by
  classical
  induction n with
  | zero =>
    intro σ hσ hn s hs0 hs hp
    by_cases hz : z ∈ coneOf r σ
    · exact ⟨((hL σ (fmem hσ)).1 z hz).ge, fun h => absurd hz h⟩
    · obtain ⟨σ', hσ', -, hlt, -⟩ := step S h hL hσ hgen hs0 hs hp hz
      have h1 : σ' ∈ (facets Φ).filter fun d => L σ z < L d z := Finset.mem_filter.2 ⟨hσ', hlt⟩
      have := Finset.card_pos.2 ⟨σ', h1⟩
      omega
  | succ n ih =>
    intro σ hσ hn s hs0 hs hp
    by_cases hz : z ∈ coneOf r σ
    · exact ⟨((hL σ (fmem hσ)).1 z hz).ge, fun h => absurd hz h⟩
    · obtain ⟨σ', hσ', -, hlt, s', hss, hs1, hp'⟩ := step S h hL hσ hgen hs0 hs hp hz
      have hsub : ((facets Φ).filter fun d => L σ' z < L d z) ⊂ (facets Φ).filter fun d => L σ z < L d z := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun d hd => ?_, fun e => ?_⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hd
          exact Finset.mem_filter.2 ⟨h1, hlt.trans h2⟩
        · have h1 : σ' ∈ (facets Φ).filter fun d => L σ z < L d z := Finset.mem_filter.2 ⟨hσ', hlt⟩
          rw [← e] at h1
          exact lt_irrefl _ (Finset.mem_filter.1 h1).2
      have h1 := (ih σ' hσ' (by have := Finset.card_lt_card hsub; omega) s' (hs0.trans hss.le) hs1 hp').1
      exact ⟨(hlt.trans_le h1).le, fun _ => hlt.trans_le h1⟩

/-- **(C1), along the printed proof.**
Source: the paper on the geometry of the doubled cluster fan, Section 5.1, fact (C1), and its printed proof.
Hand proof. Let `τ` be a maximal cone and `z` a point outside `τ`. (1) `generic`: for a cone `c` with at most `dim X - 2` rays, the points `w` for which the segment from `w` to `z` meets `c` before `z` lie in the span of `c` and `z`, a proper
subspace. There are finitely many such subspaces, so there is a point `w` in the interior of `τ` outside all of them. (2) `step`: let a point of the segment before `z` be in a maximal cone `σ` that does not contain `z`. The coordinates of the
points of the segment in the basis of `σ` are affine functions. At the last point in `σ` exactly one coordinate is `0`, by the choice of `w`, say at the ray `v`. So this point is in the interior of the wall opposite `v`, and the segment goes
into the maximal cone `σ'` on the other side. The rays `v` of `σ` and `v'` of `σ'` off the wall are on opposite sides of it (`opposite`), so `z` has a positive coordinate `κ` at `v'` in the basis of `σ'`. The function `λ_σ' - λ_σ` is `0` on the
wall, so `λ_σ'(z) - λ_σ(z) = κ (H_v' - λ_σ(r_v')) > 0`. (3) `walk`: the numbers `λ_σ(z)` increase and there are finitely many maximal cones, so the walk ends, at a maximal cone that contains `z`, where the number is `f(z)`. So `λ_τ(z) < f(z)`.
(4) Now let `z + z' ∈ τ`. Then `f(z + z') = λ_τ(z) + λ_τ(z') ≤ f(z) + f(z')`, with equality only if `z` and `z'` are in `τ`.
Difference from the print: the print numbers the cones of the walk, and here the walk is an induction on the number of the maximal cones `σ` with a larger value `λ_σ(z)`.
Fidelity. `Heights r Φ H f` is the setting of Section 5.1: a complete simplicial fan `Φ` with the vector `r v` on the ray `v`, numbers `H v > 0`, and the function `f` that is linear on each cone with `f (r v) = H v`. `Below r H f τ τ'` is the
inequality `λ_τ(r_v) < H_v` for the ray `v` of `τ'` that is not in `τ`. No hypothesis is added; the space `0` is included. -/
theorem C1_walk (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') : StrictlyConvexOnFan r Φ f := by
  obtain ⟨L, hL⟩ := S.forms
  refine strict_of_max S (fun c hc => (hL c (fmem hc)).1) fun τ hτ z => ?_
  obtain ⟨w, ⟨b, hb, hw⟩, hgen⟩ := generic S hτ z
  obtain ⟨h1, h2⟩ := walk S h hL hgen _ τ hτ le_rfl 0 le_rfl one_pos (by rw [zero_smul, add_zero]; exact ⟨b, fun u hu => (hb u hu).le, hw⟩)
  exact ⟨h1, fun he => by by_contra hz; exact (h2 hz).ne he⟩

/-- **(C1), last sentence, along the printed proof**: for each wall one of the two orders is enough.
Source: Section 5.1, fact (C1), last sentence. Hand proof. The function `λ_τ' - λ_τ` is `0` on the common wall. If it is positive at the ray of `τ'` off the wall, then it is negative at the ray of `τ` off the wall
(`FANGAP.other_order`). So the inequality for one order gives it for the other order, and `C1_walk` applies. Fidelity. As in `C1_walk`. No hypothesis is added. -/
theorem C1_walk_one_order (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ' ∨ Below r H f τ' τ) :
    StrictlyConvexOnFan r Φ f :=
  C1_walk S fun τ hτ τ' hτ' hw => (h τ hτ τ' hτ' hw).elim id fun h1 => other_order S hτ' hτ (by unfold CommonWall at hw ⊢; rwa [Finset.inter_comm]) h1

end Convex

end WALLWALK
