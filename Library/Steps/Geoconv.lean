/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Sympolyeq
public import Library.Steps.A3polygen
public import Library.Steps.Ftdih
public import Library.Steps.Fusscltool

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of the two present papers. -/

namespace FANGAP
open F1 F16 F74 FUSSNP SYMPOLYEQ

section Convex
variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] {ι : Type} [LinearOrder ι]

/-- The setting of Section 5.1 of the paper: `Φ` is a complete simplicial fan in `X` (its cones are the sets of nonnegative combinations of the vectors `r v`, `v ∈ c`,
for the ray sets `c ∈ Φ`), `r v` is a vector on the ray `v`, `H v > 0`, and `f` is linear on each cone with `f (r v) = H v`. The rays of the fan are the `v` with `{v} ∈ Φ`. -/
structure Heights (r : ι → X) (Φ : Finset (Finset ι)) (H : ι → ℝ) (f : X → ℝ) : Prop where
  fan : IsCompleteFan (⊤ : Submodule ℝ X) r Φ
  pos : ∀ v, {v} ∈ Φ → 0 < H v
  lin : LinearOnFan r Φ f
  val : ∀ v, {v} ∈ Φ → f (r v) = H v

/-- the set `Q` of the linear functions `λ` with `λ(r_v) ≤ H_v` for all rays `v` -/
def polyQ (r : ι → X) (Φ : Finset (Finset ι)) (H : ι → ℝ) : Set (X →ₗ[ℝ] ℝ) := {l | ∀ v, {v} ∈ Φ → l (r v) ≤ H v}

/-- `τ` and `τ'` have a common wall: the number of their common rays is `dim X - 1` -/
def CommonWall (X : Type) [AddCommGroup X] [Module ℝ X] (τ τ' : Finset ι) : Prop := (τ ∩ τ').card + 1 = Module.finrank ℝ X

/-- the inequality of (C1) for the ordered pair `(τ, τ')`: the linear function that agrees with `f` on `τ` is `< H_v` at the ray `v` of `τ'` that is not in `τ` -/
def Below (r : ι → X) (H : ι → ℝ) (f : X → ℝ) (τ τ' : Finset ι) : Prop :=
  ∀ l : X →ₗ[ℝ] ℝ, (∀ z ∈ coneOf r τ, f z = l z) → ∀ v ∈ τ', v ∉ τ → l (r v) < H v

variable {r : ι → X} {Φ : Finset (Finset ι)} {H : ι → ℝ} {f : X → ℝ}

omit [FiniteDimensional ℝ X] in
theorem Heights.single (S : Heights r Φ H f) {c : Finset ι} (hc : c ∈ Φ) {v : ι} (hv : v ∈ c) : {v} ∈ Φ :=
  S.fan.1.2 _ hc _ (Finset.singleton_subset_iff.2 hv)

omit [FiniteDimensional ℝ X] in
theorem Heights.in_facet (S : Heights r Φ H f) (z : X) : ∃ d ∈ facets Φ, z ∈ coneOf r d := by
  obtain ⟨c, hc, hz⟩ := S.fan.2.2.2.2 z trivial
  obtain ⟨d, hd, hcd⟩ := FUSSCLASS.facet_over hc
  exact ⟨d, hd, FUSSCLASS.cone_sub hcd hz⟩

theorem fmem {c : Finset ι} (h : c ∈ facets Φ) : c ∈ Φ := (Finset.mem_filter.1 h).1

omit [FiniteDimensional ℝ X] in
theorem Heights.forms (S : Heights r Φ H f) : ∃ L : Finset ι → X →ₗ[ℝ] ℝ, ∀ c ∈ Φ, (∀ z ∈ coneOf r c, f z = L c z) ∧ ∀ v ∈ c, L c (r v) = H v := by
  have h : ∀ c, ∃ L : X →ₗ[ℝ] ℝ, c ∈ Φ → ∀ z ∈ coneOf r c, f z = L z := fun c => by
    by_cases hc : c ∈ Φ
    · obtain ⟨L, hL⟩ := S.lin c hc; exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose L hL using h
  exact ⟨L, fun c hc => ⟨hL c hc, fun v hv => by rw [← hL c hc _ (FANCOUNT.ray_mem hv)]; exact S.val v (S.single hc hv)⟩⟩

theorem Heights.span (S : Heights r Φ H f) {c : Finset ι} (hc : c ∈ facets Φ) : Submodule.span ℝ (r '' (c : Set ι)) = ⊤ :=
  HXT8.span_facet (E := (⊤ : Submodule ℝ X)) S.fan c hc

theorem Heights.coord (S : Heights r Φ H f) {c : Finset ι} (hc : c ∈ facets Φ) (z : X) : ∃ a : ι → ℝ, z = ∑ v ∈ c, a v • r v := by
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ (v := r) (s := c) (x := z)).1 (by rw [S.span hc]; trivial)
  refine ⟨fun v => if h : v ∈ c then c0 ⟨v, h⟩ else 0, ?_⟩
  rw [← hc0, ← Finset.sum_coe_sort c fun v => (if h : v ∈ c then c0 ⟨v, h⟩ else 0) • r v]
  exact Finset.sum_congr rfl fun v _ => by simp

omit [FiniteDimensional ℝ X] in
/-- strict convexity from the maximum property of the functions of the maximal cones -/
theorem strict_of_max (S : Heights r Φ H f) {L : Finset ι → X →ₗ[ℝ] ℝ} (hL : ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, f z = L c z)
    (h : ∀ c ∈ facets Φ, ∀ z, L c z ≤ f z ∧ (L c z = f z → z ∈ coneOf r c)) : StrictlyConvexOnFan r Φ f := by
  refine ⟨fun z z' => ?_, fun z z' he => ?_⟩
  · obtain ⟨c, hc, hz⟩ := S.in_facet (z + z')
    rw [hL c hc _ hz, map_add]
    exact add_le_add (h c hc z).1 (h c hc z').1
  · obtain ⟨c, hc, hz⟩ := S.in_facet (z + z')
    rw [hL c hc _ hz, map_add] at he
    have h1 := h c hc z
    have h2 := h c hc z'
    exact ⟨c, fmem hc, h1.2 (by linarith), h2.2 (by linarith)⟩

theorem dim_zero (S : Heights r Φ H f) (h0 : Module.finrank ℝ X = 0) : StrictlyConvexOnFan r Φ f := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h0
  obtain ⟨L, hL⟩ := S.forms
  refine strict_of_max S (fun c hc => (hL c (fmem hc)).1) fun c hc z => ?_
  obtain ⟨d, hd, hz⟩ := S.in_facet z
  have hz0 : z = 0 := Subsingleton.elim _ _
  have h1 := (hL d (fmem hd)).1 z hz
  subst hz0
  exact ⟨by rw [h1, map_zero, map_zero], fun _ => ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩⟩

/-- The two orders of a wall: the inequality of (C1) for `(τ, τ')` gives the inequality for `(τ', τ)`.
Source: geometry paper, Section 5.1, the last sentence of (C1). Proof. Let `v` be the ray of `τ` that is not in `τ'`, and `v'` the ray of `τ'` that is not in `τ`. The two rays are on opposite sides of the common wall. The function
`λ_τ' - λ_τ` is zero on the wall and positive at `r_v'`, so it is negative at `r_v`, where `λ_τ` has the value `H_v`.
Fidelity. No hypothesis is added. The printed text states only the consequence (`cond_C1_one_order`). -/
theorem other_order (S : Heights r Φ H f) {τ τ' : Finset ι} (hτ : τ ∈ facets Φ) (hτ' : τ' ∈ facets Φ) (hw : CommonWall X τ τ') (h : Below r H f τ τ') : Below r H f τ' τ := by
  classical
  intro l' hl' v hv hvn
  have hc := FANUNIQ.fan_card S.fan hτ
  have hc' := FANUNIQ.fan_card S.fan hτ'
  unfold CommonWall at hw
  have e1 : τ.erase v = τ ∩ τ' := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · have := Finset.mem_inter.1 hu
      exact Finset.mem_erase.2 ⟨fun e => hvn (e ▸ this.2), this.1⟩
    · rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨v', hv', hvn'⟩ : ∃ v' ∈ τ', v' ∉ τ := by
    by_contra hn
    push Not at hn
    have : τ ∩ τ' = τ' := Finset.inter_eq_right.2 hn
    rw [this] at hw; omega
  have e2 : τ'.erase v' = τ ∩ τ' := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · have := Finset.mem_inter.1 hu
      exact Finset.mem_erase.2 ⟨fun e => hvn' (e ▸ this.1), this.2⟩
    · rw [Finset.card_erase_of_mem hv']; omega
  obtain ⟨L, hL⟩ := S.forms
  have h1 := h (L τ) (hL τ (fmem hτ)).1 v' hv' hvn'
  have hl2 : ∀ u ∈ τ', l' (r u) = H u := fun u hu => by rw [← hl' _ (FANCOUNT.ray_mem hu)]; exact S.val u (S.single (fmem hτ') hu)
  obtain ⟨a, ha⟩ := S.coord hτ (r v')
  have hsplit : r v' = a v • r v + ∑ u ∈ τ ∩ τ', a u • r u := by rw [ha, ← e1, Finset.add_sum_erase τ (fun u => a u • r u) hv]
  have hne1 : ∀ u ∈ τ ∩ τ', u ≠ v := fun u hu e => hvn (by rw [← e]; exact (Finset.mem_inter.1 hu).2)
  have hne2 : ∀ u ∈ τ ∩ τ', u ≠ v' := fun u hu e => hvn' (by rw [← e]; exact (Finset.mem_inter.1 hu).1)
  have hneg : a v < 0 := by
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
  have q1 : L τ (r v') = a v * H v + ∑ u ∈ τ ∩ τ', a u * H u := by
    rw [hsplit, map_add, map_smul, map_sum, smul_eq_mul, (hL τ (fmem hτ)).2 v hv]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [map_smul, smul_eq_mul, (hL τ (fmem hτ)).2 u (Finset.mem_inter.1 hu).1]
  have q2 : H v' = a v * l' (r v) + ∑ u ∈ τ ∩ τ', a u * H u := by
    rw [← hl2 v' hv', hsplit, map_add, map_smul, map_sum, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun u hu => by rw [map_smul, smul_eq_mul, hl2 u (Finset.mem_inter.1 hu).2]
  nlinarith

/-- **(C1), with one order for each wall** (last sentence of (C1), Section 5.1).
Source: geometry paper, Section 5.1, condition (C1). The theorem says: if for each two maximal cones with a common wall the inequality `λ_τ(r_v) < H_v` holds
for at least one of the two orders, then `f` is strictly convex.
Proof. The inequality for one order gives it for the other order (`other_order`: the two rays off the wall are on opposite sides of it).
Take `z` and a maximal cone `σ` at which `λ_σ(z)` is the largest. If `z` is not in `σ`, it has a negative coordinate at some ray `v` of `σ`. Let `τ` be the cone on the
other side of the wall opposite `v`. Then `λ_τ - λ_σ` is zero on the wall and negative at `r_v`, so `λ_τ(z) > λ_σ(z)`, a contradiction. So `f` is the largest of the
functions `λ_σ`, and `λ_σ(z) = f(z)` only for `z` in `σ`. This gives strict convexity. (The proof in the paper uses a segment that avoids small cones; this one does not.)
Fidelity. No hypothesis is added. Dimension zero is included. The common wall is given by the number of common rays, which is `dim X - 1`. -/
theorem cond_C1_one_order (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ' ∨ Below r H f τ' τ) :
    StrictlyConvexOnFan r Φ f := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ X) with h0 | h0
  · exact dim_zero S h0
  obtain ⟨L, hL⟩ := S.forms
  let ρ : ι → X := fun v => (H v)⁻¹ • r v
  have hF : IsCompleteFan (⊤ : Submodule ℝ X) ρ Φ := SYMPOLYEQ.fan_scale (s := fun v => (H v)⁻¹) S.fan (fun v hv => inv_pos.2 (S.pos v hv)) fun v _ => rfl
  have hcone : ∀ c ∈ Φ, coneOf ρ c = coneOf r c := fun c hc => SYMPOLYEQ.cone_scale (s := fun v => (H v)⁻¹) (fun v hv => inv_pos.2 (S.pos v (S.single hc hv))) fun v _ => rfl
  obtain ⟨z0, hz0, -⟩ := S.in_facet 0
  obtain ⟨L', h1, h2⟩ := FTDIH.strict_forms (ρ := ρ) (Φ := facets Φ) ⟨z0, hz0⟩ (fun c hc => hF.2.2.1 c (fmem hc)) (fun c hc => FANUNIQ.fan_card S.fan hc) h0
    (fun c hc c' hc' => hF.2.2.2.1 c (fmem hc) c' (fmem hc')) fun c hc v hv => by
      obtain ⟨c', hc', k1, k2⟩ := FANTIGHT.wall S.fan hc hv
      have e : c' ∩ c = c.erase v := by
        ext u
        rw [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h => ⟨fun e => k2 (e ▸ h.1), h.2⟩, fun h => ⟨k1 u h.2 h.1, h.2⟩⟩
      have hw : CommonWall X c' c := by
        unfold CommonWall
        rw [e, Finset.card_erase_of_mem hv, ← FANUNIQ.fan_card S.fan hc]
        have := Finset.card_pos.2 ⟨v, hv⟩; omega
      have hw' : CommonWall X c c' := by unfold CommonWall at hw ⊢; rwa [Finset.inter_comm]
      have hb : Below r H f c' c := (h c' hc' c hc hw).elim id (other_order S hc hc' hw')
      refine ⟨c', hc', fun u hu => k1 u (Finset.mem_erase.1 hu).2 (Finset.mem_erase.1 hu).1, fun l hl => ?_⟩
      have hle := hb l (fun z hz => by
        rw [(hL c' (fmem hc')).1 z hz]
        obtain ⟨a, -, rfl⟩ := hz
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hp := S.pos u (S.single (fmem hc') hu)
        have := hl u hu
        rw [show ρ u = (H u)⁻¹ • r u from rfl, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hp.ne', mul_one] at this
        rw [map_smul, map_smul, (hL c' (fmem hc')).2 u hu, this]) v hv k2
      have hp := S.pos v (S.single (fmem hc) hv)
      rw [show ρ v = (H v)⁻¹ • r v from rfl, map_smul, smul_eq_mul, inv_mul_lt_iff₀ hp, mul_one]
      exact hle
  have h3 : ∀ c ∈ facets Φ, ∀ z ∈ coneOf r c, f z = L' c z := fun c hc z hz => by
    rw [(hL c (fmem hc)).1 z hz]
    obtain ⟨a, -, rfl⟩ := hz
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hp := S.pos u (S.single (fmem hc) hu)
    have := h1 c hc u hu
    rw [show ρ u = (H u)⁻¹ • r u from rfl, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hp.ne', mul_one] at this
    rw [map_smul, map_smul, (hL c (fmem hc)).2 u hu, this]
  refine strict_of_max S h3 fun c hc z => ?_
  obtain ⟨d, hd, hz⟩ := S.in_facet z
  have := h2 d hd z (by rw [hcone d (fmem hd)]; exact hz) c hc
  rw [h3 d hd z hz, ← hcone c (fmem hc)]
  exact this

/-- **(C1)**, first sentence: the inequality for all ordered pairs of maximal cones with a common wall gives strict convexity.
Source: geometry paper, Section 5.1, condition (C1). Proof: a special case of `cond_C1_one_order`. No hypothesis is added. -/
theorem cond_C1 (S : Heights r Φ H f) (h : ∀ τ ∈ facets Φ, ∀ τ' ∈ facets Φ, CommonWall X τ τ' → Below r H f τ τ') : StrictlyConvexOnFan r Φ f :=
  cond_C1_one_order S fun τ hτ τ' hτ' hw => Or.inl (h τ hτ τ' hτ' hw)

omit [FiniteDimensional ℝ X] in
theorem low_iff {l : X →ₗ[ℝ] ℝ} : A3POLY.Low r (F16.verts Φ) H l ↔ l ∈ polyQ r Φ H :=
  ⟨fun h v hv => h v (SYMPOLY.mem_vtx.2 hv), fun h v hv => h v (SYMPOLY.mem_vtx.1 hv)⟩

omit [FiniteDimensional ℝ X] in
theorem fun_unique (S : Heights r Φ H f) {g : X → ℝ} (hg : LinearOnFan r Φ g) (hv : ∀ v, {v} ∈ Φ → g (r v) = H v) : g = f := by
  funext z
  obtain ⟨c, hc, hz⟩ := S.fan.2.2.2.2 z trivial
  obtain ⟨L, hL⟩ := S.lin c hc
  obtain ⟨L', hL'⟩ := hg c hc
  rw [hL z hz, hL' z hz]
  obtain ⟨a, -, rfl⟩ := hz
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [map_smul, map_smul, ← hL _ (FANCOUNT.ray_mem hu), ← hL' _ (FANCOUNT.ray_mem hu), S.val u (S.single hc hu), hv u (S.single hc hu)]

/-- the data that follow from the condition of (C2) -/
theorem crit_data (S : Heights r Φ H f) (hne : ∃ z : X, z ≠ 0)
    (h : ∀ l ∈ polyQ r Φ H, Submodule.span ℝ (r '' {v | {v} ∈ Φ ∧ l (r v) = H v}) = ⊤ → ∃ c ∈ Φ, ∀ v, v ∈ c ↔ {v} ∈ Φ ∧ l (r v) = H v) :
    StrictlyConvexOnFan r Φ f ∧ ∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ ((fun v => (H v)⁻¹ • r v) '' (F16.verts Φ : Set ι)) := by
  have hT : ∀ l, ((A3POLY.Tt r (F16.verts Φ) H l : Finset ι) : Set ι) = {v | {v} ∈ Φ ∧ l (r v) = H v} := fun l => by
    ext v; rw [Finset.mem_coe, A3POLY.mem_Tt, SYMPOLY.mem_vtx]; rfl
  obtain ⟨g, h1, h2, h3, h4, -⟩ := A3POLY.criterion (VS := F16.verts Φ) (H := H) S.fan (fun c hc v hv => SYMPOLY.mem_vtx.2 (S.single hc hv)) hne (fun v hv => S.pos v (SYMPOLY.mem_vtx.1 hv))
    (fun l hl hs => by
      rw [hT] at hs
      obtain ⟨c, hc, e⟩ := h l (low_iff.1 hl) hs
      have : A3POLY.Tt r (F16.verts Φ) H l = c := Finset.ext fun v => by rw [A3POLY.mem_Tt, SYMPOLY.mem_vtx, e v]
      rwa [this]) fun v hv => SYMPOLY.mem_vtx.1 hv
  have := fun_unique S h1 fun v hv => h3 v (SYMPOLY.mem_vtx.2 hv)
  subst this
  exact ⟨h2, h4⟩

/-- **(C2)**. Source: geometry paper, Section 5.1, condition (C2). The theorem says: if for each `λ ∈ Q` for which the vectors `r_v` with `λ(r_v) = H_v` span `X` these rays `v` are
the rays of a cone of the fan, then `f` is strictly convex.
Proof. For `z` take the element of `Q` that is largest at `z` and has the most tight rays; its tight rays span `X`, so they are the rays of a cone, and by linear programming duality `z` is in this cone
(`A3POLY.criterion` of the library). So the largest value of `Q` at `z` is `f(z)`, and equality in the triangle inequality puts `z` and `z'` in one cone.
Fidelity. No hypothesis is added. Dimension zero is included. The rays are compared by their labels `v`, which is the same as to compare the vectors, because different rays of the fan have different vectors. -/
theorem cond_C2 (S : Heights r Φ H f)
    (h : ∀ l ∈ polyQ r Φ H, Submodule.span ℝ (r '' {v | {v} ∈ Φ ∧ l (r v) = H v}) = ⊤ → ∃ c ∈ Φ, ∀ v, v ∈ c ↔ {v} ∈ Φ ∧ l (r v) = H v) :
    StrictlyConvexOnFan r Φ f := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ X) with h0 | h0
  · exact dim_zero S h0
  have := Module.finrank_pos_iff.1 h0
  exact (crit_data S (exists_ne 0) h).1

/-- a maximal cone is the set where its linear function is equal to `f` -/
theorem facet_le (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) {c : Finset ι} (hc : c ∈ facets Φ)
    {L : X →ₗ[ℝ] ℝ} (hL : ∀ z ∈ coneOf r c, f z = L z) (z : X) : L z ≤ f z ∧ (L z = f z → z ∈ coneOf r c) := by
  classical
  have hcX := fmem hc
  obtain ⟨a, ha⟩ := S.coord hc z
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + ∑ v ∈ c, |a v| := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := Finset.sum_nonneg fun v (_ : v ∈ c) => abs_nonneg (a v); linarith
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = ∑ v ∈ c, t • r v := ⟨_, rfl⟩
  have m0 : z0 ∈ coneOf r c := ⟨fun _ => t, fun _ _ => t0.le, hz0⟩
  have m1 : z0 + z ∈ coneOf r c := by
    refine ⟨fun v => t + a v, fun v hv => ?_, ?_⟩
    · have h1 := Finset.single_le_sum (f := fun v => |a v|) (fun v _ => abs_nonneg (a v)) hv
      have h2 := neg_abs_le (a v)
      have h3 : |a v| ≤ ∑ v ∈ c, |a v| := h1
      show 0 ≤ t + a v
      rw [ht]; linarith
    · rw [hz0, ha, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (add_smul _ _ _).symm
  have h1 := hs.1 z0 z
  have h2 := hL _ m0
  have h3 := hL _ m1
  rw [map_add] at h3
  refine ⟨by linarith, fun h => ?_⟩
  obtain ⟨c', hc', k1, k2⟩ := hs.2 z0 z (by linarith)
  have h4 : z0 ∈ coneOf r c ∩ coneOf r c' := ⟨m0, k1⟩
  rw [S.fan.2.2.2.1 c hcX c' hc'] at h4
  obtain ⟨l, -, e⟩ := h4
  have hsub : c ⊆ c' := by
    intro v hv
    by_contra hn
    have e2 : ∑ v ∈ c, (t - if v ∈ c' then l v else 0) • r v = 0 := by
      have e3 : ∀ v ∈ c, (t - if v ∈ c' then l v else 0) • r v = t • r v - if v ∈ c' then l v • r v else 0 := fun v _ => by
        split_ifs <;> module
      rw [Finset.sum_congr rfl e3, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, sub_eq_zero, ← hz0]
      exact e
    have := ROTCM.eq_zero_of (S.fan.2.2.1 c hcX) e2 hv
    simp only [hn, ite_false, sub_zero] at this
    exact t0.ne' this
  have h6 : c = c' := (Finset.mem_filter.1 hc).2 c' hc' hsub
  rw [h6]; exact k2

omit [FiniteDimensional ℝ X] in
theorem below_le (S : Heights r Φ H f) {l : X →ₗ[ℝ] ℝ} (hl : l ∈ polyQ r Φ H) (z : X) : l z ≤ f z := by
  obtain ⟨L, hL⟩ := S.forms
  obtain ⟨c, hc, hz⟩ := S.fan.2.2.2.2 z trivial
  rw [(hL c hc).1 z hz]
  obtain ⟨a, ha, rfl⟩ := hz
  rw [map_sum, map_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [map_smul, map_smul, (hL c hc).2 v hv]
  exact mul_le_mul_of_nonneg_left (hl v (S.single hc hv)) (ha v hv)

omit [FiniteDimensional ℝ X] in
theorem ray_in (S : Heights r Φ H f) {v : ι} (hv : {v} ∈ Φ) {c : Finset ι} (hc : c ∈ Φ) (h : r v ∈ coneOf r c) : v ∈ c := by
  by_contra hn
  have h1 : r v ∈ coneOf r {v} ∩ coneOf r c := ⟨FANCOUNT.ray_mem (Finset.mem_singleton_self v), h⟩
  rw [S.fan.2.2.2.1 _ hv _ hc, Finset.singleton_inter_of_notMem hn] at h1
  obtain ⟨l, -, h2⟩ := h1
  have := S.pos v hv
  rw [← S.val v hv, h2, Finset.sum_empty] at this
  obtain ⟨L, hL⟩ := S.lin {v} hv
  rw [hL 0 ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩, map_zero] at this
  exact lt_irrefl _ this

/-- each cone has a function of `Q` that is equal to `H` at its rays only -/
theorem face_form (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) {c : Finset ι} (hc : c ∈ Φ) :
    ∃ l ∈ polyQ r Φ H, ∀ v, {v} ∈ Φ → (l (r v) = H v ↔ v ∈ c) := by
  classical
  obtain ⟨d, hd, hcd⟩ := FUSSCLASS.facet_over hc
  obtain ⟨L0, hL0⟩ := S.forms
  obtain ⟨L, hL, hLv⟩ : ∃ L : X →ₗ[ℝ] ℝ, (∀ z ∈ coneOf r d, f z = L z) ∧ ∀ v ∈ d, L (r v) = H v := ⟨L0 d, hL0 d (fmem hd)⟩
  have li := S.fan.2.2.1 d (fmem hd)
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun a : d => r (a : ι)) := by
    rw [← S.span hd]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let b := Module.Basis.mk li sp
  let μ : X →ₗ[ℝ] ℝ := b.constr ℝ fun v : d => if (v : ι) ∈ c then (0 : ℝ) else 1
  have hμv : ∀ v ∈ d, μ (r v) = if v ∈ c then 0 else 1 := fun v hv => by
    have : r v = b ⟨v, hv⟩ := (Module.Basis.mk_apply li sp ⟨v, hv⟩).symm
    rw [this]; exact b.constr_basis ℝ _ _
  have hLn : ∀ v, {v} ∈ Φ → v ∉ d → L (r v) < H v := fun v hv hvd => by
    have h1 := facet_le S hs hd hL (r v)
    rw [S.val v hv] at h1
    exact lt_of_le_of_ne h1.1 fun e => hvd (ray_in S hv (fmem hd) (h1.2 e))
  obtain ⟨ε, hε, hsm⟩ := small_eps ((F16.verts Φ).filter fun v => v ∉ d) (fun v => -μ (r v)) (fun v => H v - L (r v))
    fun v hv => sub_pos.2 (hLn v (SYMPOLY.mem_vtx.1 (Finset.mem_filter.1 hv).1) (Finset.mem_filter.1 hv).2)
  have key : ∀ v, {v} ∈ Φ → (L - ε • μ) (r v) ≤ H v ∧ ((L - ε • μ) (r v) = H v ↔ v ∈ c) := fun v hv => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hvd : v ∈ d
    · rw [hLv v hvd, hμv v hvd]
      by_cases hvc : v ∈ c
      · simp [hvc]
      · rw [ite_eq_right hvc, mul_one]
        exact ⟨by linarith, fun e => absurd e (by linarith), fun e => absurd e hvc⟩
    · have h3 := hsm v (Finset.mem_filter.2 ⟨SYMPOLY.mem_vtx.2 hv, hvd⟩)
      have h4 : L (r v) - ε * μ (r v) < H v := by linarith
      exact ⟨h4.le, fun e => absurd e h4.ne, fun e => absurd (hcd e) hvd⟩
  exact ⟨L - ε • μ, fun v hv => (key v hv).1, fun v hv => (key v hv).2⟩

/-- rays with a common function of `Q` are the rays of a cone -/
theorem tight_face (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) {l : X →ₗ[ℝ] ℝ} (hl : l ∈ polyQ r Φ H) {c : Finset ι}
    (hcV : ∀ v ∈ c, {v} ∈ Φ) (h2 : ∀ v ∈ c, l (r v) = H v) : c ∈ Φ := by
  obtain ⟨d, hd, hz⟩ := S.in_facet (∑ v ∈ c, r v)
  obtain ⟨L0, hL0⟩ := S.forms
  obtain ⟨L, hL⟩ : ∃ L : X →ₗ[ℝ] ℝ, ∀ z ∈ coneOf r d, f z = L z := ⟨L0 d, (hL0 d (fmem hd)).1⟩
  have h3 := below_le S hl (∑ v ∈ c, r v)
  rw [hL _ hz, map_sum, map_sum] at h3
  have h4 : ∀ v ∈ c, L (r v) ≤ H v := fun v hv => by rw [← S.val v (hcV v hv)]; exact (facet_le S hs hd hL _).1
  rw [Finset.sum_congr rfl h2] at h3
  have h6 := (Finset.sum_eq_sum_iff_of_le h4).1 (le_antisymm (Finset.sum_le_sum h4) h3)
  refine S.fan.1.2 d (fmem hd) c fun v hv => ?_
  exact ray_in S (hcV v hv) (fmem hd) ((facet_le S hs hd hL _).2 (by rw [S.val v (hcV v hv)]; exact h6 v hv))

omit [FiniteDimensional ℝ X] in
/-- the set where a function of `Q` is equal to `f` is the cone over its tight rays -/
theorem eq_cone (S : Heights r Φ H f) {l : X →ₗ[ℝ] ℝ} (hl : l ∈ polyQ r Φ H) {c : Finset ι} (hc : c ∈ Φ) (h : ∀ v, {v} ∈ Φ → (l (r v) = H v ↔ v ∈ c)) :
    {z | l z = f z} = coneOf r c := by
  classical
  obtain ⟨L, hL⟩ := S.forms
  ext z
  constructor
  · intro hz
    have hz : l z = f z := hz
    obtain ⟨d, hd, hzd⟩ := S.fan.2.2.2.2 z trivial
    rw [(hL d hd).1 z hzd] at hz
    obtain ⟨a, ha, rfl⟩ := hzd
    rw [map_sum, map_sum] at hz
    have h4 : ∀ v ∈ d, l (a v • r v) ≤ L d (a v • r v) := fun v hv => by
      rw [map_smul, map_smul, (hL d hd).2 v hv]; exact mul_le_mul_of_nonneg_left (hl v (S.single hd hv)) (ha v hv)
    have h5 := (Finset.sum_eq_sum_iff_of_le h4).1 hz
    have h6 : ∀ v ∈ d, v ∉ c → a v = 0 := fun v hv hn => by
      have := h5 v hv
      rw [map_smul, map_smul, (hL d hd).2 v hv, smul_eq_mul, smul_eq_mul] at this
      by_contra h0
      exact hn ((h v (S.single hd hv)).1 (mul_left_cancel₀ h0 this))
    refine FUSSCLASS.cone_sub (Finset.inter_subset_right : d ∩ c ⊆ c) ⟨a, fun v hv => ha v (Finset.mem_inter.1 hv).1, ?_⟩
    exact (Finset.sum_subset Finset.inter_subset_left fun v hv hn => by rw [h6 v hv fun e => hn (Finset.mem_inter.2 ⟨hv, e⟩), zero_smul]).symm
  · intro hz
    show l z = f z
    rw [(hL c hc).1 z hz]
    obtain ⟨a, ha, rfl⟩ := hz
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun v hv => by rw [map_smul, map_smul, (hL c hc).2 v hv, (h v (S.single hc hv)).2 hv]

theorem max_eq (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) {p : X →ₗ[ℝ] ℝ} (hp : p ∈ polyQ r Φ H) :
    {z | ∀ q ∈ polyQ r Φ H, q z ≤ p z} = {z | p z = f z} := by
  obtain ⟨L, hL⟩ := S.forms
  ext z
  refine ⟨fun hz => ?_, fun hz q hq => ?_⟩
  · obtain ⟨d, hd, hzd⟩ := S.in_facet z
    have hdQ : L d ∈ polyQ r Φ H := fun v hv => by rw [← S.val v hv]; exact (facet_le S hs hd (hL d (fmem hd)).1 _).1
    have h2 : L d z ≤ p z := hz _ hdQ
    rw [← (hL d (fmem hd)).1 z hzd] at h2
    exact le_antisymm (below_le S hp z) h2
  · have hz : p z = f z := hz
    rw [hz]; exact below_le S hq z

/-- `Σ` is the normal fan of `Q` -/
theorem normal_eq (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) : normalFan (polyQ r Φ H) = {K | ∃ c ∈ Φ, K = coneOf r c} := by
  classical
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    let c := (F16.verts Φ).filter fun v => p (r v) = H v
    have hm : ∀ v, v ∈ c ↔ {v} ∈ Φ ∧ p (r v) = H v := fun v => by rw [Finset.mem_filter, SYMPOLY.mem_vtx]
    have hc : c ∈ Φ := tight_face S hs hp (fun v hv => ((hm v).1 hv).1) fun v hv => ((hm v).1 hv).2
    exact ⟨c, hc, by rw [max_eq S hs hp, eq_cone S hp hc fun v hv => by rw [hm]; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩]⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨p, hp, h⟩ := face_form S hs hc
    exact ⟨p, hp, by rw [max_eq S hs hp, eq_cone S hp hc h]⟩

/-- `Q` is the convex hull of the functions of the maximal cones -/
theorem Q_hull (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) : IsPolytope (polyQ r Φ H) := by
  classical
  obtain ⟨L, hL⟩ := S.forms
  refine ⟨(facets Φ).image L, Set.Subset.antisymm (fun l hl => ?_) (convexHull_min (fun q hq => ?_) ?_)⟩
  · let b := Module.finBasis ℝ (X →ₗ[ℝ] ℝ)
    let e := b.equivFun
    by_contra hn
    set T : Set (X →ₗ[ℝ] ℝ) := (((facets Φ).image L : Finset _) : Set (X →ₗ[ℝ] ℝ)) with hT
    have h1 : e l ∉ convexHull ℝ (e '' T) := fun h => by
      rw [← LinearEquiv.coe_coe, ← LinearMap.image_convexHull] at h
      obtain ⟨q, hq, he⟩ := h
      exact hn (e.injective he ▸ hq)
    have h2 : IsClosed (convexHull ℝ (e '' T)) := ((Finset.finite_toSet _).image e).isClosed_convexHull ℝ
    obtain ⟨g, u, k1, k2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (e '' T)) h2 h1
    obtain ⟨z, hz⟩ : ∃ z : X, ∀ q : X →ₗ[ℝ] ℝ, q z = g (e q) := by
      let G : Module.Dual ℝ (Module.Dual ℝ X) := (g : (Fin _ → ℝ) →ₗ[ℝ] ℝ).comp e.toLinearMap
      refine ⟨(Module.evalEquiv ℝ X).symm G, fun q => ?_⟩
      have := Module.apply_evalEquiv_symm_apply ℝ X q G
      exact this
    obtain ⟨d, hd, hzd⟩ := S.in_facet z
    have k3 := k1 (e (L d)) (subset_convexHull ℝ _ ⟨L d, Finset.mem_coe.2 (Finset.mem_image_of_mem L hd), rfl⟩)
    have k4 := below_le S hl z
    rw [(hL d (fmem hd)).1 z hzd, hz, hz] at k4
    linarith
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact fun v hv => by rw [← S.val v hv]; exact (facet_le S hs hd (hL d (fmem hd)).1 _).1
  · intro p hp q hq a b ha hb hab v hv
    have h1 := mul_le_mul_of_nonneg_left (hp v hv) ha
    have h2 := mul_le_mul_of_nonneg_left (hq v hv) hb
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ ≤ a * H v + b * H v := add_le_add h1 h2
      _ = H v := by rw [← add_mul, hab, one_mul]

omit [FiniteDimensional ℝ X] in
theorem Q_inside (S : Heights r Φ H f) : ZeroInside (polyQ r Φ H) := fun l => by
  obtain ⟨ε, h0, h1⟩ := small_eps (F16.verts Φ) (fun v => l (r v)) H fun v hv => S.pos v (SYMPOLY.mem_vtx.1 hv)
  exact ⟨ε, h0, fun v hv => by rw [LinearMap.smul_apply, smul_eq_mul]; exact (h1 v (SYMPOLY.mem_vtx.2 hv)).le⟩

theorem crit_of (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) (hne : ∃ z : X, z ≠ 0) : Crit Φ fun v => (H v)⁻¹ • r v := by
  have hp : ∀ v ∈ F16.verts Φ, 0 < H v := fun v hv => S.pos v (SYMPOLY.mem_vtx.1 hv)
  have ele : ∀ (l : X →ₗ[ℝ] ℝ) v, v ∈ F16.verts Φ → (l ((H v)⁻¹ • r v) ≤ 1 ↔ l (r v) ≤ H v) := fun l v hv => by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hp v hv), mul_one]
  have eeq : ∀ (l : X →ₗ[ℝ] ℝ) v, v ∈ F16.verts Φ → (l ((H v)⁻¹ • r v) = 1 ↔ l (r v) = H v) := fun l v hv => by
    rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (hp v hv).ne', mul_one]
  refine ⟨S.fan.1, hne, fun x => ?_, fun c hc => ?_, fun c hcV l h1 h2 => ?_⟩
  · obtain ⟨c, hc, hx⟩ := S.fan.2.2.2.2 x trivial
    rw [SYMPOLYEQ.cone_scale (ψ := r) (s := fun v => (H v)⁻¹) (fun v hv => inv_pos.2 (hp v hv)) fun v _ => rfl]
    exact FUSSCLASS.cone_sub (fun v hv => SYMPOLY.mem_vtx.2 (S.single hc hv)) hx
  · obtain ⟨l, h1, h2⟩ := face_form S hs hc
    exact ⟨l, fun v hv => (ele l v hv).2 (h1 v (SYMPOLY.mem_vtx.1 hv)), fun v hv => (eeq l v hv).trans (h2 v (SYMPOLY.mem_vtx.1 hv))⟩
  · exact tight_face S hs (fun v hv => (ele l v (SYMPOLY.mem_vtx.2 hv)).1 (h1 v (SYMPOLY.mem_vtx.2 hv))) (fun v hv => SYMPOLY.mem_vtx.1 (hcV hv)) fun v hv => (eeq l v (hcV hv)).1 (h2 v hv)

/-- **(C3)**. Source: geometry paper, Section 5.1, condition (C3), and the sentence before the list that `Q` is a convex polytope with `0` in its interior.
The theorem says, for `f` strictly convex and `X ≠ 0`: `Q` is the convex hull of a finite set, has `0` inside, and its normal fan (the set of the normal cones of all its points) is the set of the cones of `Φ`;
`P = {f ≤ 1}` is the convex hull of a finite set, has `0` inside, its extreme points are exactly the points `H_v⁻¹ r_v`, and the set of the cones over its proper faces is the set of the cones of `Φ`.
Proof. For a maximal cone `τ`, `λ_τ ≤ f` with equality only on `τ` (add a large vector of `τ`). So each cone `c` has a function in `Q` that is equal to `H` exactly at its rays (move `λ_τ` a little), and rays that
are tight for one function of `Q` are the rays of a cone. The normal cone of `p ∈ Q` is the set where `p = f`, that is, the cone over the tight rays of `p`. This is the normal fan. `Q` is the hull of the functions `λ_τ` by
separation in the dual space. The same two facts give the faces of the hull of the points `H_v⁻¹ r_v`, and this hull is `{f ≤ 1}`.
Fidelity. The space is not zero (`Nontrivial X`), as in the printed text. For `X = 0` the fan has no ray, `P` is the point `0`, and the list of the vertices is empty.
"Inside" is stated as: each vector has a positive multiple in the set; for a convex set in finite dimension this is the interior. -/
theorem cond_C3 [Nontrivial X] (S : Heights r Φ H f) (hs : StrictlyConvexOnFan r Φ f) :
    (IsPolytope (polyQ r Φ H) ∧ ZeroInside (polyQ r Φ H) ∧ normalFan (polyQ r Φ H) = {K | ∃ c ∈ Φ, K = coneOf r c}) ∧
    IsPolytope {z | f z ≤ 1} ∧ ZeroInside {z | f z ≤ 1} ∧ {z | f z ≤ 1}.extremePoints ℝ = {x | ∃ v, {v} ∈ Φ ∧ x = (H v)⁻¹ • r v} ∧
    faceFan {z | f z ≤ 1} = {K | ∃ c ∈ Φ, K = coneOf r c} := by
  classical
  have hne := exists_ne (0 : X)
  have hc := crit_of S hs hne
  have hP : ∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ ((fun v => (H v)⁻¹ • r v) '' (F16.verts Φ : Set ι)) := (crit_data S hne fun l hl _ =>
    ⟨(F16.verts Φ).filter fun v => l (r v) = H v, tight_face S hs hl (fun v hv => SYMPOLY.mem_vtx.1 (Finset.mem_filter.1 hv).1) fun v hv => (Finset.mem_filter.1 hv).2,
      fun v => by rw [Finset.mem_filter, SYMPOLY.mem_vtx]⟩).2
  have hP' : {z | f z ≤ 1} = convexHull ℝ ((fun v => (H v)⁻¹ • r v) '' (F16.verts Φ : Set ι)) := Set.ext hP
  refine ⟨⟨Q_hull S hs, Q_inside S, normal_eq S hs⟩, ?_, ?_, Set.Subset.antisymm (fun x hx => ?_) ?_, ?_⟩
  · rw [hP']; exact SYMPOLYEQ.hull_polytope _ _
  · rw [hP']; exact hc.inside
  · rw [hP'] at hx
    obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨v, SYMPOLY.mem_vtx.1 (Finset.mem_coe.1 hv), rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact A3POLY.extreme S.fan S.lin hs (fun z => Iff.rfl) hv (S.pos v hv) (S.val v hv)
  · rw [hP', hc.faceFan_eq]
    have e : ∀ c ∈ Φ, coneOf (fun v => (H v)⁻¹ • r v) c = coneOf r c := fun c h =>
      SYMPOLYEQ.cone_scale (s := fun v => (H v)⁻¹) (fun v hv => inv_pos.2 (S.pos v (S.single h hv))) fun v _ => rfl
    ext K
    exact ⟨fun ⟨c, h, hK⟩ => ⟨c, h, hK.trans (e c h)⟩, fun ⟨c, h, hK⟩ => ⟨c, h, hK.trans (e c h).symm⟩⟩

/-- **The function `f` exists and is unique.** For a complete simplicial fan `Φ` with a vector `r v` on each ray and numbers `H v > 0`
there is exactly one function that is linear on each cone and has the values `H v` at the vectors `r v`.
Proof. On each maximal cone take the linear function with the values `H v` on its basis of rays. Two of these functions agree on the common face,
because the cones meet in the cone over the common rays.
Fidelity. The printed text defines `f` in this way and does not prove that it exists. The finite dimension of `X` is a hypothesis; a finite complete fan forces it. -/
theorem heights_exist (hF : IsCompleteFan (⊤ : Submodule ℝ X) r Φ) (hH : ∀ v, {v} ∈ Φ → 0 < H v) : ∃! f : X → ℝ, Heights r Φ H f := by
  classical
  have hL : ∀ d, ∃ L : X →ₗ[ℝ] ℝ, d ∈ facets Φ → ∀ v ∈ d, L (r v) = H v := fun d => by
    by_cases hd : d ∈ facets Φ
    · have li := hF.2.2.1 d (fmem hd)
      have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun a : d => r (a : ι)) := by
        rw [← HXT8.span_facet (E := (⊤ : Submodule ℝ X)) hF d hd]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
      refine ⟨(Module.Basis.mk li sp).constr ℝ fun v : d => H v, fun _ v hv => ?_⟩
      have : r v = Module.Basis.mk li sp ⟨v, hv⟩ := (Module.Basis.mk_apply li sp ⟨v, hv⟩).symm
      rw [this]; exact (Module.Basis.mk li sp).constr_basis ℝ _ _
    · exact ⟨0, fun h => absurd h hd⟩
  choose L hL using hL
  have hc : ∀ z, ∃ d ∈ facets Φ, z ∈ coneOf r d := fun z => by
    obtain ⟨c, hc, hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨d, hd, hcd⟩ := FUSSCLASS.facet_over hc
    exact ⟨d, hd, FUSSCLASS.cone_sub hcd hz⟩
  choose d hd hz using hc
  have key : ∀ e ∈ facets Φ, ∀ z ∈ coneOf r e, L (d z) z = L e z := fun e he z h => by
    have h1 : z ∈ coneOf r (d z) ∩ coneOf r e := ⟨hz z, h⟩
    rw [hF.2.2.2.1 _ (fmem (hd z)) _ (fmem he)] at h1
    obtain ⟨a, -, h2⟩ := h1
    rw [h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← h2, map_smul, map_smul, hL _ (hd z) v (Finset.mem_inter.1 hv).1, hL e he v (Finset.mem_inter.1 hv).2]
  have S : Heights r Φ H fun z => L (d z) z := by
    refine ⟨hF, hH, fun c hc => ?_, fun v hv => ?_⟩
    · obtain ⟨e, he, hce⟩ := FUSSCLASS.facet_over hc
      exact ⟨L e, fun z h => key e he z (FUSSCLASS.cone_sub hce h)⟩
    · obtain ⟨e, he, hce⟩ := FUSSCLASS.facet_over hv
      have hve := hce (Finset.mem_singleton_self v)
      show L (d (r v)) (r v) = H v
      rw [key e he _ (FANCOUNT.ray_mem hve), hL e he v hve]
  exact ⟨_, S, fun g hg => fun_unique S hg.lin hg.val⟩

end Convex
end FANGAP
