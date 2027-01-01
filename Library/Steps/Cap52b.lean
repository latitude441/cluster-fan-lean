/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Rot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP52B

open F16

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- Proposition 5.2 (b) of the capstone paper, the second clause. -/
def UNIT_CAP52B : Prop :=
  ∀ Q : F18.CoxFactor, ∀ v ∈ verts (cpf Q.cs Q.chi),
    (∀ u ∈ verts (cpf Q.cs Q.chi), (∃ c : ℝ, u.pt = c • v.pt) ↔ ∃ k : ℕ, k < Q.chi.order + 2 ∧ (Rx Q.chi)^[k] v = u) ∧
    ((verts (cpf Q.cs Q.chi)).filter (fun u : CPFVtx Q.B => ∃ c : ℝ, u.pt = c • v.pt)).card = Q.chi.order + 2

end CAP52B

namespace HXCAP52BAux

open F16 F18

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "σ" => F16.CoxeterSystem.geometricRepresentation
local notation "geom" => F16.CoxeterMatrix.geometricForm

theorem rotatedLevel (Q : CoxFactor) {v : CPFVtx Q.B} {i : ℕ}
    (hi : i < Q.chi.order + 2) (ha : v.root ∈ lev Q.chi i) (n : ℕ) :
    ((Rx Q.chi)^[n] v).root ∈ lev Q.chi ((i + 2 * n) % (Q.chi.order + 2)) := by
  rw [F47.OptApi.iterate_rx_root]
  exact F47.Shared.lev_iterate Q.cs Q.chi (F56.Base.levelsL1_47 Q) (by omega) ha n

/-- The quotient counts how often rotation crosses from the top to the bottom levels. -/
theorem rotatedPointByWraps (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (ha : v.root ∈ lev Q.chi i) (n : ℕ) :
    ((Rx Q.chi)^[n] v).pt = (-1 : ℝ) ^ ((i + 2 * n) / (Q.chi.order + 2)) • v.pt := by
  induction n with
  | zero =>
    have hdiv : (i + 2 * 0) / (Q.chi.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
    rw [Function.iterate_zero_apply, hdiv, pow_zero, one_smul]
  | succ n ih =>
    have hL := F56.Base.levelsL1_47 Q
    have htop := F47.HalfApi.top_iff Q.cs Q.chi hL (by omega) ha n
    rw [← F47.OptApi.iterate_rx_root Q.chi v n] at htop
    have hlift := F47.OptApi.rx_lift Q.cs Q.chi hL _ (F56.Base.iterate_rx_mem_verts Q n hv)
    rw [Function.iterate_succ_apply', show i + 2 * (n + 1) = i + 2 * n + 2 by omega]
    by_cases hlow : (i + 2 * n) % (Q.chi.order + 2) + 2 < Q.chi.order + 2
    · have hdiv := F47.HalfApi.div_step_low (by omega) hlow
      rw [hdiv, ← ih]
      have hmem : ((Rx Q.chi)^[n] v).root ∉
          lev Q.chi Q.chi.order ∪ lev Q.chi (Q.chi.order + 1) := by
        intro ht
        have := htop.mp ht
        omega
      have hpt := congrArg CPFVtx.pt (hlift.2 hmem)
      exact hpt
    · have hdiv := F47.HalfApi.div_step_top (by omega)
        (Nat.le_of_not_gt hlow)
      rw [hdiv, pow_succ, mul_neg_one, neg_smul, ← ih]
      have hpt := congrArg CPFVtx.pt (hlift.1 (htop.mpr (by omega)))
      exact hpt

/-- A level starts at the positive black roots or the negative white roots. Its
initial vertex has the same point because the steps to the given level do not wrap. -/
theorem vertexAtInitialLevel (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (ha : v.root ∈ lev Q.chi i) :
    ∃ t : Q.B, i % 2 = (if Q.chi.colour t then 1 else 0) ∧
      ∃ w : CPFVtx Q.B, w ∈ verts (cpf Q.cs Q.chi) ∧
        w.root = (if Q.chi.colour t then simpleRoot t else -simpleRoot t) ∧
        w.pt = v.pt ∧ (Rx Q.chi)^[i / 2] w = v := by
  have hsource : ∃ t : Q.B, i % 2 = (if Q.chi.colour t then 1 else 0) ∧
      (Rphi Q.chi)^[i / 2] (if Q.chi.colour t then simpleRoot t else -simpleRoot t) = v.root := by
    unfold F16.lev at ha
    split_ifs at ha with h
    · obtain ⟨a, ⟨t, ht, rfl⟩, heq⟩ := ha
      exact ⟨t, by simpa [ht] using h, by simpa [ht] using heq⟩
    · obtain ⟨a, ⟨t, ht, rfl⟩, heq⟩ := ha
      exact ⟨t, by simpa [ht] using (show i % 2 = 1 by omega), by simpa [ht] using heq⟩
  obtain ⟨t, hpar, hroot⟩ := hsource
  let a : Q.B →₀ ℝ := if Q.chi.colour t then simpleRoot t else -simpleRoot t
  have haLevel : a ∈ lev Q.chi (i % 2) := by
    cases ht : Q.chi.colour t
    · have h0 : i % 2 = 0 := by simpa [ht] using hpar
      rw [h0, F47.Shared.lev_zero]
      exact ⟨t, ht, by simp [a, ht]⟩
    · have h1 : i % 2 = 1 := by simpa [ht] using hpar
      rw [h1, F47.Shared.lev_one]
      exact ⟨t, ht, by simp [a, ht]⟩
  have haPos : a ∈ (aPos Q.cs : Set (Q.B →₀ ℝ)) :=
    (F56.Base.levelsL1_47 Q).1 _ (by omega) haLevel
  obtain ⟨w, hw, hwv⟩ :=
    (F56.Rot.iterate_rx_isSimpAut Q (i / 2)).1.surjOn (Finset.mem_coe.2 hv)
  have hw' := Finset.mem_coe.1 hw
  have hwroot : w.root = a := by
    apply ((F44.Bridge.rphi_bijOn Q.cs Q.chi).iterate (i / 2)).injOn
      (Finset.mem_coe.2 ((F44.Vert.mem_verts_cpf Q.cs Q.chi w).1 hw').1) haPos
    rw [← F47.OptApi.iterate_rx_root Q.chi w (i / 2), hwv]
    exact hroot.symm
  have hwLevel : w.root ∈ lev Q.chi (i % 2) := by rwa [hwroot]
  have hpt := rotatedPointByWraps Q hw' (by omega) hwLevel (i / 2)
  have hdiv : (i % 2 + 2 * (i / 2)) / (Q.chi.order + 2) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hwv, hdiv, pow_zero, one_smul] at hpt
  exact ⟨t, hpar, w, hw', hwroot, hpt.symm, hwv⟩

theorem initialRootWeight (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, geom Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0) (t : Q.B) :
    ∃ g : Q.G, xv Q.chi (if Q.chi.colour t then simpleRoot t else -simpleRoot t) =
      σ Q.cs g ((1 / 2 : ℝ) • ω t) := by
  cases ht : Q.chi.colour t
  · refine ⟨Q.chi.prod false, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [F44.Bridge.xv_eq_iff]
    have hw := F44.Orth.prod_weight_eq Q.cs Q.chi hω ht
    have hb : σ Q.cs (Q.chi.prod true) (ω t) = ω t :=
      F44.Orth.prod_weight_ne Q.cs Q.chi hω (by simp [ht])
    have hc : σ Q.cs (Q.chi.prod true * Q.chi.prod false)
        (σ Q.cs (Q.chi.prod false) (ω t)) = ω t := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc, F44.Bridge.prod_mul_self,
        mul_one, hb]
    have hsub : ω t - (2 : ℝ) • simpleRoot t - ω t = -((2 : ℝ) • simpleRoot t) := by
      abel
    rw [map_smul, map_smul, hc, hw, ← smul_sub, hsub, smul_neg, smul_smul]
    norm_num
  · refine ⟨1, ?_⟩
    simp only [ite_true, F16.Glue.geometricRepresentation_one_apply]
    rw [F44.Bridge.xv_eq_iff]
    have hb := F44.Orth.prod_weight_eq Q.cs Q.chi hω ht
    have hw : σ Q.cs (Q.chi.prod false) (ω t) = ω t :=
      F44.Orth.prod_weight_ne Q.cs Q.chi hω (by simp [ht])
    rw [map_smul, F16.Glue.geometricRepresentation_mul_apply, hw, hb, ← smul_sub,
      sub_sub_cancel, smul_smul]
    norm_num

/-- The closed chamber identifies both the weight and its scale on a positive ray. -/
theorem matchingWeightRays (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, geom Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {s t : Q.B} {g k : Q.G} {c : ℝ} (hc : 0 < c)
    (heq : σ Q.cs k ((1 / 2 : ℝ) • ω t) = c • σ Q.cs g ((1 / 2 : ℝ) • ω s)) :
    t = s ∧ c = 1 := by
  have hmove : σ Q.cs (k⁻¹ * g) (c • ((1 / 2 : ℝ) • ω s)) =
      (1 / 2 : ℝ) • ω t := by
    rw [F16.Glue.geometricRepresentation_mul_apply, map_smul (σ Q.cs g), ← heq,
      ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
      F16.Glue.geometricRepresentation_one_apply]
  have hchamber (j : Q.B) (d : ℝ) (hd : 0 ≤ d) : d • ω j ∈ F8.closedChamber Q.M := by
    intro l
    change 0 ≤ geom Q.M (simpleRoot l) (d • ω j)
    rw [map_smul, hω]
    split <;> simp [smul_eq_mul, hd]
  have hs : c • ((1 / 2 : ℝ) • ω s) ∈ F8.closedChamber Q.M := by
    rw [smul_smul]
    exact hchamber s _ (by positivity)
  have ht : F8.CoxeterSystem.geometricRepresentation Q.cs (k⁻¹ * g)
      (c • ((1 / 2 : ℝ) • ω s)) ∈ F8.closedChamber Q.M := by
    change σ Q.cs (k⁻¹ * g) (c • ((1 / 2 : ℝ) • ω s)) ∈ _
    rw [hmove]
    exact hchamber t _ (by norm_num)
  have hfixed := F8.eq_of_mem_closedChamber Q.cs hs ht
  change σ Q.cs (k⁻¹ * g) (c • ((1 / 2 : ℝ) • ω s)) = _ at hfixed
  rw [hmove] at hfixed
  have hpair := congrArg (geom Q.M (simpleRoot t)) hfixed
  simp only [map_smul, hω, smul_eq_mul] at hpair
  by_cases hts : t = s
  · refine ⟨hts, ?_⟩
    simp [hts] at hpair
    linarith
  · simp [hts] at hpair

theorem verticesOnMatchingRays (Q : CoxFactor) {v u : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) (hu : u ∈ verts (cpf Q.cs Q.chi))
    {i j : ℕ} (hi : i < Q.chi.order + 2) (hj : j < Q.chi.order + 2)
    (hiv : v.root ∈ lev Q.chi i) (hju : u.root ∈ lev Q.chi j)
    {c : ℝ} (hc : 0 < c) (h : u.pt = c • v.pt) :
    u.pt = v.pt ∧ j % 2 = i % 2 ∧ (j = i → u = v) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨s, his, v₀, hv₀, hvs, hvpt, hsv⟩ := vertexAtInitialLevel Q hv hi hiv
  obtain ⟨t, hjt, u₀, hu₀, hut, hupt, htu⟩ := vertexAtInitialLevel Q hu hj hju
  obtain ⟨g, hg⟩ := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v₀).1 hv₀).2
  obtain ⟨k, hk⟩ := ((F44.Vert.mem_verts_cpf Q.cs Q.chi u₀).1 hu₀).2
  obtain ⟨a, ha⟩ := initialRootWeight Q hω s
  obtain ⟨b, hb⟩ := initialRootWeight Q hω t
  have hpv : v.pt = σ Q.cs (g * a) ((1 / 2 : ℝ) • ω s) := by
    rw [← hvpt, hg, hvs, ha, F16.Glue.geometricRepresentation_mul_apply]
  have hpu : u.pt = σ Q.cs (k * b) ((1 / 2 : ℝ) • ω t) := by
    rw [← hupt, hk, hut, hb, F16.Glue.geometricRepresentation_mul_apply]
  obtain ⟨hts, hc₁⟩ := matchingWeightRays Q hω hc (by simpa only [hpv, hpu] using h)
  have hpt : u.pt = v.pt := by simpa only [hc₁, one_smul] using h
  refine ⟨hpt, hjt.trans (by rw [hts, his]), fun hji => ?_⟩
  have heq : u₀ = v₀ := by
    have hroot : u₀.root = v₀.root := by rw [hut, hvs, hts]
    have hpoint : u₀.pt = v₀.pt := hupt.trans (hpt.trans hvpt.symm)
    cases u₀
    cases v₀
    congr
  rw [← htu, ← hsv, hji, heq]

theorem remainderWithWrapParity {m : ℕ} (hm : 0 < m) (x : ℕ) :
    x % (2 * m) = x % m + m * ((x / m) % 2) := by
  let r := x % m
  let q := x / m
  have hr : r < m := Nat.mod_lt x hm
  have hq : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
  have hx : x = (r + m * (q % 2)) + (2 * m) * (q / 2) := by
    calc
      x = m * q + r := (Nat.div_add_mod x m).symm
      _ = m * (2 * (q / 2) + q % 2) + r := congrArg (fun j => m * j + r) hq.symm
      _ = _ := by ring
  have hlt : r + m * (q % 2) < 2 * m := by
    rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with h | h <;> simp [h] <;> omega
  change x % (2 * m) = r + m * (q % 2)
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- The residue modulo twice the number of levels records the level and the point sign. -/
theorem rotatedSignedLevel (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (ha : v.root ∈ lev Q.chi i) (n : ℕ) :
    let m := Q.chi.order + 2
    let r := (i + 2 * n) % (2 * m)
    ((Rx Q.chi)^[n] v).root ∈ lev Q.chi (r % m) ∧
      ((Rx Q.chi)^[n] v).pt = (if r < m then v.pt else -v.pt) := by
  dsimp only
  let m := Q.chi.order + 2
  let x := i + 2 * n
  let r := x % (2 * m)
  change ((Rx Q.chi)^[n] v).root ∈ lev Q.chi (r % m) ∧
    ((Rx Q.chi)^[n] v).pt = (if r < m then v.pt else -v.pt)
  have hm : 0 < m := by dsimp [m]; omega
  have hr := remainderWithWrapParity hm x
  have hrem : r % m = x % m := by
    change (x % (2 * m)) % m = x % m
    exact Nat.mod_mod_of_dvd x ⟨2, Nat.mul_comm 2 m⟩
  refine ⟨hrem ▸ rotatedLevel Q hi ha n, ?_⟩
  have hx : x % m < m := Nat.mod_lt x hm
  have hp := rotatedPointByWraps Q hv hi ha n
  change _ = (-1 : ℝ) ^ (x / m) • v.pt at hp
  change r = x % m + m * ((x / m) % 2) at hr
  by_cases he : (x / m) % 2 = 0
  · have hlt : r < m := by simpa [he, hr] using hx
    rw [ite_eq_left hlt]
    simpa only [(Nat.even_iff.2 he).neg_one_pow, one_smul] using hp
  · have ho : (x / m) % 2 = 1 := by omega
    have hn : ¬ r < m := by simp [hr, ho]
    rw [ite_eq_right hn]
    simpa only [(Nat.odd_iff.2 ho).neg_one_pow, neg_one_smul] using hp

theorem rotationIndexExists {m i r : ℕ} (hi : i < m) (hr : r < 2 * m)
    (hparity : r % 2 = i % 2) :
    ∃ k < m, (i + 2 * k) % (2 * m) = r := by
  by_cases h : i ≤ r
  · refine ⟨(r - i) / 2, by omega, ?_⟩
    rw [show i + 2 * ((r - i) / 2) = r by omega, Nat.mod_eq_of_lt hr]
  · refine ⟨(r + 2 * m - i) / 2, by omega, ?_⟩
    rw [show i + 2 * ((r + 2 * m - i) / 2) = r + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem distinctRotationIndices (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) {i : ℕ} (hi : i < Q.chi.order + 2)
    (ha : v.root ∈ lev Q.chi i) {k l : ℕ} (hk : k < Q.chi.order + 2)
    (hl : l < Q.chi.order + 2) (heq : (Rx Q.chi)^[k] v = (Rx Q.chi)^[l] v) :
    k = l := by
  let m := Q.chi.order + 2
  let r := (i + 2 * k) % (2 * m)
  let s := (i + 2 * l) % (2 * m)
  have hm : 0 < m := by dsimp [m]; omega
  have hr : r < 2 * m := Nat.mod_lt _ (by omega)
  have hs : s < 2 * m := Nat.mod_lt _ (by omega)
  obtain ⟨hrl, hrp⟩ := rotatedSignedLevel Q hv hi ha k
  obtain ⟨hsl, hsp⟩ := rotatedSignedLevel Q hv hi ha l
  change _ ∈ lev Q.chi (r % m) at hrl
  change _ ∈ lev Q.chi (s % m) at hsl
  change _ = (if r < m then _ else _) at hrp
  change _ = (if s < m then _ else _) at hsp
  have hlev : r % m = s % m := by
    have hrm : r % m < Q.chi.order + 2 := Nat.mod_lt r hm
    have hsm : s % m < Q.chi.order + 2 := Nat.mod_lt s hm
    exact F47.Shared.lev_unique Q.cs Q.chi (F56.Base.levelsL1_47 Q)
      (by omega) (by omega) hrl (by rw [heq]; exact hsl)
  have hneg : v.pt ≠ -v.pt := by
    intro h
    apply F56.Rot.pt_ne_zero Q hv
    apply Finsupp.ext
    intro j
    have hh := congrArg (fun y : Q.B →₀ ℝ => y j) h
    change v.pt j = (-v.pt) j at hh
    simp only [Finsupp.coe_neg, Pi.neg_apply] at hh
    change v.pt j = 0
    linarith
  have hpt : ((Rx Q.chi)^[k] v).pt = ((Rx Q.chi)^[l] v).pt := congrArg CPFVtx.pt heq
  rw [hrp, hsp] at hpt
  have hcode : r = s := by
    rw [F47.HalfApi.mod_of_lt_two_mul hr, F47.HalfApi.mod_of_lt_two_mul hs] at hlev
    by_cases h₁ : r < m <;> by_cases h₂ : s < m <;> simp only [h₁, h₂, ite_true, ite_false] at hlev hpt
    · omega
    · exact (hneg hpt).elim
    · exact (hneg hpt.symm).elim
    · omega
  have hmod : Nat.ModEq (2 * m) (i + 2 * k) (i + 2 * l) := hcode
  exact (Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0)
    (Nat.ModEq.add_left_cancel' i hmod)).eq_of_lt_of_lt hk hl

open Classical in
theorem verticesOnLine (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (∀ u ∈ verts (cpf Q.cs Q.chi), (∃ c : ℝ, u.pt = c • v.pt) ↔
      ∃ k : ℕ, k < Q.chi.order + 2 ∧ (Rx Q.chi)^[k] v = u) ∧
    ((verts (cpf Q.cs Q.chi)).filter (fun u : CPFVtx Q.B => ∃ c : ℝ, u.pt = c • v.pt)).card =
      Q.chi.order + 2 := by
  classical
  let m := Q.chi.order + 2
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨i, ⟨hi₀, hiv⟩, -⟩ := (F56.Base.levelsL1_47 Q).2.1 v.root
    ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  have hi : i < m := by dsimp [m]; omega
  have reach (r : ℕ) (hr : r < 2 * m) (hpar : r % 2 = i % 2) :
      ∃ k < m, ((Rx Q.chi)^[k] v).root ∈ lev Q.chi (r % m) ∧
        ((Rx Q.chi)^[k] v).pt = (if r < m then v.pt else -v.pt) := by
    obtain ⟨k, hk, he⟩ := rotationIndexExists hi hr hpar
    have htrace := rotatedSignedLevel Q hv hi hiv k
    change ((Rx Q.chi)^[k] v).root ∈ lev Q.chi (((i + 2 * k) % (2 * m)) % m) ∧
      ((Rx Q.chi)^[k] v).pt = (if (i + 2 * k) % (2 * m) < m then v.pt else -v.pt) at htrace
    rw [he] at htrace
    exact ⟨k, hk, htrace⟩
  have matchVertex (u : CPFVtx Q.B) (hu : u ∈ verts (cpf Q.cs Q.chi)) {j r : ℕ}
      (hj : j < m) (hju : u.root ∈ lev Q.chi j) (hr : r < 2 * m)
      (hpar : r % 2 = i % 2) (hindex : r % m = j)
      (hpoint : u.pt = (if r < m then v.pt else -v.pt)) :
      ∃ k < m, (Rx Q.chi)^[k] v = u := by
    obtain ⟨k, hk, hkl, hkp⟩ := reach r hr hpar
    rw [hindex] at hkl
    have h : u.pt = (1 : ℝ) • ((Rx Q.chi)^[k] v).pt := by
      rw [one_smul, hkp, hpoint]
    have he := verticesOnMatchingRays Q (F56.Base.iterate_rx_mem_verts Q k hv)
      hu hj hj hkl hju zero_lt_one h
    exact ⟨k, hk, (he.2.2 rfl).symm⟩
  have horbit (u : CPFVtx Q.B) (hu : u ∈ verts (cpf Q.cs Q.chi)) :
      (∃ c : ℝ, u.pt = c • v.pt) ↔ ∃ k < m, (Rx Q.chi)^[k] v = u := by
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨j, ⟨hj₀, hju⟩, -⟩ := (F56.Base.levelsL1_47 Q).2.1 u.root
        ((F44.Vert.mem_verts_cpf Q.cs Q.chi u).1 hu).1
      have hj : j < m := by dsimp [m]; omega
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · let r := m + (i + m) % 2
        have hr₀ : m ≤ r := by dsimp [r]; omega
        have hr : r < 2 * m := by dsimp [r]; omega
        have hpar : r % 2 = i % 2 := by dsimp [r]; omega
        obtain ⟨k, -, hkl, hkp⟩ := reach r hr hpar
        have hkp' : ((Rx Q.chi)^[k] v).pt = -v.pt := by
          simpa only [ite_eq_right (not_lt.mpr hr₀)] using hkp
        have hc' : u.pt = (-c) • ((Rx Q.chi)^[k] v).pt := by
          simpa only [hkp', smul_neg, neg_smul, neg_neg] using hc
        have hrm : r % m < m := Nat.mod_lt r (by omega)
        have he := verticesOnMatchingRays Q (F56.Base.iterate_rx_mem_verts Q k hv)
          hu hrm hj hkl hju (neg_pos.mpr hlt) hc'
        have hsub : r % m = r - m := by
          rw [F47.HalfApi.mod_of_lt_two_mul hr, ite_eq_right (not_lt.mpr hr₀)]
        refine matchVertex u hu hj hju (r := j + m) (by omega) ?_ ?_ ?_
        · have hp := he.2.1
          omega
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · simpa only [hkp', ite_eq_right (show ¬ j + m < m by omega)] using he.1
      · exact (F56.Rot.pt_ne_zero Q hu (by simpa only [zero_smul] using hc)).elim
      · have he := verticesOnMatchingRays Q hv hu hi hj hiv hju hgt hc
        refine matchVertex u hu hj hju (r := j) (by omega) he.2.1
          (Nat.mod_eq_of_lt hj) ?_
        simpa only [ite_eq_left hj] using he.1
    · rintro ⟨k, -, rfl⟩
      rcases F56.Rot.iterate_rx_pt Q k hv with h | h
      · exact ⟨1, by simpa only [one_smul] using h⟩
      · exact ⟨-1, by simpa only [neg_one_smul] using h⟩
  refine ⟨horbit, ?_⟩
  let f : ℕ → CPFVtx Q.B := fun k => (Rx Q.chi)^[k] v
  have hs : (verts (cpf Q.cs Q.chi)).filter (fun u : CPFVtx Q.B => ∃ c : ℝ, u.pt = c • v.pt) =
      (Finset.range m).image f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hu, h⟩
      exact (horbit u hu).mp h
    · rintro ⟨k, hk, rfl⟩
      have hu : f k ∈ verts (cpf Q.cs Q.chi) := F56.Base.iterate_rx_mem_verts Q k hv
      exact ⟨hu, (horbit (f k) hu).mpr ⟨k, hk, rfl⟩⟩
  have hinj : Set.InjOn f (Finset.range m : Set ℕ) := by
    intro k hk l hl he
    exact distinctRotationIndices Q hv hi hiv
      (Finset.mem_range.mp (Finset.mem_coe.mp hk)) (Finset.mem_range.mp (Finset.mem_coe.mp hl)) he
  rw [hs, Finset.card_image_of_injOn hinj, Finset.card_range]

end HXCAP52BAux

theorem CAP52B.unitProof_CAP52B : CAP52B.UNIT_CAP52B := by
  intro Q v hv
  exact HXCAP52BAux.verticesOnLine Q hv
