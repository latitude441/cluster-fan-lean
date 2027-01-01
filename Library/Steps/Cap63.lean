/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Rot
public import Library.StepsTwo.Cvlayer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP63

open F16

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- `Lambda_Y(d, w)` for a line `Y`: the number of vertices with vector in `Y` fixed by `d w`, minus one. -/
noncomputable def lamY (Q : F18.CoxFactor) (d : Refl) (w : Q.G) (Y : Submodule ℝ (Q.B →₀ ℝ)) : ℤ :=
  (((verts (cpf Q.cs Q.chi)).filter fun v => v.pt ∈ Y ∧ Tmap Q.chi d w v = v).card : ℤ) - 1

/-- Lemma 6.3 of the capstone paper. -/
def UNIT_CAP63 : Prop :=
  ∀ Q : F18.CoxFactor, ∀ Y : Submodule ℝ (Q.B →₀ ℝ),
    Module.finrank ℝ Y = 1 →
    (letI : Fintype Q.G := Fintype.ofFinite Q.G; letI : DecidableEq Q.G := Classical.decEq Q.G; P2T1.IsFlat Q.cs Y) →
    ∀ w : Q.G, Y.map (CoxeterSystem.geometricRepresentation Q.cs w) = Y →
      lamY Q Refl.S w Y = -lamY Q Refl.SR w Y ∧
      (Odd Q.chi.order → lamY Q Refl.S w Y = 0 ∧ lamY Q Refl.SR w Y = 0) ∧
      (Even Q.chi.order → (lamY Q Refl.S w Y = 1 ∧ lamY Q Refl.SR w Y = -1) ∨ (lamY Q Refl.S w Y = -1 ∧ lamY Q Refl.SR w Y = 1))

end CAP63

namespace HXCAP63Aux

open F16 F18 F56 Function

attribute [local instance] F16.CPFVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

local notation "σ" => F16.CoxeterSystem.geometricRepresentation
local notation "geom" => F16.CoxeterMatrix.geometricForm

private theorem rotatedLevel (Q : CoxFactor) {v : CPFVtx Q.B} {i : ℕ}
    (hi : i < Q.chi.order + 2) (ha : v.root ∈ lev Q.chi i) (n : ℕ) :
    ((Rx Q.chi)^[n] v).root ∈ lev Q.chi ((i + 2 * n) % (Q.chi.order + 2)) := by
  rw [F47.OptApi.iterate_rx_root]
  exact F47.Shared.lev_iterate Q.cs Q.chi (F56.Base.levelsL1_47 Q) (by omega) ha n

/-- The quotient counts how often rotation crosses from the top to the bottom levels. -/
private theorem rotatedPointByWraps (Q : CoxFactor) {v : CPFVtx Q.B}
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
private theorem vertexAtInitialLevel (Q : CoxFactor) {v : CPFVtx Q.B}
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

private theorem initialRootWeight (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ}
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
private theorem matchingWeightRays (Q : CoxFactor) {ω : Q.B → Q.B →₀ ℝ}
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

private theorem verticesOnMatchingRays (Q : CoxFactor) {v u : CPFVtx Q.B}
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

private theorem remainderWithWrapParity {m : ℕ} (hm : 0 < m) (x : ℕ) :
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
private theorem rotatedSignedLevel (Q : CoxFactor) {v : CPFVtx Q.B}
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

private theorem rotationIndexExists {m i r : ℕ} (hi : i < m) (hr : r < 2 * m)
    (hparity : r % 2 = i % 2) :
    ∃ k < m, (i + 2 * k) % (2 * m) = r := by
  by_cases h : i ≤ r
  · refine ⟨(r - i) / 2, by omega, ?_⟩
    rw [show i + 2 * ((r - i) / 2) = r by omega, Nat.mod_eq_of_lt hr]
  · refine ⟨(r + 2 * m - i) / 2, by omega, ?_⟩
    rw [show i + 2 * ((r + 2 * m - i) / 2) = r + 2 * m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private theorem distinctRotationIndices (Q : CoxFactor) {v : CPFVtx Q.B}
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

private theorem vertexIndexOnLine (Q : CoxFactor) {v u : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) (hu : u ∈ verts (cpf Q.cs Q.chi))
    (h : ∃ c : ℝ, u.pt = c • v.pt) :
    ∃ k < Q.chi.order + 2, (Rx Q.chi)^[k] v = u := by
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
  obtain ⟨c, hc⟩ := h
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

private theorem fullRotation (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : (Rx Q.chi)^[Q.chi.order + 2] v = v := by
  have hL := Base.levelsL1_47 Q
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  obtain ⟨i, ⟨hi, hai⟩, _⟩ := hL.2.1 v.root ha
  have hr := (F47.rot_order_gamma Q.cs Q.chi hL).1 v.root ha
  rw [← F47.OptApi.iterate_rx_root Q.chi v] at hr
  have hp := rotatedPointByWraps Q hv (by omega) hai (Q.chi.order + 2)
  have hq : (i + 2 * (Q.chi.order + 2)) / (Q.chi.order + 2) = 2 := by
    rw [Nat.mul_comm 2 (Q.chi.order + 2),
      Nat.add_mul_div_left _ _ (by omega : 0 < Q.chi.order + 2),
      Nat.div_eq_of_lt (by omega : i < Q.chi.order + 2), zero_add]
  rw [hq, neg_one_sq, one_smul] at hp
  have hroot := congrArg (fun a => CPFVtx.mk a (((Rx Q.chi)^[Q.chi.order + 2] v).pt)) hr
  have hpoint := congrArg (CPFVtx.mk v.root) hp
  exact hroot.trans hpoint

section Flat

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation Q.cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm Q.M

/-- A negative simple label gives a nonzero scalar multiple of a translated fundamental weight. -/
private theorem negative_simple_point (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) (i : Q.B) :
    ∃ (b : Q.G) (a : ℝ), a ≠ 0 ∧ xv Q.chi (-simpleRoot i) = a • ρ b (weights i) := by
  cases hi : Q.chi.colour i
  · exact ⟨Q.chi.prod false, 1 / 2, by norm_num,
      F20.VecApi.xv_negSimple_white Q.cs (F44.Bridge.to20 Q.chi) weights hw i hi⟩
  · refine ⟨1, -(1 / 2), by norm_num, ?_⟩
    rw [Glue.geometricRepresentation_one_apply, neg_smul]
    exact F20.VecApi.xv_negSimple_black Q.cs (F44.Bridge.to20 Q.chi) weights hw i hi

/-- Every translated weight line has a vertex with a negative simple label. -/
private theorem weight_line_has_vertex (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) (i : Q.B) (u : Q.G) :
    ∃ v ∈ verts (cpf Q.cs Q.chi), Submodule.span ℝ {v.pt} = Submodule.span ℝ {ρ u (weights i)} := by
  obtain ⟨b, a, ha, hx⟩ := negative_simple_point Q weights hw i
  let g := u * b⁻¹
  refine ⟨⟨-simpleRoot i, ρ g (xv Q.chi (-simpleRoot i))⟩,
    F44.Vert.mk_mem_verts Q.cs Q.chi (F44.Vert.neg_simpleRoot_mem_aPos Q.cs i) g, ?_⟩
  change Submodule.span ℝ {ρ g (xv Q.chi (-simpleRoot i))} = _
  rw [hx, map_smul, ← Glue.geometricRepresentation_mul_apply, show g * b = u by simp [g]]
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) _

/-- A nonzero point of a flat determines a weight line contained in the flat. -/
private theorem flat_contains_weight_line [Fintype Q.G] [DecidableEq Q.G] (weights : Q.B → V)
    (hw : F9.IsFundamentalWeights Q.M weights) {L : Submodule ℝ V} (hflat : P2T1.IsFlat Q.cs L)
    {x : V} (hx : x ∈ L) (hx0 : x ≠ 0) :
    ∃ (i : Q.B) (u : Q.G), ρ u (weights i) ∈ L ∧ ρ u (weights i) ≠ 0 := by
  obtain ⟨u, hchamber⟩ := F9.Glue.exists_mem_closedChamber Q.cs x
  obtain ⟨i, hi⟩ : ∃ i, Bf (simpleRoot i) (ρ u x) ≠ 0 := by
    by_contra! hz
    have hzero := F9.EO.eq_zero_of_form_eq_zero Q.cs hz
    exact hx0 (Glue.geometricRepresentation_apply_injective Q.cs u (hzero.trans (map_zero (ρ u)).symm))
  have hle : F9.parabolic Q.cs (F9.wallIndices Q.M (ρ u x)) ≤
      F9.parabolic Q.cs ({i} : Set Q.B)ᶜ := by
    apply (F9.Glue.parabolic_le_iff Q.cs).2
    intro j hj
    apply F9.Glue.simple_mem_parabolic Q.cs
    change j ≠ i
    intro hij
    subst j
    exact hi hj
  refine ⟨i, u⁻¹, ?_, ?_⟩
  · obtain ⟨A, -, rfl⟩ := hflat
    simp only [Submodule.mem_iInf] at hx ⊢
    intro t ht
    have htx : ρ t x = x := by
      simpa only [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        sub_eq_zero] using hx t ht
    have hfix : ρ (u * t * u⁻¹) (ρ u x) = ρ u x := by
      simp only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply, htx]
    have hpar := (F9.Glue.fix_iff_mem_parabolic Q.cs hchamber _).1 hfix
    have hwfix := (F9.Glue.fixer_fundamentalWeights Q.cs hw ({i} : Set Q.B) _).2
      (hle hpar) i (by simp)
    change ρ (u * t * u⁻¹) (weights i) = weights i at hwfix
    rw [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    apply Glue.geometricRepresentation_apply_injective Q.cs u
    simpa only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_apply_inv_apply]
      using hwfix
  · intro hzero
    have hz : weights i = 0 :=
      Glue.geometricRepresentation_apply_injective Q.cs u⁻¹ (hzero.trans (map_zero (ρ u⁻¹)).symm)
    have h := hw i i
    simp [hz] at h

private theorem flatHasVertex (Y : Submodule ℝ V) (hdim : Module.finrank ℝ Y = 1)
    (hflat : letI : Fintype Q.G := Fintype.ofFinite Q.G
             letI : DecidableEq Q.G := Classical.decEq Q.G
             P2T1.IsFlat Q.cs Y) :
    ∃ v ∈ verts (cpf Q.cs Q.chi), Y = Submodule.span ℝ {v.pt} := by
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let : DecidableEq Q.G := Classical.decEq Q.G
  obtain ⟨weights, hw⟩ := F9.Glue.exists_isFundamentalWeights Q.cs
  have hY : Y ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hdim
    exact Nat.zero_ne_one hdim
  obtain ⟨x, hx, hx0⟩ := Y.ne_bot_iff.mp hY
  obtain ⟨i, u, hu, hu0⟩ := flat_contains_weight_line Q weights hw hflat hx hx0
  obtain ⟨v, hv, hvline⟩ := weight_line_has_vertex Q weights hw i u
  exact ⟨v, hv, (eq_span_singleton_of_mem_of_finrank_eq_one hdim hu hu0).trans hvline.symm⟩

end Flat

private theorem cardDoubleStep {m c j : ℕ} (hm : 0 < m) (hc : c < m) (hj : j ≤ 1) :
    ((Finset.range m).filter fun k => (2 * k + j) % m = c).card =
      if m % 2 = 1 then 1 else if c % 2 = j then 2 else 0 := by
  have hmem (k : ℕ) : k ∈ (Finset.range m).filter (fun k => (2 * k + j) % m = c) ↔
      k < m ∧ (2 * k + j = c ∨ 2 * k + j = c + m) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hk => ?_
    rw [F47.HalfApi.mod_of_lt_two_mul (show 2 * k + j < 2 * m by omega)]
    split_ifs <;> omega
  by_cases ho : m % 2 = 1
  · rw [ite_eq_left ho, Finset.card_eq_one]
    by_cases he : c % 2 = j
    · refine ⟨c / 2, ?_⟩
      ext k
      rw [hmem, Finset.mem_singleton]
      omega
    · refine ⟨(c + m) / 2, ?_⟩
      ext k
      rw [hmem, Finset.mem_singleton]
      omega
  · rw [ite_eq_right ho]
    by_cases he : c % 2 = j
    · rw [ite_eq_left he, Finset.card_eq_two]
      refine ⟨c / 2, (c + m) / 2, by omega, ?_⟩
      ext k
      simp only [hmem, Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [ite_eq_right he, Finset.card_eq_zero]
      ext k
      simp only [hmem, Finset.notMem_empty, iff_false]
      omega

private theorem lineLambdas (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ))
    {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) (hY : Y = Submodule.span ℝ {v.pt})
    (w : Q.G) (hw : Y.map (σ Q.cs w) = Y) :
    CAP63.lamY Q Refl.S w Y = -CAP63.lamY Q Refl.SR w Y ∧
      (Odd Q.chi.order → CAP63.lamY Q Refl.S w Y = 0 ∧ CAP63.lamY Q Refl.SR w Y = 0) ∧
      (Even Q.chi.order → (CAP63.lamY Q Refl.S w Y = 1 ∧ CAP63.lamY Q Refl.SR w Y = -1) ∨
        (CAP63.lamY Q Refl.S w Y = -1 ∧ CAP63.lamY Q Refl.SR w Y = 1)) := by
  classical
  let m := Q.chi.order + 2
  let X := verts (cpf Q.cs Q.chi)
  let r := Rx Q.chi
  let s := Tmap Q.chi Refl.S w
  let f : ℕ → CPFVtx Q.B := fun k => r^[k] v
  have hm : 0 < m := by dsimp [m]; omega
  have hfVert (k : ℕ) : f k ∈ X := Base.iterate_rx_mem_verts Q k hv
  have hfSucc (k : ℕ) : f (k + 1) = r (f k) := Function.iterate_succ_apply' r k v
  have hvY : v.pt ∈ Y := by
    rw [hY]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hfY (k : ℕ) : (f k).pt ∈ Y := by
    change ((Rx Q.chi)^[k] v).pt ∈ Y
    rcases Rot.iterate_rx_pt Q k hv with hp | hp
    · rw [hp]
      exact hvY
    · rw [hp]
      exact Y.neg_mem hvY
  have hfSurj (u : CPFVtx Q.B) (hu : u ∈ X) (hy : u.pt ∈ Y) : ∃ k < m, f k = u := by
    rw [hY] at hy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    exact vertexIndexOnLine Q hv hu ⟨a, ha.symm⟩
  obtain ⟨i, ⟨hi, hvi⟩, -⟩ := (Base.levelsL1_47 Q).2.1 v.root
    ((F44.Vert.mem_verts_cpf Q.cs Q.chi v).1 hv).1
  have hfInj {k l : ℕ} (hk : k < m) (hl : l < m) (h : f k = f l) : k = l :=
    distinctRotationIndices Q hv (by omega) hvi hk hl h
  have hperiod : IsPeriodicPt r m v := fullRotation Q hv
  have hmod (n : ℕ) : f (n % m) = f n := hperiod.iterate_mod_apply n

  have hsVert (u : CPFVtx Q.B) (hu : u ∈ X) : s u ∈ X :=
    Base.fx_mem_verts Q Refl.S (Base.act_mem_verts Q w hu)
  have hsY : (s v).pt ∈ Y := by
    have hact : (act Q.cs w v).pt ∈ Y := by
      rw [← hw]
      exact Submodule.mem_map.mpr ⟨v.pt, hvY, rfl⟩
    change (Sx Q.chi (act Q.cs w v)).pt ∈ Y
    rw [F44.sx_eq Q.cs Q.chi _ (Base.act_mem_verts Q w hv)]
    dsimp only
    split_ifs
    · exact hact
    · exact Y.neg_mem hact
  obtain ⟨c, hc, hseed⟩ := hfSurj (s v) (hsVert v hv) hsY

  -- The relation R S R = S follows from the two reflection involutions.
  -- Commutation of R with w gives the same relation with S w.
  have hreverse₁ (u : CPFVtx Q.B) (hu : u ∈ X) : r (s (r u)) = s u := by
    let a := act Q.cs w u
    have ha : a ∈ X := Base.act_mem_verts Q w hu
    have h₁ : Sx Q.chi (r (Sx Q.chi (r a))) = a := Base.fx_fx Q Refl.SR ha
    have h₂ : r (Sx Q.chi (r a)) ∈ X :=
      Base.rx_mem_verts Q (Base.fx_mem_verts Q Refl.S (Base.rx_mem_verts Q ha))
    have h₃ : Sx Q.chi (Sx Q.chi (r (Sx Q.chi (r a)))) = r (Sx Q.chi (r a)) :=
      Base.fx_fx Q Refl.S h₂
    rw [h₁] at h₃
    change Rx Q.chi (Sx Q.chi (act Q.cs w (Rx Q.chi u))) = Sx Q.chi a
    rw [← Rot.rx_act Q w hu]
    exact h₃.symm
  have hreverse (k : ℕ) : r^[k] (s (f k)) = s v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hfSucc, Function.iterate_succ_apply, hreverse₁ _ (hfVert k)]
      exact ih
  have hfixed (k j : ℕ) : s (f (k + j)) = f k ↔ (2 * k + j) % m = c := by
    have hl : r^[k + j] (s (f (k + j))) = f c := (hreverse (k + j)).trans hseed.symm
    have hr : r^[k + j] (f k) = f (2 * k + j) := by
      change r^[k + j] (r^[k] v) = r^[2 * k + j] v
      rw [← Function.iterate_add_apply, show k + j + k = 2 * k + j by omega]
    constructor
    · intro heq
      have hh : f ((2 * k + j) % m) = f c := by
        rw [hmod, ← hr, ← heq]
        exact hl
      exact hfInj (Nat.mod_lt _ hm) hc hh
    · intro heq
      have hh : r^[k + j] (s (f (k + j))) = r^[k + j] (f k) := by
        rw [hl, hr, ← hmod (2 * k + j), heq]
      exact (Rot.iterate_rx_isSimpAut Q (k + j)).1.injOn
        (Finset.mem_coe.2 (hsVert _ (hfVert _))) (Finset.mem_coe.2 (hfVert _)) hh

  have hcount (d : Refl) (j : ℕ) (hj : j ≤ 1)
      (hspec : ∀ k : ℕ, Tmap Q.chi d w (f k) = s (f (k + j))) :
      (X.filter fun u => u.pt ∈ Y ∧ Tmap Q.chi d w u = u).card =
        if m % 2 = 1 then 1 else if c % 2 = j then 2 else 0 := by
    rw [← cardDoubleStep hm hc hj]
    symm
    refine Finset.card_nbij f ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfVert k, hfY k, (hspec k).trans ((hfixed k j).2 hk')⟩)
    · intro k hk l hl hkl
      exact hfInj (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).1) hkl
    · intro u hu
      obtain ⟨hu₁, hu₂, hu₃⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨k, hk, rfl⟩ := hfSurj u hu₁ hu₂
      have heq := (hspec k).symm.trans hu₃
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩), rfl⟩
      exact (hfixed k j).1 heq
  have hS := hcount Refl.S 0 (by decide) (by intro k; rw [Nat.add_zero])
  have hSR := hcount Refl.SR 1 (by decide) (by
    intro k
    rw [hfSucc]
    change Sx Q.chi (Rx Q.chi (act Q.cs w (f k))) =
      Sx Q.chi (act Q.cs w (Rx Q.chi (f k)))
    rw [Rot.rx_act Q w (hfVert k)])
  change ((verts (cpf Q.cs Q.chi)).filter fun u => u.pt ∈ Y ∧ Tmap Q.chi Refl.S w u = u).card =
    (if m % 2 = 1 then 1 else if c % 2 = 0 then 2 else 0) at hS
  change ((verts (cpf Q.cs Q.chi)).filter fun u => u.pt ∈ Y ∧ Tmap Q.chi Refl.SR w u = u).card =
    (if m % 2 = 1 then 1 else if c % 2 = 1 then 2 else 0) at hSR
  unfold CAP63.lamY
  rw [hS, hSR]
  by_cases ho : m % 2 = 1
  · have hn : ¬ Even Q.chi.order := by
      rw [Nat.even_iff]
      dsimp [m] at ho
      omega
    norm_num [ho, hn]
  · have hn : ¬ Odd Q.chi.order := by
      rw [Nat.odd_iff]
      dsimp [m] at ho
      omega
    rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h
    · have h' : c % 2 ≠ 1 := by omega
      norm_num [ho, hn, h, h']
    · have h' : c % 2 ≠ 0 := by omega
      norm_num [ho, hn, h, h']

end HXCAP63Aux

theorem CAP63.unitProof_CAP63 : CAP63.UNIT_CAP63 := by
  intro Q Y hdim hflat w hw
  obtain ⟨v, hv, hY⟩ := HXCAP63Aux.flatHasVertex Q Y hdim hflat
  exact HXCAP63Aux.lineLambdas Q Y hv hY w hw
