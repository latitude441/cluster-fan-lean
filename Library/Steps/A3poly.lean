/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3polymain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # The headline: for type `A_3` and every `m ≥ 2` the Fuss fan is the fan of the faces of a convex polytope -/

namespace A3POLY

open F1 F16 F74 FUSSNP
open FUSSRED (Cop)
open ROTCM (rotL)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Last
variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs)

local notation "Z4" => ZMod (3 + 1)
local notation "V" => (Fin 3 →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Vx" => FUSS.FussVtx (Fin 3)

/-- the interval of the heights in terms of the angle `π/(8m+4)` -/
theorem dat {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (h1 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < b)
    (h2 : b * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2) : Dat m (tt m) b := by
  have h4 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
  have h8 : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
  have e : (m : ℝ) * Real.pi / (4 * m + 2) = Real.pi / 4 - tt m := by unfold tt; field_simp; ring
  have e2 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) = √2 * Real.cos (tt m) := by
    rw [e, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [e2] at h1 h2
  refine ⟨by exact_mod_cast hm, ?_, h1, ?_⟩
  · unfold tt; push_cast; field_simp; ring
  · have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc h9.le
    nlinarith

/-- each vector `ζ^k g ω_i` is the vector of a phase and a set of letters -/
theorem zv_ws (m : ℕ) (k : ℤ) (g : W) (i : Fin 3) : ∃ S : Finset (ZMod (3 + 1)), S.card = (i : ℕ) + 1 ∧ zv cs m k g i = rotL (Fin 3) (ag m k) (ws cs χ S, 0) := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, FUSSPL.IsPl χ (t, i) := by
    cases h : χ.colour i
    · exact ⟨0, by unfold FUSSPL.IsPl; rw [h]; rfl⟩
    · exact ⟨1, by unfold FUSSPL.IsPl; rw [h]; rfl⟩
  obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ p3 (g * (FUSSPL.Fw χ t)⁻¹)
  refine ⟨(FUSSFIX.Ar cs χ p3 (t, i)).image σ, (FUSSFIX.Ar_prop cs χ p3 (t, i) σ).2.2, ?_⟩
  unfold zv ws
  rw [← FUSSFIX.act_wS cs χ p3 hσ, ← FUSSFIX.lv_arc cs χ p3 ht]
  unfold FUSSPL.lv
  rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]; rfl

/-- each set of letters is the vector of a group element and a fundamental weight -/
theorem ws_zv (m : ℕ) (k : ℤ) {S : Finset (ZMod (3 + 1))} {i : Fin 3} (hS : S.card = (i : ℕ) + 1) : ∃ g : W, rotL (Fin 3) (ag m k) (ws cs χ S, 0) = zv cs m k g i := by
  obtain ⟨T, hT, hz⟩ := zv_ws cs χ m k 1 i
  obtain ⟨σ, h1, -⟩ := two_sets (A := T) (B := ∅) (S := S) (T := ∅) (by rw [hT, hS]) rfl (by simp)
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ p3 σ
  refine ⟨w, ?_⟩
  have h2 : ws cs χ S = ρ w (ws cs χ T) := by rw [← h1]; exact (FUSSFIX.act_wS cs χ p3 hw T).symm
  have h3 : ws cs χ T = TWM.fundW (CoxeterMatrix.A 3) i := by
    unfold zv at hz
    rw [F16.Glue.geometricRepresentation_one_apply] at hz
    have := congrArg (rotL (Fin 3) (-(ag m k))) hz
    rw [show (k : ℝ) * (Real.pi / (4 * m + 2)) = ag m k from rfl, ← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel, ROTCM.rotL_apply, ROTCM.rotL_apply] at this
    have := congrArg Prod.fst this
    simpa using this.symm
  rw [h2, h3]; rfl

theorem hgt_hh {b : ℝ} {S : Finset Z4} {i : Fin 3} (hS : S.card = (i : ℕ) + 1) : hgt b i = hh b S := by
  unfold hgt hh
  exact if_congr ⟨fun h => by rw [hS, h]; rfl, fun h => Fin.ext (by rw [hS] at h; simp only [Fin.val_one]; omega)⟩ rfl rfl

/-- each vector `ζ^k g ω_i` is the ray of a vertex of the fan, with the height `hgt b i` -/
theorem all_rays {m : ℕ} (hm : 2 ≤ m) {vt : ℤ × (Fin 3 →₀ ℝ) → (Fin 3 →₀ ℝ) → FUSS.FussVtx (Fin 3)} (hV : FUSSFAN.Mdl cs χ m vt) (b : ℝ) (k : ℤ) (g : W) (i : Fin 3) :
    ∃ a ∈ VS cs χ m, rays χ m a = zv cs m k g i ∧ Ht cs χ m b a = hgt b i := by
  obtain ⟨S, hS, hz⟩ := zv_ws cs χ m k g i
  obtain ⟨g1, g2⟩ := card_pp (x := (0, i)) hS
  obtain ⟨x, c, j, h1, h2, h3⟩ := phases cs χ (m := m) S g1 g2 k
  obtain ⟨q1, q2, q3⟩ := cpl_prop (β := b) g1 g2 j
  obtain ⟨g', hg'⟩ := Is_ex cs χ h1 h2
  obtain ⟨v, hv⟩ : ∃ v, v = vt (pl cs χ x) (ρ g' (FUSSP1.lw χ (pl cs χ x))) := ⟨_, rfl⟩
  have hI : Is cs χ vt v x (FUSSFIX.cpl j S) := ⟨h1, h2, g', hv, hg'⟩
  have hr := Is_ray cs χ hV hI c
  refine ⟨⟨c, v⟩, (mem_VS cs χ).2 (Is_vert cs χ hm hV hI), ?_, by rw [Ht_eq cs χ q1 q2 hr, q3, hgt_hh hS]⟩
  rw [hr, hz, h3]
  have e3 : ag m (k - j * (4 * m + 2)) = ag m k - j * Real.pi := by
    unfold ag
    have : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp
  rw [e3, ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi]
  by_cases hj : Even j
  · rw [FUSSFIX.cpl_even hj, hj.neg_one_zpow, one_mul, one_mul]
  · rw [FUSSFIX.cpl_odd hj, (Int.not_even_iff_odd.1 hj).neg_one_zpow, ws_compl]; simp

/-- **Type `A_3`, every level `m ≥ 2`, heights `(1, b, 1)`: the Fuss fan is the fan of the faces of a convex polytope.**

*What is stated.* Let `W` be a finite Coxeter group of type `A_3`, with either colouring `χ`, let `m ≥ 2`, `L = 4m + 2`, `ζ = exp(πi/L)`, `θ = mπ/L`, and let `Φ` be the m-fold
cluster fan `X(W, m)` of the library (`FUSSNP.IsClusterFan`, with the rays `FUSSNP.rays`). For each `b` with `sin θ + cos θ < b` and `b (sin θ + cos θ) < 2` there is a function `f`
on `V ⊗ ℂ = V × V` that is linear on each cone of `Φ`, strictly convex on `Φ`, and has the value `1`, `b`, `1` at all vectors `ζ^k g ω_1`, `ζ^k g ω_2`, `ζ^k g ω_3`. The set of the
vectors `ζ^k g ω_i / f_i` is finite; `f ≤ 1` is its convex hull `P`; the maximal cones of `Φ` are the cones over the faces of `P`; each of these vectors is an extreme point of `P`;
and `Φ` is the normal fan of the set of the linear functions `L` with `L (ζ^k g ω_i) ≤ f_i`. The value `b = √2` is in the interval.

*Hand proof.* Write a weight as the sum over a set `S` of the four letters (1, 2 or 3 letters), so the rays are `ζ^k v_S`, and `ζ^(k+L) v_S = ζ^k v_(S^c)`. Let `L` be a linear function
with `L ≤ f_i` at all these vectors. For each `S` the numbers `L (ζ^k v_S)` are a wave in `k`; if it takes its bound `h` at `k₀`, the bounds at `k₀ ± 1` give, with `t = π/(2L)`,
`h cos(2xt + t) ≤ cos t · L (ζ^(k₀ ± x) v_S) ≤ h cos(2xt - t)` for `0 ≤ 2xt ≤ π` (`wave_bd`). From this and `v_S + v_T = v_(S ∩ T) + v_(S ∪ T)`: if `L` takes its bound at
`ζ^k v_S` and `ζ^l v_T`, then up to half turns the sets are nested and `|l - k| ≤ m · | |T| - |S| | + 1`, or `S`, `T` are two crossing sets of two letters and `l - k = 2m + 1` (`tab`).
(Equal sets: the upper wave bound. Two different sets of one letter, or of three letters: the sum at a middle phase is at least `√2 / cos t > b`. Crossing sets of two letters: it is at least
`b √2 / cos t > 2`. Not nested up to half turns: the sum is at least `b - tan t > 1`. One letter in a set of two: `m` steps behind the tight phase of the pair the difference is
more than `1`.) For two vertices of one copy the parity of the times removes the `+ 1`, and this is the pair rule of `CPF^(m)(A_3)`; so the tight vertices of one copy are a face
(`FUSSFIX.letter_model`), with at most 3 elements. For vertices of different copies choose lifts with `0 ≤ t' - t < L`; the table says that the arcs of the two places have
the same relative position as `S` and `T`, and that `t' - t ≤ 4` or the pairing of the places is `0`; so the vertices are linked (`tight_link`). If the tight vectors span, there are 6 of them,
3 in each copy, and they are a maximal cone of `Φ` (`tight_mem`). The rest holds for each complete fan (`criterion`, `extreme`): for each `z` a function `L` with the largest value at
`z` can be moved until its tight vectors span; then they are a cone of `Φ` that contains `z`; `f z` is this largest value.

*Fidelity.* This is Theorem 5.3 of the geometry paper, with the interval of
heights. Differences: (1) `m ≥ 2` (at `m = 1` the library has the doubled cluster fan in another form, and its case `A_3` is Theorem 9.18 of an earlier version, Theorem 6.2 of the geometry paper);
(2) the fan is `X(W, m)` itself, not the fan of the file `FUSSFANAB`; (3) the converse, that the heights of each strictly convex invariant function are in this interval, is not stated;
(4) `ω_i` is the vector with `2 (α_i, ω_j) = δ_ij` for roots of length 1; another scale of the weights changes `f` by a positive factor; (5) "0 is an interior point of `P`" is not a clause of its
own: it follows from `f z ≤ 1 ↔ z ∈ P`, because `f` has a finite value at each vector. No hypothesis, no cited theorem. -/
def UNIT_A3POLY : Prop :=
  ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ Φ, IsClusterFan cs χ m Φ →
    (∀ b : ℝ, Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < b →
      b * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2 →
      ∃ f : (Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ) → ℝ, LinearOnFan (rays χ m) Φ f ∧ StrictlyConvexOnFan (rays χ m) Φ f ∧
        (∀ (k : ℤ) (g : W) (i : Fin 3), f (zv cs m k g i) = hgt b i) ∧
        {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}.Finite ∧
        (∀ z, f z ≤ 1 ↔ z ∈ convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}) ∧
        IsFaceFan (rays χ m) Φ (convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}) ∧
        (∀ (k : ℤ) (g : W) (i : Fin 3), (hgt b i)⁻¹ • zv cs m k g i ∈ (convexHull ℝ {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i}).extremePoints ℝ) ∧
        IsNormalFan (rays χ m) Φ {L | ∀ (k : ℤ) (g : W) (i : Fin 3), L (zv cs m k g i) ≤ hgt b i}) ∧
    (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) < √2 ∧
      √2 * (Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2))) < 2)

set_option maxHeartbeats 4000000 in
/-- The proof of `UNIT_A3POLY`; the hand proof is in the comment of the statement. -/
theorem unitProof_A3POLY : UNIT_A3POLY := by
  intro W _ _ cs χ m hm Φ hΦ
  constructor
  · intro b hb1 hb2
    obtain ⟨vt, hV, rfl⟩ := hΦ
    have P := dat (by omega) hb1 hb2
    have hF : IsCompleteFan (⊤ : Submodule ℝ ((Fin 3 →₀ ℝ) × (Fin 3 →₀ ℝ))) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (xi_fuss irr3 hV hm).1.1
    have hm1 : 1 ≤ m := by omega
    have hhpos : ∀ S : Finset Z4, 0 < hh b S := fun S => by unfold hh; split_ifs; exacts [P.bpos, one_pos]
    have hHpos : ∀ a ∈ VS cs χ m, 0 < Ht cs χ m b a := fun a _ => by unfold Ht; split_ifs; exacts [P.bpos, one_pos]
    -- vertices give vectors, and all vectors come from vertices
    have fwd : ∀ a ∈ VS cs χ m, ∃ (k : ℤ) (g : W) (i : Fin 3), rays χ m a = zv cs m k g i ∧ Ht cs χ m b a = hgt b i := by
      rintro ⟨c, v⟩ ha
      obtain ⟨x, S, h, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 ha) 0
      obtain ⟨g1, g2⟩ := card_pp h.2.1
      obtain ⟨g, hg⟩ := ws_zv cs χ m (m * x.1 + if c then 1 else 0) h.2.1
      exact ⟨_, g, x.2, (Is_ray cs χ hV h c).trans hg, by rw [Ht_eq cs χ g1 g2 (Is_ray cs χ hV h c), hgt_hh h.2.1]⟩
    have bwd := all_rays cs χ hm hV b
    have hset : (fun a => (Ht cs χ m b a)⁻¹ • rays χ m a) '' (VS cs χ m : Set (Cop Bool Vx)) = {z | ∃ (k : ℤ) (g : W) (i : Fin 3), z = (hgt b i)⁻¹ • zv cs m k g i} := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨k, g, i, h1, h2⟩ := fwd a ha
        exact ⟨k, g, i, by dsimp only; rw [h1, h2]⟩
      · rintro ⟨k, g, i, rfl⟩
        obtain ⟨a, ha, h1, h2⟩ := bwd k g i
        exact ⟨a, ha, by dsimp only; rw [h1, h2]⟩
    have hlow : {L | Low (rays χ m) (VS cs χ m) (Ht cs χ m b) L} = {L | ∀ (k : ℤ) (g : W) (i : Fin 3), L (zv cs m k g i) ≤ hgt b i} := by
      ext L
      constructor
      · intro h k g i
        obtain ⟨a, ha, h1, h2⟩ := bwd k g i
        rw [← h1, ← h2]; exact h a ha
      · intro h a ha
        obtain ⟨k, g, i, h1, h2⟩ := fwd a ha
        rw [h1, h2]; exact h k g i
    have hsing : ∀ a ∈ VS cs χ m, {a} ∈ FUSSFAN.Xi cs χ m vt := fun a ha => by
      obtain ⟨c, v⟩ := a
      have h1 : ({v} : Finset Vx) ∈ P1OF.cpfL cs χ m := by
        obtain ⟨x, S, ⟨h1, -, g, h2, -⟩, -⟩ := Is_win cs χ hm hV ((mem_VS cs χ).1 ha) 0
        change v = _ at h2
        have := hV.win {pl cs χ x} x.1 g (fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact ⟨(isPl_pl cs χ x).2 h1, le_rfl, by have := FUSSP1.per_pos cs χ m; change x.1 < _; linarith⟩)
          (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
        rwa [Finset.image_singleton, ← h2] at this
      have := (FUSSFAN.halves cs χ irr3 hV hm1 c {v}).2 h1
      rwa [Finset.image_singleton] at this
    obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := criterion hF (VS := VS cs χ m) (H := Ht cs χ m b) (fun c hc a ha => by
        obtain ⟨A, A', ⟨h1, h2, -⟩, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
        rw [mem_VS]
        rcases FUSSFAN.mem_cc.1 (h3 ha) with ⟨-, h⟩ | ⟨-, h⟩
        · exact FUSSFAN.fa_vert cs χ irr3 hV hm1 h1.1 h
        · exact FUSSFAN.fa_vert cs χ irr3 hV hm1 h2.1 h)
      ⟨(simpleRoot 0, 0), fun h => by
        have := DFunLike.congr_fun (congrArg Prod.fst h) 0
        simp [simpleRoot] at this⟩
      hHpos (fun L hL hs => tight_mem cs χ hm hV P hL hs) hsing
    rw [hset] at f4 f5
    rw [hlow] at f6
    refine ⟨f, f1, f2, fun k g i => ?_, ?_, f4, f5, fun k g i => ?_, f6⟩
    · obtain ⟨a, ha, h1, h2⟩ := bwd k g i
      rw [← h1, ← h2]; exact f3 a ha
    · rw [← hset]; exact (Finset.finite_toSet _).image _
    · obtain ⟨a, ha, h1, h2⟩ := bwd k g i
      rw [← h1, ← h2]; exact extreme hF f1 f2 f4 (hsing a ha) (hHpos a ha) (f3 a ha)
  · have h4 : (4 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h8 : (8 * (m : ℝ) + 4) ≠ 0 := by positivity
    have e : (m : ℝ) * Real.pi / (4 * m + 2) = Real.pi / 4 - tt m := by unfold tt; field_simp; ring
    have e2 : Real.sin (m * Real.pi / (4 * m + 2)) + Real.cos (m * Real.pi / (4 * m + 2)) = √2 * Real.cos (tt m) := by
      rw [e, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
    have h0 : 0 < tt m := by unfold tt; positivity
    have h1 : tt m ≤ Real.pi / 4 := by unfold tt; gcongr; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : Real.cos (tt m) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith [Real.pi_pos]) h0
      rwa [Real.cos_zero] at this
    have h9 : (0 : ℝ) < √2 := by positivity
    have h10 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [e2]
    constructor
    · nlinarith
    · rw [← mul_assoc, h10]; linarith

/-- **The fan of type `A_3` is polytopal at each level `m ≥ 2`**, in the words of the library: the m-fold cluster fan exists, it has a strictly convex function, it is a face fan and a normal
fan, and it does not have the property `NotPolytopal` that the library proves for rank at least 3 and Coxeter number more than 4.

*Hand proof.* Take `b = √2` in `UNIT_A3POLY`. *Fidelity.* The sentence "for m ≥ 2 the fan of type A3 is polytopal"; for the polytope see `UNIT_A3POLY`. -/
theorem a3_polytopal (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Φ, IsClusterFan cs χ m Φ ∧ (∃ f, LinearOnFan (rays χ m) Φ f ∧ StrictlyConvexOnFan (rays χ m) Φ f) ∧ (∃ P, IsFaceFan (rays χ m) Φ P) ∧ (∃ P, IsNormalFan (rays χ m) Φ P) ∧
      ¬ NotPolytopal (rays χ m) Φ := by
  obtain ⟨Φ, hΦ, -⟩ := ((unitProof_FUSSNP (Fin 3) W (CoxeterMatrix.A 3) cs irr3 χ).2 m hm).1
  obtain ⟨h1, h2, h3⟩ := unitProof_A3POLY W cs χ m hm Φ hΦ
  obtain ⟨f, f1, f2, -, -, -, f5, -, f6⟩ := h1 (√2) h2 h3
  exact ⟨Φ, hΦ, ⟨f, f1, f2⟩, ⟨_, f5⟩, ⟨_, f6⟩, fun h => h.2.1 ⟨f, f1, f2⟩⟩

end Last
end A3POLY
