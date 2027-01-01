/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.PrintRows
public import Library.Steps.PrintCut
public import Library.Steps.PrintChar
public import Library.Steps.FanTimes
public import Library.Steps.Mlweak

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The matrices for `Up` and `Dn` on the index set of the places

Source: "Cluster parking functions and the doubled cluster fan", proof of Theorems 4.10 and 4.11, the paragraph "Matrices for Up and Dn" and the linear forms
`Λ₁`, `Λ₂` of the paragraph "Two row vectors". The index set `𝒳` is the disjoint union of the sets `X_s` modulo the shift; here it is the set of the pairs `(s, x)`
with `0 ≤ s < L` and `x ∈ X_s`, one pair for each class.
-/

namespace PRINTLAW

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE VIII11C

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.deprecated false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 1 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "SH" => FUSSPL.shk χ st m
local notation "LL" => per χ m
local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)} {G K : ℤ × B → ℤ × B → ℝ}

/-! ### the two models of the cut spaces -/

theorem mem_Wn {C : Set (ℤ × B)} {s : ℤ} {a : ℤ × B} : a ∈ VIII11M.Wn χ m C s ↔ a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + LL - 1 := VIII11M.mem_Wn χ

theorem tb_tl (hG : VIII11M.IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) : Tl χ m C b (VIII11M.tb χ m C G b) := by
  have e : VIII11M.Lp χ m = LL := rfl
  refine ⟨?_, ?_⟩
  · unfold VIII11M.tb
    refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ?_)
    obtain ⟨h1, h2, h3⟩ := (mem_Wn cs χ).1 ha
    rw [e] at h2 h3
    exact ⟨h1, by omega, by omega⟩
  · unfold VIII11M.tb
    rw [map_sum, MLWEAK.dd_dv, hG b hb]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Rh_single, one_smul, MLWEAK.dd_dv]

include hM hω in
theorem tb_th (H : Lk χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) : VIII11M.tb χ m C G b = θ (Finsupp.single b 1) :=
  tl_uniq cs χ hM hω H.mC.1 (tb_tl cs χ hG hb) (H.t1 b)

theorem asp_as (C : Set (ℤ × B)) (S : Set ℤ) : VIII11M.Asp C S = As C fun t => t ∈ S := by
  unfold VIII11M.Asp As
  rw [Finsupp.supported_eq_span_single]
  congr 1; ext v; constructor
  · rintro ⟨a, h1, h2, rfl⟩; exact ⟨a, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨a, h1, h2, rfl⟩

include hM hω in
theorem bsp_bs (hC : Comp χ ω st m C) (hG : VIII11M.IsG χ m C D G) (S : Set ℤ) : VIII11M.Bsp χ m C D G S = Bs χ m C D fun t => t ∈ S := by
  unfold VIII11M.Bsp Bs
  congr 1; ext v; constructor
  · rintro ⟨b, h1, h2, rfl⟩; exact ⟨b, h1, h2, tb_tl cs χ hG h1⟩
  · rintro ⟨b, h1, h2, h3⟩; exact ⟨b, h1, h2, tl_uniq cs χ hM hω hC h3 (tb_tl cs χ hG h1)⟩

include hM hω in
theorem cut_eq (hC : Comp χ ω st m C) (hG : VIII11M.IsG χ m C D G) (s : ℤ) : VIII11M.Cut χ m C D G s = Cut χ m C D s := by
  unfold VIII11M.Cut Cut
  rw [asp_as, bsp_bs cs χ hM hω hC hG]; rfl

include hM hω in
theorem pr_eq (hC : Comp χ ω st m C) (hG : VIII11M.IsG χ m C D G) (s : ℤ) (w w' : (ℤ × B) →₀ ℝ) : VIII11M.IsPr χ m C D G s w w' ↔ Prj χ m C D s w w' := by
  unfold VIII11M.IsPr Prj
  rw [cut_eq cs χ hM hω hC hG, asp_as, bsp_bs cs χ hM hω hC hG]; rfl

include hM hω in
theorem kap (H : Lk χ ω st m C D θ κ) (hK : VIII11M.IsK χ m C D K) {a : ℤ × B} (ha : a ∈ C) :
    κ (Finsupp.single a 1) = ∑ b ∈ VIII11M.Wn χ m D a.1, K b a • Finsupp.single b 1 := by
  refine win_inj cs χ hM hω H.mD.1 (t := a.1) (H.k1 a).1 ?_ ?_
  · refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    obtain ⟨h1, h2, h3⟩ := (mem_Wn cs χ).1 hb
    exact sg_mem h1 ⟨h2, h3⟩ 1
  · rw [(H.k1 a).2, map_sum, MLWEAK.dd_dv, hK a ha]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, Rh_single, one_smul, MLWEAK.dd_dv]

include hM hω in
/-- the two expansions are inverse to each other, in the model of the file `Viii11m` -/
theorem inv_of (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) (hK : VIII11M.IsK χ m C D K) :
    PRINTCHAR.KInv χ m C D G K ∧ PRINTCHAR.GInv χ m C D G K := by
  constructor
  · intro a ha
    have h := H.tk0 (Finsupp.single a 1) (sg_mem ha trivial 1)
    rw [← h, kap cs χ hM hω H.toLk hK ha, map_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, tb_th cs χ hM hω H.toLk hG ((mem_Wn cs χ).1 hb).1]
  · intro b hb
    have h := H.kt0 (Finsupp.single b 1) (sg_mem hb trivial 1)
    rw [← h, ← tb_th cs χ hM hω H.toLk hG hb]
    unfold VIII11M.tb
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, kap cs χ hM hω H.toLk hK ((mem_Wn cs χ).1 ha).1]

/-! ### the vectors `p(e_x)` -/

include hM hω hm in
theorem cut_inj (H : PRINTCUT.Lk1 χ ω st m C D θ κ) {s : ℤ} {w w' : (ℤ × B) →₀ ℝ} (h : w ∈ Cut χ m C D s) (h' : w' ∈ Cut χ m C D s) (e : Rh χ w = Rh χ w') : w = w' := by
  have hL := PRINTCUT.per_ge1 cs χ hM hm
  have h1 := ((H.cut cs χ hM hω hm).1 h).1
  have h2 := ((H.cut cs χ hM hω hm).1 h').1
  exact win_inj cs χ hM hω H.mC.1 (t := s - hh) (As_mono (fun t h => ⟨h.1, by omega⟩) h1) (As_mono (fun t h => ⟨h.1, by omega⟩) h2) e

open Classical in
/-- the class of `d_x ∈ 𝒱_s` in `𝒱`, for `x ∈ X_s` -/
noncomputable def Px (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (x : ℤ × B) : VIII11M.CutQ χ st m C D G :=
  if h : ∃ w : VIII11M.Cut χ m C D G s, Rh χ (w : (ℤ × B) →₀ ℝ) = dd χ x then VIII11M.cc χ st m C D G s h.choose else 0

include hM hω hm in
theorem Px_eq (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {s : ℤ} {x : ℤ × B} (w : VIII11M.Cut χ m C D G s) (hw : Rh χ (w : (ℤ × B) →₀ ℝ) = dd χ x) :
    Px cs χ st m C D G s x = VIII11M.cc χ st m C D G s w := by
  have h : ∃ w : VIII11M.Cut χ m C D G s, Rh χ (w : (ℤ × B) →₀ ℝ) = dd χ x := ⟨w, hw⟩
  unfold Px
  rw [dif_pos h]
  congr 1
  apply Subtype.ext
  have e := cut_eq cs χ hM hω H.mC.1 hG s
  refine cut_inj cs χ hM hω hm H (s := s) ?_ ?_ (h.choose_spec.trans hw.symm)
  · rw [← e]; exact h.choose.2
  · rw [← e]; exact w.2

include hM hω in
theorem Px_ex (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) :
    ∃ w : VIII11M.Cut χ m C D G s, Rh χ (w : (ℤ × B) →₀ ℝ) = dd χ x := by
  obtain ⟨w, hw, e⟩ := H.xv s x hx
  exact ⟨⟨w, by rw [cut_eq cs χ hM hω H.mC.1 hG]; exact hw⟩, e⟩

include hM hω hm in
theorem cc_sum (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {s : ℤ} (w : VIII11M.Cut χ m C D G s) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ)
    (hZ : ∀ z ∈ Z, e z ≠ 0 → Xm χ ω m C D s z) (hw : Rh χ (w : (ℤ × B) →₀ ℝ) = ∑ z ∈ Z, e z • dd χ z) :
    VIII11M.cc χ st m C D G s w = ∑ z ∈ Z, e z • Px cs χ st m C D G s z := by
  classical
  have hf : ∀ z : ℤ × B, ∃ f : VIII11M.Cut χ m C D G s, z ∈ Z → e z ≠ 0 → Rh χ (f : (ℤ × B) →₀ ℝ) = dd χ z := fun z => by
    by_cases h : z ∈ Z ∧ e z ≠ 0
    · obtain ⟨f, hf⟩ := Px_ex cs χ hM hω H hG (hZ z h.1 h.2); exact ⟨f, fun _ _ => hf⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hf
  have ec := cut_eq cs χ hM hω H.mC.1 hG s
  have : w = ∑ z ∈ Z, e z • f z := by
    apply Subtype.ext
    refine cut_inj cs χ hM hω hm H (s := s) (by rw [← ec]; exact w.2) (by rw [← ec]; exact (∑ z ∈ Z, e z • f z).2) ?_
    rw [hw, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Submodule.coe_smul, map_smul]
    by_cases h : e z = 0
    · rw [h, zero_smul, zero_smul]
    · rw [hf z hz h]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_smul]
  by_cases h : e z = 0
  · rw [h, zero_smul, zero_smul]
  · rw [Px_eq cs χ hM hω hm H hG (f z) (hf z hz h)]

/-! ### the matrix entries -/

theorem win_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {Z T : Finset (ℤ × B)} (h : Z ⊆ T) (e : ℤ × B → ℝ) (F : ℤ × B → E) :
    ∑ z ∈ T, (if z ∈ Z then e z else 0) • F z = ∑ z ∈ Z, e z • F z := by
  rw [← Finset.sum_subset h fun z _ hz => by rw [if_neg hz, zero_smul]]
  exact Finset.sum_congr rfl fun z hz => by rw [if_pos hz]

variable {p : B → ℝ} (hp : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p)

include hp in
/-- the forms `Λ₁` and `Λ₂`: a linear form with the values `ρ_z sin (π (t_z - r) / h)` on the roots -/
theorem lam (r : ℤ) : ∃ L : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ x, Pl χ x → L (dd χ x) = p x.2 * Real.sin (((x.1 : ℝ) - r) * (Real.pi / (χ.order : ℝ))) := by
  refine form cs χ hp (fun t => Real.sin (((t : ℝ) - r) * (Real.pi / (χ.order : ℝ)))) fun t => ?_
  have e1 : (((t - 1 : ℤ) : ℝ) - r) * (Real.pi / (χ.order : ℝ)) = ((t : ℝ) - r) * (Real.pi / (χ.order : ℝ)) - Real.pi / (χ.order : ℝ) := by push_cast; ring
  have e2 : (((t + 1 : ℤ) : ℝ) - r) * (Real.pi / (χ.order : ℝ)) = ((t : ℝ) - r) * (Real.pi / (χ.order : ℝ)) + Real.pi / (χ.order : ℝ) := by push_cast; ring
  rw [e1, e2, Real.sin_sub, Real.sin_add]; ring

include hM hω hst hm hp in
/-- the column of `x ∈ X_s` of the matrix of `Up` -/
theorem up_col (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {U : Module.End ℝ (VIII11M.CutQ χ st m C D G)} (hU : VIII11M.IsUpp χ st m C D G U)
    {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) :
    ∃ c : ℤ × B → ℝ, (∀ z, 0 ≤ c z) ∧ (∀ z, c z ≠ 0 → Xm χ ω m C D (s + 1) z ∧ z.1 ≤ x.1) ∧
      U (Px cs χ st m C D G s x) = ∑ z ∈ Win χ (s + 1), c z • Px cs χ st m C D G (s + 1) z ∧
      ∑ z ∈ Win χ (s + 1), c z * (p z.2 * Real.sin (((z.1 : ℝ) - s) * (Real.pi / (χ.order : ℝ)))) = p x.2 * Real.sin (((x.1 : ℝ) - s) * (Real.pi / (χ.order : ℝ))) := by
  classical
  obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (upm χ ω D s (dd χ x))
  have hcan : Can χ ω s (upm χ ω D s (dd χ x)) Z e := hZ
  have hZX : ∀ z ∈ Z, Xm χ ω m C D (s + 1) z ∧ z.1 ≤ x.1 := by
    rcases eq_or_lt_of_le hx.1.2.1 with h | h
    · have h0 := ((PRINTCUT.X3 cs χ hM hω hst hm H.mC H.mD hx).1 h.symm).2
      have he : Z = ∅ := by
        have h1 : Can χ ω s (upm χ ω D s (dd χ x)) ∅ e := by
          rw [h0]; exact ⟨⟨fun x h => absurd h (Finset.notMem_empty x), fun x h => absurd h (Finset.notMem_empty x)⟩, fun x h => absurd h (Finset.notMem_empty x), by simp⟩
        exact (unique B W M cs hM χ ω hω s _ _ _ _ _ hcan h1).1
      rw [he]; exact fun z hz => absurd hz (Finset.notMem_empty z)
    · intro z hz
      exact ⟨((PRINTCUT.up_x cs χ hM hω hst hm H.mC H.mD H.l hx (by omega)).2.2 Z e hcan).2 z hz |>.1,
        (FANTIMES.up_t cs χ hM hω (fun y hy => (H.mD.1.1 y hy).1) hx.1.1 (by omega) hx.1.2.2 hcan z hz).2⟩
  have hsub : Z ⊆ Win χ (s + 1) := fun z hz => (mem_Win cs χ).2 (hZX z hz).1.1
  refine ⟨fun z => if z ∈ Z then e z else 0, fun z => ?_, fun z hz => ?_, ?_, ?_⟩
  · dsimp only; split_ifs with h; exacts [(hZ.2.1 z h).le, le_rfl]
  · by_cases h : z ∈ Z
    · exact hZX z h
    · exact absurd (if_neg h) hz
  · rw [win_sum hsub]
    obtain ⟨w, hw⟩ := Px_ex cs χ hM hω H hG hx
    have ec := cut_eq cs χ hM hω H.mC.1 hG
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := PRINTCUT.ops cs χ hM hω hst hm H (s := s) (w := w) (by rw [← ec]; exact w.2)
    rw [Px_eq cs χ hM hω hm H hG w hw, hU s w ⟨u, by rw [ec]; exact hu.1⟩ ((pr_eq cs χ hM hω H.mC.1 hG _ _ _).2 hu)]
    refine cc_sum cs χ hM hω hm H hG _ Z e (fun z hz _ => (hZX z hz).1) ?_
    change Rh χ u = _
    rw [hu', hw]; exact hZ.2.2
  · obtain ⟨L, hL⟩ := lam cs χ hp s
    have h1 : L (upm χ ω D s (dd χ x)) = L (dd χ x) := by
      unfold upm
      rw [map_add, map_sum, Finset.sum_eq_zero, add_zero]
      intro j _
      split_ifs with h
      · rw [map_smul, hL _ (H.mD.1.1 _ h).1]; simp
      · rw [map_zero]
    rw [hL x hx.1.1, hZ.2.2, map_sum] at h1
    rw [← h1]
    have := win_sum (E := ℝ) hsub e fun z => p z.2 * Real.sin (((z.1 : ℝ) - s) * (Real.pi / (χ.order : ℝ)))
    simp only [smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun z hz => by rw [map_smul, hL z (hZX z hz).1.1.1, smul_eq_mul]

include hM hω hst hm hp in
/-- the column of `x ∈ X_s` of the matrix of `Dn` -/
theorem dn_col (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {U : Module.End ℝ (VIII11M.CutQ χ st m C D G)} (hU : VIII11M.IsDnn χ st m C D G U)
    {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) :
    ∃ c : ℤ × B → ℝ, (∀ z, 0 ≤ c z) ∧ (∀ z, c z ≠ 0 → Xm χ ω m C D (s - 1) z ∧ x.1 ≤ z.1) ∧
      U (Px cs χ st m C D G s x) = ∑ z ∈ Win χ (s - 1), c z • Px cs χ st m C D G (s - 1) z ∧
      ∑ z ∈ Win χ (s - 1), c z * (p z.2 * Real.sin (((z.1 : ℝ) - (s - 1 : ℤ)) * (Real.pi / (χ.order : ℝ)))) = p x.2 * Real.sin (((x.1 : ℝ) - (s - 1 : ℤ)) * (Real.pi / (χ.order : ℝ))) := by
  classical
  obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (dnm χ ω C s (dd χ x))
  have hcan : Can χ ω s (dnm χ ω C s (dd χ x)) Z e := hZ
  have hZX : ∀ z ∈ Z, Xm χ ω m C D (s - 1) z ∧ x.1 ≤ z.1 := by
    rcases eq_or_lt_of_le hx.1.2.2 with h | h
    · have h0 := ((PRINTCUT.X3 cs χ hM hω hst hm H.mC H.mD hx).2 h).2
      have he : Z = ∅ := by
        have h1 : Can χ ω s (dnm χ ω C s (dd χ x)) ∅ e := by
          rw [h0]; exact ⟨⟨fun x h => absurd h (Finset.notMem_empty x), fun x h => absurd h (Finset.notMem_empty x)⟩, fun x h => absurd h (Finset.notMem_empty x), by simp⟩
        exact (unique B W M cs hM χ ω hω s _ _ _ _ _ hcan h1).1
      rw [he]; exact fun z hz => absurd hz (Finset.notMem_empty z)
    · intro z hz
      exact ⟨(PRINTCUT.dn_x cs χ hM hω hst hm H.mC H.mD H.l hx (by omega)).2.2 Z e hcan z hz,
        (FANTIMES.dn_t cs χ hM hω (fun y hy => (H.mC.1.1 y hy).1) hx.1.1 hx.1.2.1 (by omega) hcan z hz).1⟩
  have hsub : Z ⊆ Win χ (s - 1) := fun z hz => (mem_Win cs χ).2 (hZX z hz).1.1
  refine ⟨fun z => if z ∈ Z then e z else 0, fun z => ?_, fun z hz => ?_, ?_, ?_⟩
  · dsimp only; split_ifs with h; exacts [(hZ.2.1 z h).le, le_rfl]
  · by_cases h : z ∈ Z
    · exact hZX z h
    · exact absurd (if_neg h) hz
  · rw [win_sum hsub]
    obtain ⟨w, hw⟩ := Px_ex cs χ hM hω H hG hx
    have ec := cut_eq cs χ hM hω H.mC.1 hG
    obtain ⟨-, u, hu, hu'⟩ := PRINTCUT.ops cs χ hM hω hst hm H (s := s) (w := w) (by rw [← ec]; exact w.2)
    rw [Px_eq cs χ hM hω hm H hG w hw, hU s w ⟨u, by rw [ec]; exact hu.1⟩ ((pr_eq cs χ hM hω H.mC.1 hG _ _ _).2 hu)]
    refine cc_sum cs χ hM hω hm H hG _ Z e (fun z hz _ => (hZX z hz).1) ?_
    change Rh χ u = _
    rw [hu', hw]; exact hZ.2.2
  · obtain ⟨L, hL⟩ := lam cs χ hp (s - 1)
    have h1 : L (dnm χ ω C s (dd χ x)) = L (dd χ x) := by
      unfold dnm
      rw [map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      intro j _
      split_ifs with h
      · rw [map_smul, hL _ (H.mC.1.1 _ h).1]; simp
      · rw [map_zero]
    rw [hL x hx.1.1, hZ.2.2, map_sum] at h1
    rw [← h1]
    have := win_sum (E := ℝ) hsub e fun z => p z.2 * Real.sin (((z.1 : ℝ) - (s - 1 : ℤ)) * (Real.pi / (χ.order : ℝ)))
    simp only [smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun z hz => by rw [map_smul, hL z (hZX z hz).1.1.1, smul_eq_mul]

/-! ### the shift -/

theorem shk_plus (k : ℤ) (x : ℤ × B) : SH k (x.1 + 2, x.2) = ((SH k x).1 + 2, (SH k x).2) := by
  unfold FUSSPL.shk; exact Prod.ext (by simp only; ring) rfl

include hM hω hst in
/-- the shift carries `X_s` to `X_{s + kL}` -/
theorem Xm_sh (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) {s : ℤ} {x : ℤ × B} (k : ℤ) (hx : Xm χ ω m C D s x) : Xm χ ω m C D (s + k * LL) (SH k x) := by
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  have back : ∀ a, a = SH k (SH (-k) a) := fun a => by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
  have t0 : ∀ a, (SH (-k) a).1 = a.1 - k * LL := fun a => by rw [shk_fst]; ring
  refine ⟨⟨shk_pl cs χ hM hω hst p1 k, by rw [shk_fst]; omega, by rw [shk_fst]; omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_⟩
  · rw [back a, shk_bk cs χ hM hω hst]; exact x1 _ ((hC.1 a ha).2 (-k)) (by rw [t0]; omega) (by rw [t0]; omega)
  · have e : (a.1 + 2, a.2) = SH k ((SH (-k) a).1 + 2, (SH (-k) a).2) := by rw [shk_plus, ← back]
    rw [e, shk_bk cs χ hM hω hst]; exact x2 _ ((hC.1 a ha).2 (-k)) (by rw [t0]; omega) (by rw [t0]; omega)
  · rw [back a, shk_bk cs χ hM hω hst]; exact x3 _ ((hD.1 a ha).2 (-k)) (by rw [t0]; omega) (by rw [t0]; omega)
  · rw [back a, shk_bk cs χ hM hω hst]; exact x4 _ ((hD.1 a ha).2 (-k)) (by rw [t0]; omega) (by rw [t0]; omega)

local notation "sH" => VIII11M.shH χ st m

theorem shH_s (a : ℤ × B) (r : ℝ) : sH (Finsupp.single a r) = Finsupp.single (SH 1 a) r := by
  unfold VIII11M.shH; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

include hM hω hst in
theorem Rh_sh : ∃ r : ℝ, ∀ w : (ℤ × B) →₀ ℝ, Rh χ (sH w) = r • ρ (gam χ) (Rh χ w) := by
  obtain ⟨r, -, -, h⟩ := ll_L (m := m) cs χ hM hω hst
  refine ⟨r, fun w => ?_⟩
  have : (Rh χ ∘ₗ sH) = (r • (ρ (gam χ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))) ∘ₗ Rh χ := by
    refine Finsupp.lhom_ext fun a t => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, shH_s, Rh_single, Rh_single, h, LinearMap.smul_apply, map_smul, smul_comm]
  exact LinearMap.congr_fun this w

theorem As_sh (hC : ∀ x ∈ C, SH 1 x ∈ C) {I J : ℤ → Prop} (hIJ : ∀ t, I t → J (t + LL)) {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) : sH w ∈ As C J := by
  refine lin_mem fun a ha => ?_
  obtain ⟨h1, h2⟩ := mem_As.1 hw a ha
  rw [shH_s]
  exact sg_mem (hC a h1) (by have := hIJ _ h2; rwa [shk_fst, one_mul]) 1

include hM hω hst in
theorem Cut_sh (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) {s : ℤ} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ Cut χ m C D s) : sH w ∈ Cut χ m C D (s + LL) := by
  obtain ⟨r, hr⟩ := Rh_sh (m := m) cs χ hM hω hst
  refine ⟨As_sh cs χ (fun x hx => (hC.1 x hx).2 1) (fun t h => by omega) hw.1, ?_⟩
  have : Bs χ m C D (fun t => s ≤ t) ≤ (Bs χ m C D fun t => s + LL ≤ t).comap sH := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨b, h1, h2, h3⟩
    refine Submodule.subset_span ⟨SH 1 b, (hD.1 b h1).2 1, by rw [shk_fst]; omega, ?_, ?_⟩
    · have h4 : v ∈ As C fun t => 0 ≤ b.1 - t ∧ b.1 - t ≤ LL - 1 := h3.1
      have h5 := As_sh cs χ (J := fun t => 0 ≤ (SH 1 b).1 - t ∧ (SH 1 b).1 - t ≤ LL - 1) (fun x hx => (hC.1 x hx).2 1) (fun t h => by rw [shk_fst]; omega) h4
      exact h5
    · rw [hr, h3.2]
      have h6 := hr (Finsupp.single b 1)
      rw [shH_s, Rh_single, Rh_single, one_smul, one_smul] at h6
      exact h6.symm
  exact this hw.2

include hM hω hst hm in
theorem Px_sh1 (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) :
    Px cs χ st m C D G (s + LL) (SH 1 x) = Px cs χ st m C D G s x := by
  obtain ⟨w, hw⟩ := Px_ex cs χ hM hω H hG hx
  obtain ⟨r, hr⟩ := Rh_sh (m := m) cs χ hM hω hst
  have ec := cut_eq cs χ hM hω H.mC.1 hG
  have h1 : sH w ∈ VIII11M.Cut χ m C D G (s + LL) := by rw [ec]; exact Cut_sh cs χ hM hω hst H.mC.1 H.mD.1 (by rw [← ec]; exact w.2)
  have h2 : Rh χ (sH w) = dd χ (SH 1 x) := by
    have h6 := hr (Finsupp.single x 1)
    rw [shH_s, Rh_single, Rh_single, one_smul, one_smul] at h6
    rw [hr, hw, h6]
  rw [Px_eq cs χ hM hω hm H hG ⟨_, h1⟩ h2, Px_eq cs χ hM hω hm H hG w hw]
  exact VIII11M.qc_rel rfl

include hM hω hst hm in
theorem Px_shn (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) (n : ℕ) : ∀ {s : ℤ} {x : ℤ × B}, Xm χ ω m C D s x →
    Px cs χ st m C D G (s + n * LL) (SH n x) = Px cs χ st m C D G s x := by
  induction n with
  | zero => intro s x _; rw [Nat.cast_zero, zero_mul, add_zero, shk_zero]
  | succ n ih =>
    intro s x hx
    have h1 := Px_sh1 cs χ hM hω hst hm H hG (Xm_sh cs χ hM hω hst H.mC.1 H.mD.1 n hx)
    rw [ih hx, shk_shk cs χ hst] at h1
    rw [← h1]
    congr 1
    · push_cast; ring
    · congr 1; push_cast; ring

include hM hω hst hm in
theorem Px_sh (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) (k : ℤ) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) :
    Px cs χ st m C D G (s + k * LL) (SH k x) = Px cs χ st m C D G s x := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact Px_shn cs χ hM hω hst hm H hG n hx
  · have h1 := Px_shn cs χ hM hω hst hm H hG n (Xm_sh cs χ hM hω hst H.mC.1 H.mD.1 (-n) hx)
    rw [shk_shk cs χ hst, add_neg_cancel, shk_zero] at h1
    rw [← h1]; congr 1; ring

/-! ### the index set -/

/-- the index set `𝒳`: the pairs `(s, x)` with `0 ≤ s < L` and `x ∈ X_s` -/
abbrev Ix (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Type := {i : ℤ × (ℤ × B) // 0 ≤ i.1 ∧ i.1 < per χ m ∧ Xm χ ω m C D i.1 i.2}

noncomputable instance : Fintype (Ix cs χ ω m C D) := by
  classical
  have : Finite (Ix cs χ ω m C D) := by
    refine Finite.of_injective (β := (Finset.Icc (0 : ℤ) LL ×ˢ (Finset.Icc (0 : ℤ) (LL + hh) ×ˢ (Finset.univ : Finset B)) : Finset (ℤ × ℤ × B)))
      (fun i => ⟨i.1, ?_⟩) ?_
    · obtain ⟨h1, h2, h3⟩ := i.2
      have h4 := h3.1.2
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
      exact ⟨⟨h1, h2.le⟩, by omega, by omega⟩
    · intro i j h
      exact Subtype.ext (congrArg (fun z => z.1) h)
  exact Fintype.ofFinite _

include hM hω hst in
/-- a sum over the index set with the wrap-around of the frame `t` -/
theorem sum_Ix (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) {E : Type*} [AddCommGroup E] [Module ℝ E] (F : ℤ → ℤ × B → E)
    (hF : ∀ (k s : ℤ) (x : ℤ × B), Xm χ ω m C D s x → F (s + k * LL) (SH k x) = F s x) (t : ℤ) (c : ℤ × B → ℝ) (hc : ∀ z, c z ≠ 0 → Xm χ ω m C D t z) :
    ∑ i : Ix cs χ ω m C D, (if i.1.1 = t % LL then c (SH (t / LL) i.1.2) else 0) • F i.1.1 i.1.2 = ∑ z ∈ Win χ t, c z • F t z := by
  classical
  have hL := per_pos cs χ (m := m)
  have ht : t % LL + t / LL * LL = t := by have := Int.emod_add_mul_ediv t LL; linarith
  have back : ∀ a, SH (t / LL) (SH (-(t / LL)) a) = a := fun a => by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
  have back' : ∀ a, SH (-(t / LL)) (SH (t / LL) a) = a := fun a => by rw [shk_shk cs χ hst, neg_add_cancel, shk_zero]
  have hX : ∀ z, Xm χ ω m C D t z → Xm χ ω m C D (t % LL) (SH (-(t / LL)) z) := fun z hz => by
    have := Xm_sh cs χ hM hω hst hC hD (-(t / LL)) hz
    rwa [show t + -(t / LL) * LL = t % LL by linarith] at this
  symm
  refine Finset.sum_bij_ne_zero (fun z _ hz => ⟨(t % LL, SH (-(t / LL)) z), Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL, hX z (hc z fun h => hz (by rw [h, zero_smul]))⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ h
    have h1 := congrArg (fun i : Ix cs χ ω m C D => SH (t / LL) i.1.2) h
    simpa only [back] using h1
  · intro i _ hi
    have h1 : i.1.1 = t % LL := by by_contra h; exact hi (by rw [if_neg h, zero_smul])
    rw [if_pos h1] at hi
    have h2 : c (SH (t / LL) i.1.2) ≠ 0 := fun h => hi (by rw [h, zero_smul])
    have h3 := hc _ h2
    refine ⟨SH (t / LL) i.1.2, (mem_Win cs χ).2 h3.1, ?_, ?_⟩
    · intro h; apply hi
      have := hF (t / LL) _ _ i.2.2.2
      rw [h1, ht] at this
      rw [h1, ← this]; exact h
    · exact Subtype.ext (Prod.ext h1.symm (back' _))
  · intro z _ hz
    have h2 : c z ≠ 0 := fun h => hz (by rw [h, zero_smul])
    simp only [if_true, back]
    have := hF (t / LL) _ _ (hX z (hc z h2))
    rw [ht, back] at this
    rw [this]

include hM hω hst hm in
/-- the vectors `p(e_x)` span `𝒱` (Lemma 4.8) -/
theorem Px_span (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) :
    Submodule.span ℝ (Set.range fun i : Ix cs χ ω m C D => Px cs χ st m C D G i.1.1 i.1.2) = ⊤ := by
  classical
  have hL := per_pos cs χ (m := m)
  set S := Submodule.span ℝ (Set.range fun i : Ix cs χ ω m C D => Px cs χ st m C D G i.1.1 i.1.2) with hS
  have h1 : ∀ s x, Xm χ ω m C D s x → Px cs χ st m C D G s x ∈ S := fun s x hx => by
    have h2 := Px_sh cs χ hM hω hst hm H hG (-(s / LL)) hx
    have h3 := Xm_sh cs χ hM hω hst H.mC.1 H.mD.1 (-(s / LL)) hx
    have h4 : s + -(s / LL) * LL = s % LL := by have := Int.emod_add_mul_ediv s LL; linarith
    rw [h4] at h2 h3
    rw [← h2]
    exact Submodule.subset_span ⟨⟨(s % LL, _), Int.emod_nonneg _ hL.ne', Int.emod_lt_of_pos _ hL, h3⟩, rfl⟩
  have h2 : ∀ s (w : VIII11M.Cut χ m C D G s), VIII11M.cc χ st m C D G s w ∈ S := fun s w => by
    have h3 : Rh χ (w : (ℤ × B) →₀ ℝ) ∈ VV χ m C D s := ⟨w, (cut_eq cs χ hM hω H.mC.1 hG s).le w.2, rfl⟩
    rw [← PRINTCUT.span_x cs χ hM hω hst hm H s, Finsupp.mem_span_image_iff_linearCombination] at h3
    obtain ⟨l, hl, e⟩ := h3
    rw [cc_sum cs χ hM hω hm H hG w l.support l (fun z hz _ => hl hz) (by rw [← e, Finsupp.linearCombination_apply]; rfl)]
    exact Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (h1 s z (hl hz))
  have h3 : S.mkQ = 0 := VIII11M.qo_ext fun s w => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact h2 s w
  rw [← Submodule.ker_mkQ S, h3, LinearMap.ker_zero]

theorem p_sh (hps : ∀ i, p (st i) = p i) (k : ℤ) (x : ℤ × B) : p (SH k x).2 = p x.2 := by
  unfold FUSSPL.shk; dsimp only; split_ifs; exacts [rfl, hps _]

include hM hω hst hm hp in
/-- **The data of the printed proof of Theorem 4.11**: the index set, the matrices of `Up` and `Dn` with entries `≥ 0`, the numbers `k_x = t_x - s`, the Perron weights
and the two identities for the forms `Λ₁` and `Λ₂`. -/
theorem data (H : PRINTCUT.Lk1 χ ω st m C D θ κ) (hG : VIII11M.IsG χ m C D G) (hpos : ∀ i, 0 < p i) (hps : ∀ i, p (st i) = p i)
    {U D' : Module.End ℝ (VIII11M.CutQ χ st m C D G)} (hU : VIII11M.IsUpp χ st m C D G U) (hD' : VIII11M.IsDnn χ st m C D G D') :
    Nonempty (PRINTROWS.Data (Ix cs χ ω m C D) (VIII11M.CutQ χ st m C D G) χ.order U D') := by
  classical
  have hL := per_pos cs χ (m := m)
  choose cu u1 u2 u3 u4 using fun i : Ix cs χ ω m C D => up_col cs χ hM hω hst hm hp H hG hU i.2.2.2
  choose cd d1 d2 d3 d4 using fun i : Ix cs χ ω m C D => dn_col cs χ hM hω hst hm hp H hG hD' i.2.2.2
  have hk : ∀ i : Ix cs χ ω m C D, ((i.1.2.1 - i.1.1).toNat : ℤ) = i.1.2.1 - i.1.1 := fun i => Int.toNat_of_nonneg (by have := i.2.2.2.1.2.1; omega)
  have hkR : ∀ i : Ix cs χ ω m C D, ((i.1.2.1 - i.1.1).toNat : ℝ) = (i.1.2.1 : ℝ) - i.1.1 := fun i => by
    have := congrArg (fun z : ℤ => (z : ℝ)) (hk i); push_cast at this; exact_mod_cast this
  have ht : ∀ t : ℤ, t % LL + t / LL * LL = t := fun t => by have := Int.emod_add_mul_ediv t LL; linarith
  have hFP := fun (k s : ℤ) (x : ℤ × B) (hx : Xm χ ω m C D s x) => Px_sh cs χ hM hω hst hm H hG k hx
  have hFs : ∀ (r : ℝ) (k s : ℤ) (x : ℤ × B), Xm χ ω m C D s x →
      (fun (s : ℤ) (x : ℤ × B) => p x.2 * Real.sin (((x.1 : ℝ) - s + r) * (Real.pi / (χ.order : ℝ)))) (s + k * LL) (SH k x) =
        (fun (s : ℤ) (x : ℤ × B) => p x.2 * Real.sin (((x.1 : ℝ) - s + r) * (Real.pi / (χ.order : ℝ)))) s x := fun r k s x _ => by
    dsimp only
    rw [p_sh cs χ hps, shk_fst]; push_cast
    congr 3; ring
  refine ⟨{
    p := fun i => Px cs χ st m C D G i.1.1 i.1.2
    span := Px_span cs χ hM hω hst hm H hG
    U := fun z i => if z.1.1 = (i.1.1 + 1) % LL then cu i (SH ((i.1.1 + 1) / LL) z.1.2) else 0
    D := fun z i => if z.1.1 = (i.1.1 - 1) % LL then cd i (SH ((i.1.1 - 1) / LL) z.1.2) else 0
    U_nn := fun z i => by split_ifs; exacts [u1 i _, le_rfl]
    D_nn := fun z i => by split_ifs; exacts [d1 i _, le_rfl]
    U_eq := fun i => by rw [u3 i]; exact (sum_Ix cs χ hM hω hst H.mC.1 H.mD.1 _ hFP (i.1.1 + 1) (cu i) fun z hz => (u2 i z hz).1).symm
    D_eq := fun i => by rw [d3 i]; exact (sum_Ix cs χ hM hω hst H.mC.1 H.mD.1 _ hFP (i.1.1 - 1) (cd i) fun z hz => (d2 i z hz).1).symm
    k := fun i => (i.1.2.1 - i.1.1).toNat
    k_lt := fun i => by have := i.2.2.2.1.2; have := hk i; omega
    U_k := fun z i h => ?_
    D_k := fun z i h => ?_
    wt := fun i => p i.1.2.2
    wt_pos := fun i => hpos _
    U_wt := fun i => ?_
    D_wt := fun i => ?_ }⟩
  · have h1 : z.1.1 = (i.1.1 + 1) % LL := by by_contra h2; exact h (if_neg h2)
    rw [if_pos h1] at h
    have h2 := (u2 i _ h).2
    rw [shk_fst] at h2
    have h3 := ht (i.1.1 + 1); have h4 := hk z; have h5 := hk i
    omega
  · have h1 : z.1.1 = (i.1.1 - 1) % LL := by by_contra h2; exact h (if_neg h2)
    rw [if_pos h1] at h
    have h2 := (d2 i _ h).2
    rw [shk_fst] at h2
    have h3 := ht (i.1.1 - 1); have h4 := hk z; have h5 := hk i
    omega
  · have h1 := sum_Ix cs χ hM hω hst H.mC.1 H.mD.1 (E := ℝ) (fun (s : ℤ) (x : ℤ × B) => p x.2 * Real.sin (((x.1 : ℝ) - s + 1) * (Real.pi / (χ.order : ℝ)))) (hFs 1) (i.1.1 + 1) (cu i) fun z hz => (u2 i z hz).1
    simp only [smul_eq_mul] at h1
    simp only [hkR]
    rw [h1, ← u4 i]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast; congr 4; ring
  · have h1 := sum_Ix cs χ hM hω hst H.mC.1 H.mD.1 (E := ℝ) (fun (s : ℤ) (x : ℤ × B) => p x.2 * Real.sin (((x.1 : ℝ) - s + 0) * (Real.pi / (χ.order : ℝ)))) (hFs 0) (i.1.1 - 1) (cd i) fun z hz => (d2 i z hz).1
    simp only [smul_eq_mul, add_zero] at h1
    simp only [hkR]
    rw [h1, d4 i]
    push_cast; congr 3; ring

end PRINTLAW
