/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blk
public import Library.Steps.P1blcz
public import Library.Steps.P7pflat
public import Library.Steps.Sphrz
public import Library.Steps.P1rel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7P37

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

open Classical in
/-- the faces of `CPF^(m)` all of whose vertex vectors lie in `Y`. -/
noncomputable def cpfFlatM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) :
    Finset (Finset (FussVtx B)) :=
  (cpfL cs χ m).filter fun S => ∀ v ∈ S, v.pt ∈ Y

open Classical in
/-- `L`: the block `B(C, uG)` with the vertices of its least face `[D, u]` taken away from every face, so that the block is `Δ(D) * L`. -/
noncomputable def blockL (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) :
    Finset (Finset (FussVtx B)) :=
  (P1BLK.parkBlock cs χ D C u).image fun S => S \ pf χ D u

open Classical in
/-- `L(X, Y)`: the faces of `L` all of whose vertex vectors lie in `Y`. -/
noncomputable def blockLY (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W)
    (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (FussVtx B)) :=
  (blockL cs χ D C u).filter fun T => ∀ v ∈ T, v.pt ∈ Y

end Defs

open Classical in
/-- **Proposition 3.7 (Flats) of the earlier paper on parabolic geometry and homology, the block sentences and every `m`, full complex.** -/
def UNIT_P7P37 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →

      (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C →
        ¬ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u) ≤ Y) →
          ∀ S ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u, S ∉ cpfFlatM cs χ m Y) ∧

      (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), IsCl χ m C →
        P1BLC.spanPts (pf χ (Dset χ m ρ C) u) ≤ Y →
          ({S | S ∈ P1BLK.parkBlock cs χ (Dset χ m ρ C) C u ∧ S ∈ cpfFlatM cs χ m Y} : Set (Finset (FussVtx B))) =
            (((blockLY cs χ (Dset χ m ρ C) C u Y).image fun T => T ∪ pf χ (Dset χ m ρ C) u : Finset (Finset (FussVtx B))) :
              Set (Finset (FussVtx B))) ∧
          (∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) - 1 →
            Subsingleton (homology (blockLY cs χ (Dset χ m ρ C) C u Y) k)) ∧
          Module.Free ℤ (homology (blockLY cs χ (Dset χ m ρ C) C u Y)
            ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) - 1)) ∧
          Module.Finite ℤ (homology (blockLY cs χ (Dset χ m ρ C) C u Y)
            ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) - 1)) ∧
          Module.finrank ℤ (homology (blockLY cs χ (Dset χ m ρ C) C u Y)
            ((Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ (Dset χ m ρ C) u)) : ℤ) - 1)) = 1) ∧

      ((∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - 1 → Subsingleton (homology (cpfFlatM cs χ m Y) k)) ∧
        Module.Free ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
        Module.Finite ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
        Module.finrank ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) =
          (P1BLC.blkF cs χ m ρ (fun X => X ≤ Y)).ncard ∧
        ((P1BLC.blkF cs χ m ρ (fun X => X ≤ Y)).ncard : ℤ) =
          ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y)

end P7P37

namespace HXP7P37Aux

open F16 FUSS P1OF P7P37

attribute [local instance] FUSS.FussVtx.linearOrder

section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {D C : Finset ((B →₀ ℝ) × ℕ)} {u : W} {Y : Submodule ℝ (B →₀ ℝ)}

omit [Fintype B] in
theorem spanPts_le_iff (S : Finset (FussVtx B)) :
    P1BLC.spanPts S ≤ Y ↔ ∀ v ∈ S, v.pt ∈ Y := by
  classical
  rw [P1BLC.spanPts, Submodule.span_le, Finset.coe_image]
  exact ⟨fun h v hv => h ⟨v, hv, rfl⟩, fun h x ⟨v, hv, he⟩ => he ▸ h v hv⟩

theorem excluded_block
    (hleast : ∀ S ∈ P1BLK.parkBlock cs χ D C u, pf χ D u ⊆ S)
    (hY : ¬ P1BLC.spanPts (pf χ D u) ≤ Y) :
    ∀ S ∈ P1BLK.parkBlock cs χ D C u, S ∉ cpfFlatM cs χ m Y := by
  classical
  intro S hS h
  apply hY
  exact (spanPts_le_iff _).2 fun v hv =>
    (Finset.mem_filter.mp h).2 v (hleast S hS hv)

theorem block_inter_eq
    (hleast : ∀ S ∈ P1BLK.parkBlock cs χ D C u, pf χ D u ⊆ S)
    (hfull : P1BLK.parkBlock cs χ D C u ⊆ cpfL cs χ m)
    (hY : P1BLC.spanPts (pf χ D u) ≤ Y) :
    ({S | S ∈ P1BLK.parkBlock cs χ D C u ∧ S ∈ cpfFlatM cs χ m Y} : Set (Finset (FussVtx B))) =
    ↑((blockLY cs χ D C u Y).image fun T => T ∪ pf χ D u) := by
  classical
  ext S
  change (_ ∧ _) ↔ S ∈ _
  constructor
  · rintro ⟨hB, hS⟩
    apply Finset.mem_image.mpr
    refine ⟨S \ pf χ D u, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hB, rfl⟩, ?_⟩, ?_⟩
    · intro v hv
      exact (Finset.mem_filter.mp hS).2 v (Finset.mem_sdiff.mp hv).1
    · exact Finset.sdiff_union_of_subset (hleast S hB)
  · intro hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hT', hTY⟩ := Finset.mem_filter.mp hT
    obtain ⟨S, hB, rfl⟩ := Finset.mem_image.mp hT'
    rw [Finset.sdiff_union_of_subset (hleast S hB)]
    refine ⟨hB, Finset.mem_filter.mpr ⟨hfull hB, ?_⟩⟩
    intro v hv
    by_cases h : v ∈ pf χ D u
    · exact (spanPts_le_iff _).1 hY v h
    · exact hTY v (Finset.mem_sdiff.mpr ⟨hv, h⟩)

end

theorem block_count {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ)
    (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) :
    ((P1BLC.blkF cs χ m ρ (fun X => X ≤ Y)).ncard : ℤ) =
      ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y := by
  obtain ⟨ρ', hρ'⟩ := HXP1H12CAux.label_order_exists (cs := cs) (P1T51B.swapC χ) m
  exact ((P1BLCZ.unitProof_P1BLCZ.1.2.1 B W M cs hirr χ m hm ρ hρ ρ' hρ').1 Y hY).1

open F1 F18 P1BLC Finset
open scoped BigOperators

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open private type_of_labels wordTypeCounts facesBySpan HXP1BLC2Aux.finrankPF
  HXP1BLC2Aux.spanPF_flat from Library.Steps.P1blc
open private HXP1BLCAAux.flatsBelow HXP1BLCAAux.memFlatsBelow characteristicSum
  from Library.Steps.P1blc
open private listing_exists from Library.Steps.P1c53b
open private standard_coordinates standard_rank restrict_intervals shelling_euler from Library.Steps.P7pflat

section Bundled

variable {m : ℕ}

private theorem face_model {Q : CoxFactor} {χ : Bicolouring Q.cs}
    {S : Finset (FussVtx Q.B)} :
    S ∈ cpfL Q.cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ u : Q.G, pf χ f u = S := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  exact ⟨fun ⟨⟨f, u⟩, hf, he⟩ => ⟨f, hf, u, he⟩,
    fun ⟨f, hf, u, he⟩ => ⟨(f, u), hf, he⟩⟩

private theorem face_span {Q : CoxFactor} {χ : Bicolouring Q.cs} (hm : 1 ≤ m)
    {S : Finset (FussVtx Q.B)} (hS : S ∈ cpfL Q.cs χ m) :
    P2T1.IsFlat Q.cs (spanPts S) ∧ Module.finrank ℝ (spanPts S) = S.card := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨f, hf, u, rfl⟩ := (face_model (Q := Q)).1 hS
  obtain ⟨C, hC, hfC⟩ := P1MIN4.lem43b_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm f hf
  exact ⟨HXP1BLC2Aux.spanPF_flat Q.cs χ Q.irr hm hC hfC u,
    (HXP1BLC2Aux.finrankPF Q.cs χ Q.irr hm hf u).trans (P1FCP.pf_card χ f u).symm⟩

private theorem face_count_by_span (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    {μ : Submodule ℝ (Q.B →₀ ℝ) → Submodule ℝ (Q.B →₀ ℝ) → ℤ}
    (hμ : P2T1.IsMobius Q.cs μ) (X : Submodule ℝ (Q.B →₀ ℝ)) (hX : P2T1.IsFlat Q.cs X) :
    facesBySpan (cpfL Q.cs χ m) X = (-1) ^ Module.finrank ℝ X *
      P2T1.chiX Q.cs μ X (-((m : ℤ) * (P2L2.hC (P1T51B.swapC χ) : ℤ)) - 1) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  have hp := type_of_labels Q.cs χ (cpfL Q.cs χ m) (gammaP χ m)
    (fun S => face_model (Q := Q) (χ := χ) (S := S)) X hX
  rw [(wordTypeCounts Q.cs χ Q.irr hm X).1] at hp
  have h := (P2T1.unitProof_P2T1 Q.B Q.G Q.M Q.cs (P1T51B.swapC χ) Q.irr μ hμ X hX m hm).2.1
  exact mul_right_cancel₀ (HXP1FLMAux.cardWX_ne_zero Q.cs X) (hp.trans (by simpa using h))

open Classical in
private theorem flat_alternating (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    (∑ S ∈ (cpfL Q.cs χ m).filter (fun S => ∀ a ∈ S, a.pt ∈ Y), (-1 : ℤ) ^ S.card) =
      (-((m : ℤ) * (P2L2.hC (P1T51B.swapC χ) : ℤ)) - 1) ^ Module.finrank ℝ Y := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  let K := (cpfL Q.cs χ m).filter (fun S => ∀ a ∈ S, a.pt ∈ Y)
  let T := HXP1BLCAAux.flatsBelow Q.cs Y
  let c : ℤ := -((m : ℤ) * (P2L2.hC (P1T51B.swapC χ) : ℤ)) - 1
  obtain ⟨μ, hμ, hsum⟩ := characteristicSum Q.cs
  have carrier (S) (hS : S ∈ K) : spanPts S ∈ T := by
    obtain ⟨hface, hpts⟩ := Finset.mem_filter.mp hS
    exact (HXP1BLCAAux.memFlatsBelow Q.cs _ _).2
      ⟨(face_span (Q := Q) hm hface).1, (spanPts_le_iff (Y := Y) S).2 hpts⟩
  change (∑ S ∈ K, (-1 : ℤ) ^ S.card) = c ^ Module.finrank ℝ Y
  rw [← hsum Y hY c, ← Finset.sum_fiberwise_of_maps_to carrier
    (fun S : Finset (FussVtx Q.B) => (-1 : ℤ) ^ S.card)]
  apply Finset.sum_congr rfl
  intro X hX
  obtain ⟨hflat, hle⟩ := (HXP1BLCAAux.memFlatsBelow Q.cs X Y).1 hX
  have same : K.filter (fun S => spanPts S = X) =
      (cpfL Q.cs χ m).filter (fun S => spanPts S = X) := by
    ext S
    simp only [K, Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hS, _⟩, hx⟩ => ⟨hS, hx⟩
    · exact fun ⟨hS, hx⟩ => ⟨⟨hS, (spanPts_le_iff (Y := Y) S).1 (hx ▸ hle)⟩, hx⟩
  rw [same]
  calc
    (∑ S ∈ (cpfL Q.cs χ m).filter (fun S => spanPts S = X), (-1 : ℤ) ^ S.card) =
        ∑ _ ∈ (cpfL Q.cs χ m).filter (fun S => spanPts S = X),
          (-1 : ℤ) ^ Module.finrank ℝ X := by
      apply Finset.sum_congr rfl
      intro S hS
      obtain ⟨hface, rfl⟩ := Finset.mem_filter.mp hS
      rw [(face_span (Q := Q) hm hface).2]
    _ = facesBySpan (cpfL Q.cs χ m) X * (-1 : ℤ) ^ Module.finrank ℝ X := by
      simp [facesBySpan]
    _ = P2T1.chiX Q.cs μ X c := by
      rw [face_count_by_span Q χ hm hμ X hflat, ← show c = -((m : ℤ) * (P2L2.hC (P1T51B.swapC χ) : ℤ)) - 1 from rfl]
      rw [mul_comm ((-1 : ℤ) ^ Module.finrank ℝ X), mul_assoc, ← mul_pow]
      norm_num

private theorem simple_normal_wall_m (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G) (i : Q.B)
    (orth : ∀ a ∈ Tset Q.cs χ m ρ C z,
      CoxeterMatrix.geometricForm Q.M (simpleRoot i)
        (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ a)) = 0) :
    ∃ a ∈ C, ∀ b ∈ C, b ≠ a → CoxeterMatrix.geometricForm Q.M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation Q.cs z (lamL χ b)) = 0 := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let β := CoxeterMatrix.geometricForm Q.M
  let T := Tset Q.cs χ m ρ C z
  let U := C \ T
  let g := wallR Q.cs (lamL χ) C
  have hD : Dset χ m ρ C ⊆ T := by
    intro a ha
    exact (P1FCP.mem_Tset Q.cs χ m ρ C z a).2 (Or.inl ha)
  have hdata := HXP1T51BAux.P1MIN5.minimal_cluster_data Q.irr χ hm hρ hC
    (P1FCP.Tset_sub Q.cs χ m ρ C z) (P1F3R.minimal_of_D χ m ρ hρ C T hC hD)
  have pos (a) (ha : a ∈ U) : HXRF.IsPosRoot Q (σ z (g a)) := by
    have hp := (hdata.2.2.1 a ha).1
    have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z hp.1
    rcases HXFUSS.sign_root Q hr with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp ha).2 ((P1FCP.mem_Tset Q.cs χ m ρ C z a).2
        (Or.inr ⟨(Finset.mem_sdiff.mp ha).1, h⟩))).elim
  have expand (r : Q.B →₀ ℝ) (hr : r ∈ PhiP Q.cs χ T) :
      ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ a ∈ U, 0 ≤ c a) ∧
        σ z r = ∑ a ∈ U, c a • σ z (g a) := by
    obtain ⟨c, hc, h⟩ := hdata.2.2.2 r hr
    refine ⟨c, hc, ?_⟩
    calc
      σ z r = σ z (∑ a ∈ U, c a • g a) := congrArg (σ z) h
      _ = ∑ a ∈ U, c a • σ z (g a) := by simp only [map_sum, map_smul]
  let r := σ z⁻¹ (simpleRoot i)
  have hre : σ z r = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have horth (a) (ha : a ∈ T) : β r (lamL χ a) = 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs z, hre]
    exact orth a ha
  have sum_pos (c : (Q.B →₀ ℝ) × ℕ → ℝ) (hc : ∀ a ∈ U, 0 ≤ c a) (j : Q.B) :
      0 ≤ ∑ a ∈ U, (c a • σ z (g a)) j := by
    refine Finset.sum_nonneg fun a ha => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc a ha) ((pos a ha).2 j)
  have hr := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ (HXFUSS.simple_pos Q i).1
  have hrp : HXRF.IsPosRoot Q r := by
    rcases HXFUSS.sign_root Q hr with hp | hn
    · exact hp
    · obtain ⟨c, hc, h⟩ := expand (-r) ⟨hn, fun a ha => by
        change β (-r) (lamL χ a) = 0
        rw [map_neg, LinearMap.neg_apply, horth a ha, neg_zero]⟩
      rw [map_neg, hre] at h
      have eq := congrArg (fun a : Q.B →₀ ℝ => a i) h
      simp only [Finsupp.neg_apply, Finsupp.finsetSum_apply] at eq
      have h1 : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]
      rw [h1] at eq
      linarith [sum_pos c hc i]
  obtain ⟨c, hc, h⟩ := expand r ⟨hrp, horth⟩
  rw [hre] at h
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ U, c a ≠ 0 := by
    by_contra! hn
    apply F16.Glue.root_ne_zero Q.cs (HXFUSS.simple_pos Q i).1
    rw [h]
    exact Finset.sum_eq_zero fun a ha => by rw [hn a ha, zero_smul]
  have hcpos := lt_of_le_of_ne (hc a ha) (Ne.symm hca)
  have support (j : Q.B) (hj : j ≠ i) : σ z (g a) j = 0 := by
    have eq := congrArg (fun x : Q.B →₀ ℝ => x j) h
    simp only [Finsupp.finsetSum_apply] at eq
    have h0 : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, Ne.symm hj]
    rw [h0] at eq
    have hle := Finset.single_le_sum (f := fun b => (c b • σ z (g b)) j)
      (fun b hb => by
        rw [Finsupp.smul_apply, smul_eq_mul]
        exact mul_nonneg (hc b hb) ((pos b hb).2 j)) ha
    rw [← eq, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [(pos a ha).2 j]
  have ray : σ z (g a) = (σ z (g a) i) • simpleRoot i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [simpleRoot]
    · simp [simpleRoot, Ne.symm hj, support j hj]
  have coord : σ z (g a) i ≠ 0 := fun hz => F16.Glue.root_ne_zero Q.cs (pos a ha).1
    (by rw [ray, hz, zero_smul])
  have haC := (Finset.mem_sdiff.mp ha).1
  refine ⟨a, haC, fun b hb hba => ?_⟩
  have hw := (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC a haC).2.1 b hb hba
  have hh : β (σ z (g a)) (σ z (lamL χ b)) = 0 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z _ _).trans hw
  rw [ray, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left coord

open Classical in
private theorem standard_facet_m (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hT : pf χ (Tset Q.cs χ m ρ C z) z ⊆ (pf χ C z).filter (fun a => a.pt ∈ Z)) :
    ((pf χ C z).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z := by
  classical
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let f := C.filter (fun a => σ z (lamL χ a) ∈ Z)
  have hf : f ⊆ C := Finset.filter_subset _ _
  have reform : (pf χ C z).filter (fun a => a.pt ∈ Z) = pf χ f z := by
    rw [P1FCP.pf_eq, P1FCP.pf_eq, Finset.filter_image]
    rfl
  have ctr (i) (hi : i ∈ P) : ∃ a ∈ C, ∀ b ∈ C, b ≠ a →
      CoxeterMatrix.geometricForm Q.M (simpleRoot i) (σ z (lamL χ b)) = 0 := by
    apply simple_normal_wall_m Q χ hm ρ hρ C hC z i
    intro a ha
    have hp : P1FCP.vtxL Q.cs χ z a ∈ pf χ (Tset Q.cs χ m ρ C z) z := by
      rw [P1FCP.pf_eq]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    exact (hZ _).1 (Finset.mem_filter.mp (hT hp)).2 i hi
  choose a ha horth using ctr
  have omitted : C \ f ⊆ P.attach.image (fun i => a i.1 i.2) := by
    intro b hb
    obtain ⟨hbC, hbf⟩ := Finset.mem_sdiff.mp hb
    have hz' : σ z (lamL χ b) ∉ Z := fun h => hbf (Finset.mem_filter.mpr ⟨hbC, h⟩)
    rw [hZ] at hz'
    push Not at hz'
    obtain ⟨i, hi, hn⟩ := hz'
    refine Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, ?_⟩
    by_contra he
    exact hn (horth i hi b hbC (Ne.symm he))
  have hrest : (C \ f).card ≤ P.card := (Finset.card_le_card omitted).trans
    (Finset.card_image_le.trans_eq Finset.card_attach)
  have hsplit := Finset.card_sdiff_add_card_eq_card hf
  have hrank := standard_rank Q P Z hZ
  have hfcard : (pf χ f z).card = f.card := P1FCP.pf_card χ f z
  have hp : pf χ f z ∈ cpfL Q.cs χ m :=
    (face_model (Q := Q)).2 ⟨f, P1FCP.gammaP_sub χ m hC.1 hf, z, rfl⟩
  have hle : spanPts (pf χ f z) ≤ Z := by
    apply (spanPts_le_iff (Y := Z) _).2
    rw [P1FCP.pf_eq]
    intro a ha
    obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp ha
    exact (Finset.mem_filter.mp hb).2
  have hupper := Submodule.finrank_mono hle
  rw [(face_span (Q := Q) hm hp).2, hfcard] at hupper
  rw [reform, hfcard]
  have hCcard := hC.2
  omega

private noncomputable def vertexMove (Q : CoxFactor) (w : Q.G) : FussVtx Q.B ↪ FussVtx Q.B where
  toFun := P1BLK.actVtx Q.cs w
  inj' := by
    rintro ⟨a, i, x⟩ ⟨b, j, y⟩ h
    have ha : a = b := congrArg FussVtx.root h
    have hi : i = j := congrArg FussVtx.colour h
    have hx : x = y := F16.Glue.geometricRepresentation_apply_injective Q.cs w
      (congrArg FussVtx.pt h)
    cases ha
    cases hi
    cases hx
    rfl

private theorem move_face (Q : CoxFactor) (χ : Bicolouring Q.cs) (w z : Q.G)
    (f : Finset ((Q.B →₀ ℝ) × ℕ)) :
    pf χ f (w * z) = (pf χ f z).map (vertexMove Q w) := by
  rw [Finset.map_eq_image]
  exact P1FCP.pf_mul Q.cs χ f w z

private theorem full_flat_image (Q : CoxFactor) (χ : Bicolouring Q.cs) (w : Q.G)
    {Y Z : Submodule ℝ (Q.B →₀ ℝ)}
    (hZ : ∀ x, x ∈ Y ↔ CoxeterSystem.geometricRepresentation Q.cs w x ∈ Z) :
    cpfFlatM Q.cs χ m Z = (cpfFlatM Q.cs χ m Y).image (Finset.map (vertexMove Q w)) := by
  classical
  ext S
  simp only [cpfFlatM, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hS, hp⟩
    obtain ⟨f, hf, z, rfl⟩ := (face_model (Q := Q)).1 hS
    have eq : w * (w⁻¹ * z) = z := by group
    have hmap := move_face Q χ w (w⁻¹ * z) f
    rw [eq] at hmap
    refine ⟨_, ⟨(face_model (Q := Q)).2 ⟨f, hf, w⁻¹ * z, rfl⟩, ?_⟩, hmap.symm⟩
    intro a ha
    exact (hZ a.pt).2 (hp _ (hmap.symm ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩))
  · rintro ⟨S, ⟨hS, hp⟩, rfl⟩
    obtain ⟨f, hf, z, rfl⟩ := (face_model (Q := Q)).1 hS
    refine ⟨(face_model (Q := Q)).2 ⟨f, hf, w * z, move_face Q χ w z f⟩, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact (hZ b.pt).1 (hp b hb)

set_option maxHeartbeats 1000000 in
private theorem flat_shelling_m (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y) :
    SHL.Shellable (cpfFlatM Q.cs χ m Y) ∧
      dim (cpfFlatM Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1 := by
  classical
  let K := cpfL Q.cs χ m
  obtain ⟨w, P, hP⟩ := standard_coordinates Q Y hY
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let Z := LinearMap.ker (LinearMap.pi fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))
  have hZ (x : Q.B →₀ ℝ) : x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    change (LinearMap.pi (fun i : ↥P => CoxeterMatrix.geometricForm Q.M (simpleRoot i.1))) x = 0 ↔ _
    exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.1 i.2⟩
  have frame (x : Q.B →₀ ℝ) : x ∈ Y ↔ σ w x ∈ Z := (hP x).trans (hZ _).symm
  have hmap : Y.map (σ w) = Z := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (frame y).1 hy
    · intro hx
      have h := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
      exact ⟨σ w⁻¹ x, (frame _).2 (h.symm ▸ hx), h⟩
  let E := LinearEquiv.ofBijective (σ w)
    ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs w, fun x =>
      ⟨σ w⁻¹ x, F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x⟩⟩
  have hrank : Module.finrank ℝ Z = Module.finrank ℝ Y := hmap ▸ E.finrank_map_eq Y
  obtain ⟨N, Cs, zs, hlist⟩ := listing_exists Q.cs χ m ρ hρ
  let F (i : ℕ) := pf χ (Cs i) (zs i)
  let R (i : ℕ) := pf χ (Tset Q.cs χ m ρ (Cs i) (zs i)) (zs i)
  obtain ⟨hint, hcov⟩ := P1MIN6.thm51a_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs zs hlist
  have hi : ∀ i < N, R i ⊆ F i ∧ ∀ S, S ⊆ F i →
      ((S ∈ K ∧ ∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S) := fun i hi => (hint i hi).2
  have hcard i (hi : i < N) (hri : R i ⊆ (F i).filter fun a => a.pt ∈ Z) :
      ((F i).filter (fun a => a.pt ∈ Z)).card = Module.finrank ℝ Z :=
    standard_facet_m Q χ hm ρ hρ (Cs i) (hlist.1 i hi) (zs i) Z P hZ hri
  obtain ⟨hs, hd⟩ := restrict_intervals K (HXP1T51ASAux.cpfL_complex Q.cs χ m)
    (fun a => a.pt ∈ Z) N F R _ hcov hi hcard
  change SHL.Shellable (cpfFlatM Q.cs χ m Z) at hs
  change dim (cpfFlatM Q.cs χ m Z) = _ at hd
  rw [full_flat_image Q χ w frame] at hs hd
  exact ⟨(HXSHCMAux.shellable_map_iff _ _).1 hs,
    (HXSHCMAux.dim_map _ _).symm.trans (by simpa only [hrank] using hd)⟩

private theorem flat_rank_m (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y)
    (hs : SHL.Shellable (cpfFlatM Q.cs χ m Y))
    (hd : dim (cpfFlatM Q.cs χ m Y) = (Module.finrank ℝ Y : ℤ) - 1) :
    (Module.finrank ℤ (homology (cpfFlatM Q.cs χ m Y) (dim (cpfFlatM Q.cs χ m Y))) : ℤ) =
      ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Y := by
  classical
  let K := cpfFlatM Q.cs χ m Y
  let e := Module.finrank ℝ Y
  let t : ℤ := (m : ℤ) * (P2L2.hC χ : ℤ) + 1
  have hc : P2L2.hC (P1T51B.swapC χ) = P2L2.hC χ := by
    unfold P2L2.hC PRINTBR.coxC
    simp only [HXP1T51BAux.Half.swap_prod, Bool.not_true, Bool.not_false]
    have e' : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ false),
        inv_eq_of_mul_eq_one_left (HXP1T51BAux.Half.prod_mul_self χ true)]
    rw [e', orderOf_inv]
  have ha := flat_alternating Q χ hm Y hY
  rw [hc] at ha
  have he : LCTRE.rchi K = -(-t) ^ e := by
    unfold LCTRE.rchi
    rw [Finset.sum_neg_distrib]
    exact congrArg Neg.neg (by simpa only [K, e, t, cpfFlatM, neg_add_rev, sub_eq_add_neg, add_comm] using ha)
  have hd' : dim K = (e : ℤ) - 1 := hd
  have hsign : -((-1 : ℤ) ^ e) = (((-1 : ℤˣ) ^ dim K : ℤˣ) : ℤ) :=
    HXTREAux.facet_sign (by omega)
  have h := (shelling_euler K hs).symm.trans he
  rw [← hsign, ← neg_one_mul t, mul_pow, ← neg_mul] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0))) h

/-- In a shelling with one singleton interval the reduced Euler characteristic has one
contribution, which determines the rank in the unique homology degree. -/
private theorem homology_of_single_full_interval {V I : Type} [LinearOrder V] [Fintype I]
    (K : Finset (Finset V)) (hK : IsComplex K) (d : ℕ)
    (F R : I → Finset V) (key : I → ℕ) (hinj : Function.Injective key)
    (hcard : ∀ i, (F i).card = d) (hF : ∀ i, F i ∈ K) (hR : ∀ i, R i ⊆ F i)
    (hcover : ∀ S ∈ K, ∃ i, R i ⊆ S ∧ S ⊆ F i)
    (hfirst : ∀ i S, R i ⊆ S → S ⊆ F i → ∀ j, S ⊆ F j → key i ≤ key j)
    (hunique : ∃! i, R i = F i) :
    (∀ k : ℤ, k ≠ (d : ℤ) - 1 → Subsingleton (homology K k)) ∧
      Module.Free ℤ (homology K ((d : ℤ) - 1)) ∧
      Module.Finite ℤ (homology K ((d : ℤ) - 1)) ∧
      Module.finrank ℤ (homology K ((d : ℤ) - 1)) = 1 := by
  classical
  have hIv : SHL.IvShell K d := by
    apply HXFUSS.shell_of_key K hK d F R key hcard hF hR
    · intro S hS
      obtain ⟨i, _, h⟩ := hcover S hS
      exact ⟨i, h⟩
    · intro i S hSi hRi
      obtain ⟨j, hRj, hSj⟩ := hcover S (hK.2 _ (hF i) _ hSi)
      have hle := hfirst j S hRj hSj i hSi
      refine ⟨j, lt_of_le_of_ne hle (fun h => ?_), hSj⟩
      obtain rfl := hinj h
      exact hRi hRj
    · intro i S hSi hRi j hSj
      rcases lt_or_eq_of_le (hfirst i S hRi hSi j hSj) with h | h
      · exact Or.inr h
      · exact Or.inl (hinj h.symm)
  obtain ⟨hs, hd⟩ := HXSHCMAux.interval_shellable _ K d hK hIv
  have hd' : dim K = (d : ℤ) - 1 := by omega
  let A (i : I) := Finset.Icc (R i) (F i)
  have hA : K = (Finset.univ : Finset I).biUnion A := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_Icc]
    exact ⟨hcover S, fun ⟨i, _, hi⟩ => hK.2 _ (hF i) _ hi⟩
  have hdj : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro S hi hj
    obtain ⟨hRi, hSi⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hRj, hSj⟩ := Finset.mem_Icc.mp hj
    exact hij (hinj (le_antisymm (hfirst i S hRi hSi j hSj) (hfirst j S hRj hSj i hSi)))
  obtain ⟨i, hi, huniq⟩ := hunique
  have hEuler : LCTRE.rchi K = -((-1 : ℤ) ^ d) := by
    unfold LCTRE.rchi
    rw [hA, Finset.sum_biUnion hdj, Finset.sum_eq_single i]
    · change (∑ τ ∈ Finset.Icc (R i) (F i), -((-1 : ℤ) ^ τ.card)) = _
      rw [HXTREAux.interval_sum (hR i), ite_eq_left hi, hcard]
    · intro j _ hj
      change (∑ τ ∈ Finset.Icc (R j) (F j), -((-1 : ℤ) ^ τ.card)) = _
      rw [HXTREAux.interval_sum (hR j), ite_eq_right (fun h => hj (huniq j h))]
    · simp
  have hsign : -((-1 : ℤ) ^ d) = (((-1 : ℤˣ) ^ dim K : ℤˣ) : ℤ) :=
    HXTREAux.facet_sign (by omega)
  have h := (shelling_euler K hs).symm.trans hEuler
  rw [← hsign] at h
  have hr : Module.finrank ℤ (homology K (dim K)) = 1 := by
    exact_mod_cast mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)))
      (h.trans (mul_one _).symm)
  obtain ⟨hv, hf, hfin⟩ :=
    HXSPHHAux.homology_of_isCM K (SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs)
  rw [← hd']
  exact ⟨hv, hf, hfin, hr⟩

/-- An open chamber reached from the negative of a point of the standard flat, with a
positive perturbation in the directions of the walls containing that flat. -/
private theorem flat_root_signs (Q : CoxFactor) (P : Finset Q.B)
    (Z : Submodule ℝ (Q.B →₀ ℝ))
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0) :
    let β := CoxeterMatrix.geometricForm Q.M
    let σ := CoxeterSystem.geometricRepresentation Q.cs
    ∃ y ∈ Z, ∃ w : Q.G, ∀ r ∈ roots Q.cs,
      (r ∈ positiveRoots Q.cs → 0 ≤ β r y) ∧
      (β r y = 0 ↔ ∀ x ∈ Z, β r x = 0) ∧
      (σ w r ∈ positiveRoots Q.cs ↔ β r y < 0 ∨ β r y = 0 ∧ r ∈ positiveRoots Q.cs) := by
  classical
  let β := CoxeterMatrix.geometricForm Q.M
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  let y := ∑ i : Q.B, (if i ∈ P then (0 : ℝ) else 1) • ω i
  have hw (i j : Q.B) : β (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
  have hy (i : Q.B) : β (simpleRoot i) y = if i ∈ P then 0 else 1 := by
    simp only [y, map_sum, map_smul, smul_eq_mul, hw, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have hyZ : y ∈ Z := (hZ y).2 (fun i hi => by
    change β (simpleRoot i) y = 0
    rw [hy, ite_eq_left hi])
  have hex (r x : Q.B →₀ ℝ) : β r x =
      ∑ i ∈ r.support, r i * β (simpleRoot i) x := F8.CH.form_eq_sum r x
  have nonneg (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) : 0 ≤ β r y := by
    rw [hex]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hr.2 i) (by rw [hy]; split <;> norm_num))
  have zeroOn (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (hry : β r y = 0)
      (x : Q.B →₀ ℝ) (hx : x ∈ Z) : β r x = 0 := by
    rw [hex] at hry ⊢
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ r.support) => mul_nonneg (hr.2 i) (by rw [hy]; split <;> norm_num))).1 hry
    apply Finset.sum_eq_zero
    intro i hi
    have hz := (mul_eq_zero.mp (h i hi)).resolve_left (Finsupp.mem_support_iff.mp hi)
    have hiP : i ∈ P := by
      by_contra h'
      simp [hy, h'] at hz
    rw [(hZ x).1 hx i hiP, mul_zero]
  obtain ⟨p, hp⟩ := F73.RootApi.exists_openChamber Q.cs
  have hp' (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) : 0 < β r p :=
    (F73.RootApi.mem_positiveRoots_iff_form_pos Q.cs hp hr.1).1 hr
  have small (A : Finset (Q.B →₀ ℝ)) : ∃ ε : ℝ, 0 < ε ∧
      ∀ r ∈ A, r ∈ positiveRoots Q.cs → 0 < β r y → ε < β r y / β r p := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert r A _ ih =>
      obtain ⟨ε, hε, hA⟩ := ih
      by_cases h : r ∈ positiveRoots Q.cs ∧ 0 < β r y
      · let b := β r y / β r p / 2
        have hb : 0 < b := div_pos (div_pos h.2 (hp' r h.1)) (by norm_num)
        refine ⟨min ε b, lt_min hε hb, ?_⟩
        intro t ht htpos hty
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (min_le_right _ _).trans_lt (by dsimp [b] at hb ⊢; linarith)
        · exact (min_le_left _ _).trans_lt (hA t ht htpos hty)
      · refine ⟨ε, hε, ?_⟩
        intro t ht htpos hty
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (h ⟨htpos, hty⟩).elim
        · exact hA t ht htpos hty
  let A := (F73.RootApi.roots_finite Q.cs).toFinset
  obtain ⟨ε, hε, hsmall⟩ := small A
  let q := -y + ε • p
  have pair (r : Q.B →₀ ℝ) : β r q = -β r y + ε * β r p := by
    simp [q, smul_eq_mul]
  have at_zero (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (h : β r y = 0) :
      0 < β r q := by
    rw [pair, h, neg_zero, zero_add]
    exact mul_pos hε (hp' r hr)
  have at_pos (r : Q.B →₀ ℝ) (hr : r ∈ positiveRoots Q.cs) (h : 0 < β r y) :
      β r q < 0 := by
    have hlt := (lt_div_iff₀ (hp' r hr)).mp (hsmall r ((F73.RootApi.roots_finite Q.cs).mem_toFinset.mpr hr.1) hr h)
    rw [pair]
    linarith
  have reg (r : Q.B →₀ ℝ) (hr : r ∈ roots Q.cs) : β r q ≠ 0 := by
    have aux (b : Q.B →₀ ℝ) (hb : b ∈ positiveRoots Q.cs) : β b q ≠ 0 := by
      rcases eq_or_lt_of_le (nonneg b hb) with h | h
      · exact ne_of_gt (at_zero b hb h.symm)
      · exact ne_of_lt (at_pos b hb h)
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs hr with h | h
    · exact aux r h
    · simpa only [map_neg, LinearMap.neg_apply, neg_ne_zero] using aux (-r) h
  obtain ⟨w, hwc⟩ := F8.exists_mem_closedChamber Q.cs q
  have hopen (i : Q.B) : 0 < β (simpleRoot i) (σ w q) := by
    have hle : 0 ≤ β (simpleRoot i) (σ w q) := hwc i
    have hreg := reg (σ w⁻¹ (simpleRoot i)) (F16.Glue.geometricRepresentation_mem_roots Q.cs _
      (HXFUSS.simple_pos Q i).1)
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs w,
      F16.Glue.geometricRepresentation_apply_inv_apply] at hreg
    exact lt_of_le_of_ne hle (Ne.symm hreg)
  refine ⟨y, hyZ, w, fun r hr => ⟨nonneg r, ?_, ?_⟩⟩
  · refine ⟨fun h x hx => ?_, fun h => h y hyZ⟩
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs hr with hpos | hneg
    · exact zeroOn r hpos h x hx
    · have h0 : β (-r) y = 0 := by rw [map_neg, LinearMap.neg_apply, h, neg_zero]
      simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using zeroOn (-r) hneg h0 x hx
  · rw [F73.RootApi.mem_positiveRoots_iff_form_pos Q.cs hopen
      (F16.Glue.geometricRepresentation_mem_roots Q.cs w hr), F16.Glue.geometricForm_geometricRepresentation]
    change 0 < β r q ↔ β r y < 0 ∨ β r y = 0 ∧ r ∈ positiveRoots Q.cs
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs hr with hpos | hneg
    · rcases eq_or_lt_of_le (nonneg r hpos) with h | h
      · simp [h.symm, hpos, at_zero r hpos h.symm]
      · simp [not_lt.mpr h.le, ne_of_gt h, not_lt.mpr (at_pos r hpos h).le]
    · have hn : ¬ r ∈ positiveRoots Q.cs := by
        intro hp
        have hp0 := hp' r hp
        have hn0 := hp' (-r) hneg
        simp only [map_neg, LinearMap.neg_apply] at hn0
        linarith
      rcases eq_or_lt_of_le (nonneg (-r) hneg) with h | h
      · have hy0 : β r y = 0 := by
          simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using h.symm
        have hq := at_zero (-r) hneg (by simp [hy0])
        simp only [map_neg, LinearMap.neg_apply] at hq
        simp [hy0, hn, not_lt.mpr (by linarith : β r q ≤ 0)]
      · have hq := at_pos (-r) hneg h
        simp only [map_neg, LinearMap.neg_apply] at h hq
        simp [show β r y < 0 by linarith, show 0 < β r q by linarith]

open private memBlock pfLe pfLabels pfShift from Library.Steps.P1blk

private theorem block_contains_intermediate (Q : CoxFactor) (χ : Bicolouring Q.cs)
    {D C : Finset ((Q.B →₀ ℝ) × ℕ)} {u z : Q.G} {S : Finset (FussVtx Q.B)}
    (hz : u⁻¹ * z ∈ P1C53B.WF Q.cs χ D)
    (hD : pf χ D u ⊆ S) (hS : S ⊆ pf χ C z) :
    S ∈ P1BLK.parkBlock Q.cs χ D C u := by
  classical
  let f := C.filter (fun a => P1FCP.vtxL Q.cs χ z a ∈ S)
  have hDz : pf χ D u = pf χ D z := pfShift χ hz
  have hf : D ⊆ f := by
    intro a ha
    have haC := ((pfLe χ).1 (hD.trans hS)).1 ha
    refine Finset.mem_filter.mpr ⟨haC, hD ?_⟩
    rw [hDz, P1FCP.pf_eq]
    exact Finset.mem_image_of_mem _ ha
  have he : pf χ f z = S := by
    rw [P1FCP.pf_eq]
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp ha).2
    · intro hb
      have h := hS hb
      rw [P1FCP.pf_eq] at h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hb⟩)
  have e : u * (u⁻¹ * z) = z := by group
  exact (memBlock χ).2 ⟨f, u⁻¹ * z, hf, Finset.filter_subset _ _, hz, by simpa only [e] using he⟩

private theorem blockLY_complex (Q : CoxFactor) (χ : Bicolouring Q.cs)
    {D C : Finset ((Q.B →₀ ℝ) × ℕ)} {u : Q.G} {Z : Submodule ℝ (Q.B →₀ ℝ)}
    (hmin : pf χ D u ∈ P1BLK.parkBlock Q.cs χ D C u) :
    IsComplex (blockLY Q.cs χ D C u Z) := by
  classical
  let A := pf χ D u
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, hmin, Finset.sdiff_self _⟩, by simp⟩, ?_⟩
  intro T hT S hST
  obtain ⟨hT0, hpts⟩ := Finset.mem_filter.mp hT
  obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hT0
  have hd : Disjoint S A := Finset.disjoint_left.mpr (fun v hv hvA =>
    (Finset.mem_sdiff.mp (hST hv)).2 hvA)
  obtain ⟨f, v, hfD, hfC, hv, rfl⟩ := (memBlock χ).1 hT'
  have hAz : A ⊆ pf χ C (u * v) := (pfLe χ).2 ⟨hfD.trans hfC, by simpa [← mul_assoc] using hv⟩
  have hz : u⁻¹ * (u * v) ∈ P1C53B.WF Q.cs χ D := by simpa [← mul_assoc] using hv
  have hface : pf χ f (u * v) ⊆ pf χ C (u * v) := by
    rw [P1FCP.pf_eq, P1FCP.pf_eq]
    exact Finset.image_subset_image hfC
  have hSf : S ⊆ pf χ C (u * v) := hST.trans (Finset.sdiff_subset.trans hface)
  have hB := block_contains_intermediate Q χ hz
    (show A ⊆ S ∪ A from Finset.subset_union_right) (Finset.union_subset hSf hAz)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨S ∪ A, hB, Finset.union_sdiff_cancel_right hd⟩, fun a ha => hpts a (hST ha)⟩

private theorem unique_least_interval (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (u : Q.G) :
    ∃! v : Q.G, v ∈ P1C53B.WF Q.cs χ (Dset χ m ρ C) ∧
      Tset Q.cs χ m ρ C (u * v) = Dset χ m ρ C := by
  classical
  let D := Dset χ m ρ C
  have hDC : D ⊆ C := Finset.filter_subset _ _
  have hb := P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  have hmin := (hb.2.2.2.2.2.1 C u hC).1
  obtain ⟨intervals, unique⟩ := hb.2.2.2.2.2.2.2.2
  rw [intervals C u hC] at hmin
  obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.mp hmin
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨f, hf, he⟩ := Finset.mem_image.mp h
  have hfD : f = D := pfLabels χ he
  subst f
  have ht : Tset Q.cs χ m ρ C (u * v) = D :=
    Finset.Subset.antisymm (Finset.mem_filter.mp hf).2 (fun a ha =>
      (P1FCP.mem_Tset Q.cs χ m ρ C (u * v) a).2 (Or.inl ha))
  refine ⟨v, ⟨hv, ht⟩, fun v' hv' => ?_⟩
  have hw : u⁻¹ * (u * v') ∈ P1C53B.WF Q.cs χ D := by simpa [← mul_assoc] using hv'.1
  have he' := pfShift χ hw
  exact unique C u v' v D D hC hv'.1 hv (by rw [hv'.2]) hDC (by rw [ht]) hDC (he'.symm.trans he.symm)

/-- If all omitted wall normals pair with a point of the flat with the same weak sign,
their pairings with that point vanish. -/
private theorem wall_zero_outside_flat (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (z : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hD : P1BLC.spanPts (pf χ (Dset χ m ρ C) z) ≤ Z)
    (y : Q.B →₀ ℝ) (hy : y ∈ Z) :
    let β := CoxeterMatrix.geometricForm Q.M
    let σ := CoxeterSystem.geometricRepresentation Q.cs
    let p := fun a => σ z (lamL χ a)
    let r := fun a => σ z (wallR Q.cs (lamL χ) C a)
    (∀ a ∈ C, p a ∉ Z → 0 ≤ β (r a) y) ∨ (∀ a ∈ C, p a ∉ Z → β (r a) y ≤ 0) →
    ∀ a ∈ C, p a ∉ Z → β (r a) y = 0 := by
  classical
  let β := CoxeterMatrix.geometricForm Q.M
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let D := Dset χ m ρ C
  let U := C \ D
  let g := wallR Q.cs (lamL χ) C
  let p (a : (Q.B →₀ ℝ) × ℕ) := σ z (lamL χ a)
  let r (a : (Q.B →₀ ℝ) × ℕ) := σ z (g a)
  change (∀ a ∈ C, p a ∉ Z → 0 ≤ β (r a) y) ∨ (∀ a ∈ C, p a ∉ Z → β (r a) y ≤ 0) → _
  intro hsign a ha haZ
  have hDZ (b) (hb : b ∈ D) : p b ∈ Z := by
    apply (spanPts_le_iff _).1 hD (P1FCP.vtxL Q.cs χ z b)
    rw [P1FCP.pf_eq]
    exact Finset.mem_image_of_mem _ hb
  have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨ha, fun hb => haZ (hDZ a hb)⟩
  have hi : ∃ i ∈ P, β (simpleRoot i) (p a) ≠ 0 := by
    by_contra! h
    exact haZ ((hZ (p a)).2 h)
  obtain ⟨i, hi, hia⟩ := hi
  have hDC : D ⊆ C := Finset.filter_subset _ _
  have hdata := HXP1T51BAux.P1MIN5.minimal_cluster_data Q.irr χ hm hρ hC hDC
    (P1F3R.minimal_of_D χ m ρ hρ C D hC (Finset.Subset.refl _))
  let t := σ z⁻¹ (simpleRoot i)
  have htt : σ z t = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have horth (b) (hb : b ∈ D) : β t (lamL χ b) = 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation Q.cs z, htt]
    exact (hZ (p b)).1 (hDZ b hb) i hi
  have ht := F16.Glue.geometricRepresentation_mem_roots Q.cs z⁻¹ (HXFUSS.simple_pos Q i).1
  have ex : ∃ c : (Q.B →₀ ℝ) × ℕ → ℝ, (∀ b ∈ U, 0 ≤ c b) ∧
      ((∑ b ∈ U, c b • r b) = simpleRoot i ∨ (∑ b ∈ U, c b • r b) = -simpleRoot i) := by
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs ht with ht' | ht'
    · obtain ⟨c, hc, e⟩ := hdata.2.2.2 t ⟨ht', horth⟩
      refine ⟨c, hc, Or.inl ?_⟩
      simpa only [htt, r, map_sum, map_smul] using (congrArg (σ z) e).symm
    · obtain ⟨c, hc, e⟩ := hdata.2.2.2 (-t) ⟨ht', fun b hb => by
        rw [map_neg, LinearMap.neg_apply, show CoxeterMatrix.geometricForm Q.M t (lamL χ b) = 0 from horth b hb, neg_zero]⟩
      refine ⟨c, hc, Or.inr ?_⟩
      simpa only [htt, r, map_neg, map_sum, map_smul] using (congrArg (σ z) e).symm
  obtain ⟨c, hc, he⟩ := ex
  have eval (x : Q.B →₀ ℝ) : β (∑ b ∈ U, c b • r b) x =
      ∑ b ∈ U, c b * β (r b) x := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have eval_one (b) (hb : b ∈ U) : β (∑ d ∈ U, c d • r d) (p b) = c b * β (r b) (p b) := by
    rw [eval, Finset.sum_eq_single_of_mem b hb]
    intro d hd hdb
    have h :=
      (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC d (Finset.mem_sdiff.mp hd).1).2.1
        b (Finset.mem_sdiff.mp hb).1 (Ne.symm hdb)
    change c d * CoxeterMatrix.geometricForm Q.M (σ z (g d)) (σ z (lamL χ b)) = 0
    rw [F16.Glue.geometricForm_geometricRepresentation, show β (g d) (lamL χ b) = 0 from h, mul_zero]
  have hc0 (b) (hb : b ∈ U) (hbZ : p b ∈ Z) : c b = 0 := by
    have hz : β (simpleRoot i) (p b) = 0 := (hZ (p b)).1 hbZ i hi
    have hmul : c b * β (r b) (p b) = 0 := by
      rw [← eval_one b hb]
      rcases he with he | he <;> rw [he] <;> simp [hz]
    have hdiag : β (r b) (p b) ≠ 0 := by
      rw [show β (r b) (p b) = β (g b) (lamL χ b) from
        F16.Glue.geometricForm_geometricRepresentation Q.cs z _ _]
      exact (P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC b (Finset.mem_sdiff.mp hb).1).2.2
    exact (mul_eq_zero.mp hmul).resolve_right hdiag
  have hca : c a ≠ 0 := by
    intro hcza
    have h := eval_one a haU
    rw [hcza, zero_mul] at h
    rcases he with he | he
    · exact hia (he ▸ h)
    · rw [he, map_neg, LinearMap.neg_apply, neg_eq_zero] at h
      exact hia h
  have hsum : (∑ b ∈ U, c b * β (r b) y) = 0 := by
    rw [← eval]
    have hz : β (simpleRoot i) y = 0 := (hZ y).1 hy i hi
    rcases he with he | he <;> rw [he] <;> simp [hz]
  have hmul : c a * β (r a) y = 0 := by
    rcases hsign with hnonneg | hnonpos
    · apply (Finset.sum_eq_zero_iff_of_nonneg ?_).1 hsum a haU
      intro b hb
      by_cases h : p b ∈ Z
      · simp [hc0 b hb h]
      · exact mul_nonneg (hc b hb) (hnonneg b (Finset.mem_sdiff.mp hb).1 h)
    · have hnonneg (b) (hb : b ∈ U) : 0 ≤ -(c b * β (r b) y) := by
        by_cases h : p b ∈ Z
        · simp [hc0 b hb h]
        · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hc b hb)
            (hnonpos b (Finset.mem_sdiff.mp hb).1 h))
      have hn : (∑ b ∈ U, -(c b * β (r b) y)) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
      exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hn a haU)
  exact (mul_eq_zero.mp hmul).resolve_left hca

open Classical in
private theorem critical_interval_iff (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    {y : Q.B →₀ ℝ} (hy : y ∈ Z) {w : Q.G}
    (hroot : let β := CoxeterMatrix.geometricForm Q.M
      let σ := CoxeterSystem.geometricRepresentation Q.cs
      ∀ r ∈ roots Q.cs,
        (r ∈ positiveRoots Q.cs → 0 ≤ β r y) ∧
        (β r y = 0 ↔ ∀ x ∈ Z, β r x = 0) ∧
        (σ w r ∈ positiveRoots Q.cs ↔ β r y < 0 ∨ β r y = 0 ∧ r ∈ positiveRoots Q.cs))
    (z : Q.G) (hD : P1BLC.spanPts (pf χ (Dset χ m ρ C) z) ≤ Z) :
    (pf χ (Tset Q.cs χ m ρ C z) z = (pf χ C z).filter (fun a => a.pt ∈ Z)) ↔
      Tset Q.cs χ m ρ C (w * z) = Dset χ m ρ C := by
  classical
  let β := CoxeterMatrix.geometricForm Q.M
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let D := Dset χ m ρ C
  let g := wallR Q.cs (lamL χ) C
  let p (a : (Q.B →₀ ℝ) × ℕ) := σ z (lamL χ a)
  let r (a : (Q.B →₀ ℝ) × ℕ) := σ z (g a)
  let F := C.filter (fun a => p a ∈ Z)
  have filtr : (pf χ C z).filter (fun a => a.pt ∈ Z) = pf χ F z := by
    rw [P1FCP.pf_eq, P1FCP.pf_eq, Finset.filter_image]
    rfl
  have Dz (a) (ha : a ∈ D) : p a ∈ Z := by
    apply (spanPts_le_iff _).1 hD (P1FCP.vtxL Q.cs χ z a)
    rw [P1FCP.pf_eq]
    exact Finset.mem_image_of_mem _ ha
  have wall (a) (ha : a ∈ C) := P1MIN2.l44_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm C hC a ha
  have hR (v : Q.G) (a) (ha : a ∈ C) : σ v (g a) ∈ roots Q.cs :=
    F16.Glue.geometricRepresentation_mem_roots Q.cs _ (wall a ha).1.1
  have posNotNeg {b : Q.B →₀ ℝ} (hp : b ∈ positiveRoots Q.cs) (hn : -b ∈ positiveRoots Q.cs) :
      False := by
    apply F16.Glue.root_ne_zero Q.cs hp.1
    ext i
    have hn' := hn.2 i
    simp only [Finsupp.neg_apply] at hn'
    have hp' := hp.2 i
    simp only [Finsupp.zero_apply]
    linarith
  have memT (v : Q.G) (a) (ha : a ∈ C) (haD : a ∉ D) :
      a ∈ Tset Q.cs χ m ρ C v ↔ -(σ v (g a)) ∈ positiveRoots Q.cs := by
    rw [P1FCP.mem_Tset]
    simp only [show a ∉ Dset χ m ρ C from haD, ha, false_or, true_and]
    exact Iff.rfl
  have allPos (v : Q.G) :
      Tset Q.cs χ m ρ C v = D ↔ ∀ a ∈ C, a ∉ D → σ v (g a) ∈ positiveRoots Q.cs := by
    constructor
    · intro e a ha haD
      apply (F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs (hR v a ha)).resolve_right
      intro hn
      exact haD (e ▸ (memT v a ha haD).2 hn)
    · intro h
      apply Finset.Subset.antisymm
      · intro a ha
        by_contra hn
        have haC := P1FCP.Tset_sub Q.cs χ m ρ C v ha
        exact posNotNeg (h a haC hn) ((memT v a haC hn).1 ha)
      · intro a ha
        exact (P1FCP.mem_Tset Q.cs χ m ρ C v a).2 (Or.inl ha)
  have moved (a) (ha : a ∈ C) : σ (w * z) (g a) ∈ positiveRoots Q.cs ↔
      β (r a) y < 0 ∨ β (r a) y = 0 ∧ r a ∈ positiveRoots Q.cs := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact (hroot (r a) (hR z a ha)).2.2
  have nzer (a) (ha : a ∈ C) (h : p a ∈ Z) : β (r a) y ≠ 0 := by
    intro he
    have hz := ((hroot (r a) (hR z a ha)).2.1.mp he) (p a) h
    have he' : CoxeterMatrix.geometricForm Q.M (σ z (g a)) (σ z (lamL χ a)) = 0 := hz
    rw [F16.Glue.geometricForm_geometricRepresentation] at he'
    exact (wall a ha).2.2 he'
  have negForm (a) (ha : a ∈ C) (hn : -r a ∈ positiveRoots Q.cs) : β (r a) y ≤ 0 := by
    have hz := (hroot (-r a) ((F16.Glue.neg_mem_roots_iff Q.cs _).2 (hR z a ha))).1 hn
    simpa only [map_neg, LinearMap.neg_apply, neg_nonneg] using hz
  rw [filtr, allPos]
  constructor
  · intro hp
    have e : Tset Q.cs χ m ρ C z = F := pfLabels χ hp
    have outPos (a) (ha : a ∈ C) (haZ : p a ∉ Z) : r a ∈ positiveRoots Q.cs := by
      have haD : a ∉ D := fun ht => haZ (Dz a ht)
      apply (F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs (hR z a ha)).resolve_right
      intro hneg
      have hf : a ∈ F := e ▸ (memT z a ha haD).2 hneg
      exact haZ (Finset.mem_filter.mp hf).2
    have hz := wall_zero_outside_flat Q χ hm ρ hρ C hC z Z P hZ hD y hy
      (Or.inl (fun a ha haZ => (hroot (r a) (hR z a ha)).1 (outPos a ha haZ)))
    intro a ha haD
    apply (moved a ha).2
    by_cases haZ : p a ∈ Z
    · have haT : a ∈ Tset Q.cs χ m ρ C z := e.symm ▸ Finset.mem_filter.mpr ⟨ha, haZ⟩
      exact Or.inl (lt_of_le_of_ne (negForm a ha ((memT z a ha haD).1 haT)) (nzer a ha haZ))
    · exact Or.inr ⟨hz a ha haZ, outPos a ha haZ⟩
  · intro hs
    have nonpos (a) (ha : a ∈ C) (haZ : p a ∉ Z) : β (r a) y ≤ 0 := by
      have h := (moved a ha).1 (hs a ha (fun haD => haZ (Dz a haD)))
      exact h.elim (fun h => h.le) (fun h => h.1.le)
    have hz := wall_zero_outside_flat Q χ hm ρ hρ C hC z Z P hZ hD y hy (Or.inr nonpos)
    suffices e : Tset Q.cs χ m ρ C z = F by rw [e]
    apply Finset.Subset.antisymm
    · intro a ha
      have haC := P1FCP.Tset_sub Q.cs χ m ρ C z ha
      refine Finset.mem_filter.mpr ⟨haC, ?_⟩
      by_contra haZ
      have haD : a ∉ D := fun h => haZ (Dz a h)
      have hneg := (memT z a haC haD).1 ha
      have hpos := (moved a haC).1 (hs a haC haD)
      rw [hz a haC haZ] at hpos
      exact posNotNeg (hpos.resolve_left (lt_irrefl 0)).2 hneg
    · intro a ha
      obtain ⟨haC, haZ⟩ := Finset.mem_filter.mp ha
      by_cases haD : a ∈ D
      · exact (P1FCP.mem_Tset Q.cs χ m ρ C z a).2 (Or.inl haD)
      · apply (memT z a haC haD).2
        have hl := ((moved a haC).1 (hs a haC haD)).resolve_right
          (fun h => nzer a haC haZ h.1)
        exact (F73.RootApi.pos_or_neg_mem_positiveRoots Q.cs (hR z a haC)).resolve_left
          (fun hh => not_lt_of_ge ((hroot (r a) (hR z a haC)).1 hh) hl)

set_option maxHeartbeats 2000000 in
private theorem standard_block_homology (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (u : Q.G)
    (Z : Submodule ℝ (Q.B →₀ ℝ)) (P : Finset Q.B)
    (hZ : ∀ x, x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0)
    (hbase : P1BLC.spanPts (pf χ (Dset χ m ρ C) u) ≤ Z) :
    let D := Dset χ m ρ C
    let L := blockLY Q.cs χ D C u Z
    let d := (Module.finrank ℝ Z : ℤ) - ((pf χ D u).card : ℤ) - 1
    (∀ k : ℤ, k ≠ d → Subsingleton (homology L k)) ∧
      Module.Free ℤ (homology L d) ∧ Module.Finite ℤ (homology L d) ∧
      Module.finrank ℤ (homology L d) = 1 := by
  classical
  let D := Dset χ m ρ C
  let A := pf χ D u
  let L := blockLY Q.cs χ D C u Z
  let d := Module.finrank ℝ Z - A.card
  have hb := P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  obtain ⟨hmin, hleast⟩ := hb.2.2.2.2.2.1 C u hC
  have hfull : P1BLK.parkBlock Q.cs χ D C u ⊆ cpfL Q.cs χ m := hb.1 C u hC
  have hdim := (face_span (Q := Q) hm (hfull hmin)).2
  have hle : A.card ≤ Module.finrank ℝ Z := hdim ▸ Submodule.finrank_mono hbase
  have hshift : (d : ℤ) - 1 = (Module.finrank ℝ Z : ℤ) - (A.card : ℤ) - 1 := by
    dsimp [d]
    omega
  obtain ⟨N, Cs, zs, hlist⟩ := listing_exists Q.cs χ m ρ hρ
  obtain ⟨hint, _⟩ := P1MIN6.thm51a_proved Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ N Cs zs hlist
  let F (i : ℕ) := pf χ (Cs i) (zs i)
  let R (i : ℕ) := pf χ (Tset Q.cs χ m ρ (Cs i) (zs i)) (zs i)
  let G (i : ℕ) := (F i).filter (fun a => a.pt ∈ Z)
  let I := {i : Fin N // Cs i = C ∧ zs i ∈ (P1C53B.WF Q.cs χ D).image (fun v => u * v) ∧ R i ⊆ G i}
  let key (i : I) : ℕ := i.1.1
  have keyInj : Function.Injective key := fun _ _ h => Subtype.ext (Fin.ext h)
  let Ft (i : I) := G (key i) \ A
  let Rt (i : I) := R (key i) \ A
  have hz (i : I) : u⁻¹ * zs (key i) ∈ P1C53B.WF Q.cs χ D := by
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp i.2.2.1
    rw [← he]
    simpa [← mul_assoc] using hv
  have hAR (i : I) : A ⊆ R (key i) := by
    apply (pfLe χ).2
    refine ⟨?_, hz i⟩
    intro a ha
    exact (P1FCP.mem_Tset Q.cs χ m ρ _ _ a).2 (Or.inl (show a ∈ Dset χ m ρ (Cs (key i)) by
      rw [show Cs (key i) = C from i.2.1]; exact ha))
  have hRG (i : I) : R (key i) ⊆ G (key i) := i.2.2.2
  have hAG (i : I) : A ⊆ G (key i) := (hAR i).trans (hRG i)
  have hGF (i : ℕ) : G i ⊆ F i := Finset.filter_subset _ _
  have hF (i : I) : Ft i ∈ L := by
    have hSub : G (key i) ⊆ pf χ C (zs (key i)) := by simpa [F, i.2.1, key] using hGF (key i)
    have hBG := block_contains_intermediate Q χ (C := C) (hz i) (hAG i) hSub
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨G (key i), hBG, rfl⟩,
      fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩
  have hcard (i : I) : (Ft i).card = d := by
    have he := standard_facet_m Q χ hm ρ hρ (Cs (key i)) (hlist.1 _ i.1.2) (zs (key i)) Z P hZ (hRG i)
    have hsum := Finset.card_sdiff_add_card_eq_card (hAG i)
    change (Ft i).card + A.card = (G (key i)).card at hsum
    change (G (key i)).card = Module.finrank ℝ Z at he
    omega
  have cover (T) (hT : T ∈ L) : ∃ i : I, Rt i ⊆ T ∧ T ⊆ Ft i := by
    obtain ⟨hT0, hpts⟩ := Finset.mem_filter.mp hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT0
    have hOut := (hb.2.2.2.2.2.2.2.2.1 C u hC)
    have hSi := hS
    rw [hOut] at hSi
    obtain ⟨z, hz, he⟩ := Finset.mem_biUnion.mp hSi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hfC, hfT⟩ := Finset.mem_filter.mp hf
    obtain ⟨i, hi, hCi, hzi⟩ := hlist.2.1 C (u * v) hC
    have hRF : R i ⊆ pf χ f (u * v) := by
      simp only [R, hCi, hzi]
      rw [P1FCP.pf_eq, P1FCP.pf_eq]
      exact Finset.image_subset_image hfT
    have hSG : pf χ f (u * v) ⊆ G i := by
      intro a ha
      apply Finset.mem_filter.mpr
      constructor
      · simp only [F, hCi, hzi]
        rw [P1FCP.pf_eq] at ha ⊢
        exact Finset.image_subset_image (Finset.mem_powerset.mp hfC) ha
      · by_cases haA : a ∈ A
        · exact (spanPts_le_iff _).1 hbase a haA
        · exact hpts a (Finset.mem_sdiff.mpr ⟨ha, haA⟩)
    let j : I := ⟨⟨i, hi⟩, hCi, hzi.symm ▸ Finset.mem_image_of_mem _ hv, hRF.trans hSG⟩
    exact ⟨j, Finset.sdiff_subset_sdiff hRF (Finset.Subset.refl _),
      Finset.sdiff_subset_sdiff hSG (Finset.Subset.refl _)⟩
  have first (i : I) (T) (hRi : Rt i ⊆ T) (hTi : T ⊆ Ft i)
      (j : I) (hTj : T ⊆ Ft j) : key i ≤ key j := by
    have hTF (b : I) (hTb : T ⊆ Ft b) : T ∪ A ⊆ F (key b) :=
      Finset.union_subset (hTb.trans (Finset.sdiff_subset.trans (hGF _))) ((hAG b).trans (hGF _))
    have hRS : R (key i) ⊆ T ∪ A := by
      have h := Finset.union_subset_union hRi (Finset.Subset.refl A)
      rw [Finset.sdiff_union_of_subset (hAR i)] at h
      exact h
    have hfirst := ((hint (key i) i.1.2).2.2 (T ∪ A) (hTF i hTi)).2 hRS
    exact le_of_not_gt (fun hj => hfirst.2 (key j) hj (hTF j hTj))
  obtain ⟨y, hy, w, hroot⟩ := flat_root_signs Q P Z hZ
  have iffCrit (z : Q.G) (hz' : u⁻¹ * z ∈ P1C53B.WF Q.cs χ D) :=
    critical_interval_iff Q χ hm ρ hρ C hC Z P hZ hy hroot z (by rw [← pfShift χ hz']; exact hbase)
  obtain ⟨v, hv, hvuniq⟩ := unique_least_interval Q χ hm ρ hρ C hC (w * u)
  have eqT : Tset Q.cs χ m ρ C (w * (u * v)) = D := by rw [← mul_assoc, hv.2]
  have hv' : u⁻¹ * (u * v) ∈ P1C53B.WF Q.cs χ D := by simpa [← mul_assoc] using hv.1
  have hc := (iffCrit (u * v) hv').2 eqT
  obtain ⟨i, hi, hCi, hzi⟩ := hlist.2.1 C (u * v) hC
  have hRGi : R i = G i := by simpa only [R, G, F, hCi, hzi] using hc
  let i₀ : I := ⟨⟨i, hi⟩, hCi, hzi.symm ▸ Finset.mem_image_of_mem _ hv.1, hRGi.le⟩
  have single : ∃! i : I, Rt i = Ft i := by
    refine ⟨i₀, congrArg (fun S : Finset (FussVtx Q.B) => S \ A) hRGi, fun j hj => ?_⟩
    have hRGj : R (key j) = G (key j) := by
      have h := congrArg (fun S : Finset (FussVtx Q.B) => S ∪ A) hj
      simpa only [Rt, Ft, Finset.sdiff_union_of_subset (hAR j), Finset.sdiff_union_of_subset (hAG j)] using h
    have hcj : pf χ (Tset Q.cs χ m ρ C (zs (key j))) (zs (key j)) =
        (pf χ C (zs (key j))).filter (fun a => a.pt ∈ Z) := by
      simpa only [R, G, F, show Cs (key j) = C from j.2.1] using hRGj
    have hh := (iffCrit (zs (key j)) (hz j)).1 hcj
    have he : w * u * (u⁻¹ * zs (key j)) = w * zs (key j) := by group
    have hvj := hvuniq (u⁻¹ * zs (key j)) ⟨hz j, by rw [he, hh]⟩
    have hzj : zs (key j) = u * v := by
      rw [← hvj]
      group
    apply keyInj
    exact hlist.2.2.1 _ j.1.2 i hi (j.2.1.trans hCi.symm) (hzj.trans hzi.symm)
  have hL := homology_of_single_full_interval L (blockLY_complex Q χ hmin) d Ft Rt key keyInj
    hcard hF (fun i => Finset.sdiff_subset_sdiff (hRG i) (Finset.Subset.refl _)) cover first single
  let k₀ := (Module.finrank ℝ Z : ℤ) - (A.card : ℤ) - 1
  change (∀ k : ℤ, k ≠ k₀ → Subsingleton (homology L k)) ∧
    Module.Free ℤ (homology L k₀) ∧ Module.Finite ℤ (homology L k₀) ∧
    Module.finrank ℤ (homology L k₀) = 1
  have eq : (d : ℤ) - 1 = k₀ := hshift
  rw [← eq]
  exact hL

private theorem block_flat_image (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (u w : Q.G)
    {Y Z : Submodule ℝ (Q.B →₀ ℝ)}
    (hZ : ∀ x, x ∈ Y ↔ CoxeterSystem.geometricRepresentation Q.cs w x ∈ Z) :
    blockLY Q.cs χ (Dset χ m ρ C) C (w * u) Z =
      (blockLY Q.cs χ (Dset χ m ρ C) C u Y).image (Finset.map (vertexMove Q w)) := by
  classical
  let D := Dset χ m ρ C
  let e := vertexMove Q w
  have hb := P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  have hB : P1BLK.parkBlock Q.cs χ D C (w * u) =
      (P1BLK.parkBlock Q.cs χ D C u).image (Finset.map e) := by
    have he : Finset.map e = fun S => S.image (P1BLK.actVtx Q.cs w) := by
      funext S
      ext a
      rw [Finset.mem_map, Finset.mem_image] <;> rfl
    rw [he]
    exact hb.2.2.2.2.1 C u w hC
  have hmapped (S T : Finset (FussVtx Q.B)) : (S \ T).map e = S.map e \ T.map e := by
    ext a
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hvS, hvT⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨v, hvS, rfl⟩, ?_⟩
      rintro h'
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h'
      exact hvT (e.injective he ▸ hb)
    · intro h
      obtain ⟨hS, hT⟩ := Finset.mem_sdiff.mp h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hS
      exact Finset.mem_map.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h => hT
        (Finset.mem_map.mpr ⟨v, h, rfl⟩)⟩, rfl⟩
  have hL : blockL Q.cs χ D C (w * u) =
      (blockL Q.cs χ D C u).image (Finset.map e) := by
    unfold blockL
    rw [hB, move_face Q χ w u D, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro S _
    exact (hmapped S (pf χ D u)).symm
  change blockLY Q.cs χ D C (w * u) Z = (blockLY Q.cs χ D C u Y).image (Finset.map e)
  ext S
  simp only [blockLY, hL, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hs⟩
    exact ⟨T, ⟨hT, fun a ha => (hZ a.pt).2 (hs _ (Finset.mem_map.mpr ⟨a, ha, rfl⟩))⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hs⟩, rfl⟩
    refine ⟨⟨T, hT, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact (hZ b.pt).1 (hs b hb)

set_option maxHeartbeats 1000000 in
private theorem block_homology_bundled (Q : CoxFactor) (χ : Bicolouring Q.cs) (hm : 1 ≤ m)
    (ρ : (Q.B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd Q.cs χ m ρ)
    (C : Finset ((Q.B →₀ ℝ) × ℕ)) (hC : IsCl χ m C) (u : Q.G)
    (Y : Submodule ℝ (Q.B →₀ ℝ)) (hY : P2T1.IsFlat Q.cs Y)
    (hbase : P1BLC.spanPts (pf χ (Dset χ m ρ C) u) ≤ Y) :
    let D := Dset χ m ρ C
    let L := blockLY Q.cs χ D C u Y
    let d := (Module.finrank ℝ Y : ℤ) - (Module.finrank ℝ (P1BLC.spanPts (pf χ D u)) : ℤ) - 1
    (∀ k : ℤ, k ≠ d → Subsingleton (homology L k)) ∧
      Module.Free ℤ (homology L d) ∧ Module.Finite ℤ (homology L d) ∧
      Module.finrank ℤ (homology L d) = 1 := by
  classical
  let D := Dset χ m ρ C
  let L := blockLY Q.cs χ D C u Y
  let A := pf χ D u
  let d := (Module.finrank ℝ Y : ℤ) - (A.card : ℤ) - 1
  obtain ⟨w, P, hP⟩ := standard_coordinates Q Y hY
  let σ := CoxeterSystem.geometricRepresentation Q.cs
  let Z := Y.map (σ w)
  have hframe (x : Q.B →₀ ℝ) : x ∈ Y ↔ σ w x ∈ Z := by
    constructor
    · exact fun hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · intro hx
      obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx
      exact (F16.Glue.geometricRepresentation_apply_injective Q.cs w he) ▸ hy
  have hZ (x : Q.B →₀ ℝ) : x ∈ Z ↔ ∀ i ∈ P, CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := by
    have hx := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    have hx' := (hframe (σ w⁻¹ x)).symm.trans (hP (σ w⁻¹ x))
    rwa [hx] at hx'
  let E := LinearEquiv.ofBijective (σ w)
    ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs w, fun x =>
      ⟨σ w⁻¹ x, F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x⟩⟩
  have hrank : Module.finrank ℝ Z = Module.finrank ℝ Y := E.finrank_map_eq Y
  have hbaseZ : P1BLC.spanPts (pf χ D (w * u)) ≤ Z := by
    apply (spanPts_le_iff _).2
    intro a ha
    rw [move_face] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact (hframe b.pt).1 ((spanPts_le_iff _).1 hbase b hb)
  let L' := blockLY Q.cs χ D C (w * u) Z
  have hi : L' = L.image (Finset.map (vertexMove Q w)) :=
    block_flat_image Q χ hm ρ hρ C hC u w hframe
  have hcard : (pf χ D (w * u)).card = A.card := by rw [move_face, Finset.card_map]
  have hhom := standard_block_homology Q χ hm ρ hρ C hC (w * u) Z P hZ hbaseZ
  dsimp only at hhom
  rw [hrank, hcard] at hhom
  obtain ⟨hv, hf, hfin, hr⟩ := hhom
  have hb := P1BLK.unitProof_P1BLK.2.1 Q.B Q.G Q.M Q.cs Q.irr χ m hm ρ hρ
  have hmin := (hb.2.2.2.2.2.1 C u hC).1
  have hdim := (face_span (Q := Q) hm (hb.1 C u hC hmin)).2
  have him := F11.Iso.simpIso_image (vertexMove Q w) L (blockLY_complex Q χ hmin)
  rw [← hi] at him
  have hiso := F16.Glue.simpIso_homIso L L' ((F16.Glue.simpIso_iff_F11 L L').2 him)
  dsimp only
  rw [hdim]
  change (∀ k : ℤ, k ≠ d → Subsingleton (homology L k)) ∧
    Module.Free ℤ (homology L d) ∧ Module.Finite ℤ (homology L d) ∧
    Module.finrank ℤ (homology L d) = 1
  constructor
  · intro k hk
    obtain ⟨E'⟩ := hiso.2 k
    let : Subsingleton (homology L' k) := hv k hk
    exact ⟨fun a b => E'.injective (Subsingleton.elim _ _)⟩
  · obtain ⟨E'⟩ := hiso.2 d
    let : Module.Free ℤ (homology L' d) := hf
    let : Module.Finite ℤ (homology L' d) := hfin
    exact ⟨Module.Free.of_equiv E'.symm, Module.Finite.equiv E'.symm, E'.finrank_eq.trans hr⟩

end Bundled

theorem flat_homology {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
    [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (hρ : IsLabOrd cs χ m ρ)
    (Y : Submodule ℝ (B →₀ ℝ)) (hY : P2T1.IsFlat cs Y) :
    (∀ k : ℤ, k ≠ (Module.finrank ℝ Y : ℤ) - 1 → Subsingleton (homology (cpfFlatM cs χ m Y) k)) ∧
    Module.Free ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
    Module.Finite ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) ∧
    Module.finrank ℤ (homology (cpfFlatM cs χ m Y) ((Module.finrank ℝ Y : ℤ) - 1)) =
      (P1BLC.blkF cs χ m ρ (fun X => X ≤ Y)).ncard := by
  let Q : CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  obtain ⟨hs, hd⟩ := flat_shelling_m Q χ hm ρ hρ Y hY
  have hCM := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ hs
  obtain ⟨hv, hf, hfin⟩ := HXSPHHAux.homology_of_isCM (cpfFlatM cs χ m Y) hCM
  have hr := (flat_rank_m Q χ hm Y hY hs hd).trans (block_count cs hirr χ m hm ρ hρ Y hY).symm
  rw [← hd]
  exact ⟨hv, hf, hfin, by exact_mod_cast hr⟩

end HXP7P37Aux

theorem P7P37.unitProof_P7P37 : P7P37.UNIT_P7P37 := by
  intro B W _ _ M _ _ _ cs hirr χ m hm ρ hρ Y hY
  classical
  have hb := P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ
  have least := hb.2.2.2.2.2.1
  have count := HXP7P37Aux.block_count cs hirr χ m hm ρ hρ Y hY
  constructor
  · intro C u hC h
    exact HXP7P37Aux.excluded_block (least C u hC).2 h
  constructor
  rotate_left
  · obtain ⟨hv, hf, hfin, hr⟩ := HXP7P37Aux.flat_homology cs hirr χ m hm ρ hρ Y hY
    exact ⟨hv, hf, hfin, hr, count⟩
  intro C u hC h
  constructor
  · exact HXP7P37Aux.block_inter_eq (least C u hC).2 (hb.1 C u hC) h
  let Q : F18.CoxFactor := ⟨B, M, W, cs, χ, hirr⟩
  exact HXP7P37Aux.block_homology_bundled Q χ hm ρ hρ C hC u Y hY h
