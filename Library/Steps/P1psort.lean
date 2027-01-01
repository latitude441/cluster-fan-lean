/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1c14t

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1PSORT

open F1 F16 FUSS P1OF
open scoped Classical

/-- A rational top cycle of the positive complex `cpfPos`. -/
def IsRatTopPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, c S ≠ 0 → S ∈ P1T51B.cpfPos cs χ m ∧ S.card = Fintype.card B) ∧ P1HOM.bdCh cs χ m ρ c = 0

/-- Theorem 1.4, last clause, positive complex in the point model. -/
def PSORT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∃ (Φ : Finset (FussVtx B) → Finset (FussVtx B))
        (c β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ),
        P1C14T.FRAMEPOS cs χ m Φ ∧
        -- beta_B = pull-back of a_B, plus c_B
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)),
          β C u S = P1C14T.pullCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (P1HOM.aB cs (P1T51B.swapC χ) m ρ' C u) S + c C u S) ∧
        -- c_B lives on the earlier stages of cpfPos
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1HOM.Fam χ m C → ∀ S, c C u S ≠ 0 →
          S ∈ P1T51B.cpfPos cs χ m ∧ Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C) ∧
        -- its push-forward is the minimum-norm correction
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1HOM.Fam χ m C →
          P1HOM.IsMinCorr cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) C u (P1FRT.pushCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (c C u))) ∧
        -- indexed by the blocks
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), P1HOM.Fam χ m C →
          u⁻¹ * u' ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' C) → β C u = β C u') ∧
        -- rational top cycles
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1HOM.Fam χ m C → IsRatTopPos cs χ m ρ (β C u)) ∧
        -- the law w beta_b = det(w) beta_(wb)
        (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u w : W), P1HOM.Fam χ m C →
          P1HOM.actCh cs w (β C u) = (-1 : ℚ) ^ cs.length w • β C (w * u)) ∧
        -- linearly independent over pairwise distinct blocks
        (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
          (∀ p ∈ s, P1HOM.Fam χ m p.1) →
          (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' p.1))) →
          ∑ p ∈ s, x p • β p.1 p.2 = 0 → ∀ p ∈ s, x p = 0) ∧
        -- spanning
        (∀ z : Finset (FussVtx B) → ℚ, IsRatTopPos cs χ m ρ z →
          ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
            (∀ p ∈ s, P1HOM.Fam χ m p.1) ∧ z = ∑ p ∈ s, x p • β p.1 p.2) ∧
        -- stage orthogonality
        (∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), P1HOM.Fam χ m C → P1HOM.Fam χ m C' → lexLt ρ' C' C →
          ∑ S ∈ P1T51B.cpfPos cs χ m, β C u S * β C' u' S = 0)

def UNIT_P1PSORT : Prop := PSORT

end P1PSORT

section

open F1 F16 FUSS P1OF P1HOM

attribute [local instance] FUSS.FussVtx.linearOrder

open private frameVertex face_bij face_formula target_facet source_size source_in_full source_closed
  push_at push_off push_zero push_inj_supported boundary_push boundary_support push_act from Library.Steps.P1frt
open private pullLinear pull_nonzero pull_push_supported push_pull_supported family_face
  act_supported pos_orthogonality from Library.Steps.P1c14t
open private coset coset_mem wf_mul wf_inv aB_sum aB_support from Library.Steps.P1hom

namespace HXP1PSORTAux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {ρ ρ' : (B →₀ ℝ) × ℕ → ℕ}

local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "swapped" => P1T51B.swapC χ
local notation "Δ" => P1T51B.cpfPos cs χ m
local notation "Δ'" => P1S84BP.famFaces cs swapped m (Fam χ m)
local notation "Φ" => Finset.image (frameVertex χ m)
local notation "ε" => P1FRT.orientSgn χ m ρ ρ'
local notation "pull" => P1C14T.pullCh cs χ m Φ ε
local notation "push" => P1FRT.pushCh cs χ m Φ ε
local notation "RatFam" => IsTopCyc cs swapped m ρ' (Fam χ m)

omit [DecidableEq B] in
private theorem exchanged_cycle_support (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    {d : Chain} (hd : RatFam d) : ∀ T, d T ≠ 0 → T ∈ Δ' := by
  intro T hT
  obtain ⟨C, u, hC, rfl⟩ := hd.1 T hT
  exact family_face hΦ hC u

private theorem push_ratTop (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs swapped m ρ')
    {z : Chain} (hz : P1PSORT.IsRatTopPos cs χ m ρ z) : RatFam (push z) := by
  refine ⟨?_, ?_⟩
  · intro T h
    have hT : T ∈ Δ' := by_contra fun hn => h (push_off χ m ρ ρ' hΦ.1 z hn)
    obtain ⟨S, hS, rfl⟩ := hΦ.1.surjOn hT
    have hn : z S ≠ 0 := fun e => h (by rw [push_at χ m ρ ρ' hΦ.1 z hS, e, mul_zero])
    exact (target_facet χ m hm (Φ S)).1 ⟨hT, (source_size χ m hm hS).trans (hz.1 S hn).2⟩
  · rw [boundary_push χ m ρ ρ' hm hρ hρ' hΦ.1 z (fun S h => (hz.1 S h).1),
      hz.2, push_zero χ m ρ ρ']

private theorem pull_ratTop (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hm : 1 ≤ m) (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs swapped m ρ')
    {d : Chain} (hd : RatFam d) : P1PSORT.IsRatTopPos cs χ m ρ (pull d) := by
  have hsupp (S : Face) (h : pull d S ≠ 0) : S ∈ Δ ∧ S.card = Fintype.card B := by
    obtain ⟨hS, hT⟩ := pull_nonzero h
    have hcard := ((target_facet χ m hm (Φ S)).2 (hd.1 _ hT)).2
    exact ⟨hS, (source_size χ m hm hS).symm.trans hcard⟩
  have hs : ∀ S, pull d S ≠ 0 → S ∈ Δ := fun S h => (hsupp S h).1
  have he : push (pull d) = d := push_pull_supported hΦ (exchanged_cycle_support hΦ hd)
  have hbd : push (bdCh cs χ m ρ (pull d)) = push 0 := by
    rw [← boundary_push χ m ρ ρ' hm hρ hρ' hΦ.1 _ hs, he, hd.2, push_zero χ m ρ ρ']
  refine ⟨hsupp, push_inj_supported χ m ρ ρ' hΦ.1 ?_ (by simp) hbd⟩
  exact boundary_support m χ ρ Δ (source_in_full χ m)
    (fun S hS x _ => source_closed χ m hS (Finset.erase_subset x S)) (pull d) hs

omit [DecidableEq B] in
private theorem pull_commutes (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    {d : Chain} (hd : ∀ T, d T ≠ 0 → T ∈ Δ') (w : W) :
    actCh cs w (pull d) = pull (actCh cs w d) := by
  have hs : ∀ S, pull d S ≠ 0 → S ∈ Δ := fun _ h => (pull_nonzero h).1
  calc
    _ = pull (push (actCh cs w (pull d))) :=
      (pull_push_supported hΦ (act_supported w hs)).symm
    _ = _ := by rw [push_act χ m ρ ρ' hΦ.1, push_pull_supported hΦ hd]

private theorem first_chain_same_block {C : Finset ((B →₀ ℝ) × ℕ)} {u v : W}
    (h : u⁻¹ * v ∈ P1C53B.WF cs swapped (Dset swapped m ρ' C)) :
    aB cs swapped m ρ' C u = aB cs swapped m ρ' C v := by
  have hrev : v⁻¹ * u ∈ P1C53B.WF cs swapped (Dset swapped m ρ' C) := by
    simpa only [mul_inv_rev, inv_inv] using wf_inv h
  have hcoset : coset (κ := swapped) (Dset swapped m ρ' C) u =
      coset (κ := swapped) (Dset swapped m ρ' C) v := by
    ext z
    rw [coset_mem, coset_mem]
    exact ⟨fun hz => by simpa [mul_assoc] using wf_mul hrev hz,
      fun hz => by simpa [mul_assoc] using wf_mul h hz⟩
  funext S
  rw [aB_sum, aB_sum, hcoset]

end HXP1PSORTAux

open HXP1PSORTAux

set_option maxHeartbeats 800000 in
theorem P1PSORT.unitProof_P1PSORT : P1PSORT.UNIT_P1PSORT := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  classical
  let κ := P1T51B.swapC χ
  let Φ : Finset (FussVtx B) → Finset (FussVtx B) := Finset.image (frameVertex χ m)
  let ε := P1FRT.orientSgn χ m ρ ρ'
  let push := P1FRT.pushCh cs χ m Φ ε
  let pull := P1C14T.pullCh cs χ m Φ ε
  let L := pullLinear (cs := cs) (χ := χ) (m := m) (ρ := ρ) (ρ' := ρ') (Φ := Φ)
  have hΦ : P1C14T.FRAMEPOS cs χ m Φ := by
    refine ⟨face_bij χ m hirr hm hρ', ?_⟩
    intro f z _ hp
    change Finset.image (frameVertex χ m) (pf χ f z) = _
    rw [face_formula χ m f z hp]
    congr 1
    ext a
    simp only [P1FCP.mem_image_any]
  obtain ⟨existsMin, -, basis⟩ := (P1HOM.unitProof_P1HOM.1 B W M cs hirr χ m hm ρ hρ ρ' hρ').2
  let c' (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) :=
    if hC : Fam χ m C then Classical.choose (existsMin C u hC).exists else 0
  have hmin (C) (u) (hC : Fam χ m C) : IsMinCorr cs κ m ρ' (Fam χ m) C u (c' C u) := by
    simpa only [c', dite_eq_left hC] using Classical.choose_spec (existsMin C u hC).exists
  obtain ⟨hbd, hlaw, hindep, hspan⟩ := basis c' hmin
  let b (C) (u) := aB cs κ m ρ' C u + c' C u
  let c (C) (u) := pull (c' C u)
  let β (C) (u) := pull (b C u)
  have hb (C) (u) (hC : Fam χ m C) : IsTopCyc cs κ m ρ' (Fam χ m) (b C u) := by
    refine ⟨?_, hbd C u hC⟩
    intro T hT
    by_cases ha : aB cs κ m ρ' C u T = 0
    · have hc' : c' C u T ≠ 0 := by simpa only [b, Pi.add_apply, ha, zero_add] using hT
      obtain ⟨A, v, hA, _, he⟩ := (hmin C u hC).1.1 T hc'
      exact ⟨A, v, hA, he⟩
    · obtain ⟨v, _, he⟩ := aB_support ha
      exact ⟨C, v, hC, he⟩
  have hcorrection (C) (u) (hC : Fam χ m C) :
      IsMinCorr cs κ m ρ' (Fam χ m) C u (push (c C u)) := by
    have hs : ∀ T, c' C u T ≠ 0 → T ∈ P1S84BP.famFaces cs κ m (Fam χ m) := by
      intro T hT
      obtain ⟨A, v, hA, _, rfl⟩ := (hmin C u hC).1.1 T hT
      exact family_face hΦ hA v
    have hpc : push (c C u) = c' C u := push_pull_supported hΦ hs
    rw [hpc]
    exact hmin C u hC
  have hβ (C) (u) (S) : β C u S = pull (aB cs κ m ρ' C u) S + c C u S :=
    congrFun (map_add L (aB cs κ m ρ' C u) (c' C u)) S
  have hpull_sum (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ) :
      pull (∑ p ∈ s, x p • b p.1 p.2) = ∑ p ∈ s, x p • β p.1 p.2 := by
    change L (∑ p ∈ s, x p • b p.1 p.2) = ∑ p ∈ s, x p • L (b p.1 p.2)
    simp only [map_sum, map_smul]
  refine ⟨Φ, c, β, hΦ, hβ, ?_, hcorrection, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C u hC S hS
    obtain ⟨hface, hcoeff⟩ := pull_nonzero hS
    exact ⟨hface, (hmin C u hC).1.1 (Φ S) hcoeff⟩
  · intro C u v hC huv
    have ha : aB cs κ m ρ' C u = aB cs κ m ρ' C v := first_chain_same_block (χ := χ) huv
    have hv : IsMinCorr cs κ m ρ' (Fam χ m) C u (c' C v) := by
      simpa only [IsMinCorr, IsCorr, ha] using hmin C v hC
    obtain ⟨d, _, hd⟩ := existsMin C u hC
    have hc : c' C u = c' C v := (hd _ (hmin C u hC)).trans (hd _ hv).symm
    change pull (aB cs κ m ρ' C u + c' C u) = pull (aB cs κ m ρ' C v + c' C v)
    rw [ha, hc]
  · exact fun C u hC => pull_ratTop hΦ hm hρ hρ' (hb C u hC)
  · intro C u w hC
    calc
      _ = pull (actCh cs w (b C u)) :=
        pull_commutes hΦ (exchanged_cycle_support hΦ (hb C u hC)) w
      _ = pull ((-1 : ℚ) ^ cs.length w • b C (w * u)) := congrArg pull (hlaw C u w hC)
      _ = _ := map_smul L _ _
  · intro s x hs hdistinct hzero
    apply hindep s x hs hdistinct
    let d := ∑ p ∈ s, x p • b p.1 p.2
    have hd : ∀ T, d T ≠ 0 → T ∈ P1S84BP.famFaces cs κ m (Fam χ m) := by
      intro T hn
      by_contra hT
      apply hn
      simp only [d, Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hz : b p.1 p.2 T = 0 := by
        by_contra hne
        exact hT (exchanged_cycle_support hΦ (hb p.1 p.2 (hs p hp)) T hne)
      rw [hz, smul_zero]
    have he : pull d = 0 := (hpull_sum s x).trans hzero
    calc
      d = push (pull d) := (push_pull_supported hΦ hd).symm
      _ = 0 := (congrArg push he).trans (push_zero χ m ρ ρ')
  · intro z hz
    obtain ⟨s, x, hs, he⟩ := hspan (push z) (push_ratTop hΦ hm hρ hρ' hz)
    refine ⟨s, x, hs, ?_⟩
    calc
      z = pull (push z) := (pull_push_supported hΦ (fun S h => (hz.1 S h).1)).symm
      _ = ∑ p ∈ s, x p • β p.1 p.2 := (congrArg pull he).trans (hpull_sum s x)
  · intro C A u v hC hA hlt
    have horth : P1C14T.POSSTORTH cs χ m ρ ρ' Φ :=
      pos_orthogonality hΦ (P1STORTH.unitProof_P1STORTH B W M cs hirr χ m hm ρ hρ ρ' hρ').2
    simpa only [hβ] using horth c hcorrection C A u v hC hA hlt

end
