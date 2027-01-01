/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1psort
public import Library.Steps.Cap33
public import Library.Steps.Cap36
public import Library.Steps.Cap43z

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7POS

open F1 F16 FUSS P1OF

/-- Corollary 4.3 on `cpfPos`: every basis of the rational top cycles has `t^n` vectors, and the matrix of `w` has trace `det(w) t^{dim Fix(w)}`. -/
def TRCPOS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (t : ℤ) : Prop :=
  ∀ (k : ℕ) (β : Fin k → Finset (FussVtx B) → ℚ),
    (∀ i, P1PSORT.IsRatTopPos cs χ m ρ (β i)) → LinearIndependent ℚ β →
    (∀ z, P1PSORT.IsRatTopPos cs χ m ρ z → z ∈ Submodule.span ℚ (Set.range β)) →
      (k : ℤ) = t ^ Fintype.card B ∧
      ∀ (w : W) (A : Matrix (Fin k) (Fin k) ℚ), (∀ j, P1HOM.actCh cs w (β j) = ∑ i, A i j • β i) →
        A.trace = (-1 : ℚ) ^ cs.length w * (t : ℚ) ^
          Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id))

/-- Corollary 3.3 on `cpfPos` for one `w`: in every basis of the rational top cycles, the matrix of `w` has trace `det(w)` times the number of blocks (of the exchanged family) whose base flat lies in `Fix(w)`. -/
def CHARPOS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (w : W) : Prop :=
  ∀ (k : ℕ) (β : Fin k → Finset (FussVtx B) → ℚ),
    (∀ i, P1PSORT.IsRatTopPos cs χ m ρ (β i)) → LinearIndependent ℚ β →
    (∀ z, P1PSORT.IsRatTopPos cs χ m ρ z → z ∈ Submodule.span ℚ (Set.range β)) →
    ∀ A : Matrix (Fin k) (Fin k) ℚ, (∀ j, P1HOM.actCh cs w (β j) = ∑ i, A i j • β i) →
      A.trace = (-1 : ℚ) ^ cs.length w * (CAP33.fixBlk cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) w : ℚ)

/-- Proposition 3.6 on `cpfPos`, supports read through the face map `Φ`. -/
def NOINCPOS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) : Prop :=
  (∃ C, P1HOM.Fam χ m C ∧ (Dset (P1T51B.swapC χ) m ρ' C).Nonempty) →
  ¬ ∃ β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
      (∀ C (u v : W), P1HOM.Fam χ m C →
        u⁻¹ * v ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' C) → β C u = β C v) ∧
      (∀ C (u : W), P1HOM.Fam χ m C →
        P1PSORT.IsRatTopPos cs χ m ρ (β C u) ∧
          ∀ S, β C u S ≠ 0 → Φ S ∈ CAP36.blkFac cs (P1T51B.swapC χ) m ρ' C u) ∧
      (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
        (∀ p ∈ s, P1HOM.Fam χ m p.1) →
        (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
          ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' p.1))) →
        ∑ p ∈ s, x p • β p.1 p.2 = 0 → ∀ p ∈ s, x p = 0) ∧
      (∀ z, P1PSORT.IsRatTopPos cs χ m ρ z →
        ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
          (∀ p ∈ s, P1HOM.Fam χ m p.1) ∧ z = ∑ p ∈ s, x p • β p.1 p.2)

def UNIT_P7POS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∃ Φ : Finset (FussVtx B) → Finset (FussVtx B), P1C14T.FRAMEPOS cs χ m Φ ∧
        (∀ w : W, CHARPOS cs χ m ρ ρ' w) ∧
        TRCPOS cs χ m ρ ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) ∧
        NOINCPOS cs χ m ρ ρ' Φ

end P7POS

namespace HXP7POSAux

open F1 F16 FUSS P1OF P1HOM

attribute [local instance] FUSS.FussVtx.linearOrder

open private frameVertex face_bij face_formula push_inj_supported push_act from Library.Steps.P1frt
open private push_support push_pull_supported from Library.Steps.P1c14t
open private exchanged_cycle_support push_ratTop pull_ratTop from Library.Steps.P1psort

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {ρ ρ' : (B →₀ ℝ) × ℕ → ℕ}

local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "κ" => P1T51B.swapC χ
local notation "Φ" => Finset.image (frameVertex χ m)
local notation "ε" => P1FRT.orientSgn χ m ρ ρ'
local notation "push" => P1FRT.pushCh cs χ m Φ ε
local notation "pull" => P1C14T.pullCh cs χ m Φ ε
local notation "RatPos" => P1PSORT.IsRatTopPos cs χ m ρ
local notation "RatFam" => IsTopCyc cs κ m ρ' (Fam χ m)
local notation "t" => ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)

set_option maxHeartbeats 800000 in
private theorem transport_positive_clauses (hirr : IsIrreducible M) (hm : 1 ≤ m)
    (hρ : IsLabOrd cs χ m ρ) (hρ' : IsLabOrd cs κ m ρ')
    (hchar : ∀ w : W, CAP33.CHARB cs κ m ρ' (Fam χ m) w)
    (htrace : CAP43.TRC cs κ m ρ' (Fam χ m) t)
    (hnoinc : CAP36.NOINC cs κ m ρ' (Fam χ m)) :
    ∃ φ : Face → Face, P1C14T.FRAMEPOS cs χ m φ ∧
      (∀ w : W, P7POS.CHARPOS cs χ m ρ ρ' w) ∧ P7POS.TRCPOS cs χ m ρ t ∧
      P7POS.NOINCPOS cs χ m ρ ρ' φ := by
  classical
  have hΦ : P1C14T.FRAMEPOS cs χ m Φ := by
    refine ⟨face_bij χ m hirr hm hρ', ?_⟩
    intro f z hf hp
    rw [face_formula χ m f z hp]
    congr 1
    ext a
    simp only [P1FCP.mem_image_any]
  let L : Chain →ₗ[ℚ] Chain :=
    { toFun := push
      map_add' := by
        intro c d
        funext T
        change push (c + d) T = push c T + push d T
        simp only [P1FRT.pushCh, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro S _
        by_cases h : Φ S = T <;> simp [h, mul_add]
      map_smul' := by
        intro a c
        funext T
        change push (a • c) T = a * push c T
        simp only [P1FRT.pushCh, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        by_cases h : Φ S = T
        · simp only [ite_eq_left h]
          ring
        · simp [h] }
  have mapsTop {z : Chain} (hz : RatPos z) : RatFam (L z) :=
    push_ratTop hΦ hm hρ hρ' hz
  have ontoTop {d : Chain} (hd : RatFam d) : ∃ z, RatPos z ∧ L z = d :=
    ⟨pull d, pull_ratTop hΦ hm hρ hρ' hd,
      push_pull_supported hΦ (exchanged_cycle_support hΦ hd)⟩
  have commute (w : W) (c : Chain) : L (actCh cs w c) = actCh cs w (L c) :=
    push_act χ m ρ ρ' hΦ.1 c w
  have reflectSum {ι : Type} (s : Finset ι) (x : ι → ℚ) {b : ι → Chain}
      (hb : ∀ i ∈ s, RatPos (b i)) (he : ∑ i ∈ s, x i • L (b i) = 0) :
      ∑ i ∈ s, x i • b i = 0 := by
    refine push_inj_supported χ m ρ ρ' hΦ.1 ?_ (by simp) ?_
    · intro S hS
      by_contra hOff
      apply hS
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : b i S = 0 := by
        by_contra hn
        exact hOff (((hb i hi).1 S hn).1)
      rw [hz, smul_zero]
    · change L (∑ i ∈ s, x i • b i) = L 0
      simpa only [map_sum, map_smul, map_zero] using he
  have carryInd {k : ℕ} {β : Fin k → Chain} (hb : ∀ i, RatPos (β i))
      (hi : LinearIndependent ℚ β) : LinearIndependent ℚ (fun i => L (β i)) := by
    rw [linearIndependent_iff'] at hi ⊢
    intro s x he
    exact hi s x (reflectSum s x (b := β) (fun i _ => hb i) he)
  have carrySpan {k : ℕ} {β : Fin k → Chain}
      (hs : ∀ z, RatPos z → z ∈ Submodule.span ℚ (Set.range β)) :
      ∀ d, RatFam d → d ∈ Submodule.span ℚ (Set.range fun i => L (β i)) := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := ontoTop hd
    change L z ∈ Submodule.span ℚ (Set.range (L ∘ β))
    rw [Set.range_comp, ← Submodule.map_span]
    exact ⟨z, hs z hz, rfl⟩
  have carryMatrix {k : ℕ} {β : Fin k → Chain} (w : W) {A : Matrix (Fin k) (Fin k) ℚ}
      (hA : ∀ j, actCh cs w (β j) = ∑ i, A i j • β i) :
      ∀ j, actCh cs w (L (β j)) = ∑ i, A i j • L (β i) := by
    intro j
    calc
      _ = L (actCh cs w (β j)) := (commute w (β j)).symm
      _ = _ := by rw [hA j]; simp only [map_sum, map_smul]
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · intro w k β hb hi hs A hA
    exact hchar w k (fun i => L (β i)) (fun i => mapsTop (hb i))
      (carryInd hb hi) (carrySpan hs) A (carryMatrix w hA)
  · intro k β hb hi hs
    obtain ⟨hrank, htr⟩ := htrace k (fun i => L (β i)) (fun i => mapsTop (hb i))
      (carryInd hb hi) (carrySpan hs)
    exact ⟨hrank, fun w A hA => htr w A (carryMatrix w hA)⟩
  · rintro hdesc ⟨β, hblock, hcycles, hind, hspan⟩
    apply hnoinc hdesc
    refine ⟨fun C u => L (β C u), ?_, ?_, ?_, ?_⟩
    · intro C u v hC huv
      exact congrArg (fun z => L z) (hblock C u v hC huv)
    · intro C u hC
      obtain ⟨hc, hsupport⟩ := hcycles C u hC
      refine ⟨mapsTop hc, ?_⟩
      change ∀ T, push (β C u) T ≠ 0 → T ∈ CAP36.blkFac cs κ m ρ' C u
      exact push_support (Q := fun T => T ∈ CAP36.blkFac cs κ m ρ' C u) hsupport
    · intro s x hC hdistinct he
      exact hind s x hC hdistinct
        (reflectSum s x (b := fun p => β p.1 p.2) (fun p hp => (hcycles p.1 p.2 (hC p hp)).1) he)
    · intro d hd
      obtain ⟨z, hz, rfl⟩ := ontoTop hd
      obtain ⟨s, x, hC, he⟩ := hspan z hz
      exact ⟨s, x, hC, by rw [he]; simp only [map_sum, map_smul]⟩

end HXP7POSAux

theorem P7POS.unitProof_P7POS : P7POS.UNIT_P7POS := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  exact HXP7POSAux.transport_positive_clauses hirr hm hρ hρ'
    (fun w => (CAP33.unitProof_CAP33 B W M cs hirr χ m hm ρ hρ ρ' hρ' w).2)
    (CAP43Z.unitProof_CAP43Z B W M cs hirr χ m hm ρ hρ ρ' hρ').2
    (CAP36.unitProof_CAP36 B W M cs hirr χ m hm ρ hρ ρ' hρ').2
