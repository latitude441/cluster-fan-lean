/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1frt
public import Library.Steps.P1intb
public import Library.Steps.P1mdet
public import Library.Steps.P1filt
public import Library.Steps.P1storth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1C14T

open F1 F16 FUSS P1OF

open Classical in
/-- The signed pull-back along `Φ` of a chain of the exchanged frame to a chain of the positive part `cpfPos`: `(Φ^* c)(S) = ε(S) c(Φ S)` on the faces `S` of `cpfPos`, `0` elsewhere. -/
noncomputable def pullCh {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) (ε : Finset (FussVtx B) → ℚ)
    (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun S => if S ∈ P1T51B.cpfPos cs χ m then ε S * c (Φ S) else 0

/-- a bijection of the faces of `cpfPos` onto the faces of the exchanged family with `Φ [f, z] = [H f, z c_K]'`. -/
def FRAMEPOS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) : Prop :=
  Set.BijOn Φ (↑(P1T51B.cpfPos cs χ m)) (↑(P1S84BP.famFaces cs (P1T51B.swapC χ) m (P1HOM.Fam χ m))) ∧
    (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaP χ m → (∀ a ∈ f, a.1 ∈ positiveRoots cs) →
      Φ (pf χ f z) = pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * χ.prod false))

/-- The integral block basis of the positive complex in the point model, with the sign law (Theorem 1.4, first sentence; Proposition 7.2). -/
def POSBASIS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) : Prop :=
  ∃ β : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)), P1HOM.Fam χ m C → ∃ k : ℤ, β C u S = (k : ℚ)) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), P1HOM.Fam χ m C →
      u⁻¹ * u' ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' C) → β C u = β C u') ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (S : Finset (FussVtx B)), P1HOM.Fam χ m C →
      β C u S - pullCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (P1HOM.aB cs (P1T51B.swapC χ) m ρ' C u) S ≠ 0 →
        S ∈ P1T51B.cpfPos cs χ m ∧ Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1HOM.Fam χ m C → P1FRT.IsIntTopPos cs χ m ρ (β C u)) ∧
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u w : W), P1HOM.Fam χ m C →
      P1HOM.actCh cs w (β C u) = (-1 : ℚ) ^ cs.length w • β C (w * u)) ∧
    (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
      (∀ p ∈ s, P1HOM.Fam χ m p.1) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' p.1))) →
      ∑ p ∈ s, (x p : ℚ) • β p.1 p.2 = 0 → ∀ p ∈ s, x p = 0) ∧
    (∀ z : Finset (FussVtx B) → ℚ, P1FRT.IsIntTopPos cs χ m ρ z →
      ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℤ),
        (∀ p ∈ s, P1HOM.Fam χ m p.1) ∧ z = ∑ p ∈ s, (x p : ℚ) • β p.1 p.2)

open Classical in
/-- `H̃_{n-1}(Σ; ℤ) ≅ det ⊗ ℤ[B]` for the positive complex in the point model (Theorem 1.4, "thus"). -/
def POSMDET {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) : Prop :=
  ∃ ψ : TensorProduct ℤ ℤ (P1MDET.blockSet cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) →₀ ℤ) →ₗ[ℤ] (Finset (FussVtx B) → ℚ),
    Function.Injective ψ ∧
    (∀ z : Finset (FussVtx B) → ℚ, z ∈ Set.range ψ ↔ P1FRT.IsIntTopPos cs χ m ρ z) ∧
    ∀ (w : W) (t : TensorProduct ℤ ℤ (P1MDET.blockSet cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) →₀ ℤ)),
      ψ (Representation.tprod (P1MDET.detRepW cs) (P1MDET.permRep cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)) w t) = P1HOM.actCh cs w (ψ t)

open Classical in
/-- The stage filtration of the integral top cycles of `cpfPos` with subquotients `Ind_G^W det`; the stage of `C` is read through `Φ`. -/
def POSFILT {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), P1HOM.Fam χ m C →
    let G : Subgroup W := Subgroup.closure ((P1C53B.WF cs (P1T51B.swapC χ) (Dset (P1T51B.swapC χ) m ρ' C) : Finset W) : Set W)
    (∀ (w : W) (z : Finset (FussVtx B) → ℚ), P1FRT.IsIntTopPos cs χ m ρ z →
      (∀ S, z S ≠ 0 → Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C ∨ ∃ y : W, Φ S = pf (P1T51B.swapC χ) C y) →
        P1FRT.IsIntTopPos cs χ m ρ (P1HOM.actCh cs w z) ∧
        (∀ S, P1HOM.actCh cs w z S ≠ 0 →
          Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C ∨ ∃ y : W, Φ S = pf (P1T51B.swapC χ) C y)) ∧
    ∃ ψ : Representation.IndV G.subtype (P1FILT.detRep cs G) →ₗ[ℤ] (Finset (FussVtx B) → ℚ),
      (∀ x, P1FRT.IsIntTopPos cs χ m ρ (ψ x) ∧
        ∀ S, ψ x S ≠ 0 → Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C ∨ ∃ y : W, Φ S = pf (P1T51B.swapC χ) C y) ∧
      (∀ (w : W) (x : Representation.IndV G.subtype (P1FILT.detRep cs G)) (S : Finset (FussVtx B)), S ∈ P1T51B.cpfPos cs χ m →
        Φ S ∉ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C →
          ψ (Representation.ind G.subtype (P1FILT.detRep cs G) w x) S = P1HOM.actCh cs w (ψ x) S) ∧
      (∀ x, (∀ S, ψ x S ≠ 0 → Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C) → x = 0) ∧
      (∀ z : Finset (FussVtx B) → ℚ, P1FRT.IsIntTopPos cs χ m ρ z →
        (∀ S, z S ≠ 0 → Φ S ∈ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C ∨ ∃ y : W, Φ S = pf (P1T51B.swapC χ) C y) →
          ∃ x, ∀ S, S ∈ P1T51B.cpfPos cs χ m → Φ S ∉ P1HOM.facBefore (P1T51B.swapC χ) ρ' (P1HOM.Fam χ m) C → z S = ψ x S)

/-- Stage orthogonality of the rational block cycles of the positive complex in the point model (Theorem 1.4, last clause, corrected). -/
def POSSTORTH {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ ρ' : (B →₀ ℝ) × ℕ → ℕ) (Φ : Finset (FussVtx B) → Finset (FussVtx B)) : Prop :=
  ∀ c : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
    (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), P1HOM.Fam χ m C →
      P1HOM.IsMinCorr cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m) C u (P1FRT.pushCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (c C u))) →
    ∀ (C C' : Finset ((B →₀ ℝ) × ℕ)) (u u' : W), P1HOM.Fam χ m C → P1HOM.Fam χ m C' → lexLt ρ' C' C →
      ∑ S ∈ P1T51B.cpfPos cs χ m,
        (pullCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (P1HOM.aB cs (P1T51B.swapC χ) m ρ' C u) S + c C u S) *
          (pullCh cs χ m Φ (P1FRT.orientSgn χ m ρ ρ') (P1HOM.aB cs (P1T51B.swapC χ) m ρ' C' u') S + c C' u' S) = 0

/-- Theorem 1.4 for the positive complex in the point model `cpfPos`, irreducible `W`: the basis with the sign law, `det ⊗ ℤ[B]`, the stage filtration, and the stage orthogonality, carried over by the frame transport `Φ`. -/
def UNIT_P1C14T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∃ Φ : Finset (FussVtx B) → Finset (FussVtx B), FRAMEPOS cs χ m Φ ∧ POSBASIS cs χ m ρ ρ' Φ ∧ POSMDET cs χ m ρ ρ' ∧
        POSFILT cs χ m ρ ρ' Φ ∧ POSSTORTH cs χ m ρ ρ' Φ

end P1C14T

namespace HXP1C14TAux

open F1 F16 FUSS P1OF P1HOM

section

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {ρ ρ' : (B →₀ ℝ) × ℕ → ℕ} {Φ : Finset (FussVtx B) → Finset (FussVtx B)}

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "κ" => P1T51B.swapC χ
local notation "Δ" => P1T51B.cpfPos cs χ m
local notation "Δ'" => P1S84BP.famFaces cs κ m (Fam χ m)

local notation "ε" => P1FRT.orientSgn χ m ρ ρ'
local notation "pull" => P1C14T.pullCh cs χ m Φ ε
local notation "push" => P1FRT.pushCh cs χ m Φ ε
local notation "IntPos" => P1FRT.IsIntTopPos cs χ m ρ
local notation "IntFam" => P1FRT.IsIntTopFam cs χ m ρ'

private noncomputable def pullLinear : Chain →ₗ[ℚ] Chain where
  toFun := pull
  map_add' c d := by
    classical
    funext S
    by_cases hS : S ∈ Δ <;> simp [P1C14T.pullCh, hS, mul_add]
  map_smul' a c := by
    classical
    funext S
    change pull (a • c) S = (a • pull c) S
    by_cases hS : S ∈ Δ
    · simp only [P1C14T.pullCh, ite_eq_left hS, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]
    · simp [P1C14T.pullCh, hS]

local notation "pullₗ" =>
  (pullLinear (cs := cs) (χ := χ) (m := m) (ρ := ρ) (ρ' := ρ') (Φ := Φ))

private theorem pullLinear_apply (c : Chain) : pullₗ c = pull c := rfl

omit [Finite W] in
private theorem sign_square (S : Face) : ε S * ε S = 1 := by
  norm_num [P1FRT.orientSgn, ← mul_pow]

private theorem pull_at_face (c : Chain) {S : Face} (hS : S ∈ Δ) :
    pull c S = ε S * c (Φ S) := by
  unfold P1C14T.pullCh
  exact ite_eq_left hS

private theorem pull_off_faces (c : Chain) {S : Face} (hS : S ∉ Δ) :
    pull c S = 0 := by
  unfold P1C14T.pullCh
  exact ite_eq_right hS

private theorem pull_nonzero {c : Chain} {S : Face} (h : pull c S ≠ 0) :
    S ∈ Δ ∧ c (Φ S) ≠ 0 := by
  have hS : S ∈ Δ := by
    by_contra hn
    exact h (pull_off_faces c hn)
  refine ⟨hS, fun hz => h ?_⟩
  rw [pull_at_face c hS, hz, mul_zero]

private theorem push_at_face (hΦ : P1C14T.FRAMEPOS cs χ m Φ) (c : Chain) {S : Face}
    (hS : S ∈ Δ) : push c (Φ S) = ε S * c S := by
  unfold P1FRT.pushCh
  rw [Finset.sum_eq_single_of_mem S hS]
  · simp
  · intro U hU hne
    exact ite_eq_right (fun he => hne (hΦ.1.injOn hU hS he))

private theorem push_off_faces (hΦ : P1C14T.FRAMEPOS cs χ m Φ) (c : Chain) {T : Face}
    (hT : T ∉ Δ') : push c T = 0 := by
  unfold P1FRT.pushCh
  apply Finset.sum_eq_zero
  intro S hS
  have hne : Φ S ≠ T := fun he => hT (he ▸ hΦ.1.mapsTo hS)
  exact ite_eq_right hne

private theorem push_support {Q : Face → Prop} {c : Chain}
    (hc : ∀ S, c S ≠ 0 → Q (Φ S)) :
    ∀ T, push c T ≠ 0 → Q T := by
  classical
  intro T hT
  by_contra hn
  apply hT
  unfold P1FRT.pushCh
  apply Finset.sum_eq_zero
  intro S _
  by_cases he : Φ S = T
  · have hz : c S = 0 := by
      by_contra hne
      exact hn (he ▸ hc S hne)
    simp [he, hz]
  · exact ite_eq_right he

private theorem pull_push_supported (hΦ : P1C14T.FRAMEPOS cs χ m Φ) {c : Chain}
    (hc : ∀ S, c S ≠ 0 → S ∈ Δ) : pull (push c) = c := by
  classical
  funext S
  by_cases hS : S ∈ Δ
  · rw [pull_at_face _ hS, push_at_face hΦ c hS, ← mul_assoc, sign_square, one_mul]
  · rw [pull_off_faces _ hS]
    by_contra hn
    exact hS (hc S (Ne.symm hn))

private theorem push_pull_supported (hΦ : P1C14T.FRAMEPOS cs χ m Φ) {c : Chain}
    (hc : ∀ T, c T ≠ 0 → T ∈ Δ') : push (pull c) = c := by
  classical
  funext T
  by_cases hT : T ∈ Δ'
  · obtain ⟨S, hS, rfl⟩ := hΦ.1.surjOn hT
    rw [push_at_face hΦ _ hS, pull_at_face c hS, ← mul_assoc, sign_square, one_mul]
  · have hz : c T = 0 := by
      by_contra hn
      exact hT (hc T hn)
    rw [push_off_faces hΦ _ hT, hz]

private theorem family_face (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    {C : Finset Label} (hC : Fam χ m C) (w : W) : pf κ C w ∈ Δ' := by
  obtain ⟨f, ⟨hf, hpos⟩, rfl⟩ := hC
  let z := w * (χ.prod false)⁻¹
  have hS : pf χ f z ∈ Δ :=
    (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, z, hf.1, hpos, rfl⟩
  have hT : Φ (pf χ f z) ∈ Δ' := hΦ.1.mapsTo hS
  simpa only [hΦ.2 f z hf.1 hpos, z, mul_assoc, inv_mul_cancel, mul_one] using hT

private theorem family_cycle_support (hΦ : P1C14T.FRAMEPOS cs χ m Φ) {c : Chain}
    (hc : IntFam c) : ∀ T, c T ≠ 0 → T ∈ Δ' := by
  intro T hT
  obtain ⟨C, w, hC, rfl⟩ := hc.2.1 T hT
  exact family_face hΦ hC w

private theorem act_supported (w : W) {c : Chain}
    (hc : ∀ S, c S ≠ 0 → S ∈ Δ) : ∀ S, actCh cs w c S ≠ 0 → S ∈ Δ := by
  classical
  intro S hS
  have heval : actCh cs w c S = c (S.image (P1FCP.tk cs w⁻¹)) := by
    unfold actCh
    congr 1
  have hU : S.image (P1FCP.tk cs w⁻¹) ∈ Δ := hc _ (heval ▸ hS)
  obtain ⟨f, z, hf, hp, he⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hU
  refine (HXP1T51BAux.mem_cpfPos_iff χ).2 ⟨f, w * z, hf, hp, ?_⟩
  apply Finset.image_injective (P1FCP.tk_inj cs w⁻¹)
  calc
    _ = pf χ f (w⁻¹ * (w * z)) := by
      rw [P1FCP.pf_mul cs χ f w⁻¹ (w * z)]
      ext v
      simp only [P1FCP.mem_image_any]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel, one_mul, he]

private theorem pull_top (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hcycles : Set.BijOn push {c | IntPos c} {c | IntFam c})
    {d : Chain} (hd : IntFam d) : IntPos (pull d) := by
  obtain ⟨c, hc, he⟩ := hcycles.surjOn hd
  have hc' : IntPos c := hc
  rw [← he, pull_push_supported hΦ (fun S h => (hc'.2.1 S h).1)]
  exact hc'

private theorem pull_equivariant (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hcycles : Set.BijOn push {c | IntPos c} {c | IntFam c})
    (hact : ∀ c, IntPos c → ∀ w : W, push (actCh cs w c) = actCh cs w (push c))
    {d : Chain} (hd : IntFam d) (w : W) : actCh cs w (pull d) = pull (actCh cs w d) := by
  have hc := pull_top hΦ hcycles hd
  calc
    _ = pull (push (actCh cs w (pull d))) :=
      (pull_push_supported hΦ (act_supported w (fun S h => (hc.2.1 S h).1))).symm
    _ = _ := by rw [hact _ hc w, push_pull_supported hΦ (family_cycle_support hΦ hd)]

private theorem first_chain_zero (C : Finset Label) (u : W) {T : Face}
    (hT : ∀ w : W, T ≠ pf κ C w) : aB cs κ m ρ' C u T = 0 := by
  unfold aB
  exact Finset.sum_eq_zero (fun w _ => ite_eq_right (hT w))

private theorem pos_basis (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hcycles : Set.BijOn push {c | IntPos c} {c | IntFam c})
    (hact : ∀ c, IntPos c → ∀ w : W, push (actCh cs w c) = actCh cs w (push c))
    (hb : P1INTB.INTBAS cs κ m ρ' (Fam χ m)) : P1C14T.POSBASIS cs χ m ρ ρ' Φ := by
  classical
  obtain ⟨β, hint, hblock, htri, hbd, hlaw, hind, hspan⟩ := hb
  have hβ (C : Finset Label) (u : W) (hC : Fam χ m C) : IntFam (β C u) := by
    refine ⟨fun S => hint C u S hC, ?_, hbd C u hC⟩
    intro T hT
    by_cases h : ∃ w : W, T = pf κ C w
    · obtain ⟨w, hw⟩ := h
      exact ⟨C, w, hC, hw⟩
    · have hz : aB cs κ m ρ' C u T = 0 :=
        first_chain_zero C u (fun w hw => h ⟨w, hw⟩)
      have hprev := htri C u T hC (by rwa [hz, sub_zero])
      obtain ⟨D, w, hD, _, he⟩ := hprev
      exact ⟨D, w, hD, he⟩
  refine ⟨fun C u => pull (β C u), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C u S hC
    exact (pull_top hΦ hcycles (hβ C u hC)).1 S
  · intro C u u' hC he
    exact congrArg pull (hblock C u u' hC he)
  · intro C u S hC hS
    have hn : pull (β C u - aB cs κ m ρ' C u) S ≠ 0 := by
      change pullₗ (β C u - aB cs κ m ρ' C u) S ≠ 0
      simpa only [map_sub, Pi.sub_apply, pullLinear_apply] using hS
    obtain ⟨hS', hdiff⟩ := pull_nonzero hn
    exact ⟨hS', htri C u (Φ S) hC hdiff⟩
  · intro C u hC
    exact pull_top hΦ hcycles (hβ C u hC)
  · intro C u w hC
    rw [pull_equivariant hΦ hcycles hact (hβ C u hC) w, hlaw C u w hC]
    exact LinearMap.map_smul pullₗ _ _
  · intro s x hs hdistinct hzero
    let d : Chain := ∑ p ∈ s, (x p : ℚ) • β p.1 p.2
    have hd : ∀ T, d T ≠ 0 → T ∈ Δ' := by
      intro T hT
      by_contra hn
      apply hT
      change (∑ p ∈ s, (x p : ℚ) • β p.1 p.2) T = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hz : β p.1 p.2 T = 0 := by
        by_contra hz
        exact hn (family_cycle_support hΦ (hβ p.1 p.2 (hs p hp)) T hz)
      rw [Pi.smul_apply, hz, smul_zero]
    have hpull : pull d = 0 := by
      change pullₗ (∑ p ∈ s, (x p : ℚ) • β p.1 p.2) = 0
      simpa only [map_sum, map_smul, pullLinear_apply] using hzero
    apply hind s x hs hdistinct
    change d = 0
    rw [← push_pull_supported hΦ hd, hpull]
    funext T
    unfold P1FRT.pushCh
    exact Finset.sum_eq_zero (fun S _ => by simp)
  · intro z hz
    have hz' : IntFam (push z) := hcycles.mapsTo hz
    obtain ⟨s, x, hs, he⟩ := hspan (push z) hz'.2 hz'.1
    refine ⟨s, x, hs, ?_⟩
    calc
      z = pull (push z) := (pull_push_supported hΦ (fun S h => (hz.2.1 S h).1)).symm
      _ = ∑ p ∈ s, (x p : ℚ) • pull (β p.1 p.2) := by
        rw [he]
        change pullₗ (∑ p ∈ s, (x p : ℚ) • β p.1 p.2) =
          ∑ p ∈ s, (x p : ℚ) • pullₗ (β p.1 p.2)
        simp only [map_sum, map_smul]

private theorem pos_module (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hcycles : Set.BijOn push {c | IntPos c} {c | IntFam c})
    (hact : ∀ c, IntPos c → ∀ w : W, push (actCh cs w c) = actCh cs w (push c))
    (hm : P1MDET.MODDET cs κ m ρ' (Fam χ m)) : P1C14T.POSMDET cs χ m ρ ρ' := by
  obtain ⟨ψ, hinj, hrange, hψact⟩ := hm
  have hψ t : IntFam (ψ t) := by
    obtain ⟨htop, hint⟩ := (hrange (ψ t)).1 ⟨t, rfl⟩
    exact ⟨hint, htop⟩
  refine ⟨(LinearMap.restrictScalars ℤ pullₗ).comp ψ, ?_, ?_, ?_⟩
  · intro x y he
    change pull (ψ x) = pull (ψ y) at he
    apply hinj
    calc
      ψ x = push (pull (ψ x)) := (push_pull_supported hΦ (family_cycle_support hΦ (hψ x))).symm
      _ = push (pull (ψ y)) := congrArg push he
      _ = ψ y := push_pull_supported hΦ (family_cycle_support hΦ (hψ y))
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact pull_top hΦ hcycles (hψ x)
    · intro hz
      have hz' : IntFam (push z) := hcycles.mapsTo hz
      obtain ⟨x, he⟩ := (hrange (push z)).2 ⟨hz'.2, hz'.1⟩
      refine ⟨x, ?_⟩
      change pull (ψ x) = z
      rw [he]
      exact pull_push_supported hΦ (fun S h => (hz.2.1 S h).1)
  · intro w t
    change pull (ψ _) = actCh cs w (pull (ψ t))
    rw [hψact w t]
    exact (pull_equivariant hΦ hcycles hact (hψ t) w).symm

private theorem pos_filtration (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (hcycles : Set.BijOn push {c | IntPos c} {c | IntFam c})
    (hact : ∀ c, IntPos c → ∀ w : W, push (actCh cs w c) = actCh cs w (push c))
    (hf : P1FILT.FILT cs κ m ρ' (Fam χ m)) : P1C14T.POSFILT cs χ m ρ ρ' Φ := by
  intro C hC
  obtain ⟨hstable, ψ, himage, hequiv, hkernel, hsurj⟩ := hf C hC
  have hψ x : IntFam (ψ x) := ⟨(himage x).2.1, (himage x).1⟩
  refine ⟨?_, (LinearMap.restrictScalars ℤ pullₗ).comp ψ, ?_, ?_, ?_, ?_⟩
  · intro w z hz hstage
    have hz' : IntFam (push z) := hcycles.mapsTo hz
    obtain ⟨htop, hint, hstable'⟩ :=
      hstable w (push z) hz'.2 hz'.1 (push_support hstage)
    have he : pull (actCh cs w (push z)) = actCh cs w z := by
      rw [← hact z hz w]
      exact pull_push_supported hΦ (act_supported w (fun S h => (hz.2.1 S h).1))
    constructor
    · rw [← he]
      exact pull_top hΦ hcycles ⟨hint, htop⟩
    · intro S hS
      have hn : pull (actCh cs w (push z)) S ≠ 0 := by rwa [he]
      exact hstable' _ (pull_nonzero hn).2
  · intro x
    refine ⟨pull_top hΦ hcycles (hψ x), ?_⟩
    intro S hS
    exact (himage x).2.2 _ (pull_nonzero hS).2
  · intro w x S hS hbefore
    change pull (ψ _) S = actCh cs w (pull (ψ x)) S
    rw [pull_equivariant hΦ hcycles hact (hψ x) w, pull_at_face _ hS, pull_at_face _ hS,
      hequiv w x (Φ S) hbefore]
  · intro x hx
    apply hkernel x
    rw [← push_pull_supported hΦ (family_cycle_support hΦ (hψ x))]
    exact push_support (fun S hS => hx S hS)
  · intro z hz hstage
    have hz' : IntFam (push z) := hcycles.mapsTo hz
    obtain ⟨x, hx⟩ := hsurj (push z) hz'.2 hz'.1 (push_support hstage)
    refine ⟨x, ?_⟩
    intro S hS hbefore
    change z S = pull (ψ x) S
    calc
      z S = pull (push z) S :=
        congrFun (pull_push_supported hΦ (fun T h => (hz.2.1 T h).1)).symm S
      _ = pull (ψ x) S := by rw [pull_at_face _ hS, pull_at_face _ hS, hx (Φ S) hbefore]

private theorem pos_orthogonality (hΦ : P1C14T.FRAMEPOS cs χ m Φ)
    (ho : P1STORTH.STORTH cs κ m ρ' (Fam χ m)) : P1C14T.POSSTORTH cs χ m ρ ρ' Φ := by
  classical
  intro c hc C C' u u' hC hC' hlt
  let b (D : Finset Label) (v : W) : Chain := aB cs κ m ρ' D v + push (c D v)
  have hcoeff (D : Finset Label) (v : W) (S : Face) (hS : S ∈ Δ) :
      pull (aB cs κ m ρ' D v) S + c D v S = ε S * b D v (Φ S) := by
    change pull (aB cs κ m ρ' D v) S + c D v S =
      ε S * (aB cs κ m ρ' D v (Φ S) + push (c D v) (Φ S))
    rw [pull_at_face _ hS, push_at_face hΦ _ hS, mul_add, ← mul_assoc, sign_square, one_mul]
  have hoff (T : Face) (hT : T ∉ Δ') : b C u T = 0 := by
    have ha : aB cs κ m ρ' C u T = 0 :=
      first_chain_zero C u (fun w he => hT (he.symm ▸ family_face hΦ hC w))
    change aB cs κ m ρ' C u T + push (c C u) T = 0
    rw [ha, push_off_faces hΦ _ hT, add_zero]
  calc
    _ = ∑ T ∈ Δ', b C u T * b C' u' T := by
      refine Finset.sum_bij (fun S _ => Φ S) (fun _ hS => hΦ.1.mapsTo hS)
        (fun _ hS _ hU he => hΦ.1.injOn hS hU he) ?_ ?_
      · intro T hT
        obtain ⟨S, hS, he⟩ := hΦ.1.surjOn hT
        exact ⟨S, hS, he⟩
      · intro S hS
        rw [hcoeff C u S hS, hcoeff C' u' S hS, mul_mul_mul_comm, sign_square, one_mul]
    _ = ∑ T ∈ cpfL cs κ m, b C u T * b C' u' T := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro T _ hT
      rw [hoff T hT, zero_mul]
    _ = 0 := ho (fun D v => push (c D v)) hc C C' u u' hC hC' hlt

end

end HXP1C14TAux

theorem P1C14T.unitProof_P1C14T : P1C14T.UNIT_P1C14T := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨Φ, hbij, -, -, -, hformula, hcycles, hact⟩ :=
    P1FRT.unitProof_P1FRT B W M cs hirr χ m hm ρ hρ ρ' hρ'
  have hΦ : P1C14T.FRAMEPOS cs χ m Φ := by
    refine ⟨hbij, ?_⟩
    intro f z hf hp
    rw [hformula f z hf hp]
    congr 1
    ext a
    simp only [P1FCP.mem_image_any]
  have hb := (P1INTB.unitProof_P1INTB B W M cs hirr χ m hm ρ hρ ρ' hρ').2
  have hd := (P1MDET.unitProof_P1MDET B W M cs hirr χ m hm ρ hρ ρ' hρ').2
  have hf := (P1FILT.unitProof_P1FILT B W M cs hirr χ m hm ρ hρ ρ' hρ').2
  have ho := (P1STORTH.unitProof_P1STORTH B W M cs hirr χ m hm ρ hρ ρ' hρ').2
  exact ⟨Φ, hΦ, HXP1C14TAux.pos_basis hΦ hcycles hact hb,
    HXP1C14TAux.pos_module hΦ hcycles hact hd, HXP1C14TAux.pos_filtration hΦ hcycles hact hf,
    HXP1C14TAux.pos_orthogonality hΦ ho⟩
