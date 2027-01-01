/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T51BT

open F1 F16 FUSS P1OF P1T51B

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- `T^+(C, w)` of eq. (11): the labels `a ∈ C` whose half-step `H a` lies in
`T'(H C, w c_K) = D'(H C) ∪ {a' ∈ H C : w c_K g'(H C, a') ∈ −Φ⁺}` of the exchanged colouring `(K, J)`;
`c_K = χ.prod false`. -/
noncomputable def Tplus {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (w : W) :
    Finset ((B →₀ ℝ) × ℕ) :=
  C.filter fun a => H χ m a ∈ Tset cs (swapC χ) m ρ' (C.image (H χ m)) (w * χ.prod false)

/-- **Theorem 4.2 of the earlier paper on shellings with eq. (11).** In the order of the positive shelling, every facet has `n`
vertices, the faces of the `i`-th facet in no earlier facet are exactly those containing `[T^+(C_i, w_i), w_i]`, and every
face of the positive part lies in a facet. -/
def THM51BT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (swapC χ) m ρ' →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (ws : ℕ → W), IsPosList cs χ m ρ' N Cs ws →
        (∀ i < N, (pf χ (Cs i) (ws i)).card = Fintype.card B ∧
            ∀ S, S ⊆ pf χ (Cs i) (ws i) →
              ((S ∈ cpfPos cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (ws j)) ↔
                pf χ (Tplus cs χ m ρ' (Cs i) (ws i)) (ws i) ⊆ S)) ∧
          ∀ S ∈ cpfPos cs χ m, ∃ i < N, S ⊆ pf χ (Cs i) (ws i)

def UNIT_P1T51BT : Prop := THM51BT

end P1T51BT

set_option maxHeartbeats 800000 in
theorem P1T51BT.unitProof_P1T51BT : P1T51BT.UNIT_P1T51BT := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs ws hL
  constructor
  · intro i hi
    obtain ⟨hC, hp⟩ := hL.1 i hi
    have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
    let h := P1T51B.H χ m
    let C' := (Cs i).image h
    let T := P1OF.Tset cs (P1T51B.swapC χ) m ρ C' (ws i * χ.prod false)
    let R := P1T51BT.Tplus cs χ m ρ (Cs i) (ws i)
    have hRm : ∀ a, a ∈ R ↔ a ∈ Cs i ∧ h a ∈ T := fun a => by
      simp only [R, P1T51BT.Tplus, Finset.mem_filter, h, T, C']
      constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by convert h2⟩)
    have hc' : P1OF.IsCl (P1T51B.swapC χ) m C' :=
      (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
    have hTC : T ⊆ C' := P1FCP.Tset_sub cs _ _ _ _ _
    have pull (f : Finset ((B →₀ ℝ) × ℕ)) (hf : f ⊆ Cs i) :
        R ⊆ f ↔ T ⊆ f.image h := by
      constructor
      · intro hs x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hTC hx)
        exact Finset.mem_image_of_mem h (hs ((hRm a).2 ⟨ha, hx⟩))
      · intro hs a ha
        obtain ⟨haC, haT⟩ := (hRm a).1 ha
        obtain ⟨b, hb, eq⟩ := Finset.mem_image.1 (hs haT)
        exact HXP1T51BAux.halfStep_injOn χ hm (hCL (hf hb)) (hCL haC) eq ▸ hb
    refine ⟨(P1FCP.pf_card χ (Cs i) (ws i)).trans hC.2, ?_⟩
    intro S hS
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf χ (Cs i) (ws i) S hS
    have hmem := (HXP1T51BAux.mem_cpfPos_iff χ (m := m)).2
      ⟨f, ws i, P1FCP.gammaP_sub χ m hC.1 hf, fun a ha => hp a (hf ha), rfl⟩
    have hnew : (∀ j < i, ¬ P1OF.pf χ f (ws i) ⊆ P1OF.pf χ (Cs j) (ws j)) ↔ T ⊆ f.image h :=
      (HXP1T51BAux.positive_new_iff χ hirr hm hρ hL hi hf).trans
        (HXP1T51BAux.restriction_criterion (P1T51B.swapC χ) hirr hm hρ hc'
          (Finset.image_subset_image hf) (ws i * χ.prod false))
    constructor
    · rintro ⟨_, hn⟩
      exact (P1FCP.pf_sub_iff χ _ _ _).2 ((pull f hf).2 (hnew.1 hn))
    · intro hs
      exact ⟨hmem, hnew.2 ((pull f hf).1 ((P1FCP.pf_sub_iff χ _ _ _).1 hs))⟩
  · intro S hS
    obtain ⟨f, w, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
    obtain ⟨C, hC, hpC, hfC, _⟩ := HXP1T51BAux.firstPositiveLift χ hirr hm hρ hf hp
    obtain ⟨i, hi, hCi, hwi⟩ := hL.2.1 C w hC hpC
    refine ⟨i, hi, ?_⟩
    rw [hCi, hwi]
    exact (P1FCP.pf_sub_iff χ f C w).2 hfC
