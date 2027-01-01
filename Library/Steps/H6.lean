/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.H5
public import Library.Steps.R0

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H6

open F26

def UNIT_H6 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
      E1.Eform (Glue.toF16 χ) e γ β = 0

end H6

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace HXH6Aux

open F26

/-- the conclusion `E(γ, β) ≥ 0` for one system, `q`, `Y`. -/
def Goal {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)) : Prop :=
  ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
    0 ≤ E1.Eform (Glue.toF16 χ) e γ β

/-- the induction hypothesis: the claim for every system of rank `< n`. -/
def RankIH (n : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)), Fintype.card B < n →
    C2.IsPiece χ e (R0.NQ cs q) Y → Goal χ e q Y

/-- component R: a reducible system. -/
def StepRed : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)), ¬ IsIrreducible M →
    RankIH (Fintype.card B) → C2.IsPiece χ e (R0.NQ cs q) Y → Goal χ e q Y

/-- component D: induction on the rank. -/
def StepDrop : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    RankIH (Fintype.card B) → C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ k : B, ((χ.colour k = e ∧ -TWM.fundW M k ∈ C2.Cl Y) ∨ (χ.colour k = !e ∧ TWM.fundW M k ∈ C2.Cl Y)) →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y, γ k = 0 → β k = 0 →
      0 ≤ E1.Eform (Glue.toF16 χ) e γ β

/-- component RK: step 1 (`ly β > 1`), the rotation by `c_{J'}`: the pair `(c_{J'} β, c_{J'} γ)` for `N(c_{J'} q)`. -/
def StepRotK : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
    ∀ s t : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e β t → t < s → 1 < t →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e γ v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → 0 < E1.formP M γ x → x ∈ Y) →
    (∀ i : B, χ.colour i = !e → E1.formP M (simpleRoot i) v ≤ 0) →
    ∃ (q₁ : B →₀ ℝ) (Y₁ : Set (B →₀ ℝ)) (γ₁ β₁ : B →₀ ℝ),
      C2.IsPiece χ e (R0.NQ cs q₁) Y₁ ∧ γ₁ ∈ C2.NPlus χ e (R0.NQ cs q₁) Y₁ ∧
      β₁ ∈ C2.NMinus χ e (R0.NQ cs q₁) Y₁ ∧
      W4B.IsLayer χ e γ₁ (χ.order + 2 - t) ∧ W4B.IsLayer χ e β₁ (χ.order + 2 - s) ∧
      (0 ≤ E1.Eform (Glue.toF16 χ) e γ₁ β₁ → 0 ≤ E1.Eform (Glue.toF16 χ) e γ β)

/-- step 2 (`ly β = 1`), no node of `J'` to drop. -/
def StepBot2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
    ∀ s : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e β 1 → 1 < s →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e γ v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → 0 < E1.formP M γ x → x ∈ Y) →
    (∀ i : B, χ.colour i = !e → E1.formP M (simpleRoot i) v ≤ 0) →
      0 ≤ E1.Eform (Glue.toF16 χ) e γ β

/-- component RJ: step 3 with `s > 2` (`ly γ = h + 2 - σ`), the rotation by `c_J`. -/
def StepRotJ : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
    ∀ σ t : ℕ, 2 < σ → W4B.IsLayer χ e γ (χ.order + 2 - σ) → W4B.IsLayer χ e β t →
      t < χ.order + 2 - σ →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e β v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → E1.formP M β x < 0 → x ∈ Y) →
    (∀ j : B, χ.colour j = e → 0 ≤ E1.formP M (simpleRoot j) v) →
    ∃ (q₁ : B →₀ ℝ) (Y₁ : Set (B →₀ ℝ)) (γ₁ β₁ : B →₀ ℝ),
      C2.IsPiece χ e (R0.NQ cs q₁) Y₁ ∧ γ₁ ∈ C2.NPlus χ e (R0.NQ cs q₁) Y₁ ∧
      β₁ ∈ C2.NMinus χ e (R0.NQ cs q₁) Y₁ ∧
      W4B.IsLayer χ e γ₁ (χ.order - t) ∧ W4B.IsLayer χ e β₁ (χ.order - (χ.order + 2 - σ)) ∧
      (0 ≤ E1.Eform (Glue.toF16 χ) e γ₁ β₁ → 0 ≤ E1.Eform (Glue.toF16 χ) e γ β)

/-- step 3 with `s = 2` (`ly γ = h`), no node of `J` to drop. -/
def StepBot3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y →
    ∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y,
    ∀ t : ℕ, W4B.IsLayer χ e γ χ.order → W4B.IsLayer χ e β t → t < χ.order →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e β v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → E1.formP M β x < 0 → x ∈ Y) →
    (∀ j : B, χ.colour j = e → 0 ≤ E1.formP M (simpleRoot j) v) →
      0 ≤ E1.Eform (Glue.toF16 χ) e γ β

section Facts

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem nq_cc (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) : C1.IsCoClosed cs (R0.NQ cs q) := by
  obtain ⟨-, -, -, -, -, -, hc2⟩ := H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)
  have := (hc2 (H4.c χ e q)).1
  rwa [HXH4Aux.c_sq χ e q] at this

/-- drop a node of `J'`: a generic point `v` of `Σ_γ` in `overline(Y)` with `(α_i, v) > 0`. -/
theorem dropK (hDrop : StepDrop) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ))
    (hIH : RankIH (Fintype.card B)) (hY : C2.IsPiece χ e (R0.NQ cs q) Y)
    {γ β : B →₀ ℝ} (hγ : γ ∈ C2.NPlus χ e (R0.NQ cs q) Y) (hβ : β ∈ C2.NMinus χ e (R0.NQ cs q) Y)
    {v : B →₀ ℝ} (hv : v ∈ C2.Cl Y) (hgen : C2.IsGeneric χ e γ v) (i : B) (hi : χ.colour i = !e)
    (hiv : 0 < E1.formP M (simpleRoot i) v) : 0 ≤ E1.Eform (Glue.toF16 χ) e γ β := by
  have hN := nq_cc (cs := cs) χ e q
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, hro, -⟩ := hH1b i hi
  have hSi : -simpleRoot i ∈ S := hiff.1 hiv
  have hg : G5.Ro χ e v = {γ} := hgen
  have hγRo : γ ∈ G5.Ro χ e v := by rw [hg]; rfl
  have hγi : γ i = 0 := hro hiv γ hγRo
  have hcl : TWM.fundW M i ∈ C2.Cl Y := by
    have := HXH5Aux.lam_mem_cl hN hY hv hS hSi
    rwa [HXH5Aux.lamP_negsimple_ne χ e i hi] at this
  have hβi : β i = 0 := HXH5Aux.coord_zero_minus hN hY hcl hβ
  exact hDrop B W M cs χ e q Y hIH hY i (Or.inr ⟨hi, hcl⟩) γ hγ β hβ hγi hβi

/-- drop a node of `J`: a generic point `v` of `Σ_β` in `overline(Y)` with `(α_j, v) < 0`. -/
theorem dropJ (hDrop : StepDrop) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ))
    (hIH : RankIH (Fintype.card B)) (hY : C2.IsPiece χ e (R0.NQ cs q) Y)
    {γ β : B →₀ ℝ} (hγ : γ ∈ C2.NPlus χ e (R0.NQ cs q) Y) (hβ : β ∈ C2.NMinus χ e (R0.NQ cs q) Y)
    {v : B →₀ ℝ} (hv : v ∈ C2.Cl Y) (hgen : C2.IsGeneric χ e β v) (j : B) (hj : χ.colour j = e)
    (hjv : E1.formP M (simpleRoot j) v < 0) : 0 ≤ E1.Eform (Glue.toF16 χ) e γ β := by
  have hN := nq_cc (cs := cs) χ e q
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, hro, -⟩ := hH1a j hj
  have hSj : -simpleRoot j ∈ S := hiff.1 hjv
  have hg : G5.Ro χ e v = {β} := hgen
  have hβRo : β ∈ G5.Ro χ e v := by rw [hg]; rfl
  have hβj : β j = 0 := hro hjv β hβRo
  have hcl : -TWM.fundW M j ∈ C2.Cl Y := by
    have := HXH5Aux.lam_mem_cl hN hY hv hS hSj
    rwa [HXH5Aux.lamP_negsimple_e χ e j hj] at this
  have hγj : γ j = 0 := HXH5Aux.coord_zero_plus hN hY hcl hγ
  exact hDrop B W M cs χ e q Y hIH hY j (Or.inl ⟨hj, hcl⟩) γ hγ β hβ hγj hβj

theorem inner (hDrop : StepDrop) (hRotK : StepRotK) (hBot2 : StepBot2) (hRotJ : StepRotJ)
    (hBot3 : StepBot3) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    (hIH : RankIH (Fintype.card B)) :
    ∀ m : ℕ, ∀ (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)), C2.IsPiece χ e (R0.NQ cs q) Y →
      (∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y, ∀ s t : ℕ,
        W4B.IsLayer χ e γ s → W4B.IsLayer χ e β t → 2 * t ≤ m →
          0 ≤ E1.Eform (Glue.toF16 χ) e γ β) ∧
      (∀ γ ∈ C2.NPlus χ e (R0.NQ cs q) Y, ∀ β ∈ C2.NMinus χ e (R0.NQ cs q) Y, ∀ σ t : ℕ,
        2 ≤ σ → W4B.IsLayer χ e γ (χ.order + 2 - σ) → W4B.IsLayer χ e β t →
          t < χ.order + 2 - σ → 2 * σ ≤ m + 1 →
          0 ≤ E1.Eform (Glue.toF16 χ) e γ β) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro q Y hY
  have hN := nq_cc (cs := cs) χ e q
  constructor
  · intro γ hγ β hβ s t hs ht hm
    have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
    have hβpos := HXH5Aux.pos_a (χ := χ) (e := e) (Y := Y) hN (Or.inr hβ : β ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NMinus χ e (R0.NQ cs q) Y)
    by_cases hts : s ≤ t
    · exact (E2.unitProof_E2 B W M cs hirr χ e γ hγpos β hβpos
        (HXH5Aux.ne_a hY hγ (Or.inr hβ)) s t hs ht hts).1
    · have hlt : t < s := by omega
      obtain ⟨v, hvCl, hgen, hnb⟩ := HXH5Aux.exists_v_b χ e (R0.NQ cs q) Y hN hY
        (Or.inr hγ : γ ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NPlus χ e (R0.NQ cs q) Y)
      by_cases hi : ∃ i : B, χ.colour i = !e ∧ 0 < E1.formP M (simpleRoot i) v
      · obtain ⟨i, hi, hiv⟩ := hi
        exact dropK hDrop χ e q Y hIH hY hγ hβ hvCl hgen i hi hiv
      · push_neg at hi
        by_cases ht1 : t = 1
        · exact hBot2 B W M cs hirr χ e q Y hY γ hγ β hβ s hs (ht1 ▸ ht) (by omega) v hvCl hgen hnb hi
        · have h1t : 1 < t := by have := ht.1; omega
          obtain ⟨q₁, Y₁, γ₁, β₁, hY₁, hγ₁, hβ₁, hl1, hl2, himp⟩ :=
            hRotK B W M cs hirr χ e q Y hY γ hγ β hβ s t hs ht hlt h1t v hvCl hgen hnb hi
          apply himp
          have hth := ht.2.1
          exact (ih (2 * t - 1) (by omega) q₁ Y₁ hY₁).2 γ₁ hγ₁ β₁ hβ₁ t (χ.order + 2 - s) (by omega) hl1 hl2
            (by have := hs.2.1; have := hs.1; omega) (by omega)
  · intro γ hγ β hβ σ t hσ hs ht hts hm
    have hβpos := HXH5Aux.pos_a (χ := χ) (e := e) (Y := Y) hN (Or.inr hβ : β ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NMinus χ e (R0.NQ cs q) Y)
    obtain ⟨v, hvCl, hgen, hnb⟩ := HXH5Aux.exists_v_a χ e (R0.NQ cs q) Y hN hY
      (Or.inr hβ : β ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NMinus χ e (R0.NQ cs q) Y)
    by_cases hj : ∃ j : B, χ.colour j = e ∧ E1.formP M (simpleRoot j) v < 0
    · obtain ⟨j, hj, hjv⟩ := hj
      exact dropJ hDrop χ e q Y hIH hY hγ hβ hvCl hgen j hj hjv
    · push_neg at hj
      by_cases hσ2 : σ = 2
      · subst hσ2
        exact hBot3 B W M cs hirr χ e q Y hY γ hγ β hβ t (by simpa using hs) ht
          (by have := hs.2.1; omega) v hvCl hgen hnb hj
      · have hσ3 : 2 < σ := by omega
        obtain ⟨q₁, Y₁, γ₁, β₁, hY₁, hγ₁, hβ₁, hl1, hl2, himp⟩ :=
          hRotJ B W M cs hirr χ e q Y hY γ hγ β hβ σ t hσ3 hs ht hts v hvCl hgen hnb hj
        apply himp
        have hth := ht.2.1
        exact (ih (2 * σ - 4) (by omega) q₁ Y₁ hY₁).1 γ₁ hγ₁ β₁ hβ₁ (χ.order - t) (σ - 2) hl1
          (by have : χ.order - (χ.order + 2 - σ) = σ - 2 := by have := hs.1; omega
              rw [this] at hl2; exact hl2) (by omega)

end Facts

theorem rankInduction (hred : StepRed) (hDrop : StepDrop) (hRotK : StepRotK) (hBot2 : StepBot2)
    (hRotJ : StepRotJ) (hBot3 : StepBot3) : ∀ n : ℕ, RankIH n := by
  intro n
  induction n with
  | zero =>
    intro B W _ M _ _ cs χ e q Y hlt
    exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro B W _ M _ _ cs χ e q Y hlt hY
    have hIH : RankIH (Fintype.card B) := fun B' W' _ M' _ _ cs' χ' e' q' Y' hlt' hY' =>
      ih B' W' M' cs' χ' e' q' Y' (by omega) hY'
    by_cases hirr : IsIrreducible M
    · have hin := inner hDrop hRotK hBot2 hRotJ hBot3 hirr χ e hIH (2 * χ.order) q Y hY
      intro γ hγ β hβ
      have hN := nq_cc (cs := cs) χ e q
      obtain ⟨s, hs⟩ := HXH5Aux.layer_exists (χ := χ) hirr (hN.1 hγ.1) e
      obtain ⟨t, ht⟩ := HXH5Aux.layer_exists (χ := χ) hirr
        (HXH5Aux.pos_a (χ := χ) (e := e) (Y := Y) hN (Or.inr hβ : β ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NMinus χ e (R0.NQ cs q) Y)) e
      have := ht.2.1
      exact hin.1 γ hγ β hβ s t hs ht (by omega)
    · exact hred B W M cs χ e q Y hirr hIH hY

theorem assembly (hred : StepRed) (hDrop : StepDrop) (hRotK : StepRotK) (hBot2 : StepBot2)
    (hRotJ : StepRotJ) (hBot3 : StepBot3) : ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y → Goal χ e q Y := by
  intro B W _ M _ _ cs χ e q Y hY
  exact rankInduction hred hDrop hRotK hBot2 hRotJ hBot3 (Fintype.card B + 1) B W M cs χ e q Y (Nat.lt_succ_self _) hY

theorem final (hge : ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)),
    C2.IsPiece χ e (R0.NQ cs q) Y → Goal χ e q Y) : H6.UNIT_H6 := by
  intro B W _ M _ _ cs χ e q Y hY γ hγ β hβ
  have h1 := hge B W M cs χ e q Y hY γ hγ β hβ
  have hN := nq_cc (cs := cs) χ e q
  have h2 := (H5.unitProof_H5 B W M cs χ e (R0.NQ cs q) Y hN hY).1 γ hγ β (Or.inr hβ)
  exact le_antisymm h2 h1

end HXH6Aux

namespace HXH6Aux

open F26

section Comp

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `N(q)` restricts to `N(q')` on `I ∖ k`, with `q'` the restriction of the projection of `q`. -/
theorem nq_res (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : B) (K : Set B) [Fintype K]
    (hK : K = {l | l ≠ k}) (q : B →₀ ℝ) :
    ∃ q' : K →₀ ℝ, H2.NK (R0.NQ cs q) K = R0.NQ (F13.Para.paraSystem cs K) q' := by
  have hpos := HXH2Aux.fund_pos cs χ e k
  obtain ⟨q', hq'⟩ := HXH2Aux.exists_pre k K hK (H2.proj M k q) (HXH2Aux.proj_coord cs k hpos q)
  refine ⟨q', ?_⟩
  ext γ'
  simp only [H2.NK, R0.NQ, Set.mem_setOf_eq]
  rw [HXH2Aux.pos_iff cs χ k K hK γ']
  have h1 := HXH2Aux.formP_map (M := M) γ' q'
  rw [hq'] at h1
  have h2 := HXH2Aux.formP_proj cs k (Finsupp.mapDomain Subtype.val γ') q (HXH2Aux.mapk k K hK γ')
  rw [← h1, h2]

/-- the same for a block `K` orthogonal to its complement. -/
theorem nq_res_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (q : B →₀ ℝ) :
    ∃ q' : K →₀ ℝ, H2.NK (R0.NQ cs q) K = R0.NQ (F13.Para.paraSystem cs K) q' := by
  refine ⟨HXH2Aux.pre K q, ?_⟩
  ext γ'
  simp only [H2.NK, R0.NQ, Set.mem_setOf_eq]
  rw [HXCRAux.pos_iff_o cs χ K horth γ', HXCRAux.formP_res K horth γ' q]

theorem same_block6 (hCR : CRK.UNIT_CR) (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ))
    (K : Set B) [Fintype K] (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2)
    (hcard : Fintype.card K < Fintype.card B) (IH : RankIH (Fintype.card B))
    (hY : C2.IsPiece χ e (R0.NQ cs q) Y) (γ β : B →₀ ℝ) (hγK : ∀ i, i ∉ K → γ i = 0)
    (hβK : ∀ i, i ∉ K → β i = 0) :
    γ ∈ C2.NPlus χ e (R0.NQ cs q) Y → β ∈ C2.NMinus χ e (R0.NQ cs q) Y →
      0 ≤ E1.Eform (Glue.toF16 χ) e γ β := by
  intro hγ hβ
  obtain ⟨-, -, hcc, Y', hY', htr⟩ := hCR B W M cs χ e (R0.NQ cs q) Y K horth (nq_cc χ e q) hY
  obtain ⟨γ', rfl⟩ := HXH5Aux.exists_restr K γ hγK
  obtain ⟨β', rfl⟩ := HXH5Aux.exists_restr K β hβK
  obtain ⟨q', hq'⟩ := nq_res_o cs χ K horth q
  rw [hq'] at hY' htr
  have hS := IH K _ (F13.restrictMatrix M K) (F13.Para.paraSystem cs K) (H2.resColouring χ K) e q' Y'
    hcard hY'
  have := hS γ' ((htr γ').1 hγ) β' ((htr β').2.1 hβ)
  rwa [HXH2Aux.eform_map cs χ e K] at this

theorem stepRed' (hCR : CRK.UNIT_CR) : StepRed := by
  classical
  intro B W _ M _ _ cs χ e q Y hirr IH hY
  have hN := nq_cc (cs := cs) χ e q
  by_cases hB : Nonempty B
  · have hnc : ¬ (coxeterGraph M).Connected := fun hc => hirr ⟨hB, hc⟩
    obtain ⟨b⟩ := hB
    have hex : ∃ l, ¬ (coxeterGraph M).Reachable b l := by
      by_contra hall
      push_neg at hall
      haveI : Nonempty B := ⟨b⟩
      exact hnc (SimpleGraph.Connected.mk (fun u v => (hall u).symm.trans (hall v)))
    obtain ⟨l₀, hl₀⟩ := hex
    let K : Set B := {l | (coxeterGraph M).Reachable b l}
    have horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2 := by
      intro k hk l hl
      by_contra hkl
      have hne : k ≠ l := fun h => hl (h ▸ hk)
      have hadj : (coxeterGraph M).Adj k l := by
        simp only [coxeterGraph, SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl hkl⟩
      exact hl (SimpleGraph.Reachable.trans hk hadj.reachable)
    have horth' : ∀ k ∈ Kᶜ, ∀ l, l ∉ Kᶜ → M k l = 2 := by
      intro k hk l hl
      rw [M.symmetric]
      exact horth l (by simpa using hl) k hk
    have hc1 : Fintype.card K < Fintype.card B :=
      Fintype.card_subtype_lt (p := (· ∈ K)) (x := l₀) hl₀
    have hc2 : Fintype.card (Kᶜ : Set B) < Fintype.card B :=
      Fintype.card_subtype_lt (p := (· ∈ Kᶜ)) (x := b) (by simp [K])
    obtain ⟨hsplit, hzero, -⟩ := hCR B W M cs χ e (R0.NQ cs q) Y K horth hN hY
    intro γ hγ β hβ
    rcases hsplit γ (hN.1 hγ.1) with hγK | hγK <;>
      rcases hsplit β (HXH5Aux.pos_a (χ := χ) (e := e) (Y := Y) hN
        (Or.inr hβ : β ∈ C2.NZero χ e (R0.NQ cs q) Y ∪ C2.NMinus χ e (R0.NQ cs q) Y)) with hβK | hβK
    · exact same_block6 hCR χ e q Y K horth hc1 IH hY γ β hγK hβK hγ hβ
    · exact ((hzero γ β hγK hβK).1).ge
    · exact ((hzero β γ hβK hγK).2).ge
    · exact same_block6 hCR χ e q Y Kᶜ horth' hc2 IH hY γ β (fun i hi => hγK i (by simpa using hi))
        (fun i hi => hβK i (by simpa using hi)) hγ hβ
  · have hE : IsEmpty B := not_nonempty_iff.mp hB
    intro γ _ β _
    simp [E1.Eform]

theorem stepRed : StepRed := stepRed' (CRK.cr_of_cd (CRK.cd_of_d CRK.unitProof_CRd))

theorem stepDrop : StepDrop := by
  classical
  intro B W _ M _ _ cs χ e q Y IH hY k hk γ hγ β hβ hγk hβk
  let K : Set B := {l | l ≠ k}
  have hN := nq_cc (cs := cs) χ e q
  obtain ⟨hcc, -, hb⟩ := H2.unitProof_H2 B W M cs χ e (R0.NQ cs q) Y k K rfl hN hY
  have hex : ∃ H : Set (B →₀ ℝ),
      ((χ.colour k = e ∧ -TWM.fundW M k ∈ C2.Cl Y ∧ H = {y | E1.formP M (simpleRoot k) y < 0}) ∨
       (χ.colour k = !e ∧ TWM.fundW M k ∈ C2.Cl Y ∧ H = {y | 0 < E1.formP M (simpleRoot k) y})) := by
    rcases hk with ⟨hj, hcl⟩ | ⟨hi, hcl⟩
    · exact ⟨_, Or.inl ⟨hj, hcl, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨hi, hcl, rfl⟩⟩
  obtain ⟨H, hH⟩ := hex
  obtain ⟨Y', hY', -, htr⟩ := hb H hH
  obtain ⟨γ', rfl⟩ := HXH2Aux.exists_pre k K rfl γ hγk
  obtain ⟨β', rfl⟩ := HXH2Aux.exists_pre k K rfl β hβk
  obtain ⟨q', hq'⟩ := nq_res cs χ e k K rfl q
  have hcard : Fintype.card K < Fintype.card B :=
    Fintype.card_subtype_lt (p := (· ∈ K)) (x := k) (by simp [K])
  rw [hq'] at hY' htr
  have hS := IH K _ (F13.restrictMatrix M K) (F13.Para.paraSystem cs K) (H2.resColouring χ K) e q' Y'
    hcard hY'
  have := hS γ' ((htr γ').1 hγ) β' ((htr β').2.1 hβ)
  rwa [HXH2Aux.eform_map cs χ e K] at this

/-- component RK, proved: -/
theorem stepRotK : StepRotK := by
  intro B W _ M _ _ cs hirr χ e q Y hY γ hγ β hβ s t hs ht hts h1t v hv hgen hnb hK
  have hN := nq_cc (cs := cs) χ e q
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hβpos : β ∈ positiveRoots cs := hN.1 hβ.1
  obtain ⟨-, hlayK, -⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  have hγK : ∀ i : B, χ.colour i = !e → γ ≠ simpleRoot i := by
    rintro i hi rfl
    have := HXH5Aux.layer_unique hirr e hγpos hs (hlayK i hi)
    omega
  have hβK : ∀ i : B, χ.colour i = !e → β ≠ simpleRoot i := by
    rintro i hi rfl
    have := HXH5Aux.layer_unique hirr e hβpos ht (hlayK i hi)
    omega
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {γ} := hgen
  have hvK : v ∈ H4.HJo χ (!e) (-1) := by
    intro i hi
    rcases (hK i hi).lt_or_eq with h | h
    · linarith
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1b i hi
      have hmem := (hzero h).1
      rw [hg] at hmem
      exact hγK i hi (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ (!e) (-1) v hvK
  obtain ⟨r, hr, hrε⟩ := HXH5Aux.small_step γ (lt_min hε hδ)
  set x := v + r • γ with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact hrε i
  have hv0 : E1.formP M γ v = 0 := by
    have h : γ ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, HXH5Aux.formP_lin2, hv0]
    have := mul_pos hr (HXH5Aux.formP_root_pos χ e hγpos)
    linarith
  have hxK : x ∈ H4.HJo χ (!e) (-1) := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  obtain ⟨-, hH3b⟩ := H3.unitProof_H3 B W M cs χ e (R0.NQ cs q) Y hN hY
  obtain ⟨y, hyCl, hygen, hyK⟩ := hH3b β hβ (fun i hi _ => ⟨x, hxY, by have := hxK i hi; linarith⟩)
  have hyKo : y ∈ H4.HJo χ (!e) (-1) := fun i hi => by
    have := hyK i hi (fun h => hβK i hi h.symm)
    linarith
  obtain ⟨-, -, -, -, hH4b, -, hH4c2⟩ := H4.unitProof_H4 B W M cs χ e (!e) (-1) (Or.inr ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (R0.NQ cs (H4.c χ (!e) q)) := (hH4c2 q).1
  have hdiff := (hH4c2 q).2.1
  obtain ⟨Y₁, hY₁, -, -, hgen₁⟩ := hH4b (R0.NQ cs q) Y _ hN hY hN₁cc hdiff ⟨x, hxY, hxK⟩
  obtain ⟨-, -, -, hβ₁, -⟩ := hgen₁ y ⟨hyCl, hyKo⟩ β hygen
  obtain ⟨-, -, hγ₁, -, -⟩ := hgen₁ v ⟨hv, hvK⟩ γ hgen
  obtain ⟨-, -, -, hWe'⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  obtain ⟨-, hγl⟩ := hWe' γ hγpos hγK
  obtain ⟨-, hβl⟩ := hWe' β hβpos hβK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd2, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  refine ⟨H4.c χ (!e) q, Y₁, H4.c χ (!e) β, H4.c χ (!e) γ, hY₁, hβ₁ hβ, hγ₁ hγ, hβl t ht, hγl s hs, ?_⟩
  intro hE
  exact le_of_le_of_eq hE (hd2 β γ)

/-- component RJ, proved: -/
theorem stepRotJ : StepRotJ := by
  intro B W _ M _ _ cs hirr χ e q Y hY γ hγ β hβ σ t hσ hs ht hts v hv hgen hnb hJ
  have hN := nq_cc (cs := cs) χ e q
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hβpos : β ∈ positiveRoots cs := hN.1 hβ.1
  obtain ⟨-, -, hlayJ⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  have hγJ : ∀ j : B, χ.colour j = e → γ ≠ simpleRoot j := by
    rintro j hj rfl
    have := HXH5Aux.layer_unique hirr e hγpos hs (hlayJ j hj)
    have := hs.1
    omega
  have hβJ : ∀ j : B, χ.colour j = e → β ≠ simpleRoot j := by
    rintro j hj rfl
    have := HXH5Aux.layer_unique hirr e hβpos ht (hlayJ j hj)
    have := hs.1
    omega
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {β} := hgen
  have hvJ : v ∈ H4.HJo χ e 1 := by
    intro j hj
    rw [one_mul]
    rcases (hJ j hj).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1a j hj
      have hmem := (hzero h.symm).1
      rw [hg] at hmem
      exact hβJ j hj (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ e 1 v hvJ
  obtain ⟨r, hr, hrε⟩ := HXH5Aux.small_step β (lt_min hε hδ)
  set x := v - r • β with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg]
    exact hrε i
  have hv0 : E1.formP M β v = 0 := by
    have h : β ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, HXH5Aux.formP_lin2', hv0]
    have := mul_pos hr (HXH5Aux.formP_root_pos χ e hβpos)
    linarith
  have hxJ : x ∈ H4.HJo χ e 1 := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  obtain ⟨hH3a, -⟩ := H3.unitProof_H3 B W M cs χ e (R0.NQ cs q) Y hN hY
  obtain ⟨y, hyCl, hygen, hyJ⟩ := hH3a γ hγ (fun j hj _ => ⟨x, hxY, by have := hxJ j hj; linarith⟩)
  have hyJo : y ∈ H4.HJo χ e 1 := fun j hj => by
    have := hyJ j hj (fun h => hγJ j hj h.symm)
    linarith
  obtain ⟨-, -, -, -, hH4b, -, hH4c2⟩ := H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (R0.NQ cs (H4.c χ e q)) := (hH4c2 q).1
  have hdiff := (hH4c2 q).2.1
  obtain ⟨Y₁, hY₁, -, -, hgen₁⟩ := hH4b (R0.NQ cs q) Y _ hN hY hN₁cc hdiff ⟨x, hxY, hxJ⟩
  obtain ⟨-, -, hγ₁, -, -⟩ := hgen₁ y ⟨hyCl, hyJo⟩ γ hygen
  obtain ⟨-, -, -, hβ₁, -⟩ := hgen₁ v ⟨hv, hvJ⟩ β hgen
  obtain ⟨-, -, hWe, -⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  obtain ⟨-, hγl⟩ := hWe γ hγpos hγJ
  obtain ⟨-, hβl⟩ := hWe β hβpos hβJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd1, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  refine ⟨H4.c χ e q, Y₁, H4.c χ e β, H4.c χ e γ, hY₁, hβ₁ hβ, hγ₁ hγ, hβl t ht, hγl _ hs, ?_⟩
  intro hE
  exact le_of_le_of_eq hE (hd1 β γ)

end Comp

end HXH6Aux

namespace HXH6Aux

open F26

section Bot

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem simple_ne {i k : B} (h : i ≠ k) : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot k := by
  intro hh
  exact h (Finsupp.single_left_injective one_ne_zero hh)

theorem formP_neg_left (x y : B →₀ ℝ) : E1.formP M (-x) y = -E1.formP M x y := by
  unfold E1.formP
  simp

/-- `Ro` of the rotated point `-c_d v` for a point with `Ro(v) = {α_k}`, `k` of class `d`: -/
theorem ro_rot (χ : Bicolouring cs) (e d : Bool) (s : ℝ) (hds : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1))
    (v : B →₀ ℝ) (hv : v ∈ H4.HJ χ d s) (k : B) (hk : χ.colour k = d)
    (hRo : G5.Ro χ e v = {simpleRoot k}) : G5.Ro χ e (-H4.c χ d v) = {simpleRoot k} := by
  classical
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨-, -, hcar, -, -, -, -⟩ := H4.unitProof_H4 B W M cs χ e d s hds
  obtain ⟨hS1, hPhi⟩ := hcar v hv S hS
  have hG4 := fun (γ : B →₀ ℝ) (hγ : γ ∈ positiveRoots cs) => G4.unitProof_G4 B W M cs χ e γ hγ
  have hαk : simpleRoot k ∈ positiveRoots cs := F26.Glue.simpleRoot_mem_positiveRoots cs k
  have hαS : simpleRoot k ∈ G3.PhiS χ e S := by
    have : simpleRoot k ∈ G5.Ro χ e v := by rw [hRo]; rfl
    exact ((hG4 _ hαk).1 v S hS).2 this.2
  have hnegS : ∀ δ ∈ G3.PhiS χ e S, -δ ∈ G3.PhiS χ e S := by
    intro δ hδ
    refine ⟨(F26.Glue.neg_mem_roots_iff cs δ).2 hδ.1, fun b hb => ?_⟩
    rw [formP_neg_left, hδ.2 b hb, neg_zero]
  have hcα : H4.c χ d (simpleRoot k) = -simpleRoot k := HXH4Aux.c_simple χ d k hk
  ext γ
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hγpos, hγw⟩
    have hmem : γ ∈ G3.PhiS χ e (S.image (H4.FL χ d)) := ((hG4 γ hγpos).1 _ _ hS1).2 hγw
    rw [hPhi] at hmem
    obtain ⟨δ, hδ, rfl⟩ := hmem
    rcases HXG1Aux.pos_or_neg (cs := cs) hδ.1 with hδp | hδn
    · exfalso
      have hro : δ ∈ G5.Ro χ e v := ⟨⟨hδ.1, hδp⟩, ((hG4 δ ⟨hδ.1, hδp⟩).1 v S hS).1 hδ⟩
      rw [hRo, Set.mem_singleton_iff] at hro
      subst hro
      have := hγpos.2 k
      rw [hcα] at this
      simp [simpleRoot] at this
      linarith
    · have hδ' := hnegS δ hδ
      have hro : -δ ∈ G5.Ro χ e v :=
        ⟨⟨hδ'.1, hδn⟩, ((hG4 (-δ) ⟨hδ'.1, hδn⟩).1 v S hS).1 hδ'⟩
      rw [hRo, Set.mem_singleton_iff] at hro
      have : δ = -simpleRoot k := by rw [← hro]; simp
      rw [this, HXH4Aux.c_neg, hcα, neg_neg]
  · rintro rfl
    refine ⟨hαk, ?_⟩
    have : simpleRoot k ∈ G3.PhiS χ e (S.image (H4.FL χ d)) := by
      rw [hPhi]
      exact ⟨-simpleRoot k, hnegS _ hαS, by rw [HXH4Aux.c_neg, hcα, neg_neg]⟩
    exact ((hG4 _ hαk).1 _ _ hS1).1 this

theorem gen_nb (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) (Y : Set (B →₀ ℝ)) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (hY : C2.IsPiece χ e (R0.NQ cs q) Y) {η : B →₀ ℝ}
    (hηN : η ∈ R0.NQ cs q) (hsign : ∀ z ∈ Y, 0 < s * E1.formP M η z) {y : B →₀ ℝ}
    (hyCl : y ∈ C2.Cl Y) (hgen : C2.IsGeneric χ e η y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → 0 < s * E1.formP M η x → x ∈ Y := by
  obtain ⟨-, -, -, -, -, -, -, hc, -⟩ := C2.unitProof_C2 B W M cs χ e (R0.NQ cs q) Y (nq_cc χ e q) hY
  obtain ⟨-, ⟨s', hs', hpos, ε, hε, hnb⟩, -⟩ := hc η hηN y hyCl hgen
  obtain ⟨z, hz⟩ := HXH5Aux.piece_nonempty hY
  have h1 := hpos z hz
  have h2 := hsign z hz
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  · exact ⟨ε, hε, hnb⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨ε, hε, hnb⟩

/-- `y` with `(α_k, y) = 0` and `s (α_j, y) > 0` for the other `j` of class `d` is a limit of points of `Y ∩ H_d°`. -/
theorem cl_lim (χ : Bicolouring cs) (d : Bool) (s : ℝ) (hs : s = 1 ∨ s = -1) (Y : Set (B →₀ ℝ))
    (y : B →₀ ℝ) (k : B) (hk : χ.colour k = d)
    (hkpos : 0 < E1.formP M (simpleRoot k) (simpleRoot k))
    (hyk : E1.formP M (simpleRoot k) y = 0)
    (hyo : ∀ j : B, χ.colour j = d → j ≠ k → 0 < s * E1.formP M (simpleRoot j) y)
    (ε' : ℝ) (hε' : 0 < ε')
    (hnb : ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε') → 0 < s * E1.formP M (simpleRoot k) x → x ∈ Y) :
    y ∈ C2.Cl (Y ∩ H4.HJo χ d s) := by
  intro ε hε
  have key : ∀ (j : B) (z : B →₀ ℝ), s * E1.formP M (simpleRoot j) z =
      ((2 * s) • F16.CoxeterMatrix.geometricForm M (simpleRoot j)) z := by
    intro j z
    unfold E1.formP
    rw [LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.fun_open
    (fun j => (2 * s) • F16.CoxeterMatrix.geometricForm M (simpleRoot j))
    (fun j => χ.colour j = d ∧ j ≠ k) y (by
      intro j hj
      rw [← key]
      exact hyo j hj.1 hj.2)
  obtain ⟨r, hr, hrε⟩ := HXH5Aux.small_step (simpleRoot k : B →₀ ℝ) (lt_min (lt_min hε hε') hδ)
  set z := y + (s * r) • (simpleRoot k : B →₀ ℝ) with hzdef
  have hzy : ∀ i, |z i - y i| < min (min ε ε') δ := by
    intro i
    rw [hzdef]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [mul_assoc, abs_mul]
    rcases hs with rfl | rfl
    · simpa using hrε i
    · simpa using hrε i
  have hfk : 0 < s * E1.formP M (simpleRoot k) z := by
    rw [hzdef, HXH5Aux.formP_lin2, hyk, zero_add]
    rcases hs with rfl | rfl
    · nlinarith
    · nlinarith
  refine ⟨z, ⟨hnb z (fun i => lt_of_lt_of_le (hzy i) ((min_le_left _ _).trans (min_le_right _ _))) hfk, ?_⟩,
    fun i => lt_of_lt_of_le (hzy i) ((min_le_left _ _).trans (min_le_left _ _))⟩
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    exact hfk
  · rw [key]
    exact hδo z (fun i => lt_of_lt_of_le (hzy i) (min_le_right _ _)) j ⟨hj, hjk⟩

end Bot

end HXH6Aux

namespace HXH6Aux

open F26

section Bot23

/-- step 2 (`ly β = 1`): -/
theorem stepBot2 : StepBot2 := by
  classical
  intro B W _ M _ _ cs hirr χ e q Y hY γ hγ β hβ s hs hβ1 hs1 v hv hgen hnb hK
  have hN := nq_cc (cs := cs) χ e q
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hβpos : β ∈ positiveRoots cs := hN.1 hβ.1
  obtain ⟨-, hlayK, -⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  obtain ⟨-, -, -, hWe'⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  have hex : ∃ k, χ.colour k = !e ∧ β = simpleRoot k := by
    by_contra hne
    push_neg at hne
    obtain ⟨-, hl⟩ := hWe' β hβpos (fun i hi => hne i hi)
    have := (hl 1 hβ1).2.1
    omega
  obtain ⟨k, hk, rfl⟩ := hex
  have hγK : ∀ i : B, χ.colour i = !e → γ ≠ simpleRoot i := by
    rintro i hi rfl
    have := HXH5Aux.layer_unique hirr e hγpos hs (hlayK i hi)
    omega
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {γ} := hgen
  have hvK : v ∈ H4.HJo χ (!e) (-1) := by
    intro i hi
    rcases (hK i hi).lt_or_eq with h | h
    · linarith
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1b i hi
      have hmem := (hzero h).1
      rw [hg] at hmem
      exact hγK i hi (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ (!e) (-1) v hvK
  obtain ⟨r, hr, hrε⟩ := HXH5Aux.small_step γ (lt_min hε hδ)
  set x := v + r • γ with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact hrε i
  have hv0 : E1.formP M γ v = 0 := by
    have h : γ ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, HXH5Aux.formP_lin2, hv0]
    have := mul_pos hr (HXH5Aux.formP_root_pos χ e hγpos)
    linarith
  have hxK : x ∈ H4.HJo χ (!e) (-1) := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  -- the generic point `y` of `Σ_{α_k}` with `(α_i, y) < 0` for `i ≠ k`
  obtain ⟨-, hH3b⟩ := H3.unitProof_H3 B W M cs χ e (R0.NQ cs q) Y hN hY
  obtain ⟨y, hyCl, hygen, hyK⟩ := hH3b (simpleRoot k) hβ
    (fun i hi _ => ⟨x, hxY, by have := hxK i hi; linarith⟩)
  have hg2 : G5.Ro χ e y = {simpleRoot k} := hygen
  have hy0 : E1.formP M (simpleRoot k) y = 0 := by
    have h : simpleRoot k ∈ G5.Ro χ e y := by rw [hg2]; rfl
    exact h.2.1
  have hyo : ∀ j : B, χ.colour j = !e → j ≠ k → 0 < (-1 : ℝ) * E1.formP M (simpleRoot j) y := by
    intro j hj hjk
    have := hyK j hj (simple_ne hjk)
    linarith
  have hyHJ : y ∈ H4.HJ χ (!e) (-1) := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk; rw [hy0]; simp
    · exact (hyo j hj hjk).le
  have hαpos : 0 < E1.formP M (simpleRoot k) (simpleRoot k) :=
    HXH5Aux.formP_root_pos χ e (F26.Glue.simpleRoot_mem_positiveRoots cs k)
  obtain ⟨ε', hε', hnby⟩ := gen_nb χ e q Y (-1) (Or.inr rfl) hY hβ.1
    (fun z hz => by have := hβ.2.2 z hz; linarith) hyCl hygen
  have hcl : y ∈ C2.Cl (Y ∩ H4.HJo χ (!e) (-1)) :=
    cl_lim χ (!e) (-1) (Or.inr rfl) Y y k hk hαpos hy0 hyo ε' hε' hnby
  obtain ⟨-, -, -, -, hH4b, -, hH4c2⟩ := H4.unitProof_H4 B W M cs χ e (!e) (-1) (Or.inr ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (R0.NQ cs (H4.c χ (!e) q)) := (hH4c2 q).1
  have hdiff := (hH4c2 q).2.1
  obtain ⟨Y₁, hY₁, -, hlim, hgen₁⟩ := hH4b (R0.NQ cs q) Y _ hN hY hN₁cc hdiff ⟨x, hxY, hxK⟩
  have hv₁cl := hlim y ⟨hyCl, hyHJ⟩ hcl
  have hRo₁ := ro_rot χ e (!e) (-1) (Or.inr ⟨rfl, rfl⟩) y hyHJ k hk hg2
  have hαk : simpleRoot k ∈ positiveRoots cs := F26.Glue.simpleRoot_mem_positiveRoots cs k
  have hαN : simpleRoot k ∉ R0.NQ cs (H4.c χ (!e) q) := by
    intro h
    have h' := ((hH4c2 q).2.2 k hk).1 h
    have := hβ.1.2
    linarith
  have hv₁Y : -H4.c χ (!e) y ∈ Y₁ := by
    by_contra hnot
    obtain ⟨-, -, -, -, -, -, hb5, -⟩ := C2.unitProof_C2 B W M cs χ e _ Y₁ hN₁cc hY₁
    have hon := hb5 _ hv₁cl hnot
    simp only [C1.ON, Set.mem_iUnion] at hon
    obtain ⟨γ', hγ'N, hw⟩ := hon
    have hro : γ' ∈ G5.Ro χ e (-H4.c χ (!e) y) := ⟨hN₁cc.1 hγ'N, hw⟩
    rw [hRo₁, Set.mem_singleton_iff] at hro
    exact hαN (hro ▸ hγ'N)
  have hz : simpleRoot k ∈ C2.NZero χ e (R0.NQ cs (H4.c χ (!e) q)) Y₁ := by
    refine ⟨hαk, hαN, -H4.c χ (!e) y, hv₁Y, ?_⟩
    have hm : simpleRoot k ∈ G5.Ro χ e (-H4.c χ (!e) y) := by rw [hRo₁]; rfl
    exact hm.2
  obtain ⟨-, -, hγ₁, -, -⟩ := hgen₁ v ⟨hv, hvK⟩ γ hgen
  have h5 := (H5.unitProof_H5 B W M cs χ e _ Y₁ hN₁cc hY₁).2 (H4.c χ (!e) γ) (hγ₁ hγ)
    (simpleRoot k) (Or.inl hz)
  obtain ⟨-, -, -, -, -, hb1, hb2, -, -, -, -, -, -, -⟩ :=
    E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have e1 : E1.Eform (Glue.toF16 χ) e (simpleRoot k) (H4.c χ (!e) γ) = (H4.c χ (!e) γ) k :=
    hb1 k (H4.c χ (!e) γ) hk
  have e2 : E1.Eform (Glue.toF16 χ) e γ (simpleRoot k) =
      -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ) k := hb2 k γ hk
  have hc : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) γ) k = (H4.c χ (!e) γ) k := rfl
  rw [e1] at h5
  rw [e2, hc]
  linarith

/-- step 3 with `s = 2` (`ly γ = h`): -/
theorem stepBot3 : StepBot3 := by
  classical
  intro B W _ M _ _ cs hirr χ e q Y hY γ hγ β hβ t hs ht htt v hv hgen hnb hJ
  have hN := nq_cc (cs := cs) χ e q
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hβpos : β ∈ positiveRoots cs := hN.1 hβ.1
  obtain ⟨-, -, hlayJ⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  obtain ⟨-, -, hWe, -⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  have hex : ∃ k, χ.colour k = e ∧ γ = simpleRoot k := by
    by_contra hne
    push_neg at hne
    obtain ⟨-, hl⟩ := hWe γ hγpos (fun j hj => hne j hj)
    have := (hl χ.order hs).1
    simp at this
  obtain ⟨k, hk, rfl⟩ := hex
  have hβJ : ∀ j : B, χ.colour j = e → β ≠ simpleRoot j := by
    rintro j hj rfl
    have := HXH5Aux.layer_unique hirr e hβpos ht (hlayJ j hj)
    omega
  obtain ⟨S, hS⟩ := HXH5Aux.carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {β} := hgen
  have hvJ : v ∈ H4.HJo χ e 1 := by
    intro j hj
    rw [one_mul]
    rcases (hJ j hj).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1a j hj
      have hmem := (hzero h.symm).1
      rw [hg] at hmem
      exact hβJ j hj (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ e 1 v hvJ
  obtain ⟨r, hr, hrε⟩ := HXH5Aux.small_step β (lt_min hε hδ)
  set x := v - r • β with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg]
    exact hrε i
  have hv0 : E1.formP M β v = 0 := by
    have h : β ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, HXH5Aux.formP_lin2', hv0]
    have := mul_pos hr (HXH5Aux.formP_root_pos χ e hβpos)
    linarith
  have hxJ : x ∈ H4.HJo χ e 1 := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  -- the generic point `y` of `Σ_{α_k}` with `(α_j, y) > 0` for `j ≠ k`
  obtain ⟨hH3a, -⟩ := H3.unitProof_H3 B W M cs χ e (R0.NQ cs q) Y hN hY
  obtain ⟨y, hyCl, hygen, hyJ⟩ := hH3a (simpleRoot k) hγ
    (fun j hj _ => ⟨x, hxY, by have := hxJ j hj; linarith⟩)
  have hg2 : G5.Ro χ e y = {simpleRoot k} := hygen
  have hy0 : E1.formP M (simpleRoot k) y = 0 := by
    have h : simpleRoot k ∈ G5.Ro χ e y := by rw [hg2]; rfl
    exact h.2.1
  have hyo : ∀ j : B, χ.colour j = e → j ≠ k → 0 < (1 : ℝ) * E1.formP M (simpleRoot j) y := by
    intro j hj hjk
    have := hyJ j hj (simple_ne hjk)
    linarith
  have hyHJ : y ∈ H4.HJ χ e 1 := by
    intro j hj
    by_cases hjk : j = k
    · subst hjk; rw [hy0]; simp
    · exact (hyo j hj hjk).le
  have hαpos : 0 < E1.formP M (simpleRoot k) (simpleRoot k) :=
    HXH5Aux.formP_root_pos χ e (F26.Glue.simpleRoot_mem_positiveRoots cs k)
  obtain ⟨ε', hε', hnby⟩ := gen_nb χ e q Y 1 (Or.inl rfl) hY hγ.1
    (fun z hz => by have := hγ.2.2 z hz; linarith) hyCl hygen
  have hcl : y ∈ C2.Cl (Y ∩ H4.HJo χ e 1) :=
    cl_lim χ e 1 (Or.inl rfl) Y y k hk hαpos hy0 hyo ε' hε' hnby
  obtain ⟨-, -, -, -, hH4b, -, hH4c2⟩ := H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (R0.NQ cs (H4.c χ e q)) := (hH4c2 q).1
  have hdiff := (hH4c2 q).2.1
  obtain ⟨Y₁, hY₁, -, hlim, hgen₁⟩ := hH4b (R0.NQ cs q) Y _ hN hY hN₁cc hdiff ⟨x, hxY, hxJ⟩
  have hv₁cl := hlim y ⟨hyCl, hyHJ⟩ hcl
  have hRo₁ := ro_rot χ e e 1 (Or.inl ⟨rfl, rfl⟩) y hyHJ k hk hg2
  have hαk : simpleRoot k ∈ positiveRoots cs := F26.Glue.simpleRoot_mem_positiveRoots cs k
  have hαN : simpleRoot k ∉ R0.NQ cs (H4.c χ e q) := by
    intro h
    have h' := ((hH4c2 q).2.2 k hk).1 h
    have := hγ.1.2
    linarith
  have hv₁Y : -H4.c χ e y ∈ Y₁ := by
    by_contra hnot
    obtain ⟨-, -, -, -, -, -, hb5, -⟩ := C2.unitProof_C2 B W M cs χ e _ Y₁ hN₁cc hY₁
    have hon := hb5 _ hv₁cl hnot
    simp only [C1.ON, Set.mem_iUnion] at hon
    obtain ⟨γ', hγ'N, hw⟩ := hon
    have hro : γ' ∈ G5.Ro χ e (-H4.c χ e y) := ⟨hN₁cc.1 hγ'N, hw⟩
    rw [hRo₁, Set.mem_singleton_iff] at hro
    exact hαN (hro ▸ hγ'N)
  have hz : simpleRoot k ∈ C2.NZero χ e (R0.NQ cs (H4.c χ e q)) Y₁ := by
    refine ⟨hαk, hαN, -H4.c χ e y, hv₁Y, ?_⟩
    have hm : simpleRoot k ∈ G5.Ro χ e (-H4.c χ e y) := by rw [hRo₁]; rfl
    exact hm.2
  obtain ⟨-, -, -, hβ₁, -⟩ := hgen₁ v ⟨hv, hvJ⟩ β hgen
  have h5 := (H5.unitProof_H5 B W M cs χ e _ Y₁ hN₁cc hY₁).1 (H4.c χ e β) (hβ₁ hβ)
    (simpleRoot k) (Or.inl hz)
  obtain ⟨-, -, -, -, -, -, -, hb8, hb9, -, -, -, -, -⟩ :=
    E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have e8 : E1.Eform (Glue.toF16 χ) e (H4.c χ e β) (simpleRoot k) = (H4.c χ e β) k :=
    hb8 k (H4.c χ e β) hk
  have e9 : E1.Eform (Glue.toF16 χ) e (simpleRoot k) β =
      -(F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) β) k := hb9 k β hk
  have hc : (F16.CoxeterSystem.geometricRepresentation cs (χ.prod e) β) k = (H4.c χ e β) k := rfl
  rw [e8] at h5
  rw [e9, hc]
  linarith

end Bot23

end HXH6Aux

theorem H6.unitProof_H6 : H6.UNIT_H6 :=
  HXH6Aux.final (HXH6Aux.assembly HXH6Aux.stepRed HXH6Aux.stepDrop HXH6Aux.stepRotK HXH6Aux.stepBot2
    HXH6Aux.stepRotJ HXH6Aux.stepBot3)
