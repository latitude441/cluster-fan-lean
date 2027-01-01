/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.H1
public import Library.Steps.H2
public import Library.Steps.H3
public import Library.Steps.H4
public import Library.Steps.W4e
public import Library.Steps.E2
public import Library.Steps.Lyr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H5

open F26

/--
(a) If `γ ∈ N⁺(Y)` and `η ∈ N⁰(Y) ∪ N⁻(Y)`, then `E(γ, η) ≤ 0`.
(b) If `γ ∈ N⁻(Y)` and `η ∈ N⁰(Y) ∪ N⁺(Y)`, then `E(η, γ) ≤ 0`. -/
def UNIT_H5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    -- (a)
    (∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y,
      E1.Eform (Glue.toF16 χ) e γ η ≤ 0) ∧
    -- (b)
    (∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y,
      E1.Eform (Glue.toF16 χ) e η γ ≤ 0)

end H5

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace HXH5Aux

open F26

/-- the conclusion of the sign lemma for one system, `N`, `Y`. -/
def Sign {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) : Prop :=
  (∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y,
      E1.Eform (Glue.toF16 χ) e γ η ≤ 0) ∧
  (∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y,
      E1.Eform (Glue.toF16 χ) e η γ ≤ 0)

/-- the induction hypothesis: the sign lemma for every system of rank `< n`. -/
def RankIH (n : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)), Fintype.card B < n →
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y → Sign χ e N Y

/-- component R: a reducible (or empty) system, from the induction hypothesis. -/
def StepRed : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)), ¬ IsIrreducible M →
    RankIH (Fintype.card B) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y → Sign χ e N Y

/-- (a) with `ly γ < ly η = h`. -/
def StepAtop : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y,
    ∀ s : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η χ.order → s < χ.order →
      E1.Eform (Glue.toF16 χ) e γ η ≤ 0

/-- (a) with `ly γ < ly η < h` and a generic point `v` of `Σ_η` in `overline(Y)` with `(α_j, v) < 0` for
some `j ∈ J` (drop the node `j`, induction on the rank). -/
def StepAdrop : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    RankIH (Fintype.card B) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y,
    ∀ s t : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → s < t → t < χ.order →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e η v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → E1.formP M η x < 0 → x ∈ Y) →
    (∃ j : B, χ.colour j = e ∧ E1.formP M (simpleRoot j) v < 0) →
      E1.Eform (Glue.toF16 χ) e γ η ≤ 0

/-- (a) with `ly γ < ly η < h` and `(α_j, v) ≥ 0` for all `j ∈ J`: -/
def StepArot : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y,
    ∀ s t : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → s < t → t < χ.order →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e η v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → E1.formP M η x < 0 → x ∈ Y) →
    (∀ j : B, χ.colour j = e → 0 ≤ E1.formP M (simpleRoot j) v) →
    ∃ (N₁ Y₁ : Set (B →₀ ℝ)) (γ₁ η₁ : B →₀ ℝ) (s₁ : ℕ),
      C1.IsCoClosed cs N₁ ∧ C2.IsPiece χ e N₁ Y₁ ∧ γ₁ ∈ C2.NMinus χ e N₁ Y₁ ∧
      η₁ ∈ C2.NZero χ e N₁ Y₁ ∪ C2.NPlus χ e N₁ Y₁ ∧
      W4B.IsLayer χ e γ₁ s₁ ∧ W4B.IsLayer χ e η₁ (χ.order - t) ∧
      (E1.Eform (Glue.toF16 χ) e η₁ γ₁ ≤ 0 → E1.Eform (Glue.toF16 χ) e γ η ≤ 0)

/-- (b) with `ly η = 1 < ly γ`. -/
def StepBbot : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y,
    ∀ s : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η 1 → 1 < s →
      E1.Eform (Glue.toF16 χ) e η γ ≤ 0

/-- (b) with `1 < ly η < ly γ` and a generic point `v` with `(α_i, v) > 0` for some `i ∈ J'`
(drop the node `i`, induction on the rank). -/
def StepBdrop : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    RankIH (Fintype.card B) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y,
    ∀ s t : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → t < s → 1 < t →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e η v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → 0 < E1.formP M η x → x ∈ Y) →
    (∃ i : B, χ.colour i = !e ∧ 0 < E1.formP M (simpleRoot i) v) →
      E1.Eform (Glue.toF16 χ) e η γ ≤ 0

/-- (b) with `1 < ly η < ly γ` and `(α_i, v) ≤ 0` for all `i ∈ J'`: the rotation by `c_{J'}` gives `N₁, Y₁`
and the pair `c_{J'} γ ∈ N₁⁺(Y₁)`, `c_{J'} η ∈ N₁⁰(Y₁) ∪ N₁⁻(Y₁)` with `ly(c_{J'} η) = h + 2 - ly η`. -/
def StepBrot : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y,
    ∀ s t : ℕ, W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → t < s → 1 < t →
    ∀ v ∈ C2.Cl Y, C2.IsGeneric χ e η v →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) → 0 < E1.formP M η x → x ∈ Y) →
    (∀ i : B, χ.colour i = !e → E1.formP M (simpleRoot i) v ≤ 0) →
    ∃ (N₁ Y₁ : Set (B →₀ ℝ)) (γ₁ η₁ : B →₀ ℝ) (s₁ : ℕ),
      C1.IsCoClosed cs N₁ ∧ C2.IsPiece χ e N₁ Y₁ ∧ γ₁ ∈ C2.NPlus χ e N₁ Y₁ ∧
      η₁ ∈ C2.NZero χ e N₁ Y₁ ∪ C2.NMinus χ e N₁ Y₁ ∧
      W4B.IsLayer χ e γ₁ s₁ ∧ W4B.IsLayer χ e η₁ (χ.order + 2 - t) ∧
      (E1.Eform (Glue.toF16 χ) e γ₁ η₁ ≤ 0 → E1.Eform (Glue.toF16 χ) e η γ ≤ 0)

section Facts

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem piece_nonempty {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y) :
    ∃ z, z ∈ Y := by
  obtain ⟨x, hx, rfl⟩ := hY
  refine ⟨x, ?_⟩
  show (x : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ)
  exact mem_connectedComponentIn ⟨x, hx, rfl⟩

theorem ne_a {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y)
    {γ η : B →₀ ℝ} (hγ : γ ∈ C2.NPlus χ e N Y) (hη : η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y) : γ ≠ η := by
  rintro rfl
  rcases hη with hη | hη
  · exact hη.2.1 hγ.1
  · obtain ⟨z, hz⟩ := piece_nonempty hY
    have h1 := hγ.2.2 z hz
    have h2 := hη.2.2 z hz
    linarith

theorem ne_b {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hY : C2.IsPiece χ e N Y)
    {γ η : B →₀ ℝ} (hγ : γ ∈ C2.NMinus χ e N Y) (hη : η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y) : γ ≠ η := by
  rintro rfl
  rcases hη with hη | hη
  · exact hη.2.1 hγ.1
  · obtain ⟨z, hz⟩ := piece_nonempty hY
    have h1 := hγ.2.2 z hz
    have h2 := hη.2.2 z hz
    linarith

theorem pos_a {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hN : C1.IsCoClosed cs N)
    {η : B →₀ ℝ} (hη : η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y) : η ∈ positiveRoots cs := by
  rcases hη with hη | hη
  · exact hη.1
  · exact hN.1 hη.1

theorem pos_b {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hN : C1.IsCoClosed cs N)
    {η : B →₀ ℝ} (hη : η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y) : η ∈ positiveRoots cs := by
  rcases hη with hη | hη
  · exact hη.1
  · exact hN.1 hη.1

theorem exists_v_a (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) {η : B →₀ ℝ} (hη : η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y) :
    ∃ v ∈ C2.Cl Y, C2.IsGeneric χ e η v ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) →
      E1.formP M η x < 0 → x ∈ Y := by
  obtain ⟨-, -, -, -, -, -, -, hc, -, -, -, he1, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  rcases hη with hη | hη
  · obtain ⟨y, hyY, hgen, ε, hε, hnb⟩ := he1 η hη
    refine ⟨y, fun ε' hε' => ⟨y, hyY, fun i => by simpa using hε'⟩, hgen, ε, hε, fun x hx _ => hnb x hx⟩
  · obtain ⟨y, hyCl, hgen⟩ := hη.2.1
    obtain ⟨-, ⟨σ, hσ, hpos, ε, hε, hnb⟩, -⟩ := hc η hη.1 y hyCl hgen
    obtain ⟨z, hz⟩ := piece_nonempty hY
    have hσ' : σ = -1 := by
      rcases hσ with rfl | rfl
      · have := hpos z hz; have := hη.2.2 z hz; linarith
      · rfl
    subst hσ'
    exact ⟨y, hyCl, hgen, ε, hε, fun x hx hneg => hnb x hx (by linarith)⟩

theorem exists_v_b (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) {η : B →₀ ℝ} (hη : η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y) :
    ∃ v ∈ C2.Cl Y, C2.IsGeneric χ e η v ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - v i| < ε) →
      0 < E1.formP M η x → x ∈ Y := by
  obtain ⟨-, -, -, -, -, -, -, hc, -, -, -, he1, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  rcases hη with hη | hη
  · obtain ⟨y, hyY, hgen, ε, hε, hnb⟩ := he1 η hη
    refine ⟨y, fun ε' hε' => ⟨y, hyY, fun i => by simpa using hε'⟩, hgen, ε, hε, fun x hx _ => hnb x hx⟩
  · obtain ⟨y, hyCl, hgen⟩ := hη.2.1
    obtain ⟨-, ⟨σ, hσ, hpos, ε, hε, hnb⟩, -⟩ := hc η hη.1 y hyCl hgen
    obtain ⟨z, hz⟩ := piece_nonempty hY
    have hσ' : σ = 1 := by
      rcases hσ with rfl | rfl
      · rfl
      · have := hpos z hz; have := hη.2.2 z hz; linarith
    subst hσ'
    exact ⟨y, hyCl, hgen, ε, hε, fun x hx hpos' => hnb x hx (by linarith)⟩

theorem layer_exists {χ : Bicolouring cs} (hirr : IsIrreducible M) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs)
    (e : Bool) : ∃ s : ℕ, W4B.IsLayer χ e γ s := by
  obtain ⟨-, -, h3, -⟩ := LYR.unitProof_LYR B W M cs hirr χ e
  obtain ⟨s, hs, -⟩ := h3 γ hγ
  exact ⟨s, hs⟩

theorem inner (hAtop : StepAtop) (hAdrop : StepAdrop) (hArot : StepArot) (hBbot : StepBbot)
    (hBdrop : StepBdrop) (hBrot : StepBrot) (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    (hIH : RankIH (Fintype.card B)) :
    ∀ m : ℕ, ∀ N Y : Set (B →₀ ℝ), C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
      (∀ γ ∈ C2.NPlus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y, ∀ s t : ℕ,
        W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → 2 * (χ.order - t) ≤ m →
          E1.Eform (Glue.toF16 χ) e γ η ≤ 0) ∧
      (∀ γ ∈ C2.NMinus χ e N Y, ∀ η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y, ∀ s t : ℕ,
        W4B.IsLayer χ e γ s → W4B.IsLayer χ e η t → 2 * (t - 1) + 1 ≤ m →
          E1.Eform (Glue.toF16 χ) e η γ ≤ 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro N Y hN hY
  constructor
  · intro γ hγ η hη s t hs ht hm
    have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
    have hηpos := pos_a (χ := χ) (e := e) (Y := Y) hN hη
    by_cases hst : t ≤ s
    · exact (E2.unitProof_E2 B W M cs hirr χ e η hηpos γ hγpos (ne_a hY hγ hη).symm t s ht hs hst).2
    · have hlt : s < t := by omega
      by_cases htop : t = χ.order
      · exact hAtop B W M cs hirr χ e N Y hN hY γ hγ η hη s hs (htop ▸ ht) (by have := ht.2.1; omega)
      · have hth : t < χ.order := lt_of_le_of_ne ht.2.1 htop
        obtain ⟨v, hvCl, hgen, hnb⟩ := exists_v_a χ e N Y hN hY hη
        by_cases hj : ∃ j : B, χ.colour j = e ∧ E1.formP M (simpleRoot j) v < 0
        · exact hAdrop B W M cs hirr χ e N Y hIH hN hY γ hγ η hη s t hs ht hlt hth v hvCl hgen hnb hj
        · push_neg at hj
          obtain ⟨N₁, Y₁, γ₁, η₁, s₁, hN₁, hY₁, hγ₁, hη₁, hs₁, ht₁, himp⟩ :=
            hArot B W M cs hirr χ e N Y hN hY γ hγ η hη s t hs ht hlt hth v hvCl hgen hnb hj
          apply himp
          exact (ih (2 * (χ.order - t - 1) + 1) (by omega) N₁ Y₁ hN₁ hY₁).2 γ₁ hγ₁ η₁ hη₁ s₁ _ hs₁ ht₁
            (by omega)
  · intro γ hγ η hη s t hs ht hm
    have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
    have hηpos := pos_b (χ := χ) (e := e) (Y := Y) hN hη
    by_cases hts : s ≤ t
    · exact (E2.unitProof_E2 B W M cs hirr χ e γ hγpos η hηpos (ne_b hY hγ hη) s t hs ht hts).2
    · have hlt : t < s := by omega
      by_cases hbot : t = 1
      · exact hBbot B W M cs hirr χ e N Y hN hY γ hγ η hη s hs (hbot ▸ ht) (by omega)
      · have h1t : 1 < t := by have := ht.1; omega
        obtain ⟨v, hvCl, hgen, hnb⟩ := exists_v_b χ e N Y hN hY hη
        by_cases hi : ∃ i : B, χ.colour i = !e ∧ 0 < E1.formP M (simpleRoot i) v
        · exact hBdrop B W M cs hirr χ e N Y hIH hN hY γ hγ η hη s t hs ht hlt h1t v hvCl hgen hnb hi
        · push_neg at hi
          obtain ⟨N₁, Y₁, γ₁, η₁, s₁, hN₁, hY₁, hγ₁, hη₁, hs₁, ht₁, himp⟩ :=
            hBrot B W M cs hirr χ e N Y hN hY γ hγ η hη s t hs ht hlt h1t v hvCl hgen hnb hi
          apply himp
          have hth := ht.2.1
          exact (ih (2 * (χ.order - (χ.order + 2 - t))) (by omega) N₁ Y₁ hN₁ hY₁).1 γ₁ hγ₁ η₁ hη₁ s₁ _ hs₁ ht₁
            le_rfl

end Facts

theorem key (hred : StepRed) (hAtop : StepAtop) (hAdrop : StepAdrop) (hArot : StepArot) (hBbot : StepBbot)
    (hBdrop : StepBdrop) (hBrot : StepBrot) : ∀ n : ℕ, RankIH n := by
  intro n
  induction n with
  | zero =>
    intro B W _ M _ _ cs χ e N Y hlt
    exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro B W _ M _ _ cs χ e N Y hlt hN hY
    have hIH : RankIH (Fintype.card B) := fun B' W' _ M' _ _ cs' χ' e' N' Y' hlt' hN' hY' =>
      ih B' W' M' cs' χ' e' N' Y' (by omega) hN' hY'
    by_cases hirr : IsIrreducible M
    · have hin := inner hAtop hAdrop hArot hBbot hBdrop hBrot hirr χ e hIH (2 * χ.order + 1) N Y hN hY
      refine ⟨fun γ hγ η hη => ?_, fun γ hγ η hη => ?_⟩
      · obtain ⟨s, hs⟩ := layer_exists (χ := χ) hirr (hN.1 hγ.1) e
        obtain ⟨t, ht⟩ := layer_exists (χ := χ) hirr (pos_a (χ := χ) (e := e) (Y := Y) hN hη) e
        exact hin.1 γ hγ η hη s t hs ht (by omega)
      · obtain ⟨s, hs⟩ := layer_exists (χ := χ) hirr (hN.1 hγ.1) e
        obtain ⟨t, ht⟩ := layer_exists (χ := χ) hirr (pos_b (χ := χ) (e := e) (Y := Y) hN hη) e
        have := ht.2.1
        exact hin.2 γ hγ η hη s t hs ht (by omega)
    · exact hred B W M cs χ e N Y hirr hIH hN hY

theorem assembly (hred : StepRed) (hAtop : StepAtop) (hAdrop : StepAdrop) (hArot : StepArot) (hBbot : StepBbot)
    (hBdrop : StepBdrop) (hBrot : StepBrot) : H5.UNIT_H5 := by
  intro B W _ M _ _ cs χ e N Y hN hY
  exact key hred hAtop hAdrop hArot hBbot hBdrop hBrot (Fintype.card B + 1) B W M cs χ e N Y
    (Nat.lt_succ_self _) hN hY

end HXH5Aux

namespace CRK

open F26

/-- `K` a set of nodes orthogonal to its complement
(`M k l = 2` for `k ∈ K`, `l ∉ K`, so `K` is a union of components of the Coxeter graph);  Then
(a) every positive root lies in `V_K` or in `V_{I ∖ K}`;
(b) `E(γ, η) = E(η, γ) = 0` for `γ ∈ V_K`, `η ∈ V_{I ∖ K}`;
(c) `N' = N ∩ V_K` is co-closed for `W_K`;
(d) there is a piece `Y'` of `N'` (the image of `Y` under the restriction to `K`) such that `γ ∈ N^±(Y)` gives
`γ ∈ N'^±(Y')` and `γ ∈ N^0(Y)` gives `γ ∈ N'^0(Y')` for `γ ∈ V_K`. -/
def UNIT_CR : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (K : Set B) [Fintype K],
    (∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    -- (a)
    (∀ γ ∈ positiveRoots cs, (∀ i, i ∉ K → γ i = 0) ∨ (∀ i ∈ K, γ i = 0)) ∧
    -- (b)
    (∀ γ η : B →₀ ℝ, (∀ i, i ∉ K → γ i = 0) → (∀ i ∈ K, η i = 0) →
      E1.Eform (Glue.toF16 χ) e γ η = 0 ∧ E1.Eform (Glue.toF16 χ) e η γ = 0) ∧
    -- (c)
    C1.IsCoClosed (F13.Para.paraSystem cs K) (H2.NK N K) ∧
    -- (d)
    ∃ Y' : Set (K →₀ ℝ), C2.IsPiece (H2.resColouring χ K) e (H2.NK N K) Y' ∧
      ∀ γ' : K →₀ ℝ,
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NPlus χ e N Y →
          γ' ∈ C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NMinus χ e N Y →
          γ' ∈ C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NZero χ e N Y →
          γ' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y')

end CRK

namespace HXH5Aux

open F26

section Red

variable {B : Type}

/-- a vector supported in `K` is the image of its restriction. -/
theorem exists_restr (K : Set B) (γ : B →₀ ℝ) (h : ∀ i, i ∉ K → γ i = 0) :
    ∃ γ' : K →₀ ℝ, Finsupp.mapDomain Subtype.val γ' = γ := by
  classical
  refine ⟨γ.subtypeDomain (· ∈ K), ?_⟩
  ext i
  by_cases hi : i ∈ K
  · rw [show i = ((⟨i, hi⟩ : K) : B) from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simp [Finsupp.subtypeDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi), h i hi]

/-- the sign for two roots in one block `K` orthogonal to its complement, from the rank induction. -/
theorem same_block (hCR : CRK.UNIT_CR) {W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (hcard : Fintype.card K < Fintype.card B)
    (IH : RankIH (Fintype.card B)) (hN : C1.IsCoClosed cs N) (hY : C2.IsPiece χ e N Y)
    (γ η : B →₀ ℝ) (hγK : ∀ i, i ∉ K → γ i = 0) (hηK : ∀ i, i ∉ K → η i = 0) :
    (γ ∈ C2.NPlus χ e N Y → η ∈ C2.NZero χ e N Y ∪ C2.NMinus χ e N Y →
      E1.Eform (Glue.toF16 χ) e γ η ≤ 0) ∧
    (γ ∈ C2.NMinus χ e N Y → η ∈ C2.NZero χ e N Y ∪ C2.NPlus χ e N Y →
      E1.Eform (Glue.toF16 χ) e η γ ≤ 0) := by
  obtain ⟨-, -, hcc, Y', hY', htr⟩ := hCR B W M cs χ e N Y K horth hN hY
  obtain ⟨γ', rfl⟩ := exists_restr K γ hγK
  obtain ⟨η', rfl⟩ := exists_restr K η hηK
  have hS := IH K _ (F13.restrictMatrix M K) (F13.Para.paraSystem cs K) (H2.resColouring χ K) e
    (H2.NK N K) Y' hcard hcc hY'
  refine ⟨fun hγ hη => ?_, fun hγ hη => ?_⟩
  · have h1 := (htr γ').1 hγ
    have h2 : η' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y' ∪
        C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y' := by
      rcases hη with h | h
      · exact Or.inl ((htr η').2.2 h)
      · exact Or.inr ((htr η').2.1 h)
    have := hS.1 γ' h1 η' h2
    rwa [HXH2Aux.eform_map cs χ e K] at this
  · have h1 := (htr γ').2.1 hγ
    have h2 : η' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y' ∪
        C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y' := by
      rcases hη with h | h
      · exact Or.inl ((htr η').2.2 h)
      · exact Or.inr ((htr η').1 h)
    have := hS.2 γ' h1 η' h2
    rwa [HXH2Aux.eform_map cs χ e K] at this

theorem stepRed_of_CR (hCR : CRK.UNIT_CR) : StepRed := by
  classical
  intro B W _ M _ _ cs χ e N Y hirr IH hN hY
  by_cases hB : Nonempty B
  · -- the graph is not connected: a component `K` of a node `b` and a node `l` outside it
    have hnc : ¬ (coxeterGraph M).Connected := fun hc => hirr ⟨hB, hc⟩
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
    obtain ⟨hsplit, hzero, -⟩ := hCR B W M cs χ e N Y K horth hN hY
    have hs1 := same_block hCR χ e N Y K horth hc1 IH hN hY
    have hs2 := same_block hCR χ e N Y Kᶜ horth' hc2 IH hN hY
    refine ⟨fun γ hγ η hη => ?_, fun γ hγ η hη => ?_⟩
    · rcases hsplit γ (hN.1 hγ.1) with hγK | hγK <;>
        rcases hsplit η (pos_a (χ := χ) (e := e) (Y := Y) hN hη) with hηK | hηK
      · exact (hs1 γ η hγK hηK).1 hγ hη
      · exact ((hzero γ η hγK hηK).1).le
      · exact ((hzero η γ hηK hγK).2).le
      · exact (hs2 γ η (fun i hi => hγK i (by simpa using hi))
          (fun i hi => hηK i (by simpa using hi))).1 hγ hη
    · rcases hsplit γ (hN.1 hγ.1) with hγK | hγK <;>
        rcases hsplit η (pos_b (χ := χ) (e := e) (Y := Y) hN hη) with hηK | hηK
      · exact (hs1 γ η hγK hηK).2 hγ hη
      · exact ((hzero γ η hγK hηK).2).le
      · exact ((hzero η γ hηK hγK).1).le
      · exact (hs2 γ η (fun i hi => hγK i (by simpa using hi))
          (fun i hi => hηK i (by simpa using hi))).2 hγ hη
  · -- `B` empty: the form `E` is an empty sum
    have hE : IsEmpty B := not_nonempty_iff.mp hB
    refine ⟨fun γ _ η _ => ?_, fun γ _ η _ => ?_⟩ <;> simp [E1.Eform]

end Red

end HXH5Aux

namespace HXCRAux

open F26

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `(α_j, α_i) = 0` for `M j i = 2`. -/
theorem formP_simple_orth (j i : B) (h : M j i = 2) :
    E1.formP M (F16.simpleRoot j) (F16.simpleRoot i) = 0 := by
  unfold E1.formP
  simp [F16.CoxeterMatrix.geometricForm, F16.simpleRoot, Finsupp.linearCombination_single, h,
    Real.cos_pi_div_two]

/-- part (b): `E` vanishes between `V_K` and `V_{I ∖ K}`. -/
theorem eform_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (K : Set B)
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ η : B →₀ ℝ)
    (hγ : ∀ i, i ∉ K → γ i = 0) (hη : ∀ i ∈ K, η i = 0) :
    E1.Eform (Glue.toF16 χ) e γ η = 0 ∧ E1.Eform (Glue.toF16 χ) e η γ = 0 := by
  classical
  have hP : ∀ j i, j ∈ K → i ∉ K → E1.formP M (F16.simpleRoot j) (F16.simpleRoot i) = 0 :=
    fun j i hj hi => formP_simple_orth j i (horth j hj i hi)
  have hP' : ∀ j i, j ∉ K → i ∈ K → E1.formP M (F16.simpleRoot j) (F16.simpleRoot i) = 0 :=
    fun j i hj hi => formP_simple_orth j i (by rw [M.symmetric]; exact horth i hi j hj)
  have hd : ∀ i, γ i * η i = 0 := fun i => by
    by_cases hi : i ∈ K
    · rw [hη i hi, mul_zero]
    · rw [hγ i hi, zero_mul]
  have hd' : ∀ i, η i * γ i = 0 := fun i => by rw [mul_comm]; exact hd i
  constructor
  · unfold E1.Eform
    rw [Finset.sum_eq_zero (fun i _ => hd i), zero_add]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => ?_))
    by_cases hj : j ∈ K
    · by_cases hi : i ∈ K
      · rw [hη i hi, mul_zero]
      · rw [hP j i hj hi, zero_mul, zero_mul]
    · rw [hγ j hj, mul_zero, zero_mul]
  · unfold E1.Eform
    rw [Finset.sum_eq_zero (fun i _ => hd' i), zero_add]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun i _ => ?_))
    by_cases hj : j ∈ K
    · rw [hη j hj, mul_zero, zero_mul]
    · by_cases hi : i ∈ K
      · rw [hP' j i hj hi, zero_mul, zero_mul]
      · rw [hγ i hi, mul_zero]

/-- a simple reflection keeps `V_S` for `S` orthogonal to its complement. -/
theorem refl_supp (S : Set B) (horth : ∀ k ∈ S, ∀ l, l ∉ S → M k l = 2) (i : B) (v : B →₀ ℝ)
    (hv : ∀ l, l ∉ S → v l = 0) : ∀ l, l ∉ S → (F26.CoxeterMatrix.geometricReflection M i v) l = 0 := by
  classical
  intro l hl
  simp only [F26.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [hv l hl]
  by_cases hi : i ∈ S
  · rw [Finsupp.single_apply, if_neg (by rintro rfl; exact hl hi)]
    simp
  · have hB : F26.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v = 0 := by
      simp only [F26.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
      rw [Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkS : k ∈ S := by
        by_contra h
        exact (Finsupp.mem_support_iff.mp hk) (hv k h)
      have hM : M i k = 2 := by rw [M.symmetric]; exact horth k hkS i hi
      simp [hM, Real.cos_pi_div_two]
    simp [hB]

/-- every element of `W` keeps `V_S`. -/
theorem rep_supp (cs : CoxeterSystem M W) (S : Set B) (horth : ∀ k ∈ S, ∀ l, l ∉ S → M k l = 2)
    (w : W) : ∀ v : B →₀ ℝ, (∀ l, l ∉ S → v l = 0) →
      ∀ l, l ∉ S → (F26.CoxeterSystem.geometricRepresentation cs w v) l = 0 := by
  refine cs.simple_induction (p := fun w => ∀ v : B →₀ ℝ, (∀ l, l ∉ S → v l = 0) →
      ∀ l, l ∉ S → (F26.CoxeterSystem.geometricRepresentation cs w v) l = 0) w ?_ ?_ ?_
  · intro i v hv
    simp only [F26.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]
    exact refl_supp S horth i v hv
  · intro v hv
    simpa using hv
  · intro w w' hw hw' v hv
    rw [map_mul]
    exact hw _ (hw' v hv)

/-- part (a): every positive root lies in `V_K` or in `V_{I ∖ K}`. -/
theorem root_split (cs : CoxeterSystem M W) (K : Set B) (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) :
    ∀ γ ∈ positiveRoots cs, (∀ i, i ∉ K → γ i = 0) ∨ (∀ i ∈ K, γ i = 0) := by
  classical
  have horth' : ∀ k ∈ Kᶜ, ∀ l, l ∉ Kᶜ → M k l = 2 := by
    intro k hk l hl
    rw [M.symmetric]
    exact horth l (by simpa using hl) k hk
  rintro γ ⟨⟨w, i, rfl⟩, -⟩
  by_cases hi : i ∈ K
  · left
    exact rep_supp cs K horth w _ (fun l hl => by
      rw [simpleRoot, Finsupp.single_apply, if_neg (by rintro rfl; exact hl hi)])
  · right
    intro l hl
    exact rep_supp cs Kᶜ horth' w _ (fun l' hl' => by
      rw [simpleRoot, Finsupp.single_apply, if_neg (by rintro rfl; exact hl' hi)]) l (by simpa using hl)

/-- `B(α_i, v) = 0` for `i ∉ S` and `v ∈ V_S`. -/
theorem form_zero (S : Set B) (horth : ∀ k ∈ S, ∀ l, l ∉ S → M k l = 2) (i : B) (hi : i ∉ S)
    (v : B →₀ ℝ) (hv : ∀ l, l ∉ S → v l = 0) :
    F26.CoxeterMatrix.geometricForm M (Finsupp.single i 1) v = 0 := by
  classical
  simp only [F26.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hkS : k ∈ S := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (hv k h)
  have hM : M i k = 2 := by rw [M.symmetric]; exact horth k hkS i hi
  simp [hM, Real.cos_pi_div_two]

/-- `s_i` fixes `V_S` pointwise for `i ∉ S`. -/
theorem refl_fix (S : Set B) (horth : ∀ k ∈ S, ∀ l, l ∉ S → M k l = 2) (i : B) (hi : i ∉ S)
    (v : B →₀ ℝ) (hv : ∀ l, l ∉ S → v l = 0) : F26.CoxeterMatrix.geometricReflection M i v = v := by
  simp [F26.CoxeterMatrix.geometricReflection, form_zero S horth i hi v hv]

/-- on `V_K` every `w` acts as an element of the parabolic subgroup `W_K`. -/
theorem decomp (cs : CoxeterSystem M W) (K : Set B) (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (w : W) :
    ∃ u ∈ F13.parabolic cs K, ∀ v : B →₀ ℝ, (∀ l, l ∉ K → v l = 0) →
      F26.CoxeterSystem.geometricRepresentation cs w v = F26.CoxeterSystem.geometricRepresentation cs u v := by
  refine cs.simple_induction (p := fun w => ∃ u ∈ F13.parabolic cs K, ∀ v : B →₀ ℝ,
      (∀ l, l ∉ K → v l = 0) →
      F26.CoxeterSystem.geometricRepresentation cs w v = F26.CoxeterSystem.geometricRepresentation cs u v)
    w ?_ ?_ ?_
  · intro i
    by_cases hi : i ∈ K
    · exact ⟨cs.simple i, Subgroup.subset_closure ⟨i, hi, rfl⟩, fun v _ => rfl⟩
    · refine ⟨1, one_mem _, fun v hv => ?_⟩
      rw [map_one, Module.End.one_apply]
      simp only [F26.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]
      exact refl_fix K horth i hi v hv
  · exact ⟨1, one_mem _, fun v _ => rfl⟩
  · rintro w w' ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    refine ⟨u * u', mul_mem hu hu', fun v hv => ?_⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h' v hv,
      h _ (rep_supp cs K horth u' v hv)]

/-- the embedding `V_K → V` intertwines the representation of `W_K` with that of `W`. -/
theorem para_compat (cs : CoxeterSystem M W) (K : Set B) (g : F13.parabolic cs K) :
    ∀ v' : K →₀ ℝ, Finsupp.mapDomain Subtype.val
        (F26.CoxeterSystem.geometricRepresentation (F13.Para.paraSystem cs K) g v') =
      F26.CoxeterSystem.geometricRepresentation cs (g : W) (Finsupp.mapDomain Subtype.val v') := by
  refine (F13.Para.paraSystem cs K).simple_induction (p := fun g => ∀ v' : K →₀ ℝ, Finsupp.mapDomain Subtype.val
        (F26.CoxeterSystem.geometricRepresentation (F13.Para.paraSystem cs K) g v') =
      F26.CoxeterSystem.geometricRepresentation cs (g : W) (Finsupp.mapDomain Subtype.val v')) g ?_ ?_ ?_
  · intro i v'
    rw [F13.Para.paraSystem_simple]
    simp only [F26.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]
    have hf := F13.Para.form_embed M K (Finsupp.single i 1) v'
    simp only [F13.Para.embed, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hf
    simp only [F26.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    have hf' : F26.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (Finsupp.single i 1) v' =
        F26.CoxeterMatrix.geometricForm M (Finsupp.single (i : B) 1) (Finsupp.mapDomain Subtype.val v') :=
      hf.symm
    rw [hf']
  · intro v'
    simp
  · intro g g' hg hg' v'
    rw [map_mul, Module.End.mul_apply, hg, hg', Subgroup.coe_mul, map_mul, Module.End.mul_apply]

/-- part (c), the root half: a positive root in `V_K` is a positive root of `W_K`. -/
theorem pos_back (cs : CoxeterSystem M W) (K : Set B) (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2)
    (γ' : K →₀ ℝ) (h : Finsupp.mapDomain Subtype.val γ' ∈ positiveRoots cs) :
    γ' ∈ positiveRoots (F13.Para.paraSystem cs K) := by
  classical
  have horth' : ∀ k ∈ Kᶜ, ∀ l, l ∉ Kᶜ → M k l = 2 := by
    intro k hk l hl
    rw [M.symmetric]
    exact horth l (by simpa using hl) k hk
  obtain ⟨⟨w, i, hwi⟩, hnn⟩ := h
  have hγK : ∀ l, l ∉ K → (Finsupp.mapDomain Subtype.val γ') l = 0 := fun l hl =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hl)
  have hi : i ∈ K := by
    by_contra hi
    have h0 : F26.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = 0 := by
      ext l
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_cases hl : l ∈ K
      · exact rep_supp cs Kᶜ horth' w _ (fun l' hl' => by
          rw [simpleRoot, Finsupp.single_apply, if_neg (by rintro rfl; exact hl' hi)]) l (by simpa using hl)
      · rw [hwi]; exact hγK l hl
    have h1 : simpleRoot i = (0 : B →₀ ℝ) := by
      have := congrArg (F26.CoxeterSystem.geometricRepresentation cs w⁻¹) h0
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at this
    have := congrArg (fun f : B →₀ ℝ => f i) h1
    simp [simpleRoot] at this
  obtain ⟨u, hu, hdu⟩ := decomp cs K horth w
  have hsK : ∀ l, l ∉ K → (simpleRoot i : B →₀ ℝ) l = 0 := fun l hl => by
    rw [simpleRoot, Finsupp.single_apply, if_neg (by rintro rfl; exact hl hi)]
  refine ⟨⟨⟨u, hu⟩, ⟨i, hi⟩, ?_⟩, ?_⟩
  · apply Finsupp.mapDomain_injective Subtype.val_injective
    rw [para_compat, ← hwi, hdu _ hsK]
    simp [simpleRoot, Finsupp.mapDomain_single]
  · intro l
    have := hnn l
    rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at this

section CoCl

variable [Fintype B] [Finite W]

/-- positive roots of `W_K` are the positive roots of `W` in `V_K`, `K` orthogonal to its complement. -/
theorem pos_iff_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ' : K →₀ ℝ) :
    γ' ∈ positiveRoots (F13.Para.paraSystem cs K) ↔
      Finsupp.mapDomain Subtype.val γ' ∈ positiveRoots cs := by
  constructor
  · intro h
    have ha : γ' ∈ F16.aPos (F13.Para.paraSystem cs K) := (F16.CpfApi.mem_aPos _ γ').2 (Or.inl h)
    obtain ⟨h1, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) K _ (F13.restrictMatrix M K)
      (F13.Para.paraSystem cs K) (Glue.toF16 (H2.resColouring χ K)) Subtype.val Subtype.val_injective
      (fun _ _ => rfl) (fun _ => rfl)
    have hb := ((h1 (Finsupp.mapDomain Subtype.val γ')).1 ⟨γ', ha, rfl⟩).1
    exact ⟨HXF1CAux.aPos_root hb, HXH2Aux.isNonneg_map h.2⟩
  · exact pos_back cs K horth γ'

theorem roots_iff_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ' : K →₀ ℝ) :
    γ' ∈ roots (F13.Para.paraSystem cs K) ↔ Finsupp.mapDomain Subtype.val γ' ∈ roots cs := by
  constructor
  · intro h
    rcases HXG1Aux.pos_or_neg h with hp | hn
    · exact ((pos_iff_o cs χ K horth γ').1 ⟨h, hp⟩).1
    · have h' : -γ' ∈ positiveRoots (F13.Para.paraSystem cs K) :=
        ⟨(Glue.neg_mem_roots_iff _ _).2 h, hn⟩
      have := ((pos_iff_o cs χ K horth (-γ')).1 h').1
      rw [HXH2Aux.mapDomain_neg'] at this
      exact (Glue.neg_mem_roots_iff _ _).1 this
  · intro h
    rcases HXG1Aux.pos_or_neg h with hp | hn
    · exact ((pos_iff_o cs χ K horth γ').2 ⟨h, hp⟩).1
    · have h' : -(Finsupp.mapDomain Subtype.val γ') ∈ positiveRoots cs :=
        ⟨(Glue.neg_mem_roots_iff _ _).2 h, hn⟩
      rw [← HXH2Aux.mapDomain_neg'] at h'
      have := ((pos_iff_o cs χ K horth (-γ')).2 h').1
      exact (Glue.neg_mem_roots_iff _ _).1 this

theorem plane_map_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (Ψ' : Set (K →₀ ℝ))
    (hΨ' : G1.IsPlane (cs := F13.Para.paraSystem cs K) Ψ') :
    ∃ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧
      ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ := by
  obtain ⟨U', hfin, ⟨α, hα, β, hβ, hαU, hβU, hli⟩, rfl⟩ := hΨ'
  let f : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Subtype.val
  have hfinj : Function.Injective f := Finsupp.mapDomain_injective Subtype.val_injective
  have hf : ∀ x, f x = Finsupp.mapDomain Subtype.val x := fun x => Finsupp.lmapDomain_apply _ _ _ _
  refine ⟨{γ | γ ∈ roots cs ∧ γ ∈ U'.map f}, ⟨U'.map f, ?_, ⟨f α, ?_, f β, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [← hfin]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hfinj U')).symm
  · rw [hf]; exact (roots_iff_o cs χ K horth α).1 hα
  · rw [hf]; exact (roots_iff_o cs χ K horth β).1 hβ
  · exact Submodule.mem_map_of_mem hαU
  · exact Submodule.mem_map_of_mem hβU
  · have := hli.map' f (LinearMap.ker_eq_bot.2 hfinj)
    convert this using 1
    ext i; fin_cases i <;> rfl
  · intro γ
    constructor
    · rintro ⟨hγ, u, hu, rfl⟩
      rw [hf] at hγ
      exact ⟨u, ⟨(roots_iff_o cs χ K horth u).2 hγ, hu⟩, hf u⟩
    · rintro ⟨γ', ⟨hγ', hγ'U⟩, rfl⟩
      exact ⟨(roots_iff_o cs χ K horth γ').1 hγ', γ', hγ'U, hf γ'⟩

theorem basic_pull_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ)
    (hb : G1.IsBasic cs Ψ (Finsupp.mapDomain Subtype.val β')) :
    G1.IsBasic (F13.Para.paraSystem cs K) Ψ' β' := by
  classical
  have hinj : Function.Injective (Finsupp.mapDomain (Subtype.val : K → B) : (K →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨?_, (pos_iff_o cs χ K horth β').2 h2, ?_⟩
  · obtain ⟨g, hg, hgeq⟩ := (hΨ _).1 h1
    rw [← hinj hgeq]; exact hg
  · rintro ⟨T', c', hT', hsum⟩
    apply h3
    refine ⟨T'.image (Finsupp.mapDomain Subtype.val),
      fun β => c' (Function.invFun (Finsupp.mapDomain Subtype.val) β), ?_, ?_⟩
    · intro β hβ
      obtain ⟨β'', hβ'', rfl⟩ := Finset.mem_image.1 hβ
      obtain ⟨a, b, c, d⟩ := hT' β'' hβ''
      refine ⟨(hΨ _).2 ⟨β'', a, rfl⟩, (pos_iff_o cs χ K horth β'').1 b, fun h => c (hinj h), ?_⟩
      show 0 ≤ c' (Function.invFun (Finsupp.mapDomain Subtype.val) (Finsupp.mapDomain Subtype.val β''))
      rw [Function.leftInverse_invFun hinj β'']; exact d
    · have hf : ∀ x : K →₀ ℝ, Finsupp.mapDomain (Subtype.val : K → B) x =
          Finsupp.lmapDomain ℝ ℝ (Subtype.val : K → B) x := fun x => rfl
      have hinjOn : Set.InjOn (Finsupp.mapDomain Subtype.val : (K →₀ ℝ) → (B →₀ ℝ)) T' :=
        fun x _ y _ h => hinj h
      rw [Finset.sum_image hinjOn]
      calc Finsupp.mapDomain Subtype.val β'
          = Finsupp.lmapDomain ℝ ℝ Subtype.val (∑ β ∈ T', c' β • β) := by rw [← hsum, hf]
        _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul]
          show _ = c' (Function.invFun (Finsupp.mapDomain Subtype.val) (Finsupp.mapDomain Subtype.val x)) •
            Finsupp.mapDomain Subtype.val x
          rw [Function.leftInverse_invFun hinj x, hf]

theorem coclosed_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) :
    C1.IsCoClosed (F13.Para.paraSystem cs K) (H2.NK N K) := by
  refine ⟨fun γ' hγ' => ?_, fun Ψ' γ' hΨ' hγ'N hnb => ?_⟩
  · exact (pos_iff_o cs χ K horth γ').2 (hN.1 hγ')
  · obtain ⟨Ψ, hΨ, hΨiff⟩ := plane_map_o cs χ K horth Ψ' hΨ'
    obtain ⟨h1, h2, h3⟩ := hnb
    have hnbΨ : G1.IsNonBasic cs Ψ (Finsupp.mapDomain Subtype.val γ') :=
      ⟨(hΨiff _).2 ⟨γ', h1, rfl⟩, (pos_iff_o cs χ K horth γ').1 h2,
        fun hb => h3 (basic_pull_o cs χ K horth Ψ' Ψ hΨiff γ' hb)⟩
    obtain ⟨β, hβb, hβN⟩ := hN.2 Ψ _ hΨ hγ'N hnbΨ
    obtain ⟨β', hβ'Ψ', rfl⟩ := (hΨiff β).1 hβb.1
    exact ⟨β', basic_pull_o cs χ K horth Ψ' Ψ hΨiff β' hβb, hβN⟩

/-! ### part (a) infrastructure -/

end CoCl

end HXCRAux

namespace CRK

open F26

/-- Component restriction, the parts still open: -/
def UNIT_CRcd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (K : Set B) [Fintype K],
    (∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    -- (c)
    C1.IsCoClosed (F13.Para.paraSystem cs K) (H2.NK N K) ∧
    -- (d)
    ∃ Y' : Set (K →₀ ℝ), C2.IsPiece (H2.resColouring χ K) e (H2.NK N K) Y' ∧
      ∀ γ' : K →₀ ℝ,
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NPlus χ e N Y →
          γ' ∈ C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NMinus χ e N Y →
          γ' ∈ C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NZero χ e N Y →
          γ' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y')

theorem cr_of_cd (h : UNIT_CRcd) : UNIT_CR := by
  intro B W _ M _ _ cs χ e N Y K _ horth hN hY
  exact ⟨HXCRAux.root_split cs K horth,
    fun γ η hγ hη => HXCRAux.eform_zero χ e K horth γ η hγ hη, h B W M cs χ e N Y K horth hN hY⟩

end CRK

namespace HXH5Aux

theorem stepRed_of_CRcd (h : CRK.UNIT_CRcd) : StepRed := stepRed_of_CR (CRK.cr_of_cd h)

end HXH5Aux

namespace CRK

open F26

/-- Component restriction, the part still open: -/
def UNIT_CRd : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (K : Set B) [Fintype K],
    (∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) → C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∃ Y' : Set (K →₀ ℝ), C2.IsPiece (H2.resColouring χ K) e (H2.NK N K) Y' ∧
      ∀ γ' : K →₀ ℝ,
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NPlus χ e N Y →
          γ' ∈ C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NMinus χ e N Y →
          γ' ∈ C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y') ∧
        (Finsupp.mapDomain Subtype.val γ' ∈ C2.NZero χ e N Y →
          γ' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y')

theorem cd_of_d (h : UNIT_CRd) : UNIT_CRcd := by
  intro B W _ M _ _ cs χ e N Y K _ horth hN hY
  exact ⟨HXCRAux.coclosed_o cs χ K horth N hN, h B W M cs χ e N Y K horth hN hY⟩

end CRK

namespace HXH5Aux

theorem stepRed_of_CRd (h : CRK.UNIT_CRd) : StepRed := stepRed_of_CRcd (CRK.cd_of_d h)

end HXH5Aux

namespace HXCRAux

open F26

section CRd

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem map_vanish (K : Set B) (γ' : K →₀ ℝ) :
    ∀ i, i ∉ K → (Finsupp.mapDomain Subtype.val γ') i = 0 := by
  intro i hi
  exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨l, rfl⟩; exact hi l.2)

theorem pre_apply (K : Set B) (x : B →₀ ℝ) (k : K) : HXH2Aux.pre K x k = x k := by
  simp [HXH2Aux.pre, Finsupp.comapDomain_apply]

theorem pre_spec_o (K : Set B) (β : B →₀ ℝ) (hβ : ∀ i, i ∉ K → β i = 0) :
    Finsupp.mapDomain Subtype.val (HXH2Aux.pre K β) = β := by
  have hsub : ↑β.support ⊆ Set.range (Subtype.val : K → B) := by
    intro b hb
    by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (hβ b (fun hbK => h ⟨⟨b, hbK⟩, rfl⟩))
  exact Finsupp.mapDomain_comapDomain (f := (Subtype.val : K → B)) (M := ℝ) Subtype.val_injective β hsub

theorem map_pre_apply (K : Set B) (x : B →₀ ℝ) (i : B) (hi : i ∈ K) :
    (Finsupp.mapDomain Subtype.val (HXH2Aux.pre K x)) i = x i := by
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective (HXH2Aux.pre K x) ⟨i, hi⟩).trans (pre_apply K x ⟨i, hi⟩)

theorem formP_orth (K : Set B) (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ z : B →₀ ℝ)
    (hγ : ∀ i, i ∉ K → γ i = 0) (hz : ∀ i ∈ K, z i = 0) : E1.formP M γ z = 0 := by
  classical
  unfold E1.formP F16.CoxeterMatrix.geometricForm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    Finset.sum_eq_zero, mul_zero]
  intro i hi
  have hiK : i ∈ K := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hi) (hγ i h)
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_zero, smul_zero]
  intro l hl
  have hlK : l ∉ K := fun h => (Finsupp.mem_support_iff.1 hl) (hz l h)
  rw [horth i hiK l hlK]
  simp [Real.cos_pi_div_two]

theorem formP_res [Fintype B] (K : Set B) (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ' : K →₀ ℝ)
    (x : B →₀ ℝ) :
    E1.formP M (Finsupp.mapDomain Subtype.val γ') x =
      E1.formP (F13.restrictMatrix M K) γ' (HXH2Aux.pre K x) := by
  rw [← HXH2Aux.formP_map]
  have hsplit : x = Finsupp.mapDomain Subtype.val (HXH2Aux.pre K x) +
      (x - Finsupp.mapDomain Subtype.val (HXH2Aux.pre K x)) := by abel
  have h0 : E1.formP M (Finsupp.mapDomain Subtype.val γ')
      (x - Finsupp.mapDomain Subtype.val (HXH2Aux.pre K x)) = 0 :=
    formP_orth K horth _ _ (map_vanish K γ') (fun i hi => by
      rw [Finsupp.sub_apply, map_pre_apply K x i hi, sub_self])
  conv_lhs => rw [hsplit]
  rw [HXH2Aux.fP_add, h0, add_zero]

variable [Fintype B] [Finite W]

theorem basic_push_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ)
    (hb : G1.IsBasic (F13.Para.paraSystem cs K) Ψ' β') :
    G1.IsBasic cs Ψ (Finsupp.mapDomain Subtype.val β') := by
  classical
  have hinj : Function.Injective (Finsupp.mapDomain (Subtype.val : K → B) : (K →₀ ℝ) → (B →₀ ℝ)) :=
    Finsupp.mapDomain_injective Subtype.val_injective
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨(hΨ _).2 ⟨β', h1, rfl⟩, (pos_iff_o cs χ K horth β').1 h2, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  apply h3
  have hz : ∀ β ∈ T, ∀ i, i ∉ K → c β * β i = 0 := by
    intro β0 hβ0 i hi
    have hk := congrArg (Finsupp.lapply (R := ℝ) i) hsum
    rw [map_sum] at hk
    simp only [map_smul, Finsupp.lapply_apply, smul_eq_mul] at hk
    rw [map_vanish K β' i hi] at hk
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => mul_nonneg (hT β hβ).2.2.2
      ((hT β hβ).2.1.2 i))).1 hk.symm β0 hβ0
  have hmap : ∀ (s : Finset (B →₀ ℝ)) (g : (B →₀ ℝ) → ℝ),
      Finsupp.mapDomain (Subtype.val : K → B) (∑ β ∈ s, g β • HXH2Aux.pre K β) =
        ∑ β ∈ s, g β • Finsupp.mapDomain (Subtype.val : K → B) (HXH2Aux.pre K β) := by
    intro s g
    have := map_sum (Finsupp.lmapDomain ℝ ℝ (Subtype.val : K → B)) (fun β => g β • HXH2Aux.pre K β) s
    simp only [Finsupp.lmapDomain_apply, map_smul] at this
    exact this
  let T₀ := T.filter (fun β => ∀ i, i ∉ K → β i = 0)
  have hT0 : ∀ β ∈ T₀, ∀ i, i ∉ K → β i = 0 := fun β hβ => (Finset.mem_filter.1 hβ).2
  have hinjOn : Set.InjOn (HXH2Aux.pre K) (T₀ : Set (B →₀ ℝ)) := by
    intro x hx y hy hxy
    have := congrArg (Finsupp.mapDomain (Subtype.val : K → B)) hxy
    rwa [pre_spec_o K x (hT0 x hx), pre_spec_o K y (hT0 y hy)] at this
  refine ⟨T₀.image (HXH2Aux.pre K), fun β'' => c (Finsupp.mapDomain Subtype.val β''), ?_, ?_⟩
  · intro β'' hβ''
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hβ''
    have hβT := (Finset.mem_filter.1 hβ).1
    have hβk := hT0 β hβ
    obtain ⟨a, b, d, e⟩ := hT β hβT
    have hpre := pre_spec_o K β hβk
    obtain ⟨g, hg, hgeq⟩ := (hΨ β).1 a
    have hg2 : HXH2Aux.pre K β = g := hinj (by rw [hpre, hgeq])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hg2]; exact hg
    · apply (pos_iff_o cs χ K horth _).2; rw [hpre]; exact b
    · intro heq; apply d; rw [← hpre, heq]
    · show 0 ≤ c (Finsupp.mapDomain Subtype.val (HXH2Aux.pre K β))
      rw [hpre]; exact e
  · apply hinj
    rw [Finset.sum_image hinjOn, hmap]
    calc Finsupp.mapDomain Subtype.val β' = ∑ β ∈ T, c β • β := hsum
      _ = ∑ β ∈ T₀, c β • β := by
          symm
          apply Finset.sum_filter_of_ne
          intro β hβ hne
          by_contra hβk
          apply hne
          push_neg at hβk
          obtain ⟨i, hi, hβi⟩ := hβk
          have := hz β hβ i hi
          have hc : c β = 0 := by
            rcases mul_eq_zero.1 this with h | h
            · exact h
            · exact absurd h hβi
          rw [hc, zero_smul]
      _ = _ := by
          refine Finset.sum_congr rfl fun β hβ => ?_
          show c β • β = c (Finsupp.mapDomain Subtype.val (HXH2Aux.pre K β)) •
            Finsupp.mapDomain Subtype.val (HXH2Aux.pre K β)
          rw [pre_spec_o K β (hT0 β hβ)]

open HXH2Aux in
theorem plane_pull_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (Ψ : Set (B →₀ ℝ)) (hΨ : G1.IsPlane (cs := cs) Ψ)
    (γ : B →₀ ℝ) (hγ : G1.IsNonBasic cs Ψ γ) (hγK : ∀ i, i ∉ K → γ i = 0) :
    ∃ Ψ' : Set (K →₀ ℝ), G1.IsPlane (cs := F13.Para.paraSystem cs K) Ψ' ∧
      ∀ δ, δ ∈ Ψ ↔ ∃ δ' ∈ Ψ', Finsupp.mapDomain Subtype.val δ' = δ := by
  obtain ⟨β1, β2, hne, hbas, -, -, -, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hγ⟩
  have h1 : G1.IsBasic cs Ψ β1 := (hbas β1).2 (Or.inl rfl)
  have h2 : G1.IsBasic cs Ψ β2 := (hbas β2).2 (Or.inr rfl)
  obtain ⟨U, -, -, hΨU⟩ := id hΨ
  have hmem : ∀ x, x ∈ Ψ ↔ x ∈ roots cs ∧ x ∈ U := by
    intro x; rw [hΨU]; rfl
  have hcomb : ∀ δ ∈ Ψ, δ ∈ positiveRoots cs → ∃ a a' : ℝ, δ = a • β1 + a' • β2 := by
    intro δ hδ hδp
    by_cases hb : G1.IsBasic cs Ψ δ
    · rcases (hbas δ).1 hb with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · obtain ⟨a, a', -, -, h⟩ := HXG2Aux.rank2 hΨ ⟨hδ, hδp, hb⟩ h1 h2 (Ne.symm hne)
      exact ⟨a, a', h⟩
  have hcomb2 : ∀ δ ∈ Ψ, ∃ a a' : ℝ, δ = a • β1 + a' • β2 := by
    intro δ hδ
    have hδr := ((hmem δ).1 hδ).1
    rcases HXG1Aux.pos_or_neg hδr with hp | hn
    · exact hcomb δ hδ ⟨hδr, hp⟩
    · have hnr : -δ ∈ roots cs := (Glue.neg_mem_roots_iff _ _).2 hδr
      have hnΨ : -δ ∈ Ψ := (hmem _).2 ⟨hnr, U.neg_mem ((hmem δ).1 hδ).2⟩
      obtain ⟨a, a', h⟩ := hcomb (-δ) hnΨ ⟨hnr, hn⟩
      refine ⟨-a, -a', ?_⟩
      rw [neg_smul, neg_smul, ← neg_add, ← h, neg_neg]
  obtain ⟨a, a', ha, ha', hγeq⟩ := HXG2Aux.rank2 hΨ hγ h1 h2 (Ne.symm hne)
  obtain ⟨b, b', hb, hb', hγeq2⟩ := HXG2Aux.rank2 hΨ hγ h2 h1 hne
  have hβK : ∀ i, i ∉ K → β1 i = 0 ∧ β2 i = 0 := by
    intro i hi
    have hβ1k0 : 0 ≤ β1 i := h1.2.1.2 i
    have hβ2k0 : 0 ≤ β2 i := h2.2.1.2 i
    have hk1 := congrArg (fun v : B →₀ ℝ => v i) hγeq
    have hk2 := congrArg (fun v : B →₀ ℝ => v i) hγeq2
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, hγK i hi] at hk1 hk2
    constructor
    · nlinarith [mul_nonneg ha' hβ2k0, mul_nonneg hb' hβ1k0]
    · nlinarith [mul_nonneg ha' hβ2k0, mul_nonneg hb' hβ1k0]
  have hp1 := pre_spec_o K β1 (fun i hi => (hβK i hi).1)
  have hp2 := pre_spec_o K β2 (fun i hi => (hβK i hi).2)
  set b1 := pre K β1 with hb1def
  set b2 := pre K β2 with hb2def
  let U' : Submodule ℝ (K →₀ ℝ) := Submodule.span ℝ (Set.range ![b1, b2])
  have hb1U : b1 ∈ U' := Submodule.subset_span ⟨0, by simp⟩
  have hb2U : b2 ∈ U' := Submodule.subset_span ⟨1, by simp⟩
  have hβ1r : β1 ∈ roots cs := ((hmem _).1 h1.1).1
  have hβ2r : β2 ∈ roots cs := ((hmem _).1 h2.1).1
  have hb1r : b1 ∈ roots (F13.Para.paraSystem cs K) := (roots_iff_o cs χ K horth b1).2 (by rw [hp1]; exact hβ1r)
  have hb2r : b2 ∈ roots (F13.Para.paraSystem cs K) := (roots_iff_o cs χ K horth b2).2 (by rw [hp2]; exact hβ2r)
  have hli : LinearIndependent ℝ ![b1, b2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have := congrArg (Finsupp.mapDomain (Subtype.val : K → B)) hst
    rw [map_comb, hp1, hp2, Finsupp.mapDomain_zero] at this
    exact HXG2Aux.indep h1 h2 (Ne.symm hne) s t this
  have hrank : Module.finrank ℝ U' = 2 := by
    show Module.finrank ℝ (Submodule.span ℝ (Set.range ![b1, b2])) = 2
    have := finrank_span_eq_card hli
    simpa using this
  refine ⟨{δ' | δ' ∈ roots (F13.Para.paraSystem cs K) ∧ δ' ∈ U'},
    ⟨U', hrank, ⟨b1, hb1r, b2, hb2r, hb1U, hb2U, hli⟩, rfl⟩, ?_⟩
  intro δ
  constructor
  · intro hδ
    obtain ⟨c, d, hcd⟩ := hcomb2 δ hδ
    refine ⟨c • b1 + d • b2, ⟨?_, ?_⟩, ?_⟩
    · apply (roots_iff_o cs χ K horth _).2
      rw [map_comb, hp1, hp2, ← hcd]; exact ((hmem δ).1 hδ).1
    · exact U'.add_mem (U'.smul_mem c hb1U) (U'.smul_mem d hb2U)
    · rw [map_comb, hp1, hp2, ← hcd]
  · rintro ⟨δ', ⟨hδ'r, hδ'U⟩, rfl⟩
    refine (hmem _).2 ⟨(roots_iff_o cs χ K horth δ').1 hδ'r, ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hδ'U
    rw [← hc, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [map_comb, hp1, hp2]
    exact U.add_mem (U.smul_mem _ ((hmem _).1 h1.1).2) (U.smul_mem _ ((hmem _).1 h2.1).2)

theorem first_iff_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (Ψ' : Set (K →₀ ℝ)) (Ψ : Set (B →₀ ℝ))
    (hΨ : ∀ γ, γ ∈ Ψ ↔ ∃ γ' ∈ Ψ', Finsupp.mapDomain Subtype.val γ' = γ) (β' : K →₀ ℝ) :
    G2.IsFirst χ e Ψ (Finsupp.mapDomain Subtype.val β') ↔ G2.IsFirst (H2.resColouring χ K) e Ψ' β' := by
  constructor
  · rintro ⟨hb, β2, hb2, hne, hE⟩
    obtain ⟨β2', -, rfl⟩ := (hΨ β2).1 hb2.1
    refine ⟨basic_pull_o cs χ K horth Ψ' Ψ hΨ β' hb, β2', basic_pull_o cs χ K horth Ψ' Ψ hΨ β2' hb2,
      fun h => hne (by rw [h]), ?_⟩
    rw [HXH2Aux.eform_map cs χ e K]; exact hE
  · rintro ⟨hb, β2', hb2, hne, hE⟩
    refine ⟨basic_push_o cs χ K horth Ψ' Ψ hΨ β' hb, _, basic_push_o cs χ K horth Ψ' Ψ hΨ β2' hb2,
      fun h => hne (HXH2Aux.map_inj h), ?_⟩
    rw [← HXH2Aux.eform_map cs χ e K]; exact hE

/-- the wall of `γ = ι γ'` and the wall of `γ'` for `W_K`, `K` orthogonal to its complement. -/
theorem wall_iff_o (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (K : Set B) [Fintype K]
    (horth : ∀ k ∈ K, ∀ l, l ∉ K → M k l = 2) (γ' : K →₀ ℝ) (x : B →₀ ℝ) :
    x ∈ G2.Wall χ e (Finsupp.mapDomain Subtype.val γ') ↔
      HXH2Aux.pre K x ∈ G2.Wall (H2.resColouring χ K) e γ' := by
  have hf : ∀ δ' : K →₀ ℝ, E1.formP (F13.restrictMatrix M K) δ' (HXH2Aux.pre K x) =
      E1.formP M (Finsupp.mapDomain Subtype.val δ') x := fun δ' => (formP_res K horth δ' x).symm
  constructor
  · rintro ⟨h0, hw⟩
    refine ⟨by rw [hf]; exact h0, fun Ψ' hΨ' hnb β1' hβ1' => ?_⟩
    obtain ⟨Ψ, hΨ, hΨiff⟩ := plane_map_o cs χ K horth Ψ' hΨ'
    obtain ⟨n1, n2, n3⟩ := hnb
    have hnbΨ : G1.IsNonBasic cs Ψ (Finsupp.mapDomain Subtype.val γ') :=
      ⟨(hΨiff _).2 ⟨γ', n1, rfl⟩, (pos_iff_o cs χ K horth γ').1 n2,
        fun hb => n3 (basic_pull_o cs χ K horth Ψ' Ψ hΨiff γ' hb)⟩
    rw [hf]
    exact hw Ψ hΨ hnbΨ _ ((first_iff_o cs χ e K horth Ψ' Ψ hΨiff β1').2 hβ1')
  · rintro ⟨h0, hw⟩
    refine ⟨by rw [← hf]; exact h0, fun Ψ hΨ hnb β1 hβ1 => ?_⟩
    obtain ⟨Ψ', hΨ', hΨiff⟩ := plane_pull_o cs χ e K horth Ψ hΨ _ hnb (map_vanish K γ')
    obtain ⟨β1', -, rfl⟩ := (hΨiff β1).1 hβ1.1.1
    obtain ⟨n1, n2, n3⟩ := hnb
    obtain ⟨g', hg', hgeq⟩ := (hΨiff _).1 n1
    have hgg : g' = γ' := HXH2Aux.map_inj hgeq
    rw [hgg] at hg'
    have hnb' : G1.IsNonBasic (F13.Para.paraSystem cs K) Ψ' γ' :=
      ⟨hg', (pos_iff_o cs χ K horth γ').2 n2, fun hb => n3 (basic_push_o cs χ K horth Ψ' Ψ hΨiff γ' hb)⟩
    rw [← hf]
    exact hw Ψ' hΨ' hnb' β1' ((first_iff_o cs χ e K horth Ψ' Ψ hΨiff β1').1 hβ1)

/-- the wall of a root in `V_S` depends only on the `S`-coordinates. -/
theorem wall_congr (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (S : Set B) [Fintype S]
    (horth : ∀ k ∈ S, ∀ l, l ∉ S → M k l = 2) (γ : B →₀ ℝ) (hγ : ∀ i, i ∉ S → γ i = 0)
    (x x' : B →₀ ℝ) (hxx : ∀ i ∈ S, x i = x' i) :
    x ∈ G2.Wall χ e γ ↔ x' ∈ G2.Wall χ e γ := by
  obtain ⟨γ', rfl⟩ := HXH5Aux.exists_restr S γ hγ
  have h : HXH2Aux.pre S x = HXH2Aux.pre S x' := by
    ext k; rw [pre_apply, pre_apply]; exact hxx k k.2
  rw [wall_iff_o cs χ e S horth, wall_iff_o cs χ e S horth, h]

end CRd

end HXCRAux

namespace CRK

open F26 HXCRAux

/-- part (d) of the component restriction. -/
theorem unitProof_CRd : UNIT_CRd := by
  classical
  intro B W _ M _ _ cs χ e N Y K _ horth hN hY
  obtain ⟨x0, hx0, rfl⟩ := hY
  have horth' : ∀ k ∈ Kᶜ, ∀ l, l ∉ Kᶜ → M k l = 2 := by
    intro k hk l hl
    rw [M.symmetric]
    exact horth l (by simpa using hl) k hk
  set A : Set (B → ℝ) := (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ with hA
  set A' : Set (K → ℝ) := (fun z : K →₀ ℝ => (z : K → ℝ)) ''
    (C1.ON (H2.resColouring χ K) e (H2.NK N K))ᶜ with hA'
  -- a point off `O(N)` restricts to a point off `O(N')`
  have hres : ∀ z : B →₀ ℝ, z ∉ C1.ON χ e N →
      HXH2Aux.pre K z ∉ C1.ON (H2.resColouring χ K) e (H2.NK N K) := by
    intro z hz hz'
    apply hz
    simp only [C1.ON, Set.mem_iUnion] at hz' ⊢
    obtain ⟨γ', hγ'N, hw⟩ := hz'
    exact ⟨_, hγ'N, (wall_iff_o cs χ e K horth γ' z).2 hw⟩
  set Y' : Set (K →₀ ℝ) := {y' | (y' : K → ℝ) ∈ connectedComponentIn A' (HXH2Aux.pre K x0 : K → ℝ)}
    with hY'
  have hpiece : C2.IsPiece (H2.resColouring χ K) e (H2.NK N K) Y' := ⟨HXH2Aux.pre K x0, hres x0 hx0, rfl⟩
  -- the restriction maps `Y` into `Y'`
  let r : (B → ℝ) → (K → ℝ) := fun f k => f k.1
  have hr : Continuous r := continuous_pi fun k => continuous_apply _
  have hrpre : ∀ z : B →₀ ℝ, r (z : B → ℝ) = (HXH2Aux.pre K z : K → ℝ) := by
    intro z; funext k; simp [r, pre_apply]
  have hRsub : r '' connectedComponentIn A (x0 : B → ℝ) ⊆
      connectedComponentIn A' (HXH2Aux.pre K x0 : K → ℝ) := by
    apply (isPreconnected_connectedComponentIn.image r hr.continuousOn).subset_connectedComponentIn
    · exact ⟨x0, mem_connectedComponentIn ⟨x0, hx0, rfl⟩, hrpre x0⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hf
      exact ⟨HXH2Aux.pre K w, hres w hw, (hrpre w).symm⟩
  have hRY : ∀ z : B →₀ ℝ, (z : B → ℝ) ∈ connectedComponentIn A (x0 : B → ℝ) →
      HXH2Aux.pre K z ∈ Y' := by
    intro z hz
    show (HXH2Aux.pre K z : K → ℝ) ∈ connectedComponentIn A' (HXH2Aux.pre K x0 : K → ℝ)
    rw [← hrpre]
    exact hRsub ⟨_, hz, rfl⟩
  -- every point of `Y'` is the restriction of a point of `Y`
  let φ : (K → ℝ) → (B → ℝ) := fun g b => if h : b ∈ K then g ⟨b, h⟩ else x0 b
  have hφ : Continuous φ := by
    refine continuous_pi fun b => ?_
    by_cases h : b ∈ K
    · simp only [φ, dif_pos h]; exact continuous_apply _
    · simp only [φ, dif_neg h]; exact continuous_const
  let F : (K → ℝ) → (B →₀ ℝ) := fun g => Finsupp.equivFunOnFinite.symm (φ g)
  have hF : ∀ g, ((F g : B →₀ ℝ) : B → ℝ) = φ g := fun g => by simp [F]
  have hFin : ∀ g b (hb : b ∈ K), (F g) b = g ⟨b, hb⟩ := by
    intro g b hb
    show ((F g : B →₀ ℝ) : B → ℝ) b = _
    rw [hF]; simp [φ, hb]
  have hFout : ∀ g b, b ∉ K → (F g) b = x0 b := by
    intro g b hb
    show ((F g : B →₀ ℝ) : B → ℝ) b = _
    rw [hF]; simp [φ, hb]
  have hFpre : ∀ g : K →₀ ℝ, HXH2Aux.pre K (F g) = g := by
    intro g; ext k; rw [pre_apply, hFin g k.1 k.2]
  have hFnot : ∀ g ∈ A', F g ∉ C1.ON χ e N := by
    rintro g ⟨u, hu, rfl⟩ hmem
    simp only [C1.ON, Set.mem_iUnion] at hmem
    obtain ⟨γ, hγN, hw⟩ := hmem
    rcases root_split cs K horth γ (hN.1 hγN) with hK | hK
    · obtain ⟨γ', rfl⟩ := HXH5Aux.exists_restr K γ hK
      have h1 := (wall_iff_o cs χ e K horth γ' _).1 hw
      rw [hFpre] at h1
      exact hu (by simp only [C1.ON, Set.mem_iUnion]; exact ⟨γ', hγN, h1⟩)
    · have hγc : ∀ i, i ∉ Kᶜ → γ i = 0 := fun i hi => hK i (by simpa using hi)
      have hag : ∀ i ∈ Kᶜ, (F ⇑u) i = x0 i := fun i hi => hFout _ i hi
      have h1 := (wall_congr cs χ e Kᶜ horth' γ hγc (F ⇑u) x0 hag).1 hw
      exact hx0 (by simp only [C1.ON, Set.mem_iUnion]; exact ⟨γ, hγN, h1⟩)
  have hPsub : φ '' connectedComponentIn A' (HXH2Aux.pre K x0 : K → ℝ) ⊆
      connectedComponentIn A (x0 : B → ℝ) := by
    apply (isPreconnected_connectedComponentIn.image φ hφ.continuousOn).subset_connectedComponentIn
    · refine ⟨_, mem_connectedComponentIn ⟨_, hres x0 hx0, rfl⟩, ?_⟩
      funext b
      by_cases h : b ∈ K
      · simp [φ, h, pre_apply]
      · simp [φ, h]
    · rintro _ ⟨g, hg, rfl⟩
      exact ⟨F g, hFnot g (connectedComponentIn_subset _ _ hg), hF g⟩
  have hS : ∀ u ∈ Y', ∃ z : B →₀ ℝ, (z : B → ℝ) ∈ connectedComponentIn A (x0 : B → ℝ) ∧
      HXH2Aux.pre K z = u := by
    intro u hu
    refine ⟨F ⇑u, ?_, hFpre u⟩
    rw [hF]; exact hPsub ⟨_, hu, rfl⟩
  -- generic points in the closure
  have hgen : ∀ (γ' : K →₀ ℝ) (y : B →₀ ℝ),
      y ∈ C2.Cl {y : B →₀ ℝ | (y : B → ℝ) ∈ connectedComponentIn A (x0 : B → ℝ)} →
      C2.IsGeneric χ e (Finsupp.mapDomain Subtype.val γ') y →
      HXH2Aux.pre K y ∈ C2.Cl Y' ∧ C2.IsGeneric (H2.resColouring χ K) e γ' (HXH2Aux.pre K y) := by
    intro γ' y hy hg
    refine ⟨fun ε hε => ?_, ?_⟩
    · obtain ⟨z, hz, hzy⟩ := hy ε hε
      exact ⟨_, hRY z hz, fun k => by rw [pre_apply, pre_apply]; exact hzy k⟩
    · have hg' : ∀ δ, (δ ∈ positiveRoots cs ∧ y ∈ G2.Wall χ e δ) ↔
          δ = Finsupp.mapDomain Subtype.val γ' := fun δ => Set.ext_iff.1 hg δ
      ext δ'
      show (δ' ∈ positiveRoots (F13.Para.paraSystem cs K) ∧
        HXH2Aux.pre K y ∈ G2.Wall (H2.resColouring χ K) e δ') ↔ δ' = γ'
      rw [pos_iff_o cs χ K horth δ', ← wall_iff_o cs χ e K horth δ' y, hg' _]
      exact ⟨fun h => HXH2Aux.map_inj h, fun h => congrArg _ h⟩
  refine ⟨Y', hpiece, fun γ' => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨hN', ⟨y, hy, hg⟩, hpos⟩
    obtain ⟨h1, h2⟩ := hgen γ' y hy hg
    refine ⟨hN', ⟨_, h1, h2⟩, fun u hu => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hS u hu
    rw [← formP_res K horth γ' z]; exact hpos z hz
  · rintro ⟨hN', ⟨y, hy, hg⟩, hneg⟩
    obtain ⟨h1, h2⟩ := hgen γ' y hy hg
    refine ⟨hN', ⟨_, h1, h2⟩, fun u hu => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hS u hu
    rw [← formP_res K horth γ' z]; exact hneg z hz
  · rintro ⟨hp, hnN, y, hy, hw⟩
    exact ⟨(pos_iff_o cs χ K horth γ').2 hp, hnN, _, hRY y hy, (wall_iff_o cs χ e K horth γ' y).1 hw⟩

end CRK

namespace HXH5Aux

/-- component R, proved. -/
theorem stepRed : StepRed := stepRed_of_CRd CRK.unitProof_CRd

end HXH5Aux

namespace HXH5Aux

open F26

section Layers

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem carrier_exists (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) : ∃ S, G4.IsCarrier χ e y S := by
  obtain ⟨S, hS, t, ht, hy⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 y
  exact ⟨S, hS, t, ht, hy⟩

/-- `λ_{-α_j} = -ω_j` for `j ∈ J`. -/
theorem lamP_negsimple_e (χ : Bicolouring cs) (e : Bool) (j : B) (hj : χ.colour j = e) :
    E1.lamP (Glue.toF16 χ) e (-simpleRoot j) = -TWM.fundW M j := by
  classical
  have hc : (Glue.toF16 χ).colour j = e := hj
  unfold E1.lamP
  rw [Finset.sum_eq_single j]
  · simp [hc, simpleRoot]
  · intro i _ hij
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hij]
  · simp

/-- `λ_{-α_i} = ω_i` for `i ∈ J'`. -/
theorem lamP_negsimple_ne (χ : Bicolouring cs) (e : Bool) (i : B) (hi : χ.colour i = !e) :
    E1.lamP (Glue.toF16 χ) e (-simpleRoot i) = TWM.fundW M i := by
  classical
  have hc : ¬ (Glue.toF16 χ).colour i = e := by
    have h' : (Glue.toF16 χ).colour i = !e := hi
    rw [h']; cases e <;> simp
  unfold E1.lamP
  rw [Finset.sum_eq_single i]
  · simp [hc, simpleRoot]
  · intro l _ hli
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hli]
  · simp

theorem formP_neg_fund (cs : CoxeterSystem M W) (j : B) (γ : B →₀ ℝ) :
    E1.formP M γ (-TWM.fundW M j) = -(γ j) := by
  rw [← HXH2Aux.formP_fund cs j γ]
  unfold E1.formP
  simp

theorem formP_lin2 (x v w : B →₀ ℝ) (t : ℝ) :
    E1.formP M x (v + t • w) = E1.formP M x v + t * E1.formP M x w := by
  unfold E1.formP
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem lam_mem_cl {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) {y : B →₀ ℝ} (hy : y ∈ C2.Cl Y) {S : Finset (B →₀ ℝ)}
    (hS : G4.IsCarrier χ e y S) {b : B →₀ ℝ} (hb : b ∈ S) : E1.lamP (Glue.toF16 χ) e b ∈ C2.Cl Y := by
  classical
  obtain ⟨-, -, -, -, hb3, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  apply hb3 y hy S hS
  refine ⟨fun b' => if b' = b then 1 else 0, fun b' _ => by by_cases h : b' = b <;> simp [h], ?_⟩
  rw [Finset.sum_eq_single_of_mem b hb (fun b' _ hb' => by simp [hb'])]
  simp

theorem mem_cl_self {Y : Set (B →₀ ℝ)} {y : B →₀ ℝ} (hy : y ∈ Y) : y ∈ C2.Cl Y :=
  fun ε hε => ⟨y, hy, fun i => by simpa using hε⟩

theorem coord_zero_plus {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) {j : B} (hcl : -TWM.fundW M j ∈ C2.Cl Y) {γ : B →₀ ℝ}
    (hγ : γ ∈ C2.NPlus χ e N Y) : γ j = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd2, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  have h1 := ((hd2 _).1 hcl).1 γ hγ
  rw [formP_neg_fund cs j γ] at h1
  have h2 : 0 ≤ γ j := (hN.1 hγ.1).2 j
  linarith

theorem coord_zero_minus {χ : Bicolouring cs} {e : Bool} {N Y : Set (B →₀ ℝ)} (hN : C1.IsCoClosed cs N)
    (hY : C2.IsPiece χ e N Y) {i : B} (hcl : TWM.fundW M i ∈ C2.Cl Y) {γ : B →₀ ℝ}
    (hγ : γ ∈ C2.NMinus χ e N Y) : γ i = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hd2, -⟩ := C2.unitProof_C2 B W M cs χ e N Y hN hY
  have h1 := ((hd2 _).1 hcl).2 γ hγ
  rw [HXH2Aux.formP_fund cs i γ] at h1
  have h2 : 0 ≤ γ i := (hN.1 hγ.1).2 i
  linarith

/-- a small positive multiple of a vector stays in a coordinate ball. -/
theorem small_step (w : B →₀ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : B, |t * w i| < ε := by
  classical
  set C : ℝ := ∑ i : B, |w i| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun i => ?_⟩
  have hi : |w i| ≤ C := Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)
  rw [abs_mul, abs_of_pos (div_pos hε (by linarith))]
  calc ε / (C + 1) * |w i| ≤ ε / (C + 1) * C :=
        mul_le_mul_of_nonneg_left hi (le_of_lt (div_pos hε (by linarith)))
    _ < ε / (C + 1) * (C + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- the carrier of `v + t λ_b` is `insert b S` when `S` is the carrier of `v`, `insert b S` is a cluster face, `b ∉ S`. -/
theorem carrier_insert {χ : Bicolouring cs} {e : Bool} {v : B →₀ ℝ} {S : Finset (B →₀ ℝ)}
    (hS : G4.IsCarrier χ e v S) {b : B →₀ ℝ} (hbS : b ∉ S)
    (hface : insert b S ∈ F16.gammaC (Glue.toF16 χ)) {t : ℝ} (ht : 0 < t) :
    G4.IsCarrier χ e (v + t • E1.lamP (Glue.toF16 χ) e b) (insert b S) := by
  obtain ⟨-, c, hc, hv⟩ := hS
  refine ⟨hface, fun b' => if b' = b then t else c b', fun b' hb' => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hb' with rfl | h
    · simp [ht]
    · have : b' ≠ b := fun h' => hbS (h' ▸ h)
      simp [this, hc b' h]
  · rw [Finset.sum_insert hbS]
    have h1 : (fun b' => if b' = b then t else c b') b = t := if_pos rfl
    have h2 : ∑ x ∈ S, (fun b' => if b' = b then t else c b') x • E1.lamP (Glue.toF16 χ) e x =
        ∑ x ∈ S, c x • E1.lamP (Glue.toF16 χ) e x := Finset.sum_congr rfl fun x hx => by
      have : x ≠ b := fun h' => hbS (h' ▸ hx)
      simp only [if_neg this]
    rw [h1, h2, ← hv, add_comm]

/-- (a) with `ly η = h`. -/
theorem stepAtop : StepAtop := by
  intro B W _ M _ _ cs hirr χ e N Y hN hY γ hγ η hη s hs hηh hsh
  have hηpos := pos_a (χ := χ) (e := e) (Y := Y) hN hη
  obtain ⟨-, -, hWe, -⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  have hex : ∃ j, χ.colour j = e ∧ η = simpleRoot j := by
    by_contra hne
    push_neg at hne
    obtain ⟨-, hl⟩ := hWe η hηpos (fun j hj => hne j hj)
    have := (hl χ.order hηh).1
    simp at this
  obtain ⟨j, hj, rfl⟩ := hex
  obtain ⟨v, hv, hgen, ε, hε, hnb⟩ := exists_v_a χ e N Y hN hY hη
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, -, hzero⟩ := hH1a j hj
  have hg : G5.Ro χ e v = {simpleRoot j} := hgen
  have hv0 : E1.formP M (simpleRoot j) v = 0 := by
    have h : simpleRoot j ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  obtain ⟨-, hface⟩ := hzero hv0
  have hnS : -simpleRoot j ∉ S := fun h => by have := hiff.2 h; linarith
  obtain ⟨t, ht, htε⟩ := small_step (TWM.fundW M j) hε
  have hE1 := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hfund : E1.formP M (simpleRoot j) (TWM.fundW M j) = 1 := hE1.1 j
  set y := v + t • E1.lamP (Glue.toF16 χ) e (-simpleRoot j) with hydef
  have hy' : y = v + (-t) • TWM.fundW M j := by
    rw [hydef, lamP_negsimple_e χ e j hj, smul_neg, neg_smul]
  have hyY : y ∈ Y := by
    apply hnb
    · intro i
      rw [hy']
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      rw [show -t * TWM.fundW M j i = -(t * TWM.fundW M j i) by ring, abs_neg]
      exact htε i
    · rw [hy', formP_lin2, hv0, hfund]
      linarith
  have hcar := carrier_insert hS hnS hface ht
  have hcl := lam_mem_cl hN hY (mem_cl_self hyY) hcar (Finset.mem_insert_self _ _)
  rw [lamP_negsimple_e χ e j hj] at hcl
  have hγj : γ j = 0 := coord_zero_plus hN hY hcl hγ
  have hb3 : E1.Eform (Glue.toF16 χ) e γ (simpleRoot j) = γ j := hE1.2.2.2.2.2.2.2.1 j γ hj
  rw [hb3, hγj]

/-- (b) with `ly η = 1`. -/
theorem stepBbot : StepBbot := by
  intro B W _ M _ _ cs hirr χ e N Y hN hY γ hγ η hη s hs hη1 hs1
  have hηpos := pos_b (χ := χ) (e := e) (Y := Y) hN hη
  obtain ⟨-, -, -, hWe⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  have hex : ∃ i, χ.colour i = !e ∧ η = simpleRoot i := by
    by_contra hne
    push_neg at hne
    obtain ⟨-, hl⟩ := hWe η hηpos (fun i hi => hne i hi)
    have := (hl 1 hη1).2.1
    omega
  obtain ⟨i, hi, rfl⟩ := hex
  obtain ⟨v, hv, hgen, ε, hε, hnb⟩ := exists_v_b χ e N Y hN hY hη
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, -, hzero⟩ := hH1b i hi
  have hg : G5.Ro χ e v = {simpleRoot i} := hgen
  have hv0 : E1.formP M (simpleRoot i) v = 0 := by
    have h : simpleRoot i ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  obtain ⟨-, hface⟩ := hzero hv0
  have hnS : -simpleRoot i ∉ S := fun h => by have := hiff.2 h; linarith
  obtain ⟨t, ht, htε⟩ := small_step (TWM.fundW M i) hε
  have hE1 := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hfund : E1.formP M (simpleRoot i) (TWM.fundW M i) = 1 := hE1.1 i
  set y := v + t • E1.lamP (Glue.toF16 χ) e (-simpleRoot i) with hydef
  have hy' : y = v + t • TWM.fundW M i := by
    rw [hydef, lamP_negsimple_ne χ e i hi]
  have hyY : y ∈ Y := by
    apply hnb
    · intro l
      rw [hy']
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      exact htε l
    · rw [hy', formP_lin2, hv0, hfund]
      linarith
  have hcar := carrier_insert hS hnS hface ht
  have hcl := lam_mem_cl hN hY (mem_cl_self hyY) hcar (Finset.mem_insert_self _ _)
  rw [lamP_negsimple_ne χ e i hi] at hcl
  have hγi : γ i = 0 := coord_zero_minus hN hY hcl hγ
  have hb1 : E1.Eform (Glue.toF16 χ) e (simpleRoot i) γ = γ i := hE1.2.2.2.2.2.1 i γ hi
  rw [hb1, hγi]

theorem stepAdrop : StepAdrop := by
  classical
  intro B W _ M _ _ cs hirr χ e N Y IH hN hY γ hγ η hη s t hs ht hst hth v hv hgen hnb hj0
  obtain ⟨j, hj, hjv⟩ := hj0
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, hro, -⟩ := hH1a j hj
  have hSj : -simpleRoot j ∈ S := hiff.1 hjv
  have hg : G5.Ro χ e v = {η} := hgen
  have hηRo : η ∈ G5.Ro χ e v := by rw [hg]; rfl
  have hηj : η j = 0 := hro hjv η hηRo
  have hcl : -TWM.fundW M j ∈ C2.Cl Y := by
    have := lam_mem_cl hN hY hv hS hSj
    rwa [lamP_negsimple_e χ e j hj] at this
  have hγj : γ j = 0 := coord_zero_plus hN hY hcl hγ
  let K : Set B := {l | l ≠ j}
  obtain ⟨hcc, -, hb⟩ := H2.unitProof_H2 B W M cs χ e N Y j K rfl hN hY
  obtain ⟨Y', hY', -, htr⟩ := hb {y | E1.formP M (simpleRoot j) y < 0} (Or.inl ⟨hj, hcl, rfl⟩)
  obtain ⟨γ', rfl⟩ := HXH2Aux.exists_pre j K rfl γ hγj
  obtain ⟨η', rfl⟩ := HXH2Aux.exists_pre j K rfl η hηj
  have hcard : Fintype.card K < Fintype.card B :=
    Fintype.card_subtype_lt (p := (· ∈ K)) (x := j) (by simp [K])
  have hS' := IH K _ (F13.restrictMatrix M K) (F13.Para.paraSystem cs K) (H2.resColouring χ K) e
    (H2.NK N K) Y' hcard hcc hY'
  have h1 := (htr γ').1 hγ
  have h2 : η' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y' ∪
      C2.NMinus (H2.resColouring χ K) e (H2.NK N K) Y' := by
    rcases hη with h | h
    · exact Or.inl ((htr η').2.2 h)
    · exact Or.inr ((htr η').2.1 h)
  have := hS'.1 γ' h1 η' h2
  rwa [HXH2Aux.eform_map cs χ e K] at this

/-- (b) with a generic point `v` and `(α_i, v) > 0` for some `i ∈ J'`. -/
theorem stepBdrop : StepBdrop := by
  classical
  intro B W _ M _ _ cs hirr χ e N Y IH hN hY γ hγ η hη s t hs ht hst hth v hv hgen hnb hi0
  obtain ⟨i, hi, hiv⟩ := hi0
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  obtain ⟨hiff, hro, -⟩ := hH1b i hi
  have hSi : -simpleRoot i ∈ S := hiff.1 hiv
  have hg : G5.Ro χ e v = {η} := hgen
  have hηRo : η ∈ G5.Ro χ e v := by rw [hg]; rfl
  have hηi : η i = 0 := hro hiv η hηRo
  have hcl : TWM.fundW M i ∈ C2.Cl Y := by
    have := lam_mem_cl hN hY hv hS hSi
    rwa [lamP_negsimple_ne χ e i hi] at this
  have hγi : γ i = 0 := coord_zero_minus hN hY hcl hγ
  let K : Set B := {l | l ≠ i}
  obtain ⟨hcc, -, hb⟩ := H2.unitProof_H2 B W M cs χ e N Y i K rfl hN hY
  obtain ⟨Y', hY', -, htr⟩ := hb {y | 0 < E1.formP M (simpleRoot i) y} (Or.inr ⟨hi, hcl, rfl⟩)
  obtain ⟨γ', rfl⟩ := HXH2Aux.exists_pre i K rfl γ hγi
  obtain ⟨η', rfl⟩ := HXH2Aux.exists_pre i K rfl η hηi
  have hcard : Fintype.card K < Fintype.card B :=
    Fintype.card_subtype_lt (p := (· ∈ K)) (x := i) (by simp [K])
  have hS' := IH K _ (F13.restrictMatrix M K) (F13.Para.paraSystem cs K) (H2.resColouring χ K) e
    (H2.NK N K) Y' hcard hcc hY'
  have h1 := (htr γ').2.1 hγ
  have h2 : η' ∈ C2.NZero (H2.resColouring χ K) e (H2.NK N K) Y' ∪
      C2.NPlus (H2.resColouring χ K) e (H2.NK N K) Y' := by
    rcases hη with h | h
    · exact Or.inl ((htr η').2.2 h)
    · exact Or.inr ((htr η').1 h)
  have := hS'.2 γ' h1 η' h2
  rwa [HXH2Aux.eform_map cs χ e K] at this

end Layers

end HXH5Aux

namespace HXH5Aux

open F26

section Rot

variable {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem layer_unique {χ : Bicolouring cs} (hirr : IsIrreducible M) (e : Bool) {γ : B →₀ ℝ}
    (hγ : γ ∈ positiveRoots cs) {s t : ℕ} (hs : W4B.IsLayer χ e γ s) (ht : W4B.IsLayer χ e γ t) :
    s = t := by
  obtain ⟨-, -, h3, -⟩ := LYR.unitProof_LYR B W M cs hirr χ e
  exact (h3 γ hγ).unique hs ht

theorem N1_diff (χ : Bicolouring cs) (d : Bool) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) :
    (H4.c χ d '' (N \ H4.alphaD χ d) ∪ H4.alphaD χ d) \ H4.alphaD χ d =
      H4.c χ d '' (N \ H4.alphaD χ d) := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact hx
    · exact absurd hx hxD
  · rintro hx
    refine ⟨Or.inl hx, ?_⟩
    obtain ⟨β, ⟨hβN, -⟩, rfl⟩ := hx
    exact HXH4Aux.c_not_alpha χ d (hN.1 hβN)

theorem formP_root_pos (χ : Bicolouring cs) (e : Bool) {η : B →₀ ℝ} (hη : η ∈ positiveRoots cs) :
    0 < E1.formP M η η := by
  obtain ⟨-, -, -, ha2, ha3, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have h1 := ha3 η (Glue.root_ne_zero cs hη.1)
  rw [ha2] at h1
  linarith

theorem formP_lin2' (x v w : B →₀ ℝ) (t : ℝ) :
    E1.formP M x (v - t • w) = E1.formP M x v - t * E1.formP M x w := by
  unfold E1.formP
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

theorem stepArot : StepArot := by
  intro B W _ M _ _ cs hirr χ e N Y hN hY γ hγ η hη s t hs ht hst hth v hv hgen hnb hJ
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hηpos := pos_a (χ := χ) (e := e) (Y := Y) hN hη
  obtain ⟨-, -, hlayJ⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  have hγJ : ∀ j : B, χ.colour j = e → γ ≠ simpleRoot j := by
    rintro j hj rfl
    have := layer_unique hirr e hγpos hs (hlayJ j hj)
    omega
  have hηJ : ∀ j : B, χ.colour j = e → η ≠ simpleRoot j := by
    rintro j hj rfl
    have := layer_unique hirr e hηpos ht (hlayJ j hj)
    omega
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨hH1a, -⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {η} := hgen
  have hvJ : v ∈ H4.HJo χ e 1 := by
    intro j hj
    rw [one_mul]
    rcases (hJ j hj).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1a j hj
      have hmem := (hzero h.symm).1
      rw [hg] at hmem
      exact hηJ j hj (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ e 1 v hvJ
  obtain ⟨r, hr, hrε⟩ := small_step η (lt_min hε hδ)
  set x := v - r • η with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg]
    exact hrε i
  have hv0 : E1.formP M η v = 0 := by
    have h : η ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, formP_lin2', hv0]
    have := mul_pos hr (formP_root_pos χ e hηpos)
    linarith
  have hxJ : x ∈ H4.HJo χ e 1 := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  obtain ⟨hH3a, -⟩ := H3.unitProof_H3 B W M cs χ e N Y hN hY
  obtain ⟨y, hyCl, hygen, hyJ⟩ := hH3a γ hγ (fun j hj _ => ⟨x, hxY, by have := hxJ j hj; linarith⟩)
  have hyJo : y ∈ H4.HJo χ e 1 := fun j hj => by
    have := hyJ j hj (fun h => hγJ j hj h.symm)
    linarith
  obtain ⟨-, -, -, -, hH4b, hH4c1, -⟩ := H4.unitProof_H4 B W M cs χ e e 1 (Or.inl ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (H4.c χ e '' (N \ H4.alphaD χ e) ∪ H4.alphaD χ e) := hH4c1 N hN
  obtain ⟨Y₁, hY₁, -, -, hgen₁⟩ := hH4b N Y _ hN hY hN₁cc (N1_diff χ e N hN) ⟨x, hxY, hxJ⟩
  obtain ⟨-, -, hγ₁, -, -⟩ := hgen₁ y ⟨hyCl, hyJo⟩ γ hygen
  obtain ⟨-, -, -, hηm, hη0⟩ := hgen₁ v ⟨hv, hvJ⟩ η hgen
  obtain ⟨-, -, hWe, -⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  obtain ⟨-, hγl⟩ := hWe γ hγpos hγJ
  obtain ⟨-, hηl⟩ := hWe η hηpos hηJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd1, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  refine ⟨_, Y₁, H4.c χ e γ, H4.c χ e η, χ.order - s, hN₁cc, hY₁, hγ₁ hγ, ?_, hγl s hs, hηl t ht, ?_⟩
  · rcases hη with h | h
    · exact Or.inl (hη0 h)
    · exact Or.inr (hηm h)
  · intro hE
    exact (hd1 η γ).symm.trans_le hE

theorem stepBrot : StepBrot := by
  intro B W _ M _ _ cs hirr χ e N Y hN hY γ hγ η hη s t hs ht hts h1t v hv hgen hnb hJ'
  have hγpos : γ ∈ positiveRoots cs := hN.1 hγ.1
  have hηpos := pos_b (χ := χ) (e := e) (Y := Y) hN hη
  obtain ⟨-, hlayK, -⟩ := W4B.unitProof_W4B B W M cs hirr χ e
  have hγK : ∀ i : B, χ.colour i = !e → γ ≠ simpleRoot i := by
    rintro i hi rfl
    have := layer_unique hirr e hγpos hs (hlayK i hi)
    omega
  have hηK : ∀ i : B, χ.colour i = !e → η ≠ simpleRoot i := by
    rintro i hi rfl
    have := layer_unique hirr e hηpos ht (hlayK i hi)
    omega
  obtain ⟨S, hS⟩ := carrier_exists χ e v
  obtain ⟨-, hH1b⟩ := H1.unitProof_H1 B W M cs χ e v S hS
  have hg : G5.Ro χ e v = {η} := hgen
  have hvK : v ∈ H4.HJo χ (!e) (-1) := by
    intro i hi
    rcases (hJ' i hi).lt_or_eq with h | h
    · linarith
    · exfalso
      obtain ⟨-, -, hzero⟩ := hH1b i hi
      have hmem := (hzero h).1
      rw [hg] at hmem
      exact hηK i hi (Set.mem_singleton_iff.1 hmem).symm
  obtain ⟨ε, hε, hnbε⟩ := hnb
  obtain ⟨δ, hδ, hδo⟩ := HXH4Aux.HJo_open χ (!e) (-1) v hvK
  obtain ⟨r, hr, hrε⟩ := small_step η (lt_min hε hδ)
  set x := v + r • η with hxdef
  have hxv : ∀ i, |x i - v i| < min ε δ := by
    intro i
    rw [hxdef]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact hrε i
  have hv0 : E1.formP M η v = 0 := by
    have h : η ∈ G5.Ro χ e v := by rw [hg]; rfl
    exact h.2.1
  have hxY : x ∈ Y := by
    apply hnbε x (fun i => lt_of_lt_of_le (hxv i) (min_le_left _ _))
    rw [hxdef, formP_lin2, hv0]
    have := mul_pos hr (formP_root_pos χ e hηpos)
    linarith
  have hxK : x ∈ H4.HJo χ (!e) (-1) := hδo x (fun i => lt_of_lt_of_le (hxv i) (min_le_right _ _))
  obtain ⟨-, hH3b⟩ := H3.unitProof_H3 B W M cs χ e N Y hN hY
  obtain ⟨y, hyCl, hygen, hyK⟩ := hH3b γ hγ (fun i hi _ => ⟨x, hxY, by have := hxK i hi; linarith⟩)
  have hyKo : y ∈ H4.HJo χ (!e) (-1) := fun i hi => by
    have := hyK i hi (fun h => hγK i hi h.symm)
    linarith
  obtain ⟨-, -, -, -, hH4b, hH4c1, -⟩ := H4.unitProof_H4 B W M cs χ e (!e) (-1) (Or.inr ⟨rfl, rfl⟩)
  have hN₁cc : C1.IsCoClosed cs (H4.c χ (!e) '' (N \ H4.alphaD χ (!e)) ∪ H4.alphaD χ (!e)) := hH4c1 N hN
  obtain ⟨Y₁, hY₁, -, -, hgen₁⟩ := hH4b N Y _ hN hY hN₁cc (N1_diff χ (!e) N hN) ⟨x, hxY, hxK⟩
  obtain ⟨-, -, -, hγ₁, -⟩ := hgen₁ y ⟨hyCl, hyKo⟩ γ hygen
  obtain ⟨-, -, hηp, -, hη0⟩ := hgen₁ v ⟨hv, hvK⟩ η hgen
  obtain ⟨-, -, -, hWe'⟩ := W4E.unitProof_W4E B W M cs hirr χ e
  obtain ⟨-, hγl⟩ := hWe' γ hγpos hγK
  obtain ⟨-, hηl⟩ := hWe' η hηpos hηK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd2, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  refine ⟨_, Y₁, H4.c χ (!e) γ, H4.c χ (!e) η, χ.order + 2 - s, hN₁cc, hY₁, hγ₁ hγ, ?_, hγl s hs,
    hηl t ht, ?_⟩
  · rcases hη with h | h
    · exact Or.inl (hη0 h)
    · exact Or.inr (hηp h)
  · intro hE
    exact (hd2 γ η).symm.trans_le hE

end Rot

end HXH5Aux

/-- Theorem 9.5 (the sign lemma), proved. -/
theorem H5.unitProof_H5 : H5.UNIT_H5 :=
  HXH5Aux.assembly HXH5Aux.stepRed HXH5Aux.stepAtop HXH5Aux.stepAdrop HXH5Aux.stepArot HXH5Aux.stepBbot
    HXH5Aux.stepBdrop HXH5Aux.stepBrot
