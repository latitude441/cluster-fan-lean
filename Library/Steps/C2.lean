/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C1
public import Library.Steps.G5
public import Library.Steps.G4
public import Library.Steps.F1c
public import Library.Steps.F2a
public import Library.Steps.F2bc
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace C2

open F26

/-- `Y` is a piece of `N`: `Y` is the set of the `y`
whose vector lies in the connected component, in the image of `V ∖ O(N)`, of the vector of some `x ∉ O(N)`. -/
def IsPiece {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) : Prop :=
  ∃ x : B →₀ ℝ, x ∉ C1.ON χ e N ∧
    Y = {y : B →₀ ℝ | (y : B → ℝ) ∈
      connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ)}

/-- the closure `overline(Y)` of `Y`, written with coordinates: `y` is in it iff for every `ε > 0` some
`z ∈ Y` has `|z_i - y_i| < ε` for all `i`. -/
def Cl {B : Type} (Y : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∀ ε : ℝ, 0 < ε → ∃ z ∈ Y, ∀ i : B, |z i - y i| < ε}

/-- `y` is a generic point of `Σ_γ`: -/
def IsGeneric {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) : Prop :=
  G5.Ro χ e y = {γ}

/-- `N⁺(Y)`, the `γ ∈ N` such that `Σ_γ` has a generic point in `overline(Y)` and `(γ, ·) > 0` on `Y`. -/
def NPlus {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ N ∧ (∃ y ∈ Cl Y, IsGeneric χ e γ y) ∧ ∀ z ∈ Y, 0 < E1.formP M γ z}

/-- `N⁻(Y)`, the same with `(γ, ·) < 0` on `Y`. -/
def NMinus {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ N ∧ (∃ y ∈ Cl Y, IsGeneric χ e γ y) ∧ ∀ z ∈ Y, E1.formP M γ z < 0}

/-- `N⁰(Y)`, the positive roots `γ ∉ N` such that `Σ_γ` meets `Y`. -/
def NZero {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ γ ∉ N ∧ ∃ y ∈ Y, y ∈ G2.Wall χ e γ}

/-- let `N` be co-closed in planes and `Y` a piece of `N`.
`n = Fintype.card B`;
"near `y`" is a coordinate ball `|x_i - y_i| < ε`. -/
def UNIT_C2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → IsPiece χ e N Y →
    -- (a)
    (∀ (γ y : B →₀ ℝ), IsGeneric χ e γ y → ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      S.card = Fintype.card B - 1 ∧ ∀ y' : B →₀ ℝ, G4.IsCarrier χ e y' S → IsGeneric χ e γ y') ∧
    (∀ γ : B →₀ ℝ, γ ∈ positiveRoots cs → ∀ y ∈ G2.Wall χ e γ, ∀ ε : ℝ, 0 < ε →
      ∃ y' : B →₀ ℝ, IsGeneric χ e γ y' ∧ ∀ i : B, |y' i - y i| < ε) ∧
    -- (b)
    (∀ y ∈ Y, ∀ t : ℝ, 0 < t → t • y ∈ Y) ∧
    (∀ y ∈ Y, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      ∀ y' : B →₀ ℝ, G4.IsCarrier χ e y' S → y' ∈ Y) ∧
    (∀ y ∈ Cl Y, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S → G4.LamCone χ e S ⊆ Cl Y) ∧
    (∀ y ∈ Y, ∀ y' ∈ Cl Y, y + y' ∈ Y) ∧
    (∀ y ∈ Cl Y, y ∉ Y → y ∈ C1.ON χ e N) ∧
    -- (c)
    (∀ γ ∈ N, ∀ y ∈ Cl Y, IsGeneric χ e γ y →
      (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
        (x ∈ C1.ON χ e N ↔ E1.formP M γ x = 0)) ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ z ∈ Y, 0 < s * E1.formP M γ z) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → 0 < s * E1.formP M γ x → x ∈ Y) ∧
      γ ∈ NPlus χ e N Y ∪ NMinus χ e N Y) ∧
    -- (d)
    (∀ y : B →₀ ℝ, y ∈ Y ↔
      (∀ γ ∈ NPlus χ e N Y, 0 < E1.formP M γ y) ∧ ∀ γ ∈ NMinus χ e N Y, E1.formP M γ y < 0) ∧
    (∀ y : B →₀ ℝ, y ∈ Cl Y ↔
      (∀ γ ∈ NPlus χ e N Y, 0 ≤ E1.formP M γ y) ∧ ∀ γ ∈ NMinus χ e N Y, E1.formP M γ y ≤ 0) ∧
    (∀ x ∈ Cl Y, ∀ γ ∈ NPlus χ e N Y ∪ NMinus χ e N Y, E1.formP M γ x = 0 → γ ∈ G5.Ro χ e x) ∧
    -- (e)
    (∀ γ ∈ NZero χ e N Y, ∃ y ∈ Y, IsGeneric χ e γ y ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → x ∈ Y) ∧
    (∀ y ∈ Y, G5.Ro χ e y ⊆ NZero χ e N Y)

end C2

namespace C2y

open F26

theorem formP_smul_right {B : Type} [Fintype B] {M : CoxeterMatrix B} (γ y : B →₀ ℝ) (c : ℝ) :
    E1.formP M γ (c • y) = c * E1.formP M γ y := by
  unfold E1.formP
  simp only [map_smul, smul_eq_mul]
  ring

theorem wall_smul {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (c : ℝ) (hc : 0 < c) :
    c • y ∈ G2.Wall χ e γ ↔ y ∈ G2.Wall χ e γ := by
  unfold G2.Wall
  simp only [Set.mem_setOf_eq, formP_smul_right]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun Ψ hΨ hn β hβ => ?_⟩
    · rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hc.ne'
      · exact h
    · have := h1 Ψ hΨ hn β hβ
      by_contra hneg
      push_neg at hneg
      linarith [mul_pos hc hneg]
  · rintro ⟨h0, h1⟩
    refine ⟨by rw [h0, mul_zero], fun Ψ hΨ hn β hβ => ?_⟩
    have := h1 Ψ hΨ hn β hβ
    nlinarith

theorem on_smul {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (y : B →₀ ℝ) (c : ℝ) (hc : 0 < c) :
    c • y ∈ C1.ON χ e N ↔ y ∈ C1.ON χ e N := by
  simp only [C1.ON, Set.mem_iUnion, wall_smul χ e _ y c hc]

theorem memO {B : Type} (O : Set (B →₀ ℝ)) (y : B →₀ ℝ) :
    ((y : B → ℝ) ∈ (fun z : B →₀ ℝ => (z : B → ℝ)) '' Oᶜ) ↔ y ∉ O := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    have : z = y := Finsupp.ext (fun i => congrFun hzy i)
    exact this ▸ hz
  · intro h
    exact ⟨y, h, rfl⟩

theorem box_of_open {B : Type} [Fintype B] {K : Set (B → ℝ)} (hK : IsOpen K) (y : B →₀ ℝ)
    (hy : (y : B → ℝ) ∈ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : B →₀ ℝ, (∀ i : B, |z i - y i| < ε) → (z : B → ℝ) ∈ K := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK _ hy
  refine ⟨ε, hε, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  exact hz i

/-- Piece basics: `Y` non-empty, outside `O(N)`, open (coordinate box), convex, a cone, `Y + Cl Y ⊆ Y`,
`Cl Y ∖ Y ⊆ O(N)`, `Ro(y) ⊆ N⁰(Y)` on `Y`, and the segment criterion. -/
def UNIT_C2y : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    Y.Nonempty ∧
    (∀ y ∈ Y, y ∉ C1.ON χ e N) ∧
    (∀ y ∈ Y, ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → x ∈ Y) ∧
    (∀ y ∈ Y, ∀ z ∈ Y, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • y + q • z ∈ Y) ∧
    (∀ y ∈ Y, ∀ t : ℝ, 0 < t → t • y ∈ Y) ∧
    (∀ y ∈ Y, ∀ y' ∈ C2.Cl Y, y + y' ∈ Y) ∧
    (∀ y ∈ C2.Cl Y, y ∉ Y → y ∈ C1.ON χ e N) ∧
    (∀ y ∈ Y, G5.Ro χ e y ⊆ C2.NZero χ e N Y) ∧
    (∀ y z : B →₀ ℝ, y ∈ Y →
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • y + q • z ∉ C1.ON χ e N) → z ∈ Y)

theorem unitProof_C2y : UNIT_C2y := by
  intro B W _ M _ _ cs χ e N Y hN hY
  obtain ⟨x, hx, rfl⟩ := hY
  obtain ⟨hKo, hKc⟩ := C1.unitProof_C1 B W M cs χ e N hN x hx
  have hsub : ∀ y : B →₀ ℝ, (y : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) → y ∉ C1.ON χ e N :=
    fun y hy => (memO _ y).1 (connectedComponentIn_subset _ _ hy)
  have hseg : ∀ y z : B →₀ ℝ, (y : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) →
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • y + q • z ∉ C1.ON χ e N) →
      (z : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) := by
    intro y z hy hpq
    have hpre : IsPreconnected (segment ℝ (y : B → ℝ) (z : B → ℝ)) := (convex_segment _ _).isPreconnected
    have hss : segment ℝ (y : B → ℝ) (z : B → ℝ) ⊆
        (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ := by
      rintro w ⟨p, q, hp, hq, hpq', rfl⟩
      refine ⟨p • y + q • z, hpq p q hp hq hpq', ?_⟩
      simp only [Finsupp.coe_add, Finsupp.coe_smul]
    have h1 := (IsPreconnected.subset_connectedComponentIn hpre (left_mem_segment ℝ _ _) hss)
      (right_mem_segment ℝ _ _)
    rw [connectedComponentIn_eq hy]
    exact h1
  have hcone : ∀ y : B →₀ ℝ, (y : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) → ∀ t : ℝ, 0 < t →
      ((t • y : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) := by
    intro y hy t ht
    refine hseg y (t • y) hy (fun p q hp hq hpq => ?_)
    have hpos : 0 < p + q * t := by
      rcases hp.lt_or_eq with hp' | hp'
      · have := mul_nonneg hq ht.le
        linarith
      · have hq1 : q = 1 := by linarith
        rw [hq1, one_mul]
        linarith
    have heq : p • y + q • (t • y) = (p + q * t) • y := by rw [smul_smul, ← add_smul]
    rw [heq, on_smul χ e N y _ hpos]
    exact hsub y hy
  have hconv : ∀ y z : B →₀ ℝ, (y : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) →
      (z : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      ((p • y + q • z : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) := by
    intro y z hy hz p q hp hq hpq
    simp only [Finsupp.coe_add, Finsupp.coe_smul]
    exact hKc hy hz hp hq hpq
  refine ⟨⟨x, mem_connectedComponentIn ((memO _ x).2 hx)⟩, hsub, fun y hy => box_of_open hKo y hy,
    fun y hy z hz => hconv y z hy hz, hcone, ?_, ?_, ?_, hseg⟩
  · -- Y + Cl Y ⊆ Y
    intro y hy y' hy'
    obtain ⟨ε, hε, hbox⟩ := box_of_open hKo y hy
    obtain ⟨z, hzY, hz⟩ := hy' ε hε
    have hu : ((y + y' - z : B →₀ ℝ) : B → ℝ) ∈ connectedComponentIn
        ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ) := by
      apply hbox
      intro i
      have := hz i
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply]
      rw [show y i + y' i - z i - y i = -(z i - y' i) by ring, abs_neg]
      exact this
    have hv := hconv _ _ hu hzY (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hw := hcone _ hv 2 (by norm_num)
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • (y + y' - z) + (1 / 2 : ℝ) • z) = y + y' := by
      ext i
      simp only [Finsupp.coe_smul, Finsupp.coe_add, Finsupp.coe_sub, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq] at hw
    exact hw
  · -- Cl Y ∖ Y ⊆ O(N)
    intro y hy hyY
    by_contra hy'
    obtain ⟨hKo', -⟩ := C1.unitProof_C1 B W M cs χ e N hN y hy'
    obtain ⟨ε, hε, hbox⟩ := box_of_open hKo' y (mem_connectedComponentIn ((memO _ y).2 hy'))
    obtain ⟨z, hzY, hz⟩ := hy ε hε
    have hz' := hbox z hz
    apply hyY
    show (y : B → ℝ) ∈ connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ)
    rw [connectedComponentIn_eq hzY, ← connectedComponentIn_eq hz']
    exact mem_connectedComponentIn ((memO _ y).2 hy')
  · -- Ro(y) ⊆ N⁰(Y)
    intro y hy δ hδ
    obtain ⟨hδp, hδw⟩ := hδ
    exact ⟨hδp, fun hδN => hsub y hy (Set.mem_biUnion hδN hδw), y, hy, hδw⟩

end C2y

namespace C2r

open F26

theorem carrier_comb {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (y y' : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hy : G4.IsCarrier χ e y S) (hy' : G4.IsCarrier χ e y' S) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : G4.IsCarrier χ e (p • y + q • y') S := by
  obtain ⟨hS, t, ht, rfl⟩ := hy
  obtain ⟨-, t', ht', rfl⟩ := hy'
  refine ⟨hS, fun b => p * t b + q * t' b, fun b hb => ?_, ?_⟩
  · rcases hp.lt_or_eq with hp' | hp'
    · have h1 := mul_pos hp' (ht b hb)
      have h2 := mul_nonneg hq (ht' b hb).le
      linarith
    · have hq1 : q = 1 := by linarith
      show 0 < p * t b + q * t' b
      rw [← hp', hq1, zero_mul, zero_add, one_mul]
      exact ht' b hb
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [smul_smul, smul_smul, ← add_smul]

theorem ro_eq {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (y y' : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hy : G4.IsCarrier χ e y S) (hy' : G4.IsCarrier χ e y' S) : G5.Ro χ e y = G5.Ro χ e y' := by
  ext δ
  constructor
  · rintro ⟨hδ, hw⟩
    have h := (G4.unitProof_G4 _ _ _ cs χ e δ hδ).1
    exact ⟨hδ, (h y' S hy').1 ((h y S hy).2 hw)⟩
  · rintro ⟨hδ, hw⟩
    have h := (G4.unitProof_G4 _ _ _ cs χ e δ hδ).1
    exact ⟨hδ, (h y S hy).1 ((h y' S hy').2 hw)⟩

theorem on_iff {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ)) (hN : N ⊆ positiveRoots cs) (w : B →₀ ℝ) :
    w ∈ C1.ON χ e N ↔ ∃ γ ∈ N, γ ∈ G5.Ro χ e w := by
  simp only [C1.ON, Set.mem_iUnion]
  constructor
  · rintro ⟨γ, hγ, hw⟩
    exact ⟨γ, hγ, hN hγ, hw⟩
  · rintro ⟨γ, hγ, -, hw⟩
    exact ⟨γ, hγ, hw⟩

/-- `Ro` is constant on `relint cone(S)`, and a piece is a union of sets `relint cone(S)`. -/
def UNIT_C2r : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ (y y' : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S → G4.IsCarrier χ e y' S →
      G5.Ro χ e y = G5.Ro χ e y') ∧
    (∀ y ∈ Y, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      ∀ y' : B →₀ ℝ, G4.IsCarrier χ e y' S → y' ∈ Y)

theorem unitProof_C2r : UNIT_C2r := by
  intro B W _ M _ _ cs χ e N Y hN hY
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  refine ⟨fun y y' S hy hy' => ro_eq χ e y y' S hy hy', ?_⟩
  intro y hy S hS y' hS'
  apply hyp.2.2.2.2.2.2.2.2 y y' hy
  intro p q hp hq hpq hw
  have hc := carrier_comb χ e y y' S hS hS' p q hp hq hpq
  obtain ⟨γ, hγN, hγ⟩ := (on_iff χ e N hN.1 _).1 hw
  rw [ro_eq χ e _ y S hc hS] at hγ
  exact hyp.2.1 y hy ((on_iff χ e N hN.1 y).2 ⟨γ, hγN, hγ⟩)

end C2r

namespace C2n

open F26

theorem ro_generic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hg : C2.IsGeneric χ e γ y) (hS : G4.IsCarrier χ e y S) :
    γ ∈ positiveRoots cs ∧ γ ∈ G3.PhiS χ e S ∧
      ∀ δ ∈ G3.PhiS χ e S, δ ∈ positiveRoots cs → δ = γ := by
  have hγRo : γ ∈ G5.Ro χ e y := by
    unfold C2.IsGeneric at hg
    rw [hg]
    exact Set.mem_singleton γ
  obtain ⟨hγp, hγw⟩ := hγRo
  refine ⟨hγp, ((G4.unitProof_G4 _ _ _ cs χ e γ hγp).1 y S hS).2 hγw, fun δ hδ hδp => ?_⟩
  have hw := ((G4.unitProof_G4 _ _ _ cs χ e δ hδp).1 y S hS).1 hδ
  have h : δ ∈ G5.Ro χ e y := ⟨hδp, hw⟩
  unfold C2.IsGeneric at hg
  rw [hg] at h
  exact h

theorem pm_generic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hg : C2.IsGeneric χ e γ y) (hS : G4.IsCarrier χ e y S) :
    ∀ δ ∈ G3.PhiS χ e S, δ = γ ∨ δ = -γ := by
  obtain ⟨-, -, hone⟩ := ro_generic χ e γ y S hg hS
  intro δ hδ
  have hδr : δ ∈ roots cs := hδ.1
  rcases (F26.Glue.root_nonneg_or_nonpos cs δ hδr).1 with h | h
  · exact Or.inl (hone δ hδ ⟨hδr, h⟩)
  · right
    have hnr : -δ ∈ roots cs := (F26.Glue.neg_mem_roots_iff cs δ).2 hδr
    have hnp : -δ ∈ positiveRoots cs := ⟨hnr, fun i => by
      simp only [Finsupp.coe_neg, Pi.neg_apply]
      linarith [h i]⟩
    have hnS : -δ ∈ G3.PhiS χ e S := by
      refine ⟨hnr, fun b hb => ?_⟩
      have h2 : E1.formP M (-δ) (E1.lamP (Glue.toF16 χ) e b) =
          -E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) := by
        unfold E1.formP
        simp
      rw [h2, hδ.2 b hb, neg_zero]
    have := hone (-δ) hnS hnp
    rw [← this, neg_neg]

theorem card_generic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hg : C2.IsGeneric χ e γ y) (hS : G4.IsCarrier χ e y S) :
    S.card = Fintype.card B - 1 := by
  obtain ⟨hγp, hγS, -⟩ := ro_generic χ e γ y S hg hS
  have hmem := pm_generic χ e γ y S hg hS
  have hγ0 : γ ≠ 0 := F26.Glue.root_ne_zero cs hγp.1
  have hspan : Submodule.span ℝ (G3.PhiS χ e S) = Submodule.span ℝ {γ} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro δ hδ
      rcases hmem δ hδ with h | h
      · rw [h]
        exact Submodule.subset_span (Set.mem_singleton γ)
      · rw [h]
        exact (Submodule.span ℝ {γ}).neg_mem (Submodule.subset_span (Set.mem_singleton γ))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span hγS
  have hF : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e S)) + S.card = Fintype.card B :=
    F1C.unitProof_F1C _ _ _ cs (Glue.toF16 χ) e S hS.1
  rw [hspan, finrank_span_singleton hγ0] at hF
  omega

theorem pi_generic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (γ y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hg : C2.IsGeneric χ e γ y) (hS : G4.IsCarrier χ e y S) : γ ∈ G5.PiS χ e S := by
  obtain ⟨hγp, hγS, hone⟩ := ro_generic χ e γ y S hg hS
  refine ⟨hγS, hγp, ?_⟩
  rintro ⟨T, c, hT, hsum⟩
  have h0 : ∑ β ∈ T, c β • β = 0 :=
    Finset.sum_eq_zero (fun β hβ => absurd (hone β (hT β hβ).1 (hT β hβ).2.1) (hT β hβ).2.2.1)
  exact F26.Glue.root_ne_zero cs hγp.1 (hsum.trans h0)

/-- Part (a), first claim: a generic point `y` of `Σ_γ` has `|S(y)| = n - 1`, and every point of `relint cone(S(y))`
is a generic point of `Σ_γ`. -/
def UNIT_C2n : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    ∀ (γ y : B →₀ ℝ), C2.IsGeneric χ e γ y → ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      S.card = Fintype.card B - 1 ∧ ∀ y' : B →₀ ℝ, G4.IsCarrier χ e y' S → C2.IsGeneric χ e γ y'

theorem unitProof_C2n : UNIT_C2n := by
  intro B W _ M _ _ cs χ e γ y hg S hS
  refine ⟨card_generic χ e γ y S hg hS, fun y' hS' => ?_⟩
  unfold C2.IsGeneric at hg ⊢
  rw [← C2r.ro_eq χ e y y' S hS hS', hg]

end C2n

namespace C2k

open F26

/-- Part (b), third claim: `y ∈ Cl Y` gives `cone(S(y)) ⊆ Cl Y`. -/
def UNIT_C2k : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ y ∈ C2.Cl Y, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S → G4.LamCone χ e S ⊆ C2.Cl Y)

theorem unitProof_C2k : UNIT_C2k := by
  intro B W _ M _ _ cs χ e N Y hN hY y hy S hS u hu
  have hr := (C2r.unitProof_C2r B W M cs χ e N Y hN hY).2
  obtain ⟨hSg, t, ht, hyt⟩ := hS
  obtain ⟨ε, hε, hbox⟩ := (F2BC.unitProof_F2BC B W M cs (Glue.toF16 χ) e).2.2 y S hSg t ht hyt
  obtain ⟨z, hzY, hz⟩ := hy ε hε
  obtain ⟨T, hTg, t', ht', hzt⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 z
  have hST : S ⊆ T := hbox z hz T hTg t' ht' hzt
  obtain ⟨s, hs, rfl⟩ := hu
  obtain ⟨v, hv⟩ : ∃ v : B →₀ ℝ, v = ∑ b ∈ T, E1.lamP (Glue.toF16 χ) e b := ⟨_, rfl⟩
  intro ε' hε'
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ i : B, |v i| + 1 := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i : B, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hCpos : 0 < C := by rw [hC]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε' / C := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hε' hCpos
  refine ⟨∑ b ∈ T, ((if b ∈ S then s b else 0) + δ) • E1.lamP (Glue.toF16 χ) e b, ?_, ?_⟩
  · apply hr z hzY T ⟨hTg, t', ht', hzt⟩
    refine ⟨hTg, fun b => (if b ∈ S then s b else 0) + δ, fun b hb => ?_, rfl⟩
    show 0 < (if b ∈ S then s b else 0) + δ
    split_ifs with hbS
    · linarith [hs b hbS]
    · linarith
  · intro i
    have h1 : ∑ b ∈ S, s b • E1.lamP (Glue.toF16 χ) e b =
        ∑ b ∈ S, (if b ∈ S then s b else 0) • E1.lamP (Glue.toF16 χ) e b :=
      Finset.sum_congr rfl (fun b hb => by rw [if_pos hb])
    have h2 : ∑ b ∈ S, (if b ∈ S then s b else 0) • E1.lamP (Glue.toF16 χ) e b =
        ∑ b ∈ T, (if b ∈ S then s b else 0) • E1.lamP (Glue.toF16 χ) e b :=
      Finset.sum_subset hST (fun b _ hbS => by rw [if_neg hbS, zero_smul])
    have heq : ∑ b ∈ T, ((if b ∈ S then s b else 0) + δ) • E1.lamP (Glue.toF16 χ) e b
        = ∑ b ∈ S, s b • E1.lamP (Glue.toF16 χ) e b + δ • v := by
      rw [hv, h1, h2, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b _ => by rw [add_smul])
    rw [heq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_pos hδpos]
    have hvi : |v i| ≤ ∑ j : B, |v j| :=
      Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    calc δ * |v i| ≤ δ * (∑ j : B, |v j|) := mul_le_mul_of_nonneg_left hvi hδpos.le
      _ < δ * C := by
        apply mul_lt_mul_of_pos_left _ hδpos
        rw [hC]
        linarith
      _ = ε' := by rw [hδ]; exact div_mul_cancel₀ _ hCpos.ne'

end C2k

namespace C2g

open F26

theorem formP_add_smul {B : Type} [Fintype B] {M : CoxeterMatrix B} (f v h : B →₀ ℝ) (s : ℝ) :
    E1.formP M f (v + s • h) = E1.formP M f v + s * E1.formP M f h := by
  unfold E1.formP
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem formP_sub_smul_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (f γ h : B →₀ ℝ) (c : ℝ) :
    E1.formP M (f - c • γ) h = E1.formP M f h - c * E1.formP M γ h := by
  unfold E1.formP
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Finitely many functionals `(f, ·)`, each non-zero somewhere on a subspace `H`, have a common non-zero point
in `H`. -/
theorem gp_dir {B : Type} [Fintype B] {M : CoxeterMatrix B} (H : Submodule ℝ (B →₀ ℝ))
    (F : Finset (B →₀ ℝ)) (hF : ∀ f ∈ F, ∃ h ∈ H, E1.formP M f h ≠ 0) :
    ∃ v ∈ H, ∀ f ∈ F, E1.formP M f v ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, fun f hf => absurd hf (Finset.notMem_empty f)⟩
  | insert g F hgF ih =>
    obtain ⟨v, hvH, hv⟩ := ih (fun f hf => hF f (Finset.mem_insert_of_mem hf))
    obtain ⟨h, hhH, hh⟩ := hF g (Finset.mem_insert_self g F)
    obtain ⟨s, -, hs⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finset
      ((insert g F).image (fun f => -E1.formP M f v / E1.formP M f h))
    refine ⟨v + s • h, H.add_mem hvH (H.smul_mem s hhH), fun f hf => ?_⟩
    rw [formP_add_smul]
    by_cases hfh : E1.formP M f h = 0
    · have hfF : f ∈ F := by
        rcases Finset.mem_insert.mp hf with rfl | hfF
        · exact absurd hfh hh
        · exact hfF
      rw [hfh, mul_zero, add_zero]
      exact hv f hfF
    · intro h0
      apply hs
      refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
      rw [div_eq_iff hfh]
      linarith

/-- In the hyperplane of `γ ≠ 0`: a direction `v` with `(γ, v) = 0` and `(f, v) ≠ 0` for finitely many `f`, none a
multiple of `γ` (the form is positive definite). -/
theorem gp_hyp {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (γ : B →₀ ℝ) (hγ : γ ≠ 0) (F : Finset (B →₀ ℝ))
    (hF : ∀ f ∈ F, ∀ c : ℝ, f ≠ c • γ) :
    ∃ v : B →₀ ℝ, E1.formP M γ v = 0 ∧ ∀ f ∈ F, E1.formP M f v ≠ 0 := by
  have hpos : ∀ u : B →₀ ℝ, u ≠ 0 → 0 < E1.formP M u u := by
    intro u hu
    have h := F26.Glue.geometricForm_pos cs u hu
    have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M u u := h
    unfold E1.formP
    linarith
  have hγγ := hpos γ hγ
  obtain ⟨v, hvH, hv⟩ := gp_dir (M := M) (LinearMap.ker (F16.CoxeterMatrix.geometricForm M γ)) F
    (fun f hf => by
      refine ⟨f - (E1.formP M γ f / E1.formP M γ γ) • γ, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        have h1 : E1.formP M γ (f - (E1.formP M γ f / E1.formP M γ γ) • γ) = 0 := by
          rw [sub_eq_add_neg, ← neg_smul, formP_add_smul]
          field_simp
          ring
        have h2 : E1.formP M γ (f - (E1.formP M γ f / E1.formP M γ γ) • γ) =
            2 * F16.CoxeterMatrix.geometricForm M γ (f - (E1.formP M γ f / E1.formP M γ γ) • γ) := rfl
        rw [h2] at h1
        linarith
      · have hne : f - (E1.formP M γ f / E1.formP M γ γ) • γ ≠ 0 := by
          intro h0
          exact hF f hf _ (sub_eq_zero.mp h0)
        have hp := hpos _ hne
        have h1 : E1.formP M γ (f - (E1.formP M γ f / E1.formP M γ γ) • γ) = 0 := by
          rw [sub_eq_add_neg, ← neg_smul, formP_add_smul]
          field_simp
          ring
        rw [formP_sub_smul_left, h1, mul_zero, sub_zero] at hp
        exact hp.ne')
  refine ⟨v, ?_, hv⟩
  rw [LinearMap.mem_ker] at hvH
  unfold E1.formP
  rw [hvH, mul_zero]

/-- Moving a point `x` a little along a direction `v` with `(f, v) ≠ 0` puts it off the hyperplanes of the `f`. -/
theorem gp_point {B : Type} [Fintype B] {M : CoxeterMatrix B} (x v : B →₀ ℝ) (F : Finset (B →₀ ℝ))
    (hv : ∀ f ∈ F, E1.formP M f v ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ (∀ i : B, |(x + s • v) i - x i| < ε) ∧
      ∀ f ∈ F, E1.formP M f (x + s • v) ≠ 0 := by
  classical
  have hsum0 : 0 ≤ ∑ i : B, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hC : 0 < ∑ i : B, |v i| + 1 := by linarith
  obtain ⟨s, hsI, hs⟩ := (Set.Ioo_infinite (div_pos hε hC)).exists_notMem_finset
    (F.image (fun f => -E1.formP M f x / E1.formP M f v))
  obtain ⟨hs0, hs1⟩ := hsI
  refine ⟨s, hs0, fun i => ?_, fun f hf h0 => ?_⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_pos hs0]
    have hvi : |v i| ≤ ∑ j : B, |v j| :=
      Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : s * (∑ i : B, |v i| + 1) < ε := by
      rwa [lt_div_iff₀ hC] at hs1
    nlinarith [mul_le_mul_of_nonneg_left hvi hs0.le]
  · apply hs
    refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
    rw [formP_add_smul] at h0
    rw [div_eq_iff (hv f hf)]
    linarith

/-- The general-position facts used by Lemma 8.2. -/
def UNIT_C2g : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (γ : B →₀ ℝ), γ ≠ 0 → ∀ F : Finset (B →₀ ℝ), (∀ f ∈ F, ∀ c : ℝ, f ≠ c • γ) →
      ∀ x : B →₀ ℝ, ∀ ε : ℝ, 0 < ε → ∃ x' : B →₀ ℝ,
        E1.formP M γ x' = E1.formP M γ x ∧ (∀ i : B, |x' i - x i| < ε) ∧ ∀ f ∈ F, E1.formP M f x' ≠ 0

theorem unitProof_C2g : UNIT_C2g := by
  intro B W _ M _ _ cs γ hγ F hF x ε hε
  obtain ⟨v, hvγ, hv⟩ := gp_hyp cs γ hγ F hF
  obtain ⟨s, -, hbox, hoff⟩ := gp_point x v F hv ε hε
  refine ⟨x + s • v, ?_, hbox, hoff⟩
  rw [formP_add_smul, hvγ, mul_zero, add_zero]

end C2g

namespace C2a

open F26

theorem not_prop {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (γ δ : B →₀ ℝ) (hγ : γ ∈ positiveRoots cs) (hδ : δ ∈ positiveRoots cs) (hne : δ ≠ γ) :
    ∀ c : ℝ, δ ≠ c • γ := by
  intro c hc
  rcases le_or_gt 0 c with h | h
  · exact hne (HXG1Aux.prop_eq (cs := cs) hγ.1 hδ.1 h hc)
  · have hγ0 : γ ≠ 0 := F26.Glue.root_ne_zero cs hγ.1
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hγ0 (Finsupp.ext hall)
    have h1 : 0 ≤ γ i := hγ.2 i
    have h2 : 0 ≤ δ i := hδ.2 i
    have h3 : δ i = c * γ i := by rw [hc]; rfl
    have h4 : 0 < γ i := lt_of_le_of_ne h1 (Ne.symm hi)
    nlinarith

theorem finite_pos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) : (positiveRoots cs).Finite :=
  (HXG4cAux.roots_fin cs).subset (fun _ h => h.1)

/-- Part (a), third claim: the generic points of `Σ_γ` are dense in `Σ_γ`. -/
def UNIT_C2a : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool),
    ∀ γ : B →₀ ℝ, γ ∈ positiveRoots cs → ∀ y ∈ G2.Wall χ e γ, ∀ ε : ℝ, 0 < ε →
      ∃ y' : B →₀ ℝ, C2.IsGeneric χ e γ y' ∧ ∀ i : B, |y' i - y i| < ε

theorem unitProof_C2a : UNIT_C2a := by
  classical
  intro B W _ M _ _ cs χ e γ hγ y hy ε hε
  obtain ⟨-, -, hG3⟩ := G4.unitProof_G4 B W M cs χ e γ hγ
  obtain ⟨C, -, -, hCH, hCo, hCl⟩ := hG3
  obtain ⟨x, hxC, hx⟩ := (hCl y).1 hy (ε / 2) (by linarith)
  obtain ⟨r, hr, hrC⟩ := hCo x hxC
  let F : Finset (B →₀ ℝ) := ((finite_pos cs).toFinset).filter (fun δ => δ ≠ γ)
  have hF : ∀ f ∈ F, ∀ c : ℝ, f ≠ c • γ := by
    intro f hf
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf
    exact not_prop γ f hγ hf.1 hf.2
  obtain ⟨x', hx'γ, hx'x, hoff⟩ := C2g.unitProof_C2g B W M cs γ (F26.Glue.root_ne_zero cs hγ.1) F hF x
    (min (ε / 2) r) (lt_min (by linarith) hr)
  have hx'H : E1.formP M γ x' = 0 := by rw [hx'γ]; exact hCH x hxC
  have hx'C : x' ∈ C := hrC x' hx'H (fun i => lt_of_lt_of_le (hx'x i) (min_le_right _ _))
  have hx'W : x' ∈ G2.Wall χ e γ := (hCl x').2 (fun ε' hε' => ⟨x', hx'C, fun i => by simpa using hε'⟩)
  refine ⟨x', ?_, fun i => ?_⟩
  · unfold C2.IsGeneric
    ext δ
    constructor
    · rintro ⟨hδ, hδw⟩
      by_contra hne
      have hδF : δ ∈ F := by
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hδ, hne⟩
      exact hoff δ hδF hδw.1
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h]
      exact ⟨hγ, hx'W⟩
  · have h1 := hx'x i
    have h2 := hx i
    have h3 : |x' i - y i| ≤ |x' i - x i| + |x i - y i| := abs_sub_le _ _ _
    have h4 : |x' i - x i| < ε / 2 := lt_of_lt_of_le h1 (min_le_left _ _)
    linarith

end C2a

namespace C2e

open F26

/-- Part (e), first claim: for `γ ∈ N⁰(Y)`, `Σ_γ` has a generic point in `Y` with a box around it in `Y`. -/
def UNIT_C2e : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ γ ∈ C2.NZero χ e N Y, ∃ y ∈ Y, C2.IsGeneric χ e γ y ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → x ∈ Y)

theorem unitProof_C2e : UNIT_C2e := by
  intro B W _ M _ _ cs χ e N Y hN hY γ hγ
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  obtain ⟨hγp, -, y, hyY, hyW⟩ := hγ
  obtain ⟨ε, hε, hbox⟩ := hyp.2.2.1 y hyY
  obtain ⟨y', hg, hy'⟩ := C2a.unitProof_C2a B W M cs χ e γ hγp y hyW ε hε
  have hy'Y := hbox y' hy'
  exact ⟨y', hy'Y, hg, hyp.2.2.1 y' hy'Y⟩

end C2e

namespace C2c

open F26

theorem small {B : Type} [Fintype B] (v : B →₀ ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : B, |t * v i| < ε := by
  have hsum0 : 0 ≤ ∑ i : B, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hC : 0 < ∑ i : B, |v i| + 1 := by linarith
  refine ⟨ε / (∑ i : B, |v i| + 1), div_pos hε hC, fun i => ?_⟩
  have ht := div_pos hε hC
  rw [abs_mul, abs_of_pos ht]
  have hvi : |v i| ≤ ∑ j : B, |v j| :=
    Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 : ε / (∑ i : B, |v i| + 1) * (∑ i : B, |v i| + 1) = ε := div_mul_cancel₀ _ hC.ne'
  nlinarith [mul_le_mul_of_nonneg_left hvi ht.le]

theorem formP_comb2 {B : Type} [Fintype B] {M : CoxeterMatrix B} (γ x z : B →₀ ℝ) (p q : ℝ) :
    E1.formP M γ (p • x + q • z) = p * E1.formP M γ x + q * E1.formP M γ z := by
  unfold E1.formP
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem box_comb {B : Type} (x z y : B →₀ ℝ) (ε p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : ∀ i : B, |x i - y i| < ε) (hz : ∀ i : B, |z i - y i| < ε) :
    ∀ i : B, |(p • x + q • z) i - y i| < ε := by
  intro i
  have e1 : (p • x + q • z) i - y i = p * (x i - y i) + q * (z i - y i) := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    linear_combination (y i) * hpq
  rw [e1]
  have hm := max_lt (hx i) (hz i)
  have hpm : p * max |x i - y i| |z i - y i| + q * max |x i - y i| |z i - y i| =
      max |x i - y i| |z i - y i| := by rw [← add_mul, hpq, one_mul]
  have a1 : |p * (x i - y i) + q * (z i - y i)| ≤ p * |x i - y i| + q * |z i - y i| := by
    calc _ ≤ |p * (x i - y i)| + |q * (z i - y i)| := abs_add_le _ _
      _ = p * |x i - y i| + q * |z i - y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left |x i - y i| |z i - y i|) hp,
    mul_le_mul_of_nonneg_left (le_max_right |x i - y i| |z i - y i|) hq]

theorem near_on {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (N : Set (B →₀ ℝ))
    (hN : N ⊆ positiveRoots cs) (γ y : B →₀ ℝ) (hγN : γ ∈ N) (hg : C2.IsGeneric χ e γ y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
      (x ∈ C1.ON χ e N ↔ E1.formP M γ x = 0) := by
  obtain ⟨S, hSg, t, ht, hyt⟩ := (F2A.unitProof_F2A _ _ _ cs (Glue.toF16 χ) e).1 y
  have hS : G4.IsCarrier χ e y S := ⟨hSg, t, ht, hyt⟩
  have hG5 := G5.unitProof_G5 _ _ _ cs χ e y S hS
  obtain ⟨ε1, hε1, h1⟩ := hG5.1
  have hRo : G5.Ro χ e y = {γ} := hg
  have hγRo : γ ∈ G5.Ro χ e y := by rw [hRo]; exact Set.mem_singleton γ
  obtain ⟨ε2, hε2, h2⟩ := hG5.2.2 γ hγRo
  have hpi := C2n.pi_generic χ e γ y S hg hS
  refine ⟨min ε1 ε2, lt_min hε1 hε2, fun x hx => ?_⟩
  have hx1 : ∀ i, |x i - y i| < ε1 := fun i => lt_of_lt_of_le (hx i) (min_le_left _ _)
  have hx2 : ∀ i, |x i - y i| < ε2 := fun i => lt_of_lt_of_le (hx i) (min_le_right _ _)
  have hsub := h1 x hx1
  have hwall := (h2 x hx2).2 hpi
  rw [← hwall, C2r.on_iff χ e N hN x]
  constructor
  · rintro ⟨δ, -, hδ⟩
    have h3 := hsub hδ
    rw [hRo, Set.mem_singleton_iff] at h3
    rw [h3] at hδ
    exact hδ.2
  · intro hw
    exact ⟨γ, hγN, hN hγN, hw⟩

def UNIT_C2c : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ γ ∈ N, ∀ y ∈ C2.Cl Y, C2.IsGeneric χ e γ y →
      (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
        (x ∈ C1.ON χ e N ↔ E1.formP M γ x = 0)) ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ z ∈ Y, 0 < s * E1.formP M γ z) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → 0 < s * E1.formP M γ x → x ∈ Y) ∧
      γ ∈ C2.NPlus χ e N Y ∪ C2.NMinus χ e N Y)

theorem unitProof_C2c : UNIT_C2c := by
  intro B W _ M _ _ cs χ e N Y hN hY γ hγN y hy hg
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  obtain ⟨ε, hε, hnear⟩ := near_on χ e N hN.1 γ y hγN hg
  have hRo : G5.Ro χ e y = {γ} := hg
  have hγRo : γ ∈ G5.Ro χ e y := by rw [hRo]; exact Set.mem_singleton γ
  have hfy : E1.formP M γ y = 0 := hγRo.2.1
  obtain ⟨z0, hz0Y, hz0⟩ := hy ε hε
  have hf0 : E1.formP M γ z0 ≠ 0 := fun h => hyp.2.1 z0 hz0Y ((hnear z0 hz0).2 h)
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * E1.formP M γ z0 := by
    rcases lt_or_gt_of_ne hf0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- the half box on the side of `z0` lies in `Y`
  have hhalf : ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → 0 < s * E1.formP M γ x → x ∈ Y := by
    intro x hx hsx
    apply hyp.2.2.2.2.2.2.2.2 z0 x hz0Y
    intro p q hp hq hpq hon
    have h0 := (hnear _ (box_comb z0 x y ε p q hp hq hpq hz0 hx)).1 hon
    rw [formP_comb2] at h0
    have h1 : p * (s * E1.formP M γ z0) + q * (s * E1.formP M γ x) = 0 := by
      linear_combination s * h0
    rcases hp.lt_or_eq with hp' | hp'
    · nlinarith [mul_pos hp' hs0, mul_nonneg hq hsx.le]
    · have hq1 : q = 1 := by linarith
      rw [← hp', hq1] at h1
      linarith
  -- the sign `s` holds on all of `Y`
  have hsign : ∀ z ∈ Y, 0 < s * E1.formP M γ z := by
    intro z hz
    by_contra hneg
    push_neg at hneg
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = s * E1.formP M γ z0 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -(s * E1.formP M γ z) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hb]; linarith
    have ha0 : 0 < a := by rw [ha]; exact hs0
    have hab : 0 < a + b := by linarith
    have hl0 : 0 ≤ b / (a + b) := div_nonneg hb0 hab.le
    have hl1 : 0 ≤ 1 - b / (a + b) := by
      rw [sub_nonneg, div_le_one hab]
      linarith
    have hw := hyp.2.2.2.1 z0 hz0Y z hz (b / (a + b)) (1 - b / (a + b)) hl0 hl1 (by ring)
    have hl : b / (a + b) * (a + b) = b := div_mul_cancel₀ b hab.ne'
    have hsw : s * E1.formP M γ ((b / (a + b)) • z0 + (1 - b / (a + b)) • z) = 0 := by
      rw [formP_comb2]
      linear_combination hl - (b / (a + b)) * ha + (1 - b / (a + b)) * hb
    have hfw : E1.formP M γ ((b / (a + b)) • z0 + (1 - b / (a + b)) • z) = 0 := by
      rcases mul_eq_zero.mp hsw with h | h
      · exact absurd h hs_ne
      · exact h
    generalize (b / (a + b)) • z0 + (1 - b / (a + b)) • z = w at hw hfw
    obtain ⟨t, ht, htb⟩ := small w ε hε
    have htw := hyp.2.2.2.2.1 _ hw t ht
    have hpt := hyp.2.2.2.2.2.1 _ htw y hy
    have hbox' : ∀ i : B, |(t • w + y) i - y i| < ε := by
      intro i
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_right]
      exact htb i
    have hf' : E1.formP M γ (t • w + y) = 0 := by
      have hl2 : E1.formP M γ (t • w + y) = t * E1.formP M γ w + E1.formP M γ y := by
        unfold E1.formP
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      rw [hl2, hfw, hfy]
      ring
    exact hyp.2.1 _ hpt ((hnear _ hbox').2 hf')
  refine ⟨⟨ε, hε, hnear⟩, ⟨s, hs, hsign, ε, hε, hhalf⟩, ?_⟩
  rcases hs with h1 | h1
  · left
    refine ⟨hγN, ⟨y, hy, hg⟩, fun z hz => ?_⟩
    have := hsign z hz
    rw [h1, one_mul] at this
    exact this
  · right
    refine ⟨hγN, ⟨y, hy, hg⟩, fun z hz => ?_⟩
    have := hsign z hz
    rw [h1] at this
    linarith

end C2c

namespace C2u

open F26

theorem formP_lin_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (δ δ' z : B →₀ ℝ) (c c' : ℝ) :
    E1.formP M (c' • δ - c • δ') z = c' * E1.formP M δ z - c * E1.formP M δ' z := by
  unfold E1.formP
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem formP_pos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (u : B →₀ ℝ) (hu : u ≠ 0) : 0 < E1.formP M u u := by
  have h := F26.Glue.geometricForm_pos cs u hu
  have h2 : (0 : ℝ) < F16.CoxeterMatrix.geometricForm M u u := h
  unfold E1.formP
  linarith

/-- Part (d), the core: a point satisfying the strict system of `N⁺(Y)`, `N⁻(Y)` lies in `Cl Y`. -/
def UNIT_C2u : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    ∀ y : B →₀ ℝ, (∀ γ ∈ C2.NPlus χ e N Y, 0 < E1.formP M γ y) →
      (∀ γ ∈ C2.NMinus χ e N Y, E1.formP M γ y < 0) → y ∈ C2.Cl Y

theorem unitProof_C2u : UNIT_C2u := by
  classical
  intro B W _ M _ _ cs χ e N Y hN hY y hyP hyM
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  have hcc := C2c.unitProof_C2c B W M cs χ e N Y hN hY
  obtain ⟨x0, hx0, hYdef⟩ := hY
  obtain ⟨hKo, -⟩ := C1.unitProof_C1 B W M cs χ e N hN x0 hx0
  have hmemY : ∀ z : B →₀ ℝ, z ∈ Y ↔ (z : B → ℝ) ∈ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x0 : B → ℝ) := by
    intro z; rw [hYdef]; exact Iff.rfl
  -- the finite set of directions to avoid
  let Fp : Finset (B →₀ ℝ) := (C2a.finite_pos cs).toFinset
  let G : Finset (B →₀ ℝ) := (Fp ∪ (Fp ×ˢ Fp).image
    (fun d => E1.formP M d.2 y • d.1 - E1.formP M d.1 y • d.2)).filter (fun g => g ≠ 0)
  obtain ⟨v, -, hv⟩ := C2g.gp_dir (M := M) ⊤ G (fun g hg => ⟨g, Submodule.mem_top,
    (formP_pos cs g (Finset.mem_filter.mp hg).2).ne'⟩)
  obtain ⟨z, hzY⟩ := hyp.1
  obtain ⟨ρ, hρ, hρY⟩ := hyp.2.2.1 z hzY
  obtain ⟨s, -, hsbox, hsoff⟩ := C2g.gp_point z v G hv ρ hρ
  have hz0Y : z + s • v ∈ Y := hρY _ hsbox
  generalize z + s • v = z0 at hz0Y hsoff
  have hpos0 : ∀ δ ∈ positiveRoots cs, E1.formP M δ z0 ≠ 0 := by
    intro δ hδ
    apply hsoff
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hδ), F26.Glue.root_ne_zero cs hδ.1⟩
  have hpair : ∀ δ ∈ positiveRoots cs, ∀ δ' ∈ positiveRoots cs,
      E1.formP M (E1.formP M δ' y • δ - E1.formP M δ y • δ') z0 = 0 →
        E1.formP M δ' y • δ - E1.formP M δ y • δ' = 0 := by
    intro δ hδ δ' hδ' h0
    by_contra hne
    apply hsoff _ _ h0
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(δ, δ'), ?_, rfl⟩), hne⟩
    exact Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).2 hδ, (Set.Finite.mem_toFinset _).2 hδ'⟩
  -- the local claim: a point of `[z0, y)` in `Cl Y` is in `Y`
  have hlocal : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → (1 - θ) • z0 + θ • y ∈ C2.Cl Y →
      (1 - θ) • z0 + θ • y ∈ Y := by
    intro θ hθ0 hθ1 hcl
    by_contra hpY
    have hon := hyp.2.2.2.2.2.2.1 _ hcl hpY
    obtain ⟨δ, hδN, hδRo⟩ := (C2r.on_iff χ e N hN.1 _).1 hon
    have hδp : δ ∈ positiveRoots cs := hN.1 hδN
    have hgen : C2.IsGeneric χ e δ ((1 - θ) • z0 + θ • y) := by
      unfold C2.IsGeneric
      ext δ'
      constructor
      · intro hδ'
        rw [Set.mem_singleton_iff]
        by_contra hne
        have h1 : (1 - θ) * E1.formP M δ z0 + θ * E1.formP M δ y = 0 := by
          rw [← C2c.formP_comb2]; exact hδRo.2.1
        have h2 : (1 - θ) * E1.formP M δ' z0 + θ * E1.formP M δ' y = 0 := by
          rw [← C2c.formP_comb2]; exact hδ'.2.1
        have h3 : (1 - θ) * (E1.formP M δ' y * E1.formP M δ z0 - E1.formP M δ y * E1.formP M δ' z0) = 0 := by
          linear_combination E1.formP M δ' y * h1 - E1.formP M δ y * h2
        have h4 : E1.formP M δ' y * E1.formP M δ z0 - E1.formP M δ y * E1.formP M δ' z0 = 0 := by
          rcases mul_eq_zero.mp h3 with h | h
          · exact absurd h (by linarith)
          · exact h
        have hg0 := hpair δ hδp δ' hδ'.1 (by rw [formP_lin_left]; exact h4)
        have hgeq : E1.formP M δ' y • δ = E1.formP M δ y • δ' := sub_eq_zero.mp hg0
        by_cases hc : E1.formP M δ y = 0
        · rw [hc, zero_smul, smul_eq_zero] at hgeq
          rcases hgeq with hc' | hδ0
          · rw [hc, mul_zero, add_zero] at h1
            rcases mul_eq_zero.mp h1 with h | h
            · exact absurd h (by linarith)
            · exact hpos0 δ hδp h
          · exact F26.Glue.root_ne_zero cs hδp.1 hδ0
        · apply C2a.not_prop δ δ' hδp hδ'.1 hne (E1.formP M δ' y / E1.formP M δ y)
          rw [div_eq_inv_mul, ← smul_smul, hgeq, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · intro h
        rw [Set.mem_singleton_iff] at h
        rw [h]
        exact hδRo
    have hPM := (hcc δ hδN _ hcl hgen).2.2
    have hf0 : (1 - θ) * E1.formP M δ z0 + θ * E1.formP M δ y = 0 := by
      rw [← C2c.formP_comb2]; exact hδRo.2.1
    have h1θ : 0 < 1 - θ := by linarith
    rcases hPM with hP | hM
    · have ha := hP.2.2 z0 hz0Y
      have hc := hyP δ hP
      nlinarith [mul_pos h1θ ha, mul_nonneg hθ0 hc.le]
    · have ha := hM.2.2 z0 hz0Y
      have hc := hyM δ hM
      nlinarith [mul_pos h1θ (neg_pos.mpr ha), mul_nonneg hθ0 (neg_pos.mpr hc).le]
  -- connectedness of `[z0, y)`
  let φ : ℝ → (B → ℝ) := fun θ => (1 - θ) • (z0 : B → ℝ) + θ • (y : B → ℝ)
  have hφ : ∀ θ : ℝ, φ θ = (((1 - θ) • z0 + θ • y : B →₀ ℝ) : B → ℝ) := by
    intro θ
    simp only [φ, Finsupp.coe_add, Finsupp.coe_smul]
  have hφc : Continuous φ := by
    apply Continuous.add
    · exact (continuous_const.sub continuous_id).smul continuous_const
    · exact continuous_id.smul continuous_const
  have hpre : IsPreconnected (φ '' Set.Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image _ hφc.continuousOn
  have hsub : φ '' Set.Ico (0 : ℝ) 1 ⊆ connectedComponentIn
      ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x0 : B → ℝ) := by
    apply hpre.subset_of_closure_inter_subset hKo
    · refine ⟨φ 0, ⟨0, ⟨le_refl _, by norm_num⟩, rfl⟩, ?_⟩
      rw [hφ, sub_zero, one_smul, zero_smul, add_zero]
      exact (hmemY z0).1 hz0Y
    · rintro b ⟨hbcl, θ, ⟨hθ0, hθ1⟩, rfl⟩
      rw [hφ]
      apply (hmemY _).1
      apply hlocal θ hθ0 hθ1
      intro ε hε
      obtain ⟨b', hb'K, hdist⟩ := Metric.mem_closure_iff.mp hbcl ε hε
      obtain ⟨z', -, rfl⟩ := connectedComponentIn_subset _ _ hb'K
      refine ⟨z', (hmemY z').2 hb'K, fun i => ?_⟩
      rw [hφ, dist_pi_lt_iff hε] at hdist
      have := hdist i
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this
  -- `y` is a limit of points of `[z0, y)`
  intro ε hε
  obtain ⟨τ, hτ, hτb⟩ := C2c.small (z0 - y) ε hε
  refine ⟨(1 - (1 - min τ (1 / 2))) • z0 + (1 - min τ (1 / 2)) • y, ?_, fun i => ?_⟩
  · have hm : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
    have hm2 : min τ (1 / 2) ≤ 1 / 2 := min_le_right _ _
    apply (hmemY _).2
    rw [← hφ]
    exact hsub ⟨1 - min τ (1 / 2), ⟨by linarith, by linarith⟩, rfl⟩
  · have hm : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
    have e1 : ((1 - (1 - min τ (1 / 2))) • z0 + (1 - min τ (1 / 2)) • y) i - y i =
        min τ (1 / 2) * (z0 - y) i := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
      ring
    rw [e1, abs_mul, abs_of_pos hm]
    have h1 := hτb i
    rw [abs_mul, abs_of_pos hτ] at h1
    have h2 : min τ (1 / 2) * |(z0 - y) i| ≤ τ * |(z0 - y) i| :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    linarith

end C2u

namespace C2d

open F26

/-- Part (d), first and second claims: `Y` is given by the strict and `Cl Y` by the weak inequalities of
`N⁺(Y)` and `N⁻(Y)`. -/
def UNIT_C2d : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ y : B →₀ ℝ, y ∈ Y ↔
      (∀ γ ∈ C2.NPlus χ e N Y, 0 < E1.formP M γ y) ∧ ∀ γ ∈ C2.NMinus χ e N Y, E1.formP M γ y < 0) ∧
    (∀ y : B →₀ ℝ, y ∈ C2.Cl Y ↔
      (∀ γ ∈ C2.NPlus χ e N Y, 0 ≤ E1.formP M γ y) ∧ ∀ γ ∈ C2.NMinus χ e N Y, E1.formP M γ y ≤ 0)

theorem formP_add {B : Type} [Fintype B] {M : CoxeterMatrix B} (γ x z : B →₀ ℝ) (t : ℝ) :
    E1.formP M γ (t • x + z) = t * E1.formP M γ x + E1.formP M γ z := by
  unfold E1.formP
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem unitProof_C2d : UNIT_C2d := by
  classical
  intro B W _ M _ _ cs χ e N Y hN hY
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  have hu := C2u.unitProof_C2u B W M cs χ e N Y hN hY
  obtain ⟨z0, hz0⟩ := hyp.1
  have hd1 : ∀ y : B →₀ ℝ, y ∈ Y ↔
      (∀ γ ∈ C2.NPlus χ e N Y, 0 < E1.formP M γ y) ∧ ∀ γ ∈ C2.NMinus χ e N Y, E1.formP M γ y < 0 := by
    intro y
    constructor
    · intro hy
      exact ⟨fun γ hγ => hγ.2.2 y hy, fun γ hγ => hγ.2.2 y hy⟩
    · rintro ⟨hP, hM⟩
      let F : Finset (B →₀ ℝ) := (C2a.finite_pos cs).toFinset.filter
        (fun γ => γ ∈ C2.NPlus χ e N Y ∪ C2.NMinus χ e N Y)
      obtain ⟨m, hm, hmF⟩ := HXG4cAux.pos_min F (fun γ => E1.formP M γ y / E1.formP M γ z0) (by
        intro γ hγ
        rw [Finset.mem_filter] at hγ
        rcases hγ.2 with h | h
        · exact div_pos (hP γ h) (h.2.2 z0 hz0)
        · exact div_pos_of_neg_of_neg (hM γ h) (h.2.2 z0 hz0))
      have hmem : ∀ γ ∈ C2.NPlus χ e N Y ∪ C2.NMinus χ e N Y, γ ∈ F := by
        intro γ hγ
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        refine ⟨?_, hγ⟩
        rcases hγ with h | h
        · exact hN.1 h.1
        · exact hN.1 h.1
      have hw : y + m • (y - z0) ∈ C2.Cl Y := by
        apply hu
        · intro γ hγ
          have h1 := hmF γ (hmem γ (Or.inl hγ))
          have ha := hγ.2.2 z0 hz0
          have hb := hP γ hγ
          rw [lt_div_iff₀ ha] at h1
          have e1 : E1.formP M γ (y + m • (y - z0)) =
              (1 + m) * E1.formP M γ y - m * E1.formP M γ z0 := by
            unfold E1.formP
            simp only [map_add, map_sub, map_smul, smul_eq_mul]
            ring
          rw [e1]
          nlinarith
        · intro γ hγ
          have h1 := hmF γ (hmem γ (Or.inr hγ))
          have ha := hγ.2.2 z0 hz0
          have hb := hM γ hγ
          rw [lt_div_iff_of_neg ha] at h1
          have e1 : E1.formP M γ (y + m • (y - z0)) =
              (1 + m) * E1.formP M γ y - m * E1.formP M γ z0 := by
            unfold E1.formP
            simp only [map_add, map_sub, map_smul, smul_eq_mul]
            ring
          rw [e1]
          nlinarith
      have hsum := hyp.2.2.2.2.2.1 _ (hyp.2.2.2.2.1 z0 hz0 m hm) _ hw
      have heq : m • z0 + (y + m • (y - z0)) = (1 + m) • y := by
        rw [add_smul, one_smul, smul_sub]
        abel
      rw [heq] at hsum
      have hfin := hyp.2.2.2.2.1 _ hsum (1 / (1 + m)) (by positivity)
      rwa [smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul] at hfin
  refine ⟨hd1, fun y => ⟨fun hy => ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩, fun ⟨hP, hM⟩ => ?_⟩⟩
  · by_contra hneg
    push_neg at hneg
    have ha := hγ.2.2 z0 hz0
    have ht : 0 < -E1.formP M γ y / E1.formP M γ z0 := div_pos (by linarith) ha
    have hp := hyp.2.2.2.2.2.1 _ (hyp.2.2.2.2.1 z0 hz0 _ ht) y hy
    have h1 := hγ.2.2 _ hp
    rw [formP_add, div_mul_cancel₀ _ ha.ne'] at h1
    linarith
  · by_contra hneg
    push_neg at hneg
    have ha := hγ.2.2 z0 hz0
    have ht : 0 < -E1.formP M γ y / E1.formP M γ z0 := div_pos_of_neg_of_neg (by linarith) ha
    have hp := hyp.2.2.2.2.2.1 _ (hyp.2.2.2.2.1 z0 hz0 _ ht) y hy
    have h1 := hγ.2.2 _ hp
    rw [formP_add, div_mul_cancel₀ _ ha.ne] at h1
    linarith
  · intro ε hε
    obtain ⟨t, ht, htb⟩ := C2c.small z0 ε hε
    refine ⟨t • z0 + y, (hd1 _).2 ⟨fun γ hγ => ?_, fun γ hγ => ?_⟩, fun i => ?_⟩
    · rw [formP_add]
      have := mul_pos ht (hγ.2.2 z0 hz0)
      linarith [hP γ hγ]
    · rw [formP_add]
      have := mul_neg_of_pos_of_neg ht (hγ.2.2 z0 hz0)
      linarith [hM γ hγ]
    · rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_right]
      exact htb i

end C2d

namespace C2f

open F26

theorem cl_conv {B : Type} (Y : Set (B →₀ ℝ))
    (hconv : ∀ y ∈ Y, ∀ z ∈ Y, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p • y + q • z ∈ Y)
    (a b : B →₀ ℝ) (ha : a ∈ C2.Cl Y) (hb : b ∈ C2.Cl Y) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : p • a + q • b ∈ C2.Cl Y := by
  intro ε hε
  obtain ⟨a', ha'Y, ha'⟩ := ha ε hε
  obtain ⟨b', hb'Y, hb'⟩ := hb ε hε
  refine ⟨p • a' + q • b', hconv a' ha'Y b' hb'Y p q hp hq hpq, fun i => ?_⟩
  have e1 : (p • a' + q • b') i - (p • a + q • b) i = p * (a' i - a i) + q * (b' i - b i) := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  rw [e1]
  have hm := max_lt (ha' i) (hb' i)
  have hpm : p * max |a' i - a i| |b' i - b i| + q * max |a' i - a i| |b' i - b i| =
      max |a' i - a i| |b' i - b i| := by rw [← add_mul, hpq, one_mul]
  have a1 : |p * (a' i - a i) + q * (b' i - b i)| ≤ p * |a' i - a i| + q * |b' i - b i| := by
    calc _ ≤ |p * (a' i - a i)| + |q * (b' i - b i)| := abs_add_le _ _
      _ = p * |a' i - a i| + q * |b' i - b i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left |a' i - a i| |b' i - b i|) hp,
    mul_le_mul_of_nonneg_left (le_max_right |a' i - a i| |b' i - b i|) hq]

/-- Part (d), third claim: on the hyperplane of `γ ∈ N⁺(Y) ∪ N⁻(Y)`, `Cl Y` lies in `Σ_γ`. -/
def UNIT_C2f : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)),
    C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
    (∀ x ∈ C2.Cl Y, ∀ γ ∈ C2.NPlus χ e N Y ∪ C2.NMinus χ e N Y, E1.formP M γ x = 0 → γ ∈ G5.Ro χ e x)

theorem unitProof_C2f : UNIT_C2f := by
  classical
  intro B W _ M _ _ cs χ e N Y hN hY x hx γ hγ hfx
  have hyp := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  have hcc := C2c.unitProof_C2c B W M cs χ e N Y hN hY
  obtain ⟨hγN, y0, hy0, hg⟩ : γ ∈ N ∧ ∃ y ∈ C2.Cl Y, C2.IsGeneric χ e γ y := by
    rcases hγ with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.1, h.2.1⟩
  have hγp : γ ∈ positiveRoots cs := hN.1 hγN
  have hγ0 : γ ≠ 0 := F26.Glue.root_ne_zero cs hγp.1
  have hγγ := C2u.formP_pos cs γ hγ0
  have hRo : G5.Ro χ e y0 = {γ} := hg
  have hγRo : γ ∈ G5.Ro χ e y0 := by rw [hRo]; exact Set.mem_singleton γ
  obtain ⟨-, ⟨s, hs, hsign, ε0, hε0, hhalf⟩, -⟩ := hcc γ hγN y0 hy0 hg
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let F : Finset (B →₀ ℝ) := (C2a.finite_pos cs).toFinset.filter (fun δ => δ ≠ γ)
  have hF : ∀ f ∈ F, ∀ c : ℝ, f ≠ c • γ := by
    intro f hf
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hf
    exact C2a.not_prop γ f hγp hf.1 hf.2
  obtain ⟨y', hy'γ, hy'box, hy'off⟩ := C2g.unitProof_C2g B W M cs γ hγ0 F hF y0 (ε0 / 2) (by linarith)
  have hy'H : E1.formP M γ y' = 0 := by rw [hy'γ]; exact hγRo.2.1
  -- `y'` is in `Cl Y`
  have hy'cl : y' ∈ C2.Cl Y := by
    intro ε' hε'
    obtain ⟨τ, hτ, hτb⟩ := C2c.small (s • γ) (min ε' (ε0 / 2)) (lt_min hε' (by linarith))
    have hpY : τ • (s • γ) + y' ∈ Y := by
      apply hhalf
      · intro i
        rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have h1 := hτb i
        have h2 := hy'box i
        have h3 : |τ * (s • γ) i + y' i - y0 i| ≤ |τ * (s • γ) i| + |y' i - y0 i| := by
          rw [add_sub_assoc]
          exact abs_add_le _ _
        have h4 : |τ * (s • γ) i| < ε0 / 2 := lt_of_lt_of_le h1 (min_le_right _ _)
        linarith
      · rw [C2d.formP_add, hy'H, add_zero]
        have e1 : E1.formP M γ (s • γ) = s * E1.formP M γ γ := C2y.formP_smul_right γ γ s
        rw [e1]
        have : s * (τ * (s * E1.formP M γ γ)) = τ * E1.formP M γ γ * (s * s) := by ring
        rw [this, hss, mul_one]
        exact mul_pos hτ hγγ
    refine ⟨τ • (s • γ) + y', hpY, fun i => ?_⟩
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_sub_cancel_right]
    exact lt_of_lt_of_le (hτb i) (min_le_left _ _)
  -- `x ∈ Σ_γ`
  refine ⟨hγp, hfx, fun Ψ hΨ hn β hβ => ?_⟩
  by_contra hB
  push_neg at hB
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθT⟩ := (Set.Ioo_infinite (show |E1.formP M β y'| /
      (E1.formP M β x + |E1.formP M β y'|) < 1 by
        rw [div_lt_one (by positivity)]
        linarith)).exists_notMem_finset
    (F.image (fun δ => E1.formP M δ y' / (E1.formP M δ y' - E1.formP M δ x)))
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ1.le
  have hq := cl_conv Y hyp.2.2.2.1 y' x hy'cl hx (1 - θ) θ (by linarith) hθ0 (by ring)
  have hqH : E1.formP M γ ((1 - θ) • y' + θ • x) = 0 := by
    rw [C2c.formP_comb2, hy'H, hfx]
    ring
  have hqY : (1 - θ) • y' + θ • x ∉ Y := by
    intro h
    have := hsign _ h
    rw [hqH, mul_zero] at this
    exact lt_irrefl 0 this
  have hon := hyp.2.2.2.2.2.2.1 _ hq hqY
  obtain ⟨δ, hδN, hδRo⟩ := (C2r.on_iff χ e N hN.1 _).1 hon
  by_cases hδγ : δ = γ
  · rw [hδγ] at hδRo
    have h1 := hδRo.2.2 Ψ hΨ hn β hβ
    rw [C2c.formP_comb2] at h1
    have h2 : |E1.formP M β y'| < θ * (E1.formP M β x + |E1.formP M β y'|) := by
      rwa [div_lt_iff₀ (by positivity)] at hθ1
    have h3 : -|E1.formP M β y'| ≤ E1.formP M β y' := neg_abs_le _
    nlinarith
  · apply hθT
    have hδF : δ ∈ F := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hN.1 hδN, hδγ⟩
    refine Finset.mem_image.mpr ⟨δ, hδF, ?_⟩
    have ha := hy'off δ hδF
    have h1 := hδRo.2.1
    rw [C2c.formP_comb2] at h1
    have hac : E1.formP M δ y' - E1.formP M δ x ≠ 0 := by
      intro h0
      apply ha
      nlinarith
    rw [div_eq_iff hac]
    linarith

end C2f

theorem C2.unitProof_C2 : C2.UNIT_C2 := by
  intro B W _ M _ _ cs χ e N Y hN hY
  have hy := C2y.unitProof_C2y B W M cs χ e N Y hN hY
  have hd := C2d.unitProof_C2d B W M cs χ e N Y hN hY
  exact ⟨C2n.unitProof_C2n B W M cs χ e, C2a.unitProof_C2a B W M cs χ e,
    hy.2.2.2.2.1, (C2r.unitProof_C2r B W M cs χ e N Y hN hY).2,
    C2k.unitProof_C2k B W M cs χ e N Y hN hY, hy.2.2.2.2.2.1, hy.2.2.2.2.2.2.1,
    C2c.unitProof_C2c B W M cs χ e N Y hN hY, hd.1, hd.2,
    C2f.unitProof_C2f B W M cs χ e N Y hN hY,
    C2e.unitProof_C2e B W M cs χ e N Y hN hY, hy.2.2.2.2.2.2.2.1⟩
