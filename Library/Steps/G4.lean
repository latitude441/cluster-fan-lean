/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G3
public import Library.Steps.G2
public import Library.Steps.E1
public import Library.Steps.F1c
public import Library.Steps.G1
public import Library.Steps.G3w
public import Library.Steps.V3
public import Library.Steps.F2a
public import Library.Steps.F2bc
public import Library.Steps.Lyr
public import Library.Steps.W4e
public import Library.Steps.W4c
public import Library.Steps.W4b
public import Library.Steps.E5
public import Library.Steps.G3c3
public import Library.Steps.G3c1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G4

open F26

/-- `cone(S)`: -/
def LamCone {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {y | ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 ≤ t b) ∧ y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b}

/-- `S = S(y)`: -/
def IsCarrier {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)) : Prop :=
  S ∈ F16.gammaC (Glue.toF16 χ) ∧
    ∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b

/--
(1) For every `y` and its face `S = S(y)`: `γ ∈ Φ_S` iff `y ∈ Σ_γ`.
(2) `Σ_γ` is the union of the cones `cone(S)` over the cluster faces `S` with `γ ∈ Φ_S`.
(3) `Σ_γ` is the closure of a non-empty convex set `C` that is open in the hyperplane `H = {x : (γ, x) = 0}`.
"Open in `H`" and "closure" are written with coordinates (the space `B →₀ ℝ` carries no topology instance): every
`x ∈ C` has an `ε > 0` such that every `x' ∈ H` with `|x'_i - x_i| < ε` for all `i` is in `C`; and `y` is in the
closure of `C` iff for every `ε > 0` some `x ∈ C` has `|x_i - y_i| < ε` for all `i`. -/
def UNIT_G4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        (∀ (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), IsCarrier χ e y S →
          (γ ∈ G3.PhiS χ e S ↔ y ∈ G2.Wall χ e γ)) ∧
        (∀ y : B →₀ ℝ, y ∈ G2.Wall χ e γ ↔
          ∃ S ∈ F16.gammaC (Glue.toF16 χ), γ ∈ G3.PhiS χ e S ∧ y ∈ LamCone χ e S) ∧
        (∃ C : Set (B →₀ ℝ), C.Nonempty ∧
          (∀ x ∈ C, ∀ x' ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • x + (1 - s) • x' ∈ C) ∧
          (∀ x ∈ C, E1.formP M γ x = 0) ∧
          (∀ x ∈ C, ∃ ε : ℝ, 0 < ε ∧ ∀ x' : B →₀ ℝ, E1.formP M γ x' = 0 →
            (∀ i : B, |x' i - x i| < ε) → x' ∈ C) ∧
          (∀ y : B →₀ ℝ, y ∈ G2.Wall χ e γ ↔ ∀ ε : ℝ, 0 < ε → ∃ x ∈ C, ∀ i : B, |x i - y i| < ε))

end G4

namespace G4c

open F26

/-- The open part `Σ_γ^∘` of the wall (paper proof of Theorem 6.4, step 2): the `x` with `(γ, x) = 0` and
`(β₁, x) < 0` for every plane `Ψ` in which `γ` is non-basic, `β₁` its first basic root. -/
def Op {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {x | E1.formP M γ x = 0 ∧ ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → G1.IsNonBasic cs Ψ γ →
        ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ x < 0}

/-- `Σ_γ^∘` is convex, open in the hyperplane `H` of `γ`
(coordinate form), and, when it is not empty, `Σ_γ` is its closure (coordinate form). -/
def UNIT_G4c : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        (∀ x ∈ Op χ e γ, ∀ x' ∈ Op χ e γ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • x + (1 - s) • x' ∈ Op χ e γ) ∧
        (∀ x ∈ Op χ e γ, ∃ ε : ℝ, 0 < ε ∧ ∀ x' : B →₀ ℝ, E1.formP M γ x' = 0 →
          (∀ i : B, |x' i - x i| < ε) → x' ∈ Op χ e γ) ∧
        ((Op χ e γ).Nonempty → ∀ y : B →₀ ℝ, y ∈ G2.Wall χ e γ ↔
          ∀ ε : ℝ, 0 < ε → ∃ x ∈ Op χ e γ, ∀ i : B, |x i - y i| < ε)

end G4c

namespace HXG4cAux

theorem formP_comb {B : Type} [Fintype B] {M : CoxeterMatrix B} (β x x' : B →₀ ℝ) (s : ℝ) :
    E1.formP M β (s • x + (1 - s) • x') = s * E1.formP M β x + (1 - s) * E1.formP M β x' := by
  unfold E1.formP
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem near {B : Type} [Fintype B] {M : CoxeterMatrix B} (β x y : B →₀ ℝ) (ε : ℝ)
    (h : ∀ i : B, |x i - y i| < ε) :
    |E1.formP M β x - E1.formP M β y| ≤ ε * ∑ l, |E1.formP M β (F16.simpleRoot l)| := by
  rw [HXE1Aux.expandR β x, HXE1Aux.expandR β y, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h l).le (abs_nonneg _)

theorem roots_fin {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) : (F16.roots cs).Finite := by
  have h : Set.Finite (Set.range (fun p : W × B =>
      F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2))) := Set.finite_range _
  refine h.subset ?_
  rintro β ⟨w, j, h⟩
  exact ⟨(w, j), h⟩

theorem pos_min {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε < f a := by
  have hD : 0 ≤ ∑ a ∈ s, 1 / f a := Finset.sum_nonneg fun a ha => (one_div_pos.2 (hf a ha)).le
  refine ⟨1 / (1 + ∑ a ∈ s, 1 / f a), by positivity, fun a ha => ?_⟩
  have h1 : 1 / f a ≤ ∑ a ∈ s, 1 / f a :=
    Finset.single_le_sum (f := fun a => 1 / f a) (fun b hb => (one_div_pos.2 (hf b hb)).le) ha
  have hfa := hf a ha
  rw [div_le_iff₀ hfa] at h1
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

end HXG4cAux

open F26 in
theorem G4c.unitProof_G4c : G4c.UNIT_G4c := by
  intro B W _ M _ _ cs χ e γ hγ
  have hroot : ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → ∀ β₁, G2.IsFirst χ e Ψ β₁ →
      β₁ ∈ F16.roots cs := by
    intro Ψ hΨ β₁ hf
    obtain ⟨U, -, -, rfl⟩ := hΨ
    exact hf.1.1.1
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx0, hx⟩ x' ⟨hx0', hx'⟩ s hs hs1
    refine ⟨?_, fun Ψ hΨ hnb β₁ hf => ?_⟩
    · rw [HXG4cAux.formP_comb, hx0, hx0']; ring
    · rw [HXG4cAux.formP_comb]
      have ha := hx Ψ hΨ hnb β₁ hf
      have ha' := hx' Ψ hΨ hnb β₁ hf
      nlinarith [mul_nonneg hs (sub_nonneg.2 (le_max_left (E1.formP M β₁ x) (E1.formP M β₁ x'))),
        mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 (le_max_right (E1.formP M β₁ x) (E1.formP M β₁ x'))),
        max_lt ha ha']
  · rintro x ⟨hx0, hx⟩
    classical
    have hPf : Set.Finite {β : B →₀ ℝ | ∃ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧ G1.IsNonBasic cs Ψ γ ∧
        G2.IsFirst χ e Ψ β} :=
      (HXG4cAux.roots_fin cs).subset (by rintro β ⟨Ψ, hΨ, -, hf⟩; exact hroot Ψ hΨ β hf)
    obtain ⟨ε, hε, hεf⟩ := HXG4cAux.pos_min hPf.toFinset
      (fun β => -E1.formP M β x / (∑ l, |E1.formP M β (F16.simpleRoot l)| + 1)) (by
        intro β hβ
        obtain ⟨Ψ, hΨ, hnb, hf⟩ := hPf.mem_toFinset.1 hβ
        have := hx Ψ hΨ hnb β hf
        have hK : 0 ≤ ∑ l, |E1.formP M β (F16.simpleRoot l)| := Finset.sum_nonneg fun l _ => abs_nonneg _
        exact div_pos (by linarith) (by linarith))
    refine ⟨ε, hε, fun x' hx'0 hx'i => ⟨hx'0, fun Ψ hΨ hnb β₁ hf => ?_⟩⟩
    have hmem : β₁ ∈ hPf.toFinset := hPf.mem_toFinset.2 ⟨Ψ, hΨ, hnb, hf⟩
    have h1 := hεf β₁ hmem
    have h2 := HXG4cAux.near (M := M) β₁ x' x ε hx'i
    have hxb := hx Ψ hΨ hnb β₁ hf
    have hK : 0 ≤ ∑ l, |E1.formP M β₁ (F16.simpleRoot l)| := Finset.sum_nonneg fun l _ => abs_nonneg _
    rw [lt_div_iff₀ (by linarith)] at h1
    have h3 := (abs_le.1 h2).2
    nlinarith
  · rintro ⟨x₀, hx₀0, hx₀⟩ y
    constructor
    · rintro ⟨hy0, hy⟩ ε hε
      have hD : 0 ≤ ∑ i, |x₀ i - y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hs : 0 < ε / (ε + ∑ i, |x₀ i - y i| + 1) := div_pos hε (by linarith)
      have hs1 : ε / (ε + ∑ i, |x₀ i - y i| + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have he : ε / (ε + ∑ i, |x₀ i - y i| + 1) * ∑ i, |x₀ i - y i| < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith [mul_pos hε hε]
      refine ⟨(ε / (ε + ∑ i, |x₀ i - y i| + 1)) • x₀ + (1 - ε / (ε + ∑ i, |x₀ i - y i| + 1)) • y,
        ⟨?_, fun Ψ hΨ hnb β₁ hf => ?_⟩, fun i => ?_⟩
      · rw [HXG4cAux.formP_comb, hx₀0, hy0]; ring
      · rw [HXG4cAux.formP_comb]
        have h1 := hx₀ Ψ hΨ hnb β₁ hf
        have h2 := hy Ψ hΨ hnb β₁ hf
        nlinarith [mul_pos hs (neg_pos.2 h1), mul_nonneg (sub_nonneg.2 hs1.le) (neg_nonneg.2 h2)]
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have hi : |x₀ i - y i| ≤ ∑ i, |x₀ i - y i| :=
          Finset.single_le_sum (f := fun i => |x₀ i - y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
        calc |ε / (ε + ∑ i, |x₀ i - y i| + 1) * x₀ i + (1 - ε / (ε + ∑ i, |x₀ i - y i| + 1)) * y i - y i|
            = ε / (ε + ∑ i, |x₀ i - y i| + 1) * |x₀ i - y i| := by
              rw [show ε / (ε + ∑ i, |x₀ i - y i| + 1) * x₀ i + (1 - ε / (ε + ∑ i, |x₀ i - y i| + 1)) * y i - y i
                  = ε / (ε + ∑ i, |x₀ i - y i| + 1) * (x₀ i - y i) by ring, abs_mul, abs_of_pos hs]
          _ ≤ ε / (ε + ∑ i, |x₀ i - y i| + 1) * ∑ i, |x₀ i - y i| := mul_le_mul_of_nonneg_left hi hs.le
          _ < ε := he
    · intro hcl
      have hK : ∀ β : B →₀ ℝ, 0 ≤ ∑ l, |E1.formP M β (F16.simpleRoot l)| :=
        fun β => Finset.sum_nonneg fun l _ => abs_nonneg _
      refine ⟨?_, fun Ψ hΨ hnb β₁ hf => ?_⟩
      · by_contra hne
        have ha : 0 < |E1.formP M γ y| := abs_pos.2 hne
        obtain ⟨x, ⟨hx0, -⟩, hxi⟩ := hcl (|E1.formP M γ y| / (∑ l, |E1.formP M γ (F16.simpleRoot l)| + 1))
          (div_pos ha (by linarith [hK γ]))
        have h2 := HXG4cAux.near (M := M) γ x y _ hxi
        rw [hx0, zero_sub, abs_neg] at h2
        have h4 : |E1.formP M γ y| / (∑ l, |E1.formP M γ (F16.simpleRoot l)| + 1) *
            ∑ l, |E1.formP M γ (F16.simpleRoot l)| < |E1.formP M γ y| := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hK γ])]; nlinarith [hK γ]
        linarith
      · by_contra hne
        push_neg at hne
        obtain ⟨x, ⟨-, hx⟩, hxi⟩ := hcl (E1.formP M β₁ y / (∑ l, |E1.formP M β₁ (F16.simpleRoot l)| + 1))
          (div_pos hne (by linarith [hK β₁]))
        have h1 := hx Ψ hΨ hnb β₁ hf
        have h2 := HXG4cAux.near (M := M) β₁ x y _ hxi
        have h3 := (abs_le.1 h2).1
        have h4 : E1.formP M β₁ y / (∑ l, |E1.formP M β₁ (F16.simpleRoot l)| + 1) *
            ∑ l, |E1.formP M β₁ (F16.simpleRoot l)| < E1.formP M β₁ y := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hK β₁])]; nlinarith [hK β₁]
        linarith

namespace G4a

open F26

/-- for a positive root `γ` and a cluster
face `S` with `γ ∈ Φ_S`, the cone `cone(S)` lies in the wall `Σ_γ`. -/
def UNIT_G4a : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        ∀ S ∈ F16.gammaC (Glue.toF16 χ), γ ∈ G3.PhiS χ e S →
          ∀ y ∈ G4.LamCone χ e S, y ∈ G2.Wall χ e γ

end G4a

namespace HXG4aAux

open F26

theorem formP_sum {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (t : (B →₀ ℝ) → ℝ) (v : (B →₀ ℝ) → (B →₀ ℝ)) :
    E1.formP M β (∑ b ∈ S, t b • v b) = ∑ b ∈ S, t b * E1.formP M β (v b) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

open Classical in
theorem gamma_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) : S ⊆ F16.aPos cs := by
  unfold F16.gammaC at hS
  exact Finset.mem_powerset.1 (Finset.mem_of_mem_filter _ hS)

end HXG4aAux

open F26 in
theorem G4a.unitProof_G4a : G4a.UNIT_G4a := by
  intro B W _ M _ _ cs χ e γ hγ S hS hγS y hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hb : ∀ b ∈ S, E1.lamP (Glue.toF16 χ) e b ∈ G2.Wall χ e γ := fun b hbS =>
    G2.unitProof_G2 B W M cs χ e γ b hγ (HXG4aAux.gamma_sub (Glue.toF16 χ) hS hbS) (hγS.2 b hbS)
  refine ⟨?_, ?_⟩
  · rw [HXG4aAux.formP_sum]
    exact Finset.sum_eq_zero fun b hbS => by rw [(hb b hbS).1, mul_zero]
  · intro Ψ hΨ hnb β₁ hf
    rw [HXG4aAux.formP_sum]
    exact Finset.sum_nonpos fun b hbS => mul_nonpos_iff.2 (Or.inl ⟨ht b hbS, (hb b hbS).2 Ψ hΨ hnb β₁ hf⟩)

namespace G4b

open F26

/-- for a cluster face `R` with `n - 1` labels and
`γ ∈ Φ_R`, every `∑_{b ∈ R} t_b λ_b` with all `t_b > 0` lies in the open part `Σ_γ^∘`. -/
def UNIT_G4b : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        ∀ R ∈ F16.gammaC (Glue.toF16 χ), R.card + 1 = Fintype.card B → γ ∈ G3.PhiS χ e R →
          ∀ t : (B →₀ ℝ) → ℝ, (∀ b ∈ R, 0 < t b) →
            ∑ b ∈ R, t b • E1.lamP (Glue.toF16 χ) e b ∈ G4c.Op χ e γ

end G4b

namespace HXG4bAux

theorem formP_sum {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (t : (B →₀ ℝ) → ℝ) (v : (B →₀ ℝ) → (B →₀ ℝ)) :
    E1.formP M β (∑ b ∈ S, t b • v b) = ∑ b ∈ S, t b * E1.formP M β (v b) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

open Classical in
theorem gamma_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) : S ⊆ F16.aPos cs := by
  unfold F16.gammaC at hS
  exact Finset.mem_powerset.1 (Finset.mem_of_mem_filter _ hS)

end HXG4bAux

open F26 in
theorem G4b.unitProof_G4b : G4b.UNIT_G4b := by
  intro B W _ M _ _ cs χ e γ hγ R hR hcard hγR t ht
  have hb : ∀ b ∈ R, E1.lamP (Glue.toF16 χ) e b ∈ G2.Wall χ e γ := fun b hbR =>
    G2.unitProof_G2 B W M cs χ e γ b hγ (HXG4bAux.gamma_sub (Glue.toF16 χ) hR hbR) (hγR.2 b hbR)
  refine ⟨?_, fun Ψ hΨ hnb β₁ hf => ?_⟩
  · rw [HXG4bAux.formP_sum]
    exact Finset.sum_eq_zero fun b hbR => by rw [hγR.2 b hbR, mul_zero]
  · rw [HXG4bAux.formP_sum]
    have hle : ∀ b ∈ R, t b * E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) ≤ 0 := fun b hbR =>
      mul_nonpos_iff.2 (Or.inl ⟨(ht b hbR).le, (hb b hbR).2 Ψ hΨ hnb β₁ hf⟩)
    rcases (Finset.sum_nonpos hle).lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    have hz : ∀ b ∈ R, E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) = 0 := by
      intro b hbR
      have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 heq b hbR
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (ht b hbR).ne'
      · exact h
    -- β₁ is a root
    have hβroot : β₁ ∈ F16.roots cs := by
      obtain ⟨U, -, -, rfl⟩ := hΨ
      exact hf.1.1.1
    have hβPhi : β₁ ∈ G3.PhiS χ e R := ⟨hβroot, hz⟩
    -- span Φ_R has dimension 1
    have hF := F1C.unitProof_F1C B W M cs (Glue.toF16 χ) e R hR
    have hF' : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e R)) + R.card = Fintype.card B := hF
    have h1 : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e R)) = 1 := by omega
    have hγ0 : γ ≠ 0 := F16.Glue.root_ne_zero cs hγ.1
    have hle2 : Submodule.span ℝ {γ} ≤ Submodule.span ℝ (G3.PhiS χ e R) :=
      Submodule.span_mono (Set.singleton_subset_iff.2 hγR)
    have heq2 : Submodule.span ℝ {γ} = Submodule.span ℝ (G3.PhiS χ e R) :=
      Submodule.eq_of_le_of_finrank_eq hle2 (by rw [finrank_span_singleton hγ0, h1])
    have hβspan : β₁ ∈ Submodule.span ℝ {γ} := heq2 ▸ Submodule.subset_span hβPhi
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hβspan
    -- c ≥ 0
    have hγnn : ∀ i, 0 ≤ γ i := hγ.2
    have hβnn : ∀ i, 0 ≤ β₁ i := hf.1.2.1.2
    obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hγ0 (Finsupp.ext hcon)
    have hc0 : 0 ≤ c := by
      have h2 := hβnn i
      rw [← hc, Finsupp.smul_apply, smul_eq_mul] at h2
      have h3 : 0 < γ i := lt_of_le_of_ne (hγnn i) (Ne.symm hi)
      by_contra hneg
      push_neg at hneg
      nlinarith
    -- γ ≠ β₁
    have hne : γ ≠ β₁ := by
      rintro rfl
      exact hnb.2.2 hf.1
    -- β₁ = c γ contradicts β₁ basic
    apply hf.1.2.2
    refine ⟨{γ}, fun _ => c, ?_, ?_⟩
    · intro β hβ
      rw [Finset.mem_singleton] at hβ
      subst hβ
      exact ⟨hnb.1, hnb.2.1, hne, hc0⟩
    · rw [Finset.sum_singleton, hc]

namespace G4e1

/-- in a finite-dimensional real space `V`, let `v : ι → V` and let
`F` be a set of finite index sets, closed under subsets, with `v` independent on each member and positive
representations over members unique; let `C` be convex, let a member `T` with `|T| = dim V` have its open cone in `C`,
and let every member `S` with `|S| = dim V - 1` whose open cone meets `C` have the ridge property (next to
`S ∪ {b₀}` in `F` there is `S ∪ {b₁}` in `F`, `b₁ ≠ b₀`).  Then every `y ∈ C` is a positive combination of `v` over a
member of `F`. -/
def UNIT_G4e1 : Prop :=
  ∀ (ι V : Type) [DecidableEq ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : ι → V) (F : Finset (Finset ι)) (C : Set V),
    (∀ S ∈ F, ∀ S' : Finset ι, S' ⊆ S → S' ∈ F) →
    (∀ S ∈ F, LinearIndependent ℝ (fun b : S => v b)) →
    (∀ S ∈ F, ∀ S' ∈ F, ∀ t t' : ι → ℝ, (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
        ∑ b ∈ S, t b • v b = ∑ b ∈ S', t' b • v b → S = S') →
    (∀ x ∈ C, ∀ x' ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • x + (1 - s) • x' ∈ C) →
    (∃ T ∈ F, T.card = Module.finrank ℝ V ∧
      ∀ t : ι → ℝ, (∀ b ∈ T, 0 < t b) → ∑ b ∈ T, t b • v b ∈ C) →
    (∀ S ∈ F, S.card + 1 = Module.finrank ℝ V →
      (∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ ∑ b ∈ S, t b • v b ∈ C) →
      ∀ b0 ∉ S, insert b0 S ∈ F → ∃ b1 ∉ S, b1 ≠ b0 ∧ insert b1 S ∈ F) →
    ∀ y ∈ C, ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • v b

end G4e1

namespace HXG4e1Aux

open Finset HXF2AAux

section Reg

variable {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

open Filter Topology in
theorem exist_reg [FiniteDimensional ℝ V] (v : ι → V) (F : Finset (Finset ι)) (C : Set V)
    (hsub : ∀ S ∈ F, ∀ S' : Finset ι, S' ⊆ S → S' ∈ F)
    (hind : ∀ S ∈ F, LinearIndependent ℝ (fun b : S => v b))
    (hunq : ∀ S ∈ F, ∀ S' ∈ F, ∀ t t' : ι → ℝ, (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
        ∑ b ∈ S, t b • v b = ∑ b ∈ S', t' b • v b → S = S')
    (hconv : ∀ x ∈ C, ∀ x' ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • x + (1 - s) • x' ∈ C)
    (hex : ∃ T ∈ F, T.card = Module.finrank ℝ V ∧
      ∀ t : ι → ℝ, (∀ b ∈ T, 0 < t b) → ∑ b ∈ T, t b • v b ∈ C)
    (hridge : ∀ S ∈ F, S.card + 1 = Module.finrank ℝ V →
      (∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ ∑ b ∈ S, t b • v b ∈ C) →
      ∀ b0 ∉ S, insert b0 S ∈ F → ∃ b1 ∉ S, b1 ≠ b0 ∧ insert b1 S ∈ F)
    (y : V) (hyC : y ∈ C) : ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y = ∑ b ∈ S, t b • v b := by
  classical
  by_contra hy
  push_neg at hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℝ V := ⟨_, rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : Finset (Finset ι), ∀ T, T ∈ Cl ↔ T ∈ F ∧ T.card = n :=
    ⟨F.filter (fun T => T.card = n), fun T => Finset.mem_filter⟩
  have hcl : ∀ T ∈ Cl, ∃ c : V →ₗ[ℝ] (ι → ℝ), (∀ y, y = ∑ b ∈ T, c y b • v b) ∧
      ∀ (a : ι → ℝ) (y : V), y = ∑ b ∈ T, a b • v b → ∀ b ∈ T, c y b = a b := by
    intro T hT
    rw [hCl] at hT
    exact crd_exists v T (hind T hT.1) (by rw [hT.2, hn])
  choose! crd hcrd1 hcrd2 using hcl
  -- a point of U is a point of a positive cone of a face
  have hCU_pos : ∀ y', (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y' b) →
      ∃ S ∈ F, ∃ t : ι → ℝ, (∀ b ∈ S, 0 < t b) ∧ y' = ∑ b ∈ S, t b • v b := by
    rintro y' ⟨T, hT, hnn⟩
    refine ⟨T.filter (fun b => 0 < crd T y' b), hsub T ((hCl T).1 hT).1 _ (Finset.filter_subset _ _),
      crd T y', ?_, ?_⟩
    · intro b hb
      exact (Finset.mem_filter.1 hb).2
    · have h := hcrd1 T hT y'
      rw [Finset.sum_filter_of_ne]
      · exact h
      · intro b hb hne
        have h0 : crd T y' b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
  have hyU : ¬ (∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T y b) := by
    intro h
    obtain ⟨S, hS, t, ht, hrep⟩ := hCU_pos y h
    exact hy S hS t ht hrep
  obtain ⟨S0, hS0F, hS0c, hS0C⟩ := hex
  have hS0 : S0 ∈ Cl := (hCl S0).2 ⟨hS0F, by rw [hS0c, hn]⟩
  -- small faces and the proper subspaces
  obtain ⟨Fs, hFs⟩ : ∃ Fs : Finset (Finset ι), ∀ T, T ∈ Fs ↔ T ∈ F ∧ T.card + 2 ≤ n :=
    ⟨F.filter (fun T => T.card + 2 ≤ n), fun T => Finset.mem_filter⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset ι → Submodule ℝ V, ∀ T, W T =
      Submodule.span ℝ ((insert y (T.image v) : Finset V) : Set V) := ⟨_, fun _ => rfl⟩
  have hWtop : ∀ T ∈ Fs, W T ≠ ⊤ := by
    intro T hT hTop
    have hc := ((hFs T).1 hT).2
    have h1 : Module.finrank ℝ (W T) ≤ (insert y (T.image v)).card := by
      rw [hW]
      exact finrank_span_finset_le_card (R := ℝ) _
    have h2 : (insert y (T.image v)).card ≤ T.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    rw [hTop, finrank_top, ← hn] at h1
    omega
  have hd : ∃ d : V, ∀ T ∈ Fs, d ∉ W T := by
    have hnot : (⊤ : Subspace ℝ V) ∉ Fs.image W := by
      intro h
      obtain ⟨T, hT, hTW⟩ := Finset.mem_image.1 h
      exact hWtop T hT hTW
    have hne := Subspace.biUnion_ne_univ_of_top_notMem hnot
    by_contra hcon
    push_neg at hcon
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨T, hT, hx⟩ := hcon x
    simp only [Set.mem_iUnion]
    exact ⟨W T, Finset.mem_image_of_mem W hT, hx⟩
  obtain ⟨d, hd'⟩ := hd
  obtain ⟨e, he⟩ : ∃ e : V, e = ∑ b ∈ S0, v b := ⟨_, rfl⟩
  have hc0e : ∀ b ∈ S0, crd S0 e b = 1 := by
    intro b hb
    exact hcrd2 S0 hS0 (fun _ => 1) e (by simp [he]) b hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ b ∈ S0, |crd S0 d b| := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    have := Finset.sum_nonneg (fun b (_ : b ∈ S0) => abs_nonneg (crd S0 d b))
    rw [hM]; linarith
  have hεcone : ∀ ε : ℝ, 0 < ε → ε < 1 / M → ∀ b ∈ S0, 0 < 1 + ε * crd S0 d b := by
    intro ε hε0 hε1 b hb
    have h1 : |crd S0 d b| ≤ ∑ b ∈ S0, |crd S0 d b| :=
      Finset.single_le_sum (f := fun b => |crd S0 d b|) (fun b _ => abs_nonneg (crd S0 d b)) hb
    have h2 : ε * M < 1 := by
      calc ε * M < (1 / M) * M := mul_lt_mul_of_pos_right hε1 hMpos
        _ = 1 := by field_simp
    have h3 : -|crd S0 d b| ≤ crd S0 d b := neg_abs_le _
    have h4 := mul_le_mul_of_nonneg_left h3 hε0.le
    have h5 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [hM] at h2
    nlinarith
  have hsub1 : ∀ T ∈ Fs, ({ε : ℝ | e + ε • d ∈ W T}).Subsingleton := by
    intro T hT ε1 h1 ε2 h2
    by_contra hne
    apply hd' T hT
    have h1' : e + ε1 • d ∈ W T := h1
    have h2' : e + ε2 • d ∈ W T := h2
    have h3 : (ε1 - ε2) • d ∈ W T := by
      have : (ε1 - ε2) • d = (e + ε1 • d) - (e + ε2 • d) := by rw [sub_smul]; abel
      rw [this]
      exact Submodule.sub_mem _ h1' h2'
    have h4 : (ε1 - ε2)⁻¹ • ((ε1 - ε2) • d) ∈ W T := Submodule.smul_mem _ _ h3
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul] at h4
  have hBad : (⋃ T ∈ (Fs : Set (Finset ι)), {ε : ℝ | e + ε • d ∈ W T}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet Fs) (fun T hT => (hsub1 T hT).finite)
  obtain ⟨ε, ⟨hε0, hε1⟩, hεnot⟩ := ((Set.Ioo_infinite (show (0:ℝ) < 1 / M by positivity)).diff hBad).nonempty
  obtain ⟨y0, hy0pos, hy0W⟩ : ∃ y0 : V, (∀ b ∈ S0, 0 < crd S0 y0 b) ∧ ∀ T ∈ Fs, y0 ∉ W T := by
    refine ⟨e + ε • d, ?_, ?_⟩
    · intro b hb
      rw [map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hc0e b hb]
      exact hεcone ε hε0 hε1 b hb
    · intro T hT hmem
      apply hεnot
      simp only [Set.mem_iUnion]
      exact ⟨T, hT, hmem⟩
  have hy0cone : ∀ b ∈ S0, 0 ≤ crd S0 y0 b := fun b hb => (hy0pos b hb).le
  have hy0C : y0 ∈ C := by
    have h := hS0C _ hy0pos
    rwa [← hcrd1 S0 hS0 y0] at h
  -- the segment
  obtain ⟨p, hp⟩ : ∃ p : ℝ → V, ∀ s, p s = y0 + s • (y - y0) := ⟨_, fun _ => rfl⟩
  have hG : ∀ T ∈ Fs, ∀ s : ℝ, s < 1 → ∀ t : ι → ℝ, p s ≠ ∑ b ∈ T, t b • v b := by
    intro T hT s hs1 t heq
    apply hy0W T hT
    have hm : (1 - s) • y0 = (∑ b ∈ T, t b • v b) - s • y := by
      rw [← heq, hp]; module
    have hmem : (∑ b ∈ T, t b • v b) - s • y ∈ W T := by
      rw [hW]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ (fun b hb => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem v hb)))))) (Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))))
    have h1 : y0 = (1 - s)⁻¹ • ((1 - s) • y0) := by
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (sub_pos.2 hs1)), one_smul]
    rw [h1, hm]
    exact Submodule.smul_mem _ _ hmem
  have hg : ∀ T b (s : ℝ), crd T (p s) b = crd T y0 b + s * crd T (y - y0) b := by
    intro T b s
    rw [hp, map_add, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcont : ∀ T b, Continuous (fun s : ℝ => crd T (p s) b) := by
    intro T b
    have : (fun s : ℝ => crd T (p s) b) = fun s => crd T y0 b + s * crd T (y - y0) b :=
      funext (hg T b)
    rw [this]
    exact continuous_const.add (continuous_id.mul continuous_const)
  obtain ⟨Sset, hSset⟩ : ∃ Sset : Set ℝ, ∀ s, s ∈ Sset ↔ ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b :=
    ⟨{s | ∃ T ∈ Cl, ∀ b ∈ T, 0 ≤ crd T (p s) b}, fun s => Iff.rfl⟩
  have hclosed : IsClosed Sset := by
    have : Sset = ⋃ T ∈ (Cl : Set (Finset ι)), ⋂ b ∈ (T : Set ι), {s : ℝ | 0 ≤ crd T (p s) b} := by
      ext s
      simp [hSset]
    rw [this]
    apply (Finset.finite_toSet Cl).isClosed_biUnion
    intro T _
    apply isClosed_biInter
    intro b _
    exact isClosed_le continuous_const (hcont T b)
  have hlocal : ∀ x ∈ Sset ∩ Set.Ico (0:ℝ) 1, Sset ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx0, hx1⟩
    suffices h : Sset ∈ 𝓝 x from mem_nhdsWithin_of_mem_nhds h
    obtain ⟨T0, hT0, hnn⟩ := (hSset x).1 hxS
    have hT0F := (hCl T0).1 hT0
    set t : ι → ℝ := crd T0 (p x) with ht
    have hrep : p x = ∑ b ∈ T0, t b • v b := hcrd1 T0 hT0 (p x)
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset ι, Z = T0.filter (fun b => ¬ 0 < t b) := ⟨_, rfl⟩
    have hZcard : Z.card ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have hsum := Finset.card_filter_add_card_filter_not (s := T0) (fun b => 0 < t b)
      have hT' : T0.filter (fun b => 0 < t b) ∈ Fs :=
        (hFs _).2 ⟨hsub T0 hT0F.1 _ (Finset.filter_subset _ _), by rw [hZ] at hcon; omega⟩
      apply hG _ hT' x hx1 t
      rw [Finset.sum_filter_of_ne]
      · exact hrep
      · intro b hb hne
        have h0 : t b ≠ 0 := fun h0 => hne (by rw [h0, zero_smul])
        exact lt_of_le_of_ne (hnn b hb) (Ne.symm h0)
    have hmemS' : ∀ b, b ∈ Z ↔ b ∈ T0 ∧ ¬ 0 < t b := by
      intro b; rw [hZ]; exact Finset.mem_filter
    rcases (by omega : Z.card = 0 ∨ Z.card = 1) with h0 | h1
    · -- all coefficients positive
      have hpos : ∀ b ∈ T0, 0 < t b := by
        intro b hb
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [Finset.card_eq_zero.1 h0] at this
        simp at this
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ T0, 0 < crd T0 (p s) b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        exact ((hcont T0 b).tendsto x).eventually (lt_mem_nhds (hpos b hb))
      exact hev.mono (fun s hs => (hSset s).2 ⟨T0, hT0, fun b hb => (hs b hb).le⟩)
    · obtain ⟨b0, hZb⟩ := Finset.card_eq_one.1 h1
      have hb0 : b0 ∈ T0 ∧ ¬ 0 < t b0 := (hmemS' b0).1 (by rw [hZb]; exact Finset.mem_singleton_self _)
      have ht0 : t b0 = 0 := le_antisymm (not_lt.1 hb0.2) (hnn b0 hb0.1)
      have hpos : ∀ b ∈ T0, b ≠ b0 → 0 < t b := by
        intro b hb hne
        by_contra hcon
        have : b ∈ Z := (hmemS' b).2 ⟨hb, hcon⟩
        rw [hZb] at this
        exact hne (Finset.mem_singleton.1 this)
      obtain ⟨S, hSdef⟩ : ∃ S : Finset ι, S = T0.erase b0 := ⟨_, rfl⟩
      have hmemS : ∀ b, b ∈ S ↔ b ∈ T0 ∧ b ≠ b0 := by
        intro b; rw [hSdef, Finset.mem_erase]; tauto
      have hb0S : b0 ∉ S := fun h => ((hmemS b0).1 h).2 rfl
      have hT0S : insert b0 S = T0 := by rw [hSdef]; exact Finset.insert_erase hb0.1
      have hSF : S ∈ F := hsub T0 hT0F.1 S (by rw [hSdef]; exact Finset.erase_subset _ _)
      have hScard : S.card + 1 = n := by
        rw [hSdef, Finset.card_erase_of_mem hb0.1]
        have : 0 < T0.card := Finset.card_pos.2 ⟨b0, hb0.1⟩
        omega
      have hpxS : ∑ b ∈ S, t b • v b ∈ C := by
        have h1 : ∑ b ∈ S, t b • v b = p x := by
          rw [hrep, ← hT0S, Finset.sum_insert hb0S, ht0, zero_smul, zero_add]
        have h2 : p x = x • y + (1 - x) • y0 := by
          rw [hp x, smul_sub, sub_smul, one_smul]; abel
        rw [h1, h2]
        exact hconv y hyC y0 hy0C x hx0 hx1.le
      obtain ⟨b1, hb1S, hb1ne, hT1F⟩ := hridge S hSF (by rw [hScard, hn])
        ⟨t, fun b hb => hpos b ((hmemS b).1 hb).1 ((hmemS b).1 hb).2, hpxS⟩ b0 hb0S
        (by rw [hT0S]; exact hT0F.1)
      have hT1 : insert b1 S ∈ Cl :=
        (hCl _).2 ⟨hT1F, by rw [Finset.card_insert_of_notMem hb1S]; exact hScard⟩
      have hsum : ∀ f : ι → V, ∑ b ∈ T0, f b = f b0 + ∑ b ∈ S, f b := by
        intro f; rw [← hT0S, Finset.sum_insert hb0S]
      obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = crd T0 (v b1) := ⟨_, rfl⟩
      have hv1 : v b1 = a b0 • v b0 + ∑ b ∈ S, a b • v b := by
        have h := hcrd1 T0 hT0 (v b1)
        rw [hsum] at h
        rw [ha]; exact h
      have hκne : a b0 ≠ 0 := by
        intro hκ0
        have hv1' : v b1 = ∑ b ∈ S, a b • v b := by rw [hv1, hκ0]; simp
        have hr1 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (0:ℝ) else a b) b • v b := by
          rw [Finset.sum_insert hb1S, hv1']
          simp only [if_true, zero_smul, zero_add]
          apply Finset.sum_congr rfl
          intro b hb
          rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))]
        have hzero : ∑ b ∈ S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b = 0 :=
          Finset.sum_eq_zero (fun b hb => by
            have hne : ¬ b = b1 := fun h : b = b1 => hb1S (h ▸ hb)
            simp only [hne, if_false, zero_smul])
        have hr2 : v b1 = ∑ b ∈ insert b1 S, (fun b => if b = b1 then (1:ℝ) else 0) b • v b := by
          rw [Finset.sum_insert hb1S, hzero]
          simp
        have e1 := hcrd2 (insert b1 S) hT1 _ (v b1) hr1 b1 (Finset.mem_insert_self _ _)
        have e2 := hcrd2 (insert b1 S) hT1 _ (v b1) hr2 b1 (Finset.mem_insert_self _ _)
        simp only [if_true] at e1 e2
        have := e1.symm.trans e2
        norm_num at this
      have hκneg : a b0 < 0 := by
        rcases lt_or_gt_of_ne hκne with h | h
        · exact h
        · exfalso
          have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
            have : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ b ∈ S, 0 < t b - ε / a b0 * a b := by
              rw [Filter.eventually_all_finset]
              intro b hb
              have hc : Continuous (fun ε : ℝ => t b - ε / a b0 * a b) := by fun_prop
              have h0 : 0 < t b - (0:ℝ) / a b0 * a b := by
                rw [zero_div, zero_mul, sub_zero]
                exact hpos b ((hmemS b).1 hb).1 ((hmemS b).1 hb).2
              exact (hc.tendsto 0).eventually (lt_mem_nhds h0)
            exact Filter.Eventually.filter_mono nhdsWithin_le_nhds this
          obtain ⟨ε, hε, hε0⟩ := (hev.and (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := (0:ℝ)))).exists
          have hε' : 0 < ε := hε0
          have hpos0 : ∀ b ∈ T0, 0 < (fun b => if b = b0 then ε else t b) b := by
            intro b hb
            by_cases hbb : b = b0
            · simp only [hbb, if_true]; exact hε'
            · simp only [hbb, if_false]; exact hpos b hb hbb
          have hpos1 : ∀ b ∈ insert b1 S,
              0 < (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b := by
            intro b hb
            by_cases hbb : b = b1
            · simp only [hbb, if_true]; exact div_pos hε' h
            · simp only [hbb, if_false]
              have hbS : b ∈ S := by
                rcases Finset.mem_insert.1 hb with h' | h'
                · exact absurd h' hbb
                · exact h'
              exact hε b hbS
          have heq : ∑ b ∈ T0, (fun b => if b = b0 then ε else t b) b • v b
              = ∑ b ∈ insert b1 S, (fun b => if b = b1 then ε / a b0 else t b - ε / a b0 * a b) b • v b := by
            rw [hsum, Finset.sum_insert hb1S]
            simp only [if_true]
            have h1 : ∑ b ∈ S, (if b = b0 then ε else t b) • v b = ∑ b ∈ S, t b • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b0 => hb0S (h ▸ hb))])
            have h2 : ∑ b ∈ S, (if b = b1 then ε / a b0 else t b - ε / a b0 * a b) • v b
                = ∑ b ∈ S, (t b - ε / a b0 * a b) • v b :=
              Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
            rw [h1, h2]
            exact swap_id v S b0 b1 (a b0) hκne a hv1 t ε
          have hTT := hunq T0 hT0F.1 (insert b1 S) hT1F _ _ hpos0 hpos1 heq
          have hb1T : b1 ∈ T0 := by rw [hTT]; exact Finset.mem_insert_self _ _
          exact hb1S ((hmemS b1).2 ⟨hb1T, hb1ne⟩)
      -- the neighbourhood
      have hev : ∀ᶠ s in 𝓝 x, ∀ b ∈ S, 0 < crd T0 (p s) b ∧
          0 < crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b := by
        rw [Filter.eventually_all_finset]
        intro b hb
        have hbT : b ∈ T0 ∧ b ≠ b0 := (hmemS b).1 hb
        have hc1 := hcont T0 b
        have hc0 := hcont T0 b0
        have h1 : 0 < crd T0 (p x) b := hpos b hbT.1 hbT.2
        have h2 : 0 < crd T0 (p x) b - crd T0 (p x) b0 / a b0 * a b := by
          have h00 : crd T0 (p x) b0 = 0 := ht0
          rw [h00, zero_div, zero_mul, sub_zero]; exact h1
        have hcc : Continuous (fun s => crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) :=
          hc1.sub ((hc0.div_const _).mul_const _)
        exact ((hc1.tendsto x).eventually (lt_mem_nhds h1)).and
          ((hcc.tendsto x).eventually (lt_mem_nhds h2))
      refine hev.mono (fun s hs => ?_)
      refine (hSset s).2 ?_
      by_cases hc : 0 ≤ crd T0 (p s) b0
      · refine ⟨T0, hT0, fun b hb => ?_⟩
        by_cases hbb : b = b0
        · rw [hbb]; exact hc
        · exact (hs b ((hmemS b).2 ⟨hb, hbb⟩)).1.le
      · push_neg at hc
        refine ⟨insert b1 S, hT1, fun b hb => ?_⟩
        have hrep' : p s = ∑ b ∈ insert b1 S,
            (fun b => if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) b • v b := by
          rw [Finset.sum_insert hb1S]
          simp only [if_true]
          have h2 : ∑ b ∈ S, (if b = b1 then crd T0 (p s) b0 / a b0
              else crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b
              = ∑ b ∈ S, (crd T0 (p s) b - crd T0 (p s) b0 / a b0 * a b) • v b :=
            Finset.sum_congr rfl (fun b hb => by rw [if_neg (fun h : b = b1 => hb1S (h ▸ hb))])
          rw [h2, ← swap_id v S b0 b1 (a b0) hκne a hv1 (crd T0 (p s)) (crd T0 (p s) b0)]
          have := hcrd1 T0 hT0 (p s)
          rw [hsum] at this
          exact this
        have hcc := hcrd2 (insert b1 S) hT1 _ (p s) hrep' b hb
        rw [hcc]
        by_cases hbb : b = b1
        · simp only [hbb, if_true]
          exact (div_pos_of_neg_of_neg hc hκneg).le
        · simp only [hbb, if_false]
          have hbS : b ∈ S := by
            rcases Finset.mem_insert.1 hb with h' | h'
            · exact absurd h' hbb
            · exact h'
          exact (hs b hbS).2.le
  have h0S : (0:ℝ) ∈ Sset := by
    rw [hSset]
    refine ⟨S0, hS0, ?_⟩
    rw [hp, zero_smul, add_zero]
    exact hy0cone
  have hIcc := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hclosed.inter isClosed_Icc) h0S hlocal
  have h1S : (1:ℝ) ∈ Sset := hIcc ⟨zero_le_one, le_rfl⟩
  obtain ⟨T, hT, hnn⟩ := (hSset 1).1 h1S
  have hp1 : p 1 = y := by rw [hp, one_smul]; abel
  rw [hp1] at hnn
  exact hyU ⟨T, hT, hnn⟩

end Reg

end HXG4e1Aux

theorem G4e1.unitProof_G4e1 : G4e1.UNIT_G4e1 := by
  intro ι V _ _ _ _ v F C hsub hind hunq hconv hex hridge y hy
  exact HXG4e1Aux.exist_reg v F C hsub hind hunq hconv hex hridge y hy

namespace G4e2

open F26

/-- let `T` be a cluster face with
`n - 2` labels and `γ ∈ Φ_T`, and let some `∑_{b ∈ T} t_b λ_b` with all `t_b > 0` lie in the open part `Σ_γ^∘`.
Then there are two different labels `b, b' ∉ T` such that `T ∪ {b}` and `T ∪ {b'}` are cluster faces and `γ` lies in
`Φ` of both. -/
def UNIT_G4e2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        ∀ T ∈ F16.gammaC (Glue.toF16 χ), T.card + 2 = Fintype.card B → γ ∈ G3.PhiS χ e T →
          (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 < t b) ∧
            ∑ b ∈ T, t b • E1.lamP (Glue.toF16 χ) e b ∈ G4c.Op χ e γ) →
            ∃ b b' : B →₀ ℝ, b ≠ b' ∧ b ∉ T ∧ b' ∉ T ∧
              insert b T ∈ F16.gammaC (Glue.toF16 χ) ∧ insert b' T ∈ F16.gammaC (Glue.toF16 χ) ∧
              γ ∈ G3.PhiS χ e (insert b T) ∧ γ ∈ G3.PhiS χ e (insert b' T)

end G4e2

namespace HXG4e2Aux

open F26

theorem formP_sum {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (t : (B →₀ ℝ) → ℝ) (v : (B →₀ ℝ) → (B →₀ ℝ)) :
    E1.formP M β (∑ b ∈ S, t b • v b) = ∑ b ∈ S, t b * E1.formP M β (v b) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

theorem formP_add_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (x y z : B →₀ ℝ) :
    E1.formP M (x + y) z = E1.formP M x z + E1.formP M y z := by
  unfold E1.formP; rw [LinearMap.BilinForm.add_left]; ring

theorem formP_smul_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (c : ℝ) (x z : B →₀ ℝ) :
    E1.formP M (c • x) z = c * E1.formP M x z := by
  unfold E1.formP; rw [LinearMap.BilinForm.smul_left]; ring

theorem formP_zero_left {B : Type} [Fintype B] {M : CoxeterMatrix B} (z : B →₀ ℝ) :
    E1.formP M 0 z = 0 := by
  unfold E1.formP; rw [LinearMap.BilinForm.zero_left]; ring

theorem plane_of {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (T : Finset (B →₀ ℝ))
    (hT : T ∈ F16.gammaC (Glue.toF16 χ)) (hc : T.card + 2 = Fintype.card B) :
    G1.IsPlane (cs := cs) (G3.PhiS χ e T) := by
  have hF := F1C.unitProof_F1C B W M cs (Glue.toF16 χ) e T hT
  have hF' : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e T)) + T.card = Fintype.card B := hF
  have h2 : Module.finrank ℝ (Submodule.span ℝ (G3.PhiS χ e T)) = 2 := by omega
  obtain ⟨α, hαP, hα0⟩ : ∃ α ∈ G3.PhiS χ e T, α ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : Submodule.span ℝ (G3.PhiS χ e T) = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [h0, finrank_bot] at h2
    exact absurd h2 (by norm_num)
  obtain ⟨β, hβP, hβα⟩ : ∃ β ∈ G3.PhiS χ e T, β ∉ Submodule.span ℝ {α} := by
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span ℝ (G3.PhiS χ e T) ≤ Submodule.span ℝ {α} := Submodule.span_le.2 hcon
    have h3 := Submodule.finrank_mono hle
    rw [h2, finrank_span_singleton hα0] at h3
    omega
  refine ⟨Submodule.span ℝ (G3.PhiS χ e T), h2, ⟨β, hβP.1, α, hαP.1, Submodule.subset_span hβP,
    Submodule.subset_span hαP, ?_⟩, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases hs : s = 0
    · subst hs
      rw [zero_smul, zero_add, smul_eq_zero] at hst
      exact ⟨rfl, hst.resolve_right hα0⟩
    · exfalso
      apply hβα
      rw [Submodule.mem_span_singleton]
      refine ⟨-(t / s), ?_⟩
      have h4 : s • β = -(t • α) := eq_neg_of_add_eq_zero_left hst
      calc -(t / s) • α = s⁻¹ • (-(t • α)) := by rw [smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
        _ = s⁻¹ • (s • β) := by rw [h4]
        _ = β := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  · ext γ
    constructor
    · intro h
      exact ⟨h.1, Submodule.subset_span h⟩
    · rintro ⟨hγr, hγs⟩
      refine ⟨hγr, ?_⟩
      let K : Submodule ℝ (B →₀ ℝ) :=
        { carrier := {x | ∀ b ∈ T, E1.formP M x (E1.lamP (Glue.toF16 χ) e b) = 0}
          add_mem' := fun {x y} hx hy b hb => by
            rw [formP_add_left, hx b hb, hy b hb, add_zero]
          zero_mem' := fun b _ => formP_zero_left _
          smul_mem' := fun c x hx b hb => by
            rw [formP_smul_left, hx b hb, mul_zero] }
      have hPK : G3.PhiS χ e T ⊆ K := fun x hx => hx.2
      exact (Submodule.span_le.2 hPK) hγs

theorem other_basic {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} (Ψ : Set (B →₀ ℝ)) (hΨ : G1.IsPlane (cs := cs) Ψ) (χ : Bicolouring cs)
    (e : Bool) (γ : B →₀ ℝ) (hγb : G1.IsBasic cs Ψ γ) :
    ∃ γm : B →₀ ℝ, G1.IsBasic cs Ψ γm ∧ γm ≠ γ := by
  by_cases hnb : ∃ δ, G1.IsNonBasic cs Ψ δ
  · obtain ⟨β1, β2, hne, hiff, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ hnb
    rcases (hiff γ).1 hγb with h | h
    · exact ⟨β2, (hiff β2).2 (Or.inr rfl), by rw [h]; exact hne.symm⟩
    · exact ⟨β1, (hiff β1).2 (Or.inl rfl), by rw [h]; exact hne⟩
  · push_neg at hnb
    have hall : ∀ δ ∈ Ψ, δ ∈ positiveRoots cs → G1.IsBasic cs Ψ δ := by
      intro δ hδ hδp
      by_contra h
      exact hnb δ ⟨hδ, hδp, h⟩
    obtain ⟨U, -, ⟨α, hα, β, hβ, hαU, hβU, hli⟩, rfl⟩ := hΨ
    have hpos : ∀ ρ ∈ roots cs, ρ ∈ U → ∃ c : ℝ, c ≠ 0 ∧
        c • ρ ∈ {γ | γ ∈ roots cs ∧ γ ∈ U} ∧ c • ρ ∈ positiveRoots cs := by
      intro ρ hρ hρU
      rcases HXG1Aux.pos_or_neg (cs := cs) hρ with h | h
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact ⟨hρ, hρU⟩, by rw [one_smul]; exact ⟨hρ, h⟩⟩
      · have hn : -ρ ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs ρ).2 hρ
        refine ⟨-1, by norm_num, ?_, ?_⟩ <;> rw [neg_one_smul]
        · exact ⟨hn, U.neg_mem hρU⟩
        · exact ⟨hn, h⟩
    obtain ⟨c1, hc1, hc1Ψ, hc1p⟩ := hpos α hα hαU
    obtain ⟨c2, hc2, hc2Ψ, hc2p⟩ := hpos β hβ hβU
    have hne : c1 • α ≠ c2 • β := by
      intro h
      have h5 := (LinearIndependent.pair_iff.1 hli) c1 (-c2) (by rw [neg_smul, h, add_neg_cancel])
      exact hc1 h5.1
    by_cases h1 : c1 • α = γ
    · exact ⟨c2 • β, hall _ hc2Ψ hc2p, by rw [← h1]; exact hne.symm⟩
    · exact ⟨c1 • α, hall _ hc1Ψ hc1p, h1⟩

end HXG4e2Aux

open F26 in
theorem G4e2.unitProof_G4e2 : G4e2.UNIT_G4e2 := by
  rintro B W _ M _ _ cs χ e γ hγ T hT hc hγT ⟨t, ht, hz⟩
  have hplane := HXG4e2Aux.plane_of χ e T hT hc
  have hzero : ∀ β ∈ G3.PhiS χ e T,
      E1.formP M β (∑ b ∈ T, t b • E1.lamP (Glue.toF16 χ) e b) = 0 := by
    intro β hβ
    rw [HXG4e2Aux.formP_sum]
    exact Finset.sum_eq_zero fun b hb => by rw [hβ.2 b hb, mul_zero]
  have hbas : G1.IsBasic cs (G3.PhiS χ e T) γ := by
    by_contra hnbas
    have hnb : G1.IsNonBasic cs (G3.PhiS χ e T) γ := ⟨hγT, hγ, hnbas⟩
    obtain ⟨β1, β2, hne12, hiff, hE, -⟩ := G1.unitProof_G1 B W M cs χ e _ hplane ⟨γ, hnb⟩
    have hb1 := (hiff β1).2 (Or.inl rfl)
    have hfirst : G2.IsFirst χ e (G3.PhiS χ e T) β1 :=
      ⟨hb1, β2, (hiff β2).2 (Or.inr rfl), hne12.symm, hE⟩
    have h1 := hz.2 _ hplane hnb β1 hfirst
    rw [hzero β1 hb1.1] at h1
    exact lt_irrefl _ h1
  obtain ⟨γm, hγm, hγmne⟩ := HXG4e2Aux.other_basic _ hplane χ e γ hbas
  have h2 : 2 ≤ Fintype.card B := by omega
  have hTc : T.card = Fintype.card B - 2 := by omega
  obtain ⟨b, b', hbT, hbc, hb'T, hb'c, hγb, hγb', hmb, hmb'⟩ :=
    (G3W.unitProof_G3W B W M cs χ e T h2 hT hTc).1 γ γm hbas hγm hγmne
  have hbnot : b ∉ T := fun h => by rw [Finset.insert_eq_of_mem h] at hbc; omega
  have hb'not : b' ∉ T := fun h => by rw [Finset.insert_eq_of_mem h] at hb'c; omega
  have hbb' : b ≠ b' := by
    rintro rfl
    linarith
  have hPhi : ∀ x, E1.formP M γ (E1.lamP (Glue.toF16 χ) e x) = 0 → γ ∈ G3.PhiS χ e (insert x T) := by
    intro x hx
    refine ⟨hγT.1, fun c hcm => ?_⟩
    rcases Finset.mem_insert.1 hcm with rfl | hcT
    · exact hx
    · exact hγT.2 c hcT
  exact ⟨b, b', hbb', hbnot, hb'not, hbT, hb'T, hPhi b hγb, hPhi b' hγb'⟩

namespace G4d1

open F26

/-- for a positive root `γ` of an
irreducible `W` there is a cluster face `R` with `n - 1` labels and `γ ∈ Φ_R`. -/
def UNIT_G4d1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      IsIrreducible M → γ ∈ positiveRoots cs →
        ∃ R ∈ F16.gammaC (Glue.toF16 χ), R.card + 1 = Fintype.card B ∧ γ ∈ G3.PhiS χ e R

end G4d1

namespace HXG4d1Aux

open F26

theorem bool_ne (a b : Bool) (h : ¬ a = b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem pos_aPos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {β : B →₀ ℝ} (hβ : β ∈ F16.positiveRoots cs) : β ∈ F16.aPos cs := by
  obtain ⟨⟨w, j, hwj⟩, hnn⟩ := hβ
  unfold F16.aPos
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  left
  exact ⟨⟨(w, j), hwj⟩, hnn⟩

theorem neg_aPos {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (k : B) : -F16.simpleRoot k ∈ F16.aPos cs := by
  unfold F16.aPos
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  right
  exact ⟨k, rfl⟩

open Classical in
theorem mem_gammaC {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (R : Finset (B →₀ ℝ)) (hsub : R ⊆ F16.aPos cs)
    (hc : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → F16.Compat χ a b) : R ∈ F16.gammaC χ := by
  unfold F16.gammaC
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hc⟩

theorem pos_lab {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool) (m : ℕ) (hm : m < χ.order) (k : B)
    (hk : χ.colour k = (if Odd (m + 1) then e else !e)) :
    F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) m) (F16.simpleRoot k)
      ∈ F16.positiveRoots cs := by
  have hroot : F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) m)
      (F16.simpleRoot k) ∈ F16.roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs k)
  rcases HXG1Aux.pos_or_neg (cs := cs) hroot with h | h
  · exact ⟨hroot, h⟩
  exfalso
  have hf : F16.CoxeterSystem.geometricRepresentation cs (if Even m then χ.prod e else χ.prod (!e))
      (F16.simpleRoot k) = -F16.simpleRoot k := by
    by_cases hm2 : Even m
    · rw [if_pos (Even.add_one hm2)] at hk
      rw [if_pos hm2]
      have h2 := HXG3C3Aux.cK_alpha χ (!e) k (by rw [Bool.not_not]; exact hk)
      simp only [HXG3C3Aux.cK, Bool.not_not] at h2
      exact h2
    · have hodd : ¬ Odd (m + 1) := by
        rw [Nat.odd_add_one, not_not]; exact Nat.not_even_iff_odd.1 hm2
      rw [if_neg hodd] at hk
      rw [if_neg hm2]
      exact HXG3C3Aux.cK_alpha χ e k hk
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (m + 1))
      (F16.simpleRoot k) = -F16.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod e) (χ.prod (!e)) m) (F16.simpleRoot k) := by
    rw [HXW4BAux.alt_succ_right, map_mul, Module.End.mul_apply, hf, map_neg]
  have hL := (LYR.unitProof_LYR B W M cs hirr χ (!e)).1 m hm
  simp only [Bool.not_not] at hL
  have hneg : -F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) m)
      (F16.simpleRoot k) ∈ F16.roots cs := (F16.Glue.neg_mem_roots_iff cs _).2 hroot
  have hmem : -F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) m)
      (F16.simpleRoot k) ∈ W4B.invSet cs (F9.altProd (χ.prod e) (χ.prod (!e)) m) := by
    refine ⟨⟨hneg, h⟩, ?_⟩
    change F16.IsNonneg (-(F16.CoxeterSystem.geometricRepresentation cs
      (F9.altProd (χ.prod e) (χ.prod (!e)) m)⁻¹ (-(F16.CoxeterSystem.geometricRepresentation cs
        (F9.altProd (χ.prod e) (χ.prod (!e)) m) (F16.simpleRoot k)))))
    rw [← map_neg (F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) m))
      (F16.simpleRoot k), F16.Glue.geometricRepresentation_inv_apply_apply, neg_neg]
    exact HXW4BAux.nonneg_simple cs k
  have h2 := (hL hmem).2
  change F16.IsNonneg (-(F16.CoxeterSystem.geometricRepresentation cs
    (F9.altProd (χ.prod e) (χ.prod (!e)) (m + 1))⁻¹ (-(F16.CoxeterSystem.geometricRepresentation cs
      (F9.altProd (χ.prod e) (χ.prod (!e)) m) (F16.simpleRoot k))))) at h2
  rw [← h1, F16.Glue.geometricRepresentation_inv_apply_apply] at h2
  exact HXW4BAux.not_nonneg_neg_simple k h2

end HXG4d1Aux

open F26 in
theorem G4d1.unitProof_G4d1 : G4d1.UNIT_G4d1 := by
  intro B W _ M _ _ cs χ e γ hirr hγ
  classical
  obtain ⟨s, hs, -⟩ := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1 γ hγ
  obtain ⟨i, -, hγi⟩ := (W4E.unitProof_W4E B W M cs hirr χ e).1 γ s hs
  obtain ⟨hs1, hsh, -, -⟩ := hs
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := W4C.unitProof_W4C B W M cs (Glue.toF16 χ) e
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hs'h : s' < χ.order := by omega
  simp only [Nat.add_sub_cancel] at hγi
  rw [F26.Glue.geometricRepresentation_eq_F16] at hγi
  let lab : B → (B →₀ ℝ) := fun k =>
    if χ.colour k = (if Odd (s' + 1) then e else !e) then
      F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) s') (F16.simpleRoot k)
    else if s' = 0 then -F16.simpleRoot k
    else F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod e) (χ.prod (!e)) (s' - 1))
      (F16.simpleRoot k)
  -- (1) the vectors of the labels
  have hlam : ∀ k, E1.lamP (Glue.toF16 χ) e (lab k) =
      F16.CoxeterSystem.geometricRepresentation cs (F9.altProd (χ.prod (!e)) (χ.prod e) s') (TWM.fundW M k) := by
    intro k
    by_cases hk : χ.colour k = (if Odd (s' + 1) then e else !e)
    · simp only [lab, if_pos hk]
      by_cases ho : Odd (s' + 1)
      · rw [if_pos ho] at hk
        have h := hw3 (s' + 1) k (by omega) ho hk
        simp only [Nat.add_sub_cancel] at h
        exact h.1.trans h.2
      · rw [if_neg ho] at hk
        have h := hw4 (s' + 1) k (by omega) (Nat.not_odd_iff_even.1 ho) hk
        simp only [Nat.add_sub_cancel] at h
        exact h.1.trans h.2
    · simp only [lab, if_neg hk]
      by_cases h0 : s' = 0
      · simp only [if_pos h0]
        subst h0
        rw [zero_add, if_pos odd_one] at hk
        exact hw5 k (HXG4d1Aux.bool_ne _ _ hk)
      · simp only [if_neg h0]
        by_cases ho : Odd s'
        · have hodd : ¬ Odd (s' + 1) := by rw [Nat.odd_add_one, not_not]; exact ho
          rw [if_neg hodd] at hk
          have hk' := HXG4d1Aux.bool_ne _ _ hk
          rw [Bool.not_not] at hk'
          exact (hw3 s' k (by omega) ho hk').1
        · rw [if_pos (Nat.odd_add_one.2 ho)] at hk
          exact (hw4 s' k (by omega) (Nat.not_odd_iff_even.1 ho) (HXG4d1Aux.bool_ne _ _ hk)).1
  -- (2) orthogonality to γ
  have horth : ∀ k, k ≠ i → E1.formP M γ (E1.lamP (Glue.toF16 χ) e (lab k)) = 0 := by
    intro k hki
    rw [hlam k, hγi]
    have h := hw2 k i (Ne.symm hki)
    unfold W4C.formP at h
    unfold E1.formP
    rw [F16.Glue.geometricForm_geometricRepresentation]
    exact h
  -- (3) the labels are labels
  have hpos : ∀ k, lab k ∈ F16.aPos cs := by
    intro k
    by_cases hk : χ.colour k = (if Odd (s' + 1) then e else !e)
    · simp only [lab, if_pos hk]
      exact HXG4d1Aux.pos_aPos (HXG4d1Aux.pos_lab hirr χ e s' hs'h k hk)
    · simp only [lab, if_neg hk]
      by_cases h0 : s' = 0
      · simp only [if_pos h0]
        exact HXG4d1Aux.neg_aPos k
      · simp only [if_neg h0]
        refine HXG4d1Aux.pos_aPos (HXG4d1Aux.pos_lab hirr χ e (s' - 1) (by omega) k ?_)
        rw [Nat.sub_add_cancel (by omega)]
        by_cases ho : Odd s'
        · have hodd : ¬ Odd (s' + 1) := by rw [Nat.odd_add_one, not_not]; exact ho
          rw [if_neg hodd] at hk
          rw [if_pos ho]
          have hk' := HXG4d1Aux.bool_ne _ _ hk
          rwa [Bool.not_not] at hk'
        · rw [if_pos (Nat.odd_add_one.2 ho)] at hk
          rw [if_neg ho]
          exact HXG4d1Aux.bool_ne _ _ hk
  -- (4) every label is in the slice s' or s' + 1
  have hsl : ∀ k, W4B.InSlice χ e (lab k) s' ∨ W4B.InSlice χ e (lab k) (s' + 1) := by
    intro k
    by_cases hk : χ.colour k = (if Odd (s' + 1) then e else !e)
    · right
      refine Or.inr (Or.inl ⟨by omega, by omega, k, hk, ?_⟩)
      simp only [lab, if_pos hk, Nat.add_sub_cancel]
      try rfl
    · left
      by_cases h0 : s' = 0
      · refine Or.inl ⟨h0, k, ?_, ?_⟩
        · subst h0
          rw [zero_add, if_pos odd_one] at hk
          exact HXG4d1Aux.bool_ne _ _ hk
        · simp only [lab, if_neg hk, if_pos h0]
          try rfl
      · refine Or.inr (Or.inl ⟨by omega, by omega, k, ?_, ?_⟩)
        · by_cases ho : Odd s'
          · have hodd : ¬ Odd (s' + 1) := by rw [Nat.odd_add_one, not_not]; exact ho
            rw [if_neg hodd] at hk
            rw [if_pos ho]
            have hk' := HXG4d1Aux.bool_ne _ _ hk
            rwa [Bool.not_not] at hk'
          · rw [if_pos (Nat.odd_add_one.2 ho)] at hk
            rw [if_neg ho]
            exact HXG4d1Aux.bool_ne _ _ hk
        · simp only [lab, if_neg hk, if_neg h0]
          try rfl
  -- (5) injectivity
  have hinj : ∀ k l, lab k = lab l → k = l := by
    intro k l hkl
    have h := congrArg (E1.lamP (Glue.toF16 χ) e) hkl
    rw [hlam k, hlam l] at h
    have h' := F16.Glue.geometricRepresentation_apply_injective cs _ h
    by_contra hne
    have h1 := hw1 k
    have h0 := hw2 l k hne
    rw [h'] at h1
    rw [h1] at h0
    exact one_ne_zero h0
  -- (6) the face R
  refine ⟨(Finset.univ.erase i).image lab, ?_, ?_, ?_⟩
  · apply HXG4d1Aux.mem_gammaC
    · intro b hb
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hb
      exact hpos k
    · intro a ha b hb hab
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb
      exact E5.unitProof_E5 B W M cs hirr χ e s' hs'h.le (lab k) (lab l) hab (hsl k) (hsl l)
  · rw [Finset.card_image_of_injective _ (fun k l h => hinj k l h), Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ]
    have : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨i⟩
    omega
  · refine ⟨hγ.1, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
    exact horth k (Finset.ne_of_mem_erase hk)

namespace G4d

open F26

/-- for a positive root `γ`
there is a cluster face `R` with `n - 1` labels and `γ ∈ Φ_R`. -/
def UNIT_G4d : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        ∃ R ∈ F16.gammaC (Glue.toF16 χ), R.card + 1 = Fintype.card B ∧ γ ∈ G3.PhiS χ e R

end G4d

open F26 in
theorem G4d.unitProof_G4d : G4d.UNIT_G4d := by
  suffices h : ∀ n : ℕ, ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ), Fintype.card B = n →
        γ ∈ positiveRoots cs →
          ∃ R ∈ F16.gammaC (Glue.toF16 χ), R.card + 1 = Fintype.card B ∧ γ ∈ G3.PhiS χ e R by
    intro B W _ M _ _ cs χ e γ hγ
    exact h _ B W M cs χ e γ rfl hγ
  intro n
  refine Nat.strong_induction_on n ?_
  intro n IH B W _ M _ _ cs χ e γ hn hγ
  classical
  by_cases hfull : ∀ i, γ i ≠ 0
  ·
    obtain ⟨k0, hk0⟩ := HXG1Aux.root_reach (cs := cs) hγ.1
    have hirr : IsIrreducible M :=
      ⟨⟨k0⟩, (SimpleGraph.connected_iff _).2
        ⟨fun u v => (hk0 u (hfull u)).symm.trans (hk0 v (hfull v)), ⟨k0⟩⟩⟩
    exact G4d1.unitProof_G4d1 B W M cs χ e γ hirr hγ
  ·
    push_neg at hfull
    obtain ⟨i, hi⟩ := hfull
    let K : Set B := {k | k ≠ i}
    let cs' := F13.Para.paraSystem cs K
    have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
      intro k l hkl
      have hc := (χ.comm k.1 l.1 hkl).eq
      show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
      exact hc
    let χ' : F26.Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
    have hP : HXG3C1Aux.Pres χ i χ' (Subtype.val : K → B) :=
      ⟨Subtype.val_injective, fun k => ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩,
        fun k l => rfl, fun k => rfl⟩
    have hcard := HXG3C1Aux.card_eq hP
    obtain ⟨γ', hγ', rfl⟩ := HXG3C1Aux.pos_lift hP hγ hi
    obtain ⟨R', hR', hR'c, hγR'⟩ := IH (Fintype.card K) (by omega) K (F13.parabolic cs K)
      (F13.restrictMatrix M K) cs' χ' e γ' rfl hγ'
    refine ⟨_, ((HXG3C1Aux.e4c_iff hP _).2 ⟨R', hR', rfl⟩).1, ?_, ?_⟩
    · rw [HXG3C1Aux.card_TT hP]
      omega
    · exact (HXG3C1Aux.mem_Phi_iff hP e R' hγ').1 hγR'

namespace G4e

open F26

/-- if some cluster face `R` with
`n - 1` labels has `γ ∈ Φ_R`, every point of the open part `Σ_γ^∘` lies in `cone(S)` for a cluster face `S` with
`γ ∈ Φ_S`. -/
def UNIT_G4e : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ),
      γ ∈ positiveRoots cs →
        (∃ R ∈ F16.gammaC (Glue.toF16 χ), R.card + 1 = Fintype.card B ∧ γ ∈ G3.PhiS χ e R) →
          ∀ y ∈ G4c.Op χ e γ, ∃ S ∈ F16.gammaC (Glue.toF16 χ), γ ∈ G3.PhiS χ e S ∧ y ∈ G4.LamCone χ e S

end G4e

namespace HXG4eAux

open Classical in
theorem gamma_mono {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {S T : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) (hT : T ⊆ S) :
    T ∈ F16.gammaC χ := by
  unfold F16.gammaC at hS ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hT.trans hS.1, fun a ha b hb hab => hS.2 a (hT ha) b (hT hb) hab⟩

end HXG4eAux

set_option maxHeartbeats 1600000 in
open F26 in
theorem G4e.unitProof_G4e : G4e.UNIT_G4e := by
  rintro B W _ M _ _ cs χ e γ hγ ⟨R, hR, hRc, hγR⟩ y hy
  let f : (B →₀ ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M γ
  have hf : ∀ x, f x = E1.formP M γ x := fun x => by
    simp only [f, LinearMap.smul_apply, smul_eq_mul, E1.formP]
  let lam : (B →₀ ℝ) → (B →₀ ℝ) := fun b => E1.lamP (Glue.toF16 χ) e b
  let v : (B →₀ ℝ) → LinearMap.ker f := fun b =>
    if h : E1.formP M γ (lam b) = 0 then ⟨lam b, by rw [LinearMap.mem_ker, hf]; exact h⟩ else 0
  have hv : ∀ b, E1.formP M γ (lam b) = 0 → ((v b : LinearMap.ker f) : B →₀ ℝ) = lam b := fun b h => by
    simp only [v, dif_pos h]
  haveI : DecidablePred (fun S : Finset (B →₀ ℝ) => ∀ b ∈ S, E1.formP M γ (lam b) = 0) :=
    Classical.decPred _
  let F : Finset (Finset (B →₀ ℝ)) :=
    (F16.gammaC (Glue.toF16 χ)).filter (fun S => ∀ b ∈ S, E1.formP M γ (lam b) = 0)
  have hFmem : ∀ S, S ∈ F ↔ S ∈ F16.gammaC (Glue.toF16 χ) ∧ ∀ b ∈ S, E1.formP M γ (lam b) = 0 :=
    fun S => Finset.mem_filter
  let C : Set (LinearMap.ker f) := {z | (z : B →₀ ℝ) ∈ G4c.Op χ e γ}
  have hcoe : ∀ S ∈ F, ∀ t : (B →₀ ℝ) → ℝ,
      ((∑ b ∈ S, t b • v b : LinearMap.ker f) : B →₀ ℝ) = ∑ b ∈ S, t b • lam b := by
    intro S hS t
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Submodule.coe_smul, hv b (((hFmem S).1 hS).2 b hb)]
  -- the dimension of H = ker f is n - 1
  have hfin : Module.finrank ℝ (LinearMap.ker f) + 1 = Fintype.card B := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := Module.finrank_finsupp_self ℝ
    obtain ⟨k, hk⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact F16.Glue.root_ne_zero cs hγ.1 (Finsupp.ext hcon)
    have hγ0 : f (TWM.fundW M k) ≠ 0 := by
      rw [hf, HXE1Aux.fsymm, HXE1Aux.weight_pair cs k γ]
      exact hk
    have h3 : Module.finrank ℝ (LinearMap.range f) = 1 := by
      have hle := Submodule.finrank_le (LinearMap.range f)
      rw [Module.finrank_self] at hle
      have hne : Module.finrank ℝ (LinearMap.range f) ≠ 0 := by
        intro h0
        rw [Submodule.finrank_eq_zero] at h0
        have hm : f (TWM.fundW M k) ∈ LinearMap.range f := LinearMap.mem_range_self f _
        rw [h0] at hm
        exact hγ0 ((Submodule.mem_bot ℝ).1 hm)
      omega
    omega
  have hsub' : ∀ S ∈ F, ∀ S' : Finset (B →₀ ℝ), S' ⊆ S → S' ∈ F := by
    intro S hS S' hS'
    exact (hFmem S').2 ⟨HXG4eAux.gamma_mono (Glue.toF16 χ) ((hFmem S).1 hS).1 hS',
      fun b hb => ((hFmem S).1 hS).2 b (hS' hb)⟩
  have hind' : ∀ S ∈ F, LinearIndependent ℝ (fun b : S => v b) := by
    intro S hS
    have h := (V3.unitProof_V3 B W M cs (Glue.toF16 χ) S ((hFmem S).1 hS).1).2.2 e
    refine LinearIndependent.of_comp (LinearMap.ker f).subtype ?_
    have heq : ((LinearMap.ker f).subtype ∘ fun b : S => v b) = fun b : S => E1.lamP (Glue.toF16 χ) e b := by
      funext b
      exact hv b (((hFmem S).1 hS).2 b b.2)
    rw [heq]
    exact h
  have hunq' : ∀ S ∈ F, ∀ S' ∈ F, ∀ t t' : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 < t b) → (∀ b ∈ S', 0 < t' b) →
      ∑ b ∈ S, t b • v b = ∑ b ∈ S', t' b • v b → S = S' := by
    intro S hS S' hS' t t' ht ht' heq
    have h1 := congrArg Subtype.val heq
    rw [hcoe S hS t, hcoe S' hS' t'] at h1
    exact ((F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).2 S ((hFmem S).1 hS).1 S' ((hFmem S').1 hS').1
      t t' ht ht' h1).1
  have hconv' : ∀ x ∈ C, ∀ x' ∈ C, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • x + (1 - s) • x' ∈ C := by
    intro x hx x' hx' s hs hs1
    show ((s • x + (1 - s) • x' : LinearMap.ker f) : B →₀ ℝ) ∈ G4c.Op χ e γ
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    exact (G4c.unitProof_G4c B W M cs χ e γ hγ).1 _ hx _ hx' s hs hs1
  have hRF : R ∈ F := (hFmem R).2 ⟨hR, hγR.2⟩
  have hex' : ∃ T ∈ F, T.card = Module.finrank ℝ (LinearMap.ker f) ∧
      ∀ t : (B →₀ ℝ) → ℝ, (∀ b ∈ T, 0 < t b) → ∑ b ∈ T, t b • v b ∈ C := by
    refine ⟨R, hRF, by omega, fun t ht => ?_⟩
    show ((∑ b ∈ R, t b • v b : LinearMap.ker f) : B →₀ ℝ) ∈ G4c.Op χ e γ
    rw [hcoe R hRF t]
    exact G4b.unitProof_G4b B W M cs χ e γ hγ R hR hRc hγR t ht
  have hridge' : ∀ S ∈ F, S.card + 1 = Module.finrank ℝ (LinearMap.ker f) →
      (∃ t : (B →₀ ℝ) → ℝ, (∀ b ∈ S, 0 < t b) ∧ ∑ b ∈ S, t b • v b ∈ C) →
      ∀ b0 ∉ S, insert b0 S ∈ F → ∃ b1 ∉ S, b1 ≠ b0 ∧ insert b1 S ∈ F := by
    rintro S hS hSc ⟨t, ht, hC⟩ b0 _ _
    have hS2 : S.card + 2 = Fintype.card B := by omega
    have hγS : γ ∈ G3.PhiS χ e S := ⟨hγ.1, ((hFmem S).1 hS).2⟩
    have hzOp : ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b ∈ G4c.Op χ e γ := by
      have h1 : ((∑ b ∈ S, t b • v b : LinearMap.ker f) : B →₀ ℝ) ∈ G4c.Op χ e γ := hC
      rw [hcoe S hS t] at h1
      exact h1
    obtain ⟨b, b', hbb', hbS, hb'S, hbF, hb'F, hγb, hγb'⟩ :=
      G4e2.unitProof_G4e2 B W M cs χ e γ hγ S ((hFmem S).1 hS).1 hS2 hγS ⟨t, ht, hzOp⟩
    have hins : ∀ x, insert x S ∈ F16.gammaC (Glue.toF16 χ) → γ ∈ G3.PhiS χ e (insert x S) →
        insert x S ∈ F := fun x h1 h2 => (hFmem _).2 ⟨h1, h2.2⟩
    by_cases hb0 : b = b0
    · exact ⟨b', hb'S, fun h => hbb' (hb0.trans h.symm), hins b' hb'F hγb'⟩
    · exact ⟨b, hbS, hb0, hins b hbF hγb⟩
  have hyH : y ∈ LinearMap.ker f := by rw [LinearMap.mem_ker, hf]; exact hy.1
  obtain ⟨S, hSF, t, ht, hyS⟩ :=
    G4e1.unitProof_G4e1 (B →₀ ℝ) (LinearMap.ker f) v F C hsub' hind' hunq' hconv' hex' hridge'
      ⟨y, hyH⟩ hy
  have hy' : y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b := by
    have h1 := congrArg Subtype.val hyS
    rw [hcoe S hSF t] at h1
    exact h1
  exact ⟨S, ((hFmem S).1 hSF).1, ⟨hγ.1, ((hFmem S).1 hSF).2⟩, t, fun b hb => (ht b hb).le, hy'⟩

namespace G4W

/-- The assembly of Theorem 6.4 (paper proof, step 4, and the last sentence of the theorem): -/
def UNIT_G4W : Prop :=
  G4a.UNIT_G4a → G4b.UNIT_G4b → G4c.UNIT_G4c → G4d.UNIT_G4d → G4e.UNIT_G4e → G4.UNIT_G4

end G4W

namespace HXG4WAux

open Classical in
theorem gamma_mono {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {S T : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) (hT : T ⊆ S) :
    T ∈ F16.gammaC χ := by
  unfold F16.gammaC at hS ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hT.trans hS.1, fun a ha b hb hab => hS.2 a (hT ha) b (hT hb) hab⟩

end HXG4WAux

open F26 in
theorem G4W.unitProof_G4W : G4W.UNIT_G4W := by
  intro ha hb hc hd he B W _ M _ _ cs χ e γ hγ
  obtain ⟨hconv, hopen, hclos⟩ := hc B W M cs χ e γ hγ
  obtain ⟨R, hR, hRc, hγR⟩ := hd B W M cs χ e γ hγ
  have hne : (G4c.Op χ e γ).Nonempty :=
    ⟨_, hb B W M cs χ e γ hγ R hR hRc hγR (fun _ => 1) (fun _ _ => one_pos)⟩
  have key : ∀ (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)), G4.IsCarrier χ e y S → y ∈ G2.Wall χ e γ →
      γ ∈ G3.PhiS χ e S := by
    rintro y S ⟨hS, t, ht, hyt⟩ hy
    obtain ⟨ε, hε, hεT⟩ := (F2BC.unitProof_F2BC B W M cs (Glue.toF16 χ) e).2.2 y S hS t ht hyt
    obtain ⟨x, hx, hxi⟩ := (hclos hne y).1 hy ε hε
    obtain ⟨S', hS', hγS', u, hu, hxu⟩ := he B W M cs χ e γ hγ ⟨R, hR, hRc, hγR⟩ x hx
    classical
    have hT' : S'.filter (fun b => 0 < u b) ∈ F16.gammaC (Glue.toF16 χ) :=
      HXG4WAux.gamma_mono (Glue.toF16 χ) hS' (Finset.filter_subset _ _)
    have hxu' : x = ∑ b ∈ S'.filter (fun b => 0 < u b), u b • E1.lamP (Glue.toF16 χ) e b := by
      rw [hxu]
      refine (Finset.sum_filter_of_ne fun b hb hne0 => ?_).symm
      exact lt_of_le_of_ne (hu b hb) (fun h => hne0 (by rw [← h, zero_smul]))
    have hsub := hεT x hxi _ hT' u (fun b hb => (Finset.mem_filter.1 hb).2) hxu'
    exact ⟨hγS'.1, fun b hbS => hγS'.2 b (Finset.mem_of_mem_filter b (hsub hbS))⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y S hyS
    constructor
    · intro hγS
      obtain ⟨hS, t, ht, hyt⟩ := hyS
      exact ha B W M cs χ e γ hγ S hS hγS y ⟨t, fun b hb => (ht b hb).le, hyt⟩
    · exact key y S hyS
  · intro y
    constructor
    · intro hy
      obtain ⟨S, hS, t, ht, hyt⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 y
      exact ⟨S, hS, key y S ⟨hS, t, ht, hyt⟩ hy, t, fun b hb => (ht b hb).le, hyt⟩
    · rintro ⟨S, hS, hγS, hyS⟩
      exact ha B W M cs χ e γ hγ S hS hγS y hyS
  · exact ⟨G4c.Op χ e γ, hne, hconv, fun x hx => hx.1, hopen, hclos hne⟩

theorem G4.unitProof_G4 : G4.UNIT_G4 :=
  G4W.unitProof_G4W G4a.unitProof_G4a G4b.unitProof_G4b G4c.unitProof_G4c G4d.unitProof_G4d G4e.unitProof_G4e
