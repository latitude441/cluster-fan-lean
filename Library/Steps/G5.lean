/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G4
public import Library.Steps.G2
public import Library.Steps.G1
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G5

open F26

/-- `Ro(y) = {γ > 0 : y ∈ Σ_γ}`, for the pair with `J` = the colour class `e`; -/
def Ro {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {γ | γ ∈ positiveRoots cs ∧ y ∈ G2.Wall χ e γ}

/-- `Π_S`, the simple roots of the positive system `Φ_S ∩ Φ⁺` of the root system `Φ_S`, written as the
indecomposable elements: -/
def PiS {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (S : Finset (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {γ | γ ∈ G3.PhiS χ e S ∧ γ ∈ positiveRoots cs ∧
    ¬ ∃ (T : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (∀ β ∈ T, β ∈ G3.PhiS χ e S ∧ β ∈ positiveRoots cs ∧ β ≠ γ ∧ 0 ≤ c β) ∧ γ = ∑ β ∈ T, c β • β}

/--
(a) For all `x` near `y`: `Ro(x) ⊆ Ro(y)`.
(b) If `γ ∈ Ro(y)` is non-basic in a plane `Ψ` all of whose roots are orthogonal to `y`, then `Ψ ⊆ Φ_S`.
(c) For `γ ∈ Ro(y)` and all `x` near `y`: `x ∈ Σ_γ` iff `(γ, x) = 0` and `(β₁, x) ≤ 0` for every plane `Ψ ⊆ Φ_S` in which
`γ` is non-basic and its first basic root `β₁`; and if `γ ∈ Π_S`, then `x ∈ Σ_γ` iff `(γ, x) = 0`.
"Near `y`" is written with coordinates (the space `B →₀ ℝ` carries no topology instance): there is an `ε > 0` such that the
claim holds for every `x` with `|x_i - y_i| < ε` for all `i`. -/
def UNIT_G5 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)),
      G4.IsCarrier χ e y S →
        (∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) → Ro χ e x ⊆ Ro χ e y) ∧
        (∀ γ ∈ Ro χ e y, ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → G1.IsNonBasic cs Ψ γ →
          (∀ δ ∈ Ψ, E1.formP M δ y = 0) → Ψ ⊆ G3.PhiS χ e S) ∧
        (∀ γ ∈ Ro χ e y, ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
          (x ∈ G2.Wall χ e γ ↔ E1.formP M γ x = 0 ∧
            ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → Ψ ⊆ G3.PhiS χ e S → G1.IsNonBasic cs Ψ γ →
              ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ x ≤ 0) ∧
          (γ ∈ PiS χ e S → (x ∈ G2.Wall χ e γ ↔ E1.formP M γ x = 0)))

end G5

namespace HXG5Aux

open F26

theorem formP_sum {B : Type} [Fintype B] {M : CoxeterMatrix B} (β : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (t : (B →₀ ℝ) → ℝ) (v : (B →₀ ℝ) → (B →₀ ℝ)) :
    E1.formP M β (∑ b ∈ S, t b • v b) = ∑ b ∈ S, t b * E1.formP M β (v b) := by
  unfold E1.formP
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul]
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

open Classical in
theorem gamma_sub {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {S : Finset (B →₀ ℝ)} (hS : S ∈ F16.gammaC χ) : S ⊆ F16.aPos cs := by
  unfold F16.gammaC at hS
  exact Finset.mem_powerset.1 (Finset.mem_of_mem_filter _ hS)

/-- One `ε` for all roots: near `y`, `(β, x)` stays within `|(β, y)|` of `(β, y)` for every root `β` with
`(β, y) ≠ 0` (finitely many roots). -/
theorem near_roots {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (y : B →₀ ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
      ∀ β ∈ roots cs, E1.formP M β y ≠ 0 → |E1.formP M β x - E1.formP M β y| < |E1.formP M β y| := by
  classical
  obtain ⟨ε, hε, hεf⟩ := pos_min ((roots_fin cs).toFinset.filter (fun β => E1.formP M β y ≠ 0))
    (fun β => |E1.formP M β y| / (1 + ∑ l, |E1.formP M β (F16.simpleRoot l)|)) (by
      intro β hβ
      have h1 := (Finset.mem_filter.1 hβ).2
      have hK : 0 ≤ ∑ l, |E1.formP M β (F16.simpleRoot l)| := Finset.sum_nonneg fun l _ => abs_nonneg _
      exact div_pos (abs_pos.2 h1) (by linarith))
  refine ⟨ε, hε, fun x hx β hβ hβy => ?_⟩
  have hmem : β ∈ (roots_fin cs).toFinset.filter (fun β => E1.formP M β y ≠ 0) :=
    Finset.mem_filter.2 ⟨(roots_fin cs).mem_toFinset.2 hβ, hβy⟩
  have h1 := hεf β hmem
  have hK : 0 ≤ ∑ l, |E1.formP M β (F16.simpleRoot l)| := Finset.sum_nonneg fun l _ => abs_nonneg _
  rw [lt_div_iff₀ (by linarith)] at h1
  have h2 := near (M := M) β x y ε hx
  have h3 : ε * (1 + ∑ l, |E1.formP M β (F16.simpleRoot l)|) =
      ε + ε * ∑ l, |E1.formP M β (F16.simpleRoot l)| := by ring
  linarith

/-- The core of (b) and (c): if `γ ∈ Φ_S`, every `λ_b` (`b ∈ S`) lies in `Σ_γ`, `y = Σ_{b ∈ S} t_b λ_b` with all
`t_b > 0`, `γ` is non-basic in the plane `Ψ` with first basic root `β₁`, and `(β₁, y) = 0`, then `Ψ ⊆ Φ_S`. -/
theorem core {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) {y γ β₁ : B →₀ ℝ} {S : Finset (B →₀ ℝ)} {t : (B →₀ ℝ) → ℝ}
    (ht : ∀ b ∈ S, 0 < t b) (hy : y = ∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b)
    (hγS : γ ∈ G3.PhiS χ e S)
    (hwall : ∀ b ∈ S, E1.lamP (Glue.toF16 χ) e b ∈ G2.Wall χ e γ)
    {Ψ : Set (B →₀ ℝ)} (hΨ : G1.IsPlane (cs := cs) Ψ) (hnb : G1.IsNonBasic cs Ψ γ)
    (hf : G2.IsFirst χ e Ψ β₁) (h0 : E1.formP M β₁ y = 0) : Ψ ⊆ G3.PhiS χ e S := by
  have hle : ∀ b ∈ S, E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) ≤ 0 :=
    fun b hb => (hwall b hb).2 Ψ hΨ hnb β₁ hf
  have h1 : ∀ b ∈ S, E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b) = 0 := by
    rw [hy, formP_sum] at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (s := S)
      (f := fun b => t b * E1.formP M β₁ (E1.lamP (Glue.toF16 χ) e b))
      (fun b hb => mul_nonpos_iff.2 (Or.inl ⟨(ht b hb).le, hle b hb⟩))).1 h0
    intro b hb
    rcases mul_eq_zero.1 (hz b hb) with h | h
    · exact absurd h (ht b hb).ne'
    · exact h
  obtain ⟨hb1, β₂, hb2, hne, -⟩ := hf
  obtain ⟨a, a', ha, -, hγeq⟩ := HXG2Aux.rank2 hΨ hnb hb1 hb2 hne
  have ha'0 : a' ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at hγeq
    have hγβ : γ = β₁ := HXG1Aux.prop_eq hb1.2.1.1 hnb.2.1.1 ha.le hγeq
    exact hnb.2.2 (by rw [hγβ]; exact hb1)
  have h2 : ∀ b ∈ S, E1.formP M β₂ (E1.lamP (Glue.toF16 χ) e b) = 0 := by
    intro b hb
    have h := hγS.2 b hb
    rw [hγeq, HXG2Aux.formP_comb, h1 b hb, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left ha'0
  obtain ⟨U, hU2, -, hΨU⟩ := hΨ
  have hmem : ∀ x, x ∈ Ψ ↔ x ∈ roots cs ∧ x ∈ U := by
    intro x; rw [hΨU]; rfl
  have hβ1U : β₁ ∈ U := ((hmem _).1 hb1.1).2
  have hβ2U : β₂ ∈ U := ((hmem _).1 hb2.1).2
  have hli : LinearIndependent ℝ ![β₁, β₂] := by
    rw [LinearIndependent.pair_iff]
    exact fun s t hst => HXG2Aux.indep hb1 hb2 hne s t hst
  intro δ hδ
  obtain ⟨hδr, hδU⟩ := (hmem δ).1 hδ
  obtain ⟨p, q, hpq⟩ := HXG1Aux.plane_span U hU2 hβ1U hβ2U hli δ hδU
  refine ⟨hδr, fun b hb => ?_⟩
  rw [hpq, HXG2Aux.formP_comb, h1 b hb, h2 b hb]
  ring

end HXG5Aux

theorem G5.unitProof_G5 : G5.UNIT_G5 := by
  intro B W _ M _ _ cs χ e y S hcar
  obtain ⟨ε, hε, hnear⟩ := HXG5Aux.near_roots cs y
  have hG4 : ∀ γ ∈ G5.Ro χ e y, γ ∈ G3.PhiS χ e S := fun γ hγ =>
    ((G4.unitProof_G4 B W M cs χ e γ hγ.1).1 y S hcar).2 hγ.2
  obtain ⟨hSC, t, ht, hy⟩ := hcar
  have hwall : ∀ γ ∈ G5.Ro χ e y, ∀ b ∈ S, E1.lamP (F26.Glue.toF16 χ) e b ∈ G2.Wall χ e γ :=
    fun γ hγ b hb => G2.unitProof_G2 B W M cs χ e γ b hγ.1
      (HXG5Aux.gamma_sub (F26.Glue.toF16 χ) hSC hb) ((hG4 γ hγ).2 b hb)
  have hcore : ∀ γ ∈ G5.Ro χ e y, ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → G1.IsNonBasic cs Ψ γ →
      ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ y = 0 → Ψ ⊆ G3.PhiS χ e S :=
    fun γ hγ Ψ hΨ hnb β₁ hf h0 => HXG5Aux.core χ e ht hy (hG4 γ hγ) (hwall γ hγ) hΨ hnb hf h0
  have hc1 : ∀ γ ∈ G5.Ro χ e y, ∀ x : B →₀ ℝ, (∀ i : B, |x i - y i| < ε) →
      (x ∈ G2.Wall χ e γ ↔ E1.formP M γ x = 0 ∧
        ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → Ψ ⊆ G3.PhiS χ e S → G1.IsNonBasic cs Ψ γ →
          ∀ β₁ : B →₀ ℝ, G2.IsFirst χ e Ψ β₁ → E1.formP M β₁ x ≤ 0) := by
    intro γ hγ x hx
    constructor
    · intro hxw
      exact ⟨hxw.1, fun Ψ hΨ _ hnb β₁ hf => hxw.2 Ψ hΨ hnb β₁ hf⟩
    · rintro ⟨h0, hP⟩
      refine ⟨h0, fun Ψ hΨ hnb β₁ hf => ?_⟩
      by_cases hsub : Ψ ⊆ G3.PhiS χ e S
      · exact hP Ψ hΨ hsub hnb β₁ hf
      · have hy1 : E1.formP M β₁ y ≤ 0 := hγ.2.2 Ψ hΨ hnb β₁ hf
        have hy2 : E1.formP M β₁ y ≠ 0 := fun h => hsub (hcore γ hγ Ψ hΨ hnb β₁ hf h)
        have hlt : E1.formP M β₁ y < 0 := lt_of_le_of_ne hy1 hy2
        have h3 := hnear x hx β₁ hf.1.2.1.1 hy2
        rw [abs_of_neg hlt] at h3
        have h4 := (abs_lt.1 h3).2
        linarith
  refine ⟨⟨ε, hε, fun x hx γ hγx => ?_⟩, ?_, ?_⟩
  · -- (a)
    obtain ⟨hpos, hxw⟩ := hγx
    refine ⟨hpos, ?_, fun Ψ hΨ hnb β₁ hf => ?_⟩
    · by_contra hne
      have h3 := hnear x hx γ hpos.1 hne
      rw [hxw.1, zero_sub, abs_neg] at h3
      exact lt_irrefl _ h3
    · by_contra hgt
      have hgt' : 0 < E1.formP M β₁ y := not_le.1 hgt
      have h3 := hnear x hx β₁ hf.1.2.1.1 hgt'.ne'
      rw [abs_of_pos hgt'] at h3
      have h4 := (abs_lt.1 h3).1
      have h5 := hxw.2 Ψ hΨ hnb β₁ hf
      linarith
  · -- (b)
    intro γ hγ Ψ hΨ hnb horth
    obtain ⟨β₁, β₂, hne, hbasic, hE, -, -, -⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hnb⟩
    have hf : G2.IsFirst χ e Ψ β₁ :=
      ⟨(hbasic β₁).2 (Or.inl rfl), β₂, (hbasic β₂).2 (Or.inr rfl), hne.symm, hE⟩
    exact hcore γ hγ Ψ hΨ hnb β₁ hf (horth β₁ hf.1.1)
  · -- (c)
    intro γ hγ
    refine ⟨ε, hε, fun x hx => ⟨hc1 γ hγ x hx, fun hPi => ?_⟩⟩
    rw [hc1 γ hγ x hx]
    constructor
    · exact fun h => h.1
    · intro h0
      refine ⟨h0, fun Ψ hΨ hsub hnb β₁ hf => ?_⟩
      exfalso
      obtain ⟨hγΨ, hγpos, hnbasic⟩ := hnb
      apply hPi.2.2
      by_contra hno
      apply hnbasic
      refine ⟨hγΨ, hγpos, fun ⟨T, c, hT, hsum⟩ => hno ⟨T, c, fun β hβ =>
        ⟨hsub (hT β hβ).1, (hT β hβ).2.1, (hT β hβ).2.2.1, (hT β hβ).2.2.2⟩, hsum⟩⟩
