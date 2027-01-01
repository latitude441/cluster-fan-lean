/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.G1
public import Library.Steps.E4a2
public import Library.Steps.E4ab
public import Library.Steps.W4e
public import Library.Steps.Lyr
public import Library.Steps.W4b
public import Library.Steps.E2
public import Library.Steps.E1
public import Library.Base013.Para
public import Library.Base073.Supp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace G2

open F26

/--  (By Lemma 6.1, a plane with a non-basic root has exactly one such root.) -/
def IsFirst {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (Ψ : Set (B →₀ ℝ)) (β₁ : B →₀ ℝ) : Prop :=
  G1.IsBasic cs Ψ β₁ ∧
    ∃ β₂ : B →₀ ℝ, G1.IsBasic cs Ψ β₂ ∧ β₂ ≠ β₁ ∧ E1.Eform (Glue.toF16 χ) e β₂ β₁ < 0

/-- The wall `Σ_γ` of a positive root `γ`, for the pair with `J` = the colour class `e`: the
`x ∈ V` with `(γ, x) = 0` and `(β₁, x) ≤ 0` for every plane `Ψ` in which `γ` is non-basic, `β₁` the first basic root of
`Ψ`. -/
def Wall {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (e : Bool) (γ : B →₀ ℝ) : Set (B →₀ ℝ) :=
  {x | E1.formP M γ x = 0 ∧
    ∀ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ → G1.IsNonBasic cs Ψ γ →
      ∀ β₁ : B →₀ ℝ, IsFirst χ e Ψ β₁ → E1.formP M β₁ x ≤ 0}

/--
Then `λ_b ∈ Σ_γ`. -/
def UNIT_G2 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e : Bool) (γ b : B →₀ ℝ),
      γ ∈ positiveRoots cs → b ∈ F16.aPos cs →
        E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0 →
          E1.lamP (Glue.toF16 χ) e b ∈ Wall χ e γ

end G2

namespace HXG2Aux

open F26

section Gen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `(y, λ_b) = Σ_k ± b_k y_k` (sign `+` on the colour class `e`). -/
theorem pair_lam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (b y : B →₀ ℝ) :
    E1.formP M y (E1.lamP (Glue.toF16 χ) e b) =
      ∑ k, (if χ.colour k = e then b k * y k else -(b k * y k)) := by
  rw [HXE1Aux.fsymm]
  exact HXE1Aux.lamPair (Glue.toF16 χ) e b y

theorem formP_comb (x1 x2 y : B →₀ ℝ) (a a' : ℝ) :
    E1.formP M (a • x1 + a' • x2) y = a * E1.formP M x1 y + a' * E1.formP M x2 y := by
  unfold E1.formP
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem formP_smul (x y : B →₀ ℝ) (a a' : ℝ) :
    E1.formP M (a • x) (a' • y) = a * a' * E1.formP M x y := by
  unfold E1.formP
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- every root has norm `2`. -/
theorem form_root (cs : CoxeterSystem M W) {x : B →₀ ℝ} (hx : x ∈ roots cs) : E1.formP M x x = 2 := by
  obtain ⟨w, i, rfl⟩ := hx
  have h := F16.Glue.geometricForm_root_self cs w i
  unfold E1.formP
  show 2 * F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i))
    (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) = 2
  rw [h]; norm_num

/-- the support of a root lies in one component of the Coxeter graph. -/
theorem supp_reach (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ roots cs) {i j : B}
    (hi : b i ≠ 0) (hj : b j ≠ 0) : (F16.coxeterGraph M).Reachable i j := by
  have hc := F73.Supp.root_support_connected cs b hb
  have h := hc.preconnected ⟨i, hi⟩ ⟨j, hj⟩
  exact h.map (SimpleGraph.Embedding.induce {i | b i ≠ 0}).toHom

theorem supp_reach_label (cs : CoxeterSystem M W) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) {i j : B}
    (hi : b i ≠ 0) (hj : b j ≠ 0) : (F16.coxeterGraph M).Reachable i j := by
  rcases (F16.mem_aPos cs b).1 hb with hpos | ⟨k, rfl⟩
  · exact supp_reach cs hpos.1 hi hj
  · have hk : ∀ l, (-F16.simpleRoot k) l ≠ 0 → l = k := by
      intro l hl
      by_contra h
      apply hl
      simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm h]
    rw [hk i hi, hk j hj]

/-- Lemma 2.5 (signs), threshold form, for irreducible `W`. -/
theorem threshold {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) :
    ∃ m : ℕ, ∀ δ ∈ positiveRoots cs, ∀ s : ℕ, W4B.IsLayer χ e δ s →
      (s ≤ m → E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) ≤ 0) ∧
      (m < s → 0 ≤ E1.formP M δ (E1.lamP (Glue.toF16 χ) e b)) := by
  obtain ⟨-, -, -, -, hEpos, -, -, -, -, -, hc2, -, -, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hlyr := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1
  have hα1 := (W4B.unitProof_W4B B W M cs hirr χ e).2.1
  have hc' := (W4E.unitProof_W4E B W M cs hirr χ e).2.2.2
  rcases (F16.mem_aPos cs b).1 hb with hpos | ⟨k, rfl⟩
  · obtain ⟨u, hu, huniq⟩ := hlyr b hpos
    have hu1 : 1 ≤ u := hu.1
    have hu2 : u ≤ χ.order := hu.2.1
    refine ⟨χ.order + 1 - u, fun δ hδ s hs => ?_⟩
    have hs1 : 1 ≤ s := hs.1
    have hs2 : s ≤ χ.order := hs.2.1
    by_cases hδ' : ∃ i, χ.colour i = !e ∧ δ = simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := hδ'
      have hs' : s = 1 := (hlyr (simpleRoot i) hδ).unique hs (hα1 i hi)
      subst hs'
      have hne : ¬ χ.colour i = e := by rw [hi]; cases e <;> simp
      have hsum : E1.formP M (simpleRoot i) (E1.lamP (Glue.toF16 χ) e b) = -b i := by
        rw [pair_lam, Finset.sum_eq_single i]
        · simp [simpleRoot, hne]
        · intro j _ hj
          simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [hsum]; linarith [hpos.2 i]
    · push_neg at hδ'
      obtain ⟨hδ'pos, hδ'lay⟩ := hc' δ hδ hδ'
      have hlay := hδ'lay s hs
      have hE : E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ) b =
          E1.formP M (E1.lamP (Glue.toF16 χ) e b) δ := hc2 b δ
      have hsw : E1.formP M δ (E1.lamP (Glue.toF16 χ) e b) =
          E1.Eform (Glue.toF16 χ) e (CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ) b := by
        rw [HXE1Aux.fsymm]; exact hE.symm
      rw [hsw]
      generalize CoxeterSystem.geometricRepresentation cs (χ.prod (!e)) δ = δ' at hδ'pos hlay ⊢
      refine ⟨fun hsm => ?_, fun hms => ?_⟩
      · have hne : b ≠ δ' := by
          intro heq
          have := huniq (χ.order + 2 - s) (by rw [heq]; exact hlay)
          omega
        exact (E2.unitProof_E2 B W M cs hirr χ e b hpos δ' hδ'pos hne u (χ.order + 2 - s) hu hlay (by omega)).2
      · by_cases heq : δ' = b
        · rw [heq]; exact (hEpos b (Glue.root_ne_zero cs hpos.1)).le
        · exact (E2.unitProof_E2 B W M cs hirr χ e δ' hδ'pos b hpos heq (χ.order + 2 - s) u hlay hu
            (by omega)).1
  · by_cases hk : χ.colour k = e
    · refine ⟨χ.order, fun δ hδ s hs => ⟨fun _ => ?_, fun hlt => absurd hlt (not_lt.2 hs.2.1)⟩⟩
      rw [pair_lam, Finset.sum_eq_single k]
      · simp [F16.simpleRoot, hk]
        linarith [hδ.2 k]
      · intro j _ hj
        simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    · refine ⟨0, fun δ hδ s hs => ⟨fun h => by have := hs.1; omega, fun _ => ?_⟩⟩
      rw [pair_lam, Finset.sum_eq_single k]
      · simp [F16.simpleRoot, hk]
        exact hδ.2 k
      · intro j _ hj
        simp [F16.simpleRoot, Finsupp.single_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ k) h

/-- of two positive roots with `E(β₂, β₁) < 0`, the first has the smaller layer. -/
theorem layer_lt {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    {β1 β2 : B →₀ ℝ} (h1 : β1 ∈ positiveRoots cs) (h2 : β2 ∈ positiveRoots cs)
    (hE : E1.Eform (Glue.toF16 χ) e β2 β1 < 0) :
    ∃ s t : ℕ, W4B.IsLayer χ e β1 s ∧ W4B.IsLayer χ e β2 t ∧ s < t := by
  obtain ⟨-, -, -, -, hEpos, -, -, -, -, -, -, -, -, -⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  have hlyr := (LYR.unitProof_LYR B W M cs hirr χ e).2.2.1
  obtain ⟨s, hs, -⟩ := hlyr β1 h1
  obtain ⟨t, ht, -⟩ := hlyr β2 h2
  refine ⟨s, t, hs, ht, ?_⟩
  by_contra hst
  have hne : β2 ≠ β1 := by
    intro h
    rw [h] at hE
    have := hEpos β1 (Glue.root_ne_zero cs h1.1)
    linarith
  have := (E2.unitProof_E2 B W M cs hirr χ e β2 h2 β1 h1 hne t s ht hs (by omega)).1
  linarith

/-- the irreducible case of the key step of Lemma 6.2. -/
theorem core {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs) (e : Bool)
    {β1 β2 : B →₀ ℝ} (h1 : β1 ∈ positiveRoots cs) (h2 : β2 ∈ positiveRoots cs)
    (hE : E1.Eform (Glue.toF16 χ) e β2 β1 < 0) {a a' : ℝ} (ha : 0 < a) (ha' : 0 ≤ a')
    {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs)
    (hz : a * E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) +
      a' * E1.formP M β2 (E1.lamP (Glue.toF16 χ) e b) = 0) :
    E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) ≤ 0 := by
  obtain ⟨m, hm⟩ := threshold hirr χ e hb
  obtain ⟨s, t, hs, ht, hst⟩ := layer_lt hirr χ e h1 h2 hE
  by_contra hp
  push_neg at hp
  have hms : m < s := by
    by_contra hh
    push_neg at hh
    have := (hm β1 h1 s hs).1 hh
    linarith
  have hq := (hm β2 h2 t ht).2 (by omega)
  have h3 := mul_pos ha hp
  have h4 := mul_nonneg ha' hq
  linarith

end Gen

end HXG2Aux

namespace HXG2Aux

open F26

section Rank2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- two distinct basic roots of a plane are not proportional. -/
theorem no_prop {cs : CoxeterSystem M W} {Ψ : Set (B →₀ ℝ)} {x y : B →₀ ℝ}
    (hx : G1.IsBasic cs Ψ x) (hy : G1.IsBasic cs Ψ y) (hxy : y ≠ x) (c : ℝ) : x ≠ c • y := by
  intro hc
  have hx0 : x ≠ 0 := Glue.root_ne_zero cs hx.2.1.1
  have hy0 : y ≠ 0 := Glue.root_ne_zero cs hy.2.1.1
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hy0
    have hyi : 0 < y i := lt_of_le_of_ne (hy.2.1.2 i) (by simpa using hi.symm)
    have := hx.2.1.2 i
    rw [hc] at this
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this
    nlinarith
  · rw [hc0, zero_smul] at hc; exact hx0 hc
  · rcases lt_trichotomy c 1 with h1 | h1 | h1
    · apply hy.2.2
      refine ⟨{x}, fun _ => 1 / c, ?_, ?_⟩
      · intro β hβ
        rw [Finset.mem_singleton] at hβ
        subst hβ
        exact ⟨hx.1, hx.2.1, fun h => hxy h.symm, (div_pos one_pos hc0).le⟩
      · rw [Finset.sum_singleton]
        show y = (1 / c) • x
        rw [hc, smul_smul, one_div, inv_mul_cancel₀ hc0.ne', one_smul]
    · rw [h1, one_smul] at hc; exact hxy hc.symm
    · apply hx.2.2
      refine ⟨{y}, fun _ => c, ?_, ?_⟩
      · intro β hβ
        rw [Finset.mem_singleton] at hβ
        subst hβ
        exact ⟨hy.1, hy.2.1, hxy, hc0.le⟩
      · rw [Finset.sum_singleton]; exact hc

/-- the coefficients of a vanishing combination of two distinct basic roots vanish. -/
theorem indep {cs : CoxeterSystem M W} {Ψ : Set (B →₀ ℝ)} {x y : B →₀ ℝ}
    (hx : G1.IsBasic cs Ψ x) (hy : G1.IsBasic cs Ψ y) (hxy : y ≠ x) (s t : ℝ)
    (hst : s • x + t • y = 0) : s = 0 ∧ t = 0 := by
  have hy0 : y ≠ 0 := Glue.root_ne_zero cs hy.2.1.1
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul, zero_add] at hst
    rcases smul_eq_zero.1 hst with h | h
    · exact ⟨rfl, h⟩
    · exact absurd h hy0
  · exfalso
    apply no_prop hx hy hxy (-t / s)
    ext i
    have hco : s * x i + t * y i = 0 := by
      have := congrArg (fun v => v i) hst
      simpa using this
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-- a positive root of the plane is a combination of two distinct basic roots with coefficients `≥ 0`
(the second coefficient, here). -/
theorem coef_nonneg {cs : CoxeterSystem M W} {Ψ : Set (B →₀ ℝ)} {x y : B →₀ ℝ}
    (hx : G1.IsBasic cs Ψ x) (hy : G1.IsBasic cs Ψ y) (hxy : y ≠ x) {z : B →₀ ℝ}
    (hzΨ : z ∈ Ψ) (hz : z ∈ positiveRoots cs) {c d : ℝ} (hzc : z = c • x + d • y) : 0 ≤ d := by
  by_contra hd
  push_neg at hd
  have hz0 : z ≠ 0 := Glue.root_ne_zero cs hz.1
  have hcpos : 0 < c := by
    by_contra hc
    push_neg at hc
    apply hz0
    ext i
    have h1 := hz.2 i
    have h2 := hx.2.1.2 i
    have h3 := hy.2.1.2 i
    have h4 : z i = c * x i + d * y i := by
      rw [hzc]; simp
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have h5 : z i ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 hc) h2, mul_nonneg (neg_nonneg.2 hd.le) h3]
    linarith
  have hzy : z ≠ y := by
    intro h
    have := indep hx hy hxy c (d - 1) (by
      ext i
      have h5 : z i = c * x i + d * y i := by rw [hzc]; simp
      have h6 : z i = y i := by rw [h]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply]
      linarith)
    linarith [this.1]
  have hzx : z ≠ x := by
    intro h
    have := indep hx hy hxy (c - 1) d (by
      ext i
      have h5 : z i = c * x i + d * y i := by rw [hzc]; simp
      have h6 : z i = x i := by rw [h]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply]
      linarith)
    linarith [this.2]
  apply hx.2.2
  refine ⟨{z, y}, fun β => if β = z then 1 / c else -d / c, ?_, ?_⟩
  · intro β hβ
    rw [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with h | h
    · rw [h]
      refine ⟨hzΨ, hz, hzx, ?_⟩
      show 0 ≤ (if z = z then 1 / c else -d / c)
      rw [if_pos rfl]
      exact (div_pos one_pos hcpos).le
    · rw [h]
      refine ⟨hy.1, hy.2.1, hxy, ?_⟩
      show 0 ≤ (if y = z then 1 / c else -d / c)
      rw [if_neg hzy.symm]
      exact (div_pos (by linarith) hcpos).le
  · rw [Finset.sum_pair hzy]
    have e1 : (if z = z then 1 / c else -d / c) = 1 / c := if_pos rfl
    have e2 : (if y = z then 1 / c else -d / c) = -d / c := if_neg hzy.symm
    show x = (if z = z then 1 / c else -d / c) • z + (if y = z then 1 / c else -d / c) • y
    rw [e1, e2]
    ext i
    have h5 : z i = c * x i + d * y i := by rw [hzc]; simp
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h5]
    first | (field_simp; ring) | field_simp

/-- the rank-2 fact behind Lemma 6.2: a non-basic root of a plane is `a β₁ + a' β₂` with `a > 0`, `a' ≥ 0`
for two distinct basic roots `β₁`, `β₂` of the plane. -/
theorem rank2 {cs : CoxeterSystem M W} {Ψ : Set (B →₀ ℝ)} (hΨ : G1.IsPlane (cs := cs) Ψ)
    {γ β1 β2 : B →₀ ℝ} (hγ : G1.IsNonBasic cs Ψ γ) (h1 : G1.IsBasic cs Ψ β1) (h2 : G1.IsBasic cs Ψ β2)
    (hne : β2 ≠ β1) : ∃ a a' : ℝ, 0 < a ∧ 0 ≤ a' ∧ γ = a • β1 + a' • β2 := by
  obtain ⟨U, hU2, -, hΨU⟩ := hΨ
  have hmem : ∀ x, x ∈ Ψ ↔ x ∈ roots cs ∧ x ∈ U := by
    intro x; rw [hΨU]; rfl
  have hβ1U : β1 ∈ U := ((hmem _).1 h1.1).2
  have hβ2U : β2 ∈ U := ((hmem _).1 h2.1).2
  have hγU : γ ∈ U := ((hmem _).1 hγ.1).2
  have hli : LinearIndependent ℝ ![β1, β2] := by
    rw [LinearIndependent.pair_iff]
    exact fun s t hst => indep h1 h2 hne s t hst
  have hspan : Submodule.span ℝ (Set.range ![β1, β2]) = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [hβ1U, hβ2U]
    · rw [finrank_span_eq_card hli, hU2]; simp
  have hγs : γ ∈ Submodule.span ℝ (Set.range ![β1, β2]) := by rw [hspan]; exact hγU
  rw [Submodule.mem_span_range_iff_exists_fun] at hγs
  obtain ⟨f, hf⟩ := hγs
  have hγeq : γ = f 0 • β1 + f 1 • β2 := by
    rw [← hf, Fin.sum_univ_two]; simp
  have hd : 0 ≤ f 1 := coef_nonneg h1 h2 hne hγ.1 hγ.2.1 hγeq
  have hc : 0 ≤ f 0 :=
    coef_nonneg h2 h1 hne.symm hγ.1 hγ.2.1 (by rw [hγeq, add_comm])
  refine ⟨f 0, f 1, ?_, hd, hγeq⟩
  rcases hc.lt_or_eq with hc' | hc'
  · exact hc'
  · exfalso
    have hγ2 : γ = f 1 • β2 := by rw [hγeq, ← hc', zero_smul, zero_add]
    have hn : E1.formP M γ γ = 2 := form_root cs hγ.2.1.1
    rw [hγ2, formP_smul, form_root cs h2.2.1.1] at hn
    have hsq : (f 1 - 1) * (f 1 + 1) = 0 := by nlinarith [hn]
    have hf1 : f 1 = 1 := by
      rcases mul_eq_zero.1 hsq with h | h
      · linarith
      · linarith
    apply hγ.2.2
    rw [hγ2, hf1, one_smul]
    exact h2

end Rank2

end HXG2Aux

namespace HXG2Aux

open F26

section Red

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- a set of vertices closed under adjacency: reachability inside it is reachability in the induced graph. -/
theorem lift_reach {G : SimpleGraph B} {K : Set B} (hK : ∀ x y, G.Adj x y → x ∈ K → y ∈ K) :
    ∀ {u v : B} (p : G.Walk u v) (hu : u ∈ K) (hv : v ∈ K), (G.induce K).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro u v p
  induction p with
  | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
  | @cons a w c h q ih =>
    intro hu hv
    have hw : w ∈ K := hK a w h hu
    exact (SimpleGraph.Adj.reachable (show (G.induce K).Adj ⟨a, hu⟩ ⟨w, hw⟩ from h)).trans (ih hw hv)

/-- the reduction of the key step of Lemma 6.2 to the component of the support of `β₁`. -/
theorem reduce {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool)
    {β1 β2 b : B →₀ ℝ} (h1 : β1 ∈ positiveRoots cs) (h2 : β2 ∈ positiveRoots cs)
    (hE : E1.Eform (Glue.toF16 χ) e β2 β1 < 0) {a a' : ℝ} (ha : 0 < a) (ha' : 0 ≤ a')
    (hb : b ∈ F16.aPos cs)
    (hz : a * E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) +
      a' * E1.formP M β2 (E1.lamP (Glue.toF16 χ) e b) = 0) :
    E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) ≤ 0 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hEzero⟩ := E1.unitProof_E1 B W M cs (Glue.toF16 χ) e
  obtain ⟨k0, hk0⟩ := Finsupp.ne_iff.1 (Glue.root_ne_zero cs h1.1)
  have hk0' : β1 k0 ≠ 0 := by simpa using hk0
  set G := F16.coxeterGraph M with hG
  let K : Set B := {k | G.Reachable k0 k}
  have hβ1K : ∀ i, β1 i ≠ 0 → i ∈ K := fun i hi => supp_reach cs h1.1 hk0' hi
  have hβ2K : ∀ i, β2 i ≠ 0 → i ∈ K := by
    intro i hi
    by_contra hiK
    have hzero : E1.Eform (Glue.toF16 χ) e β2 β1 = 0 := by
      apply hEzero
      intro k l hk hl hkl
      have hlK : l ∈ K := hβ1K l hl
      apply hiK
      show G.Reachable k0 i
      exact hlK.trans (hkl.symm.trans (supp_reach cs h2.1 hk hi))
    linarith
  by_cases hbK : ∃ k ∈ K, b k ≠ 0
  · obtain ⟨k1, hk1K, hk1⟩ := hbK
    have hbK' : ∀ i, b i ≠ 0 → i ∈ K := fun i hi => hk1K.trans (supp_reach_label cs hb hk1 hi)
    -- the component as a Coxeter system
    let cs' := F13.Para.paraSystem cs K
    have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
      intro k l hkl
      have hc := (χ.comm k.1 l.1 hkl).eq
      show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
      exact hc
    let χ' : F16.Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
    let χ'' : Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
    have hM : ∀ k l, (F13.restrictMatrix M K) k l = M (Subtype.val k) (Subtype.val l) := fun k l => rfl
    have hc : ∀ k, χ'.colour k = (Glue.toF16 χ).colour (Subtype.val k) := fun k => rfl
    obtain ⟨h0, hEq, -, h4⟩ := E4A2.unitProof_E4A2 B W M cs (Glue.toF16 χ) _ _ (F13.restrictMatrix M K) cs' χ'
      Subtype.val Subtype.val_injective hM hc e
    obtain ⟨hAB, -⟩ := E4AB.unitProof_E4AB B W M cs (Glue.toF16 χ) _ _ (F13.restrictMatrix M K) cs' χ'
      Subtype.val Subtype.val_injective hM hc
    -- irreducibility of the component
    have hirr : IsIrreducible (F13.restrictMatrix M K) := by
      show Nonempty K ∧ (F26.coxeterGraph (F13.restrictMatrix M K)).Connected
      refine ⟨⟨⟨k0, SimpleGraph.Reachable.refl k0⟩⟩, ?_⟩
      rw [SimpleGraph.connected_iff]
      refine ⟨?_, ⟨⟨k0, SimpleGraph.Reachable.refl k0⟩⟩⟩
      have hclosed : ∀ x y, G.Adj x y → x ∈ K → y ∈ K := fun x y hxy hx => hx.trans hxy.reachable
      let φ : (G.induce K) →g (F26.coxeterGraph (F13.restrictMatrix M K)) :=
        ⟨fun a => a, fun {a b} h => by
          have h' : G.Adj a.1 b.1 := h
          rw [hG, F16.coxeterGraph, SimpleGraph.fromRel_adj] at h'
          show (F26.coxeterGraph (F13.restrictMatrix M K)).Adj a b
          rw [F26.coxeterGraph, SimpleGraph.fromRel_adj]
          exact ⟨fun hab => h'.1 (congrArg Subtype.val hab), h'.2⟩⟩
      have hreach : ∀ u : K, (F26.coxeterGraph (F13.restrictMatrix M K)).Reachable ⟨k0, SimpleGraph.Reachable.refl k0⟩ u := by
        intro u
        obtain ⟨p⟩ := u.2
        exact (lift_reach hclosed p (SimpleGraph.Reachable.refl k0) u.2).map φ
      intro u v
      exact (hreach u).symm.trans (hreach v)
    -- carry β₁, β₂, b to the component
    have hlift : ∀ x : B →₀ ℝ, x ∈ F16.aPos cs → (∀ i, x i ≠ 0 → i ∈ K) →
        ∃ x' ∈ F16.aPos cs', Finsupp.mapDomain (Subtype.val : K → B) x' = x := by
      intro x hx hxK
      refine (hAB x).2 ⟨hx, fun k hk => ?_⟩
      by_contra hxk
      exact hk ⟨k, hxK k hxk⟩ rfl
    have hlift_pos : ∀ x : B →₀ ℝ, x ∈ positiveRoots cs → (∀ i, x i ≠ 0 → i ∈ K) →
        ∃ x' ∈ positiveRoots cs', Finsupp.mapDomain (Subtype.val : K → B) x' = x := by
      intro x hx hxK
      obtain ⟨x', hx'a, hx'm⟩ := hlift x ((F16.mem_aPos cs x).2 (Or.inl hx)) hxK
      refine ⟨x', ?_, hx'm⟩
      rcases (F16.mem_aPos cs' x').1 hx'a with hp | ⟨i, hi⟩
      · exact hp
      · exfalso
        have hnn : 0 ≤ x' i := by
          have := hx.2 i.1
          rw [← hx'm, Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at this
          exact this
        rw [hi] at hnn
        have h1' : (-F16.simpleRoot i : K →₀ ℝ) i = -1 := by simp [F16.simpleRoot]
        linarith
    obtain ⟨β1', hβ1'p, hβ1'm⟩ := hlift_pos β1 h1 hβ1K
    obtain ⟨β2', hβ2'p, hβ2'm⟩ := hlift_pos β2 h2 hβ2K
    obtain ⟨b', hb'a, hb'm⟩ := hlift b hb hbK'
    have hE' : E1.Eform (Glue.toF16 χ'') e β2' β1' < 0 := by
      have := hEq β2' β1'
      rw [hβ2'm, hβ1'm] at this
      exact this.trans_lt hE
    have hP : ∀ y' : K →₀ ℝ, E1.formP (F13.restrictMatrix M K) y' (E1.lamP (Glue.toF16 χ'') e b') =
        E1.formP M (Finsupp.mapDomain (Subtype.val : K → B) y') (E1.lamP (Glue.toF16 χ) e b) := by
      intro y'
      calc E1.formP (F13.restrictMatrix M K) y' (E1.lamP (Glue.toF16 χ'') e b')
          = E1.formP M (Finsupp.mapDomain (Subtype.val : K → B) y')
              (Finsupp.mapDomain (Subtype.val : K → B) (E1.lamP χ' e b')) := h0 _ _
        _ = E1.formP M (Finsupp.mapDomain (Subtype.val : K → B) (E1.lamP χ' e b'))
              (Finsupp.mapDomain (Subtype.val : K → B) y') := HXE1Aux.fsymm _ _
        _ = E1.formP M (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain (Subtype.val : K → B) b'))
              (Finsupp.mapDomain (Subtype.val : K → B) y') := h4 b' y'
        _ = E1.formP M (Finsupp.mapDomain (Subtype.val : K → B) y')
              (E1.lamP (Glue.toF16 χ) e (Finsupp.mapDomain (Subtype.val : K → B) b')) := HXE1Aux.fsymm _ _
        _ = E1.formP M (Finsupp.mapDomain (Subtype.val : K → B) y') (E1.lamP (Glue.toF16 χ) e b) := by
          rw [hb'm]
    have hz' : a * E1.formP (F13.restrictMatrix M K) β1' (E1.lamP (Glue.toF16 χ'') e b') +
        a' * E1.formP (F13.restrictMatrix M K) β2' (E1.lamP (Glue.toF16 χ'') e b') = 0 := by
      rw [hP, hP, hβ1'm, hβ2'm]
      exact hz
    have := core hirr χ'' e hβ1'p hβ2'p hE' ha ha' hb'a hz'
    rw [hP, hβ1'm] at this
    exact this
  · push_neg at hbK
    rw [pair_lam]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : β1 k = 0
    · simp [hk]
    · simp [hbK k (hβ1K k hk)]

/-- `(β₁, λ_b) ≤ 0`. -/
theorem main_ineq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) {Ψ : Set (B →₀ ℝ)}
    (hΨ : G1.IsPlane (cs := cs) Ψ) {γ β1 β2 b : B →₀ ℝ} (hγ : G1.IsNonBasic cs Ψ γ)
    (h1 : G1.IsBasic cs Ψ β1) (h2 : G1.IsBasic cs Ψ β2) (hne : β2 ≠ β1)
    (hE : E1.Eform (Glue.toF16 χ) e β2 β1 < 0) (hb : b ∈ F16.aPos cs)
    (hz : E1.formP M γ (E1.lamP (Glue.toF16 χ) e b) = 0) :
    E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) ≤ 0 := by
  obtain ⟨a, a', ha, ha', hγeq⟩ := rank2 hΨ hγ h1 h2 hne
  have hz' : a * E1.formP M β1 (E1.lamP (Glue.toF16 χ) e b) +
      a' * E1.formP M β2 (E1.lamP (Glue.toF16 χ) e b) = 0 := by
    rw [← formP_comb, ← hγeq]; exact hz
  exact reduce χ e h1.2.1 h2.2.1 hE ha ha' hb hz'

end Red

end HXG2Aux

theorem G2.unitProof_G2 : G2.UNIT_G2 := by
  intro B W _ M _ _ cs χ e γ b hγ hb hz
  unfold G2.Wall
  refine ⟨hz, ?_⟩
  intro Ψ hΨ hnb β1 hfirst
  obtain ⟨hβ1, β2, hβ2, hne, hE⟩ := hfirst
  exact HXG2Aux.main_ineq χ e hΨ hnb hβ1 hβ2 hne hE hb hz
