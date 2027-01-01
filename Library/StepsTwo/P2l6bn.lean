/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.StepsTwo.P2l6a
public import Library.StepsTwo.P2mobd
public import Library.StepsTwo.P2tinv
public import Library.Base061.RankApi
public import Library.StepsTwo.P2dimyu
public import Library.StepsTwo.P2bsign
public import Library.StepsTwo.P2fspl
public import Library.Base016.Glue
public import Library.Base070.Ncp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L6BN

def UNIT_P2L6BN : Prop := P2L6C.LEM6B

end P2L6BN

namespace P2ALTF

open Module

/-- The sign stratum of `σ`: the points `x ∈ X` with `sign (ℓ i x) = σ i` for every `i`. -/
def stratum {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (X : Submodule ℝ E) (ℓ : Fin n → (E →ₗ[ℝ] ℝ))
    (σ : Fin n → SignType) : Set E :=
  {x | x ∈ X ∧ ∀ i, SignType.sign (ℓ i x) = σ i}

/-- The space of the stratum: the points of `X` on which every form `ℓ i` with `σ i = 0` vanishes. -/
def zeroSp {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (X : Submodule ℝ E) (ℓ : Fin n → (E →ₗ[ℝ] ℝ))
    (σ : Fin n → SignType) : Submodule ℝ E :=
  X ⊓ ⨅ (i : Fin n) (_ : σ i = 0), LinearMap.ker (ℓ i)

open Classical in
/-- The alternating face sum: `∑ (-1)^(dim F)` over the nonempty strata `F`. -/
noncomputable def altSum {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ} (X : Submodule ℝ E)
    (ℓ : Fin n → (E →ₗ[ℝ] ℝ)) : ℤ :=
  ∑ σ : Fin n → SignType, if (stratum X ℓ σ).Nonempty then (-1 : ℤ) ^ finrank ℝ (zeroSp X ℓ σ) else 0

/-- **Lemma 11.1 (alternating face identity)**: (1) the span of a nonempty stratum is its space `zeroSp`; (2) the alternating
sum of the strata of the arrangement on `X` is `(-1)^(dim X)`. -/
def ALTF : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (n : ℕ) (X : Submodule ℝ E)
    (ℓ : Fin n → (E →ₗ[ℝ] ℝ)),
    (∀ σ : Fin n → SignType, (stratum X ℓ σ).Nonempty → Submodule.span ℝ (stratum X ℓ σ) = zeroSp X ℓ σ) ∧
    altSum X ℓ = (-1 : ℤ) ^ finrank ℝ X

def UNIT_P2ALTF : Prop := ALTF

end P2ALTF

namespace P2L6BS

/-- SZ: the signed region count of the arrangement cut out on a flat `Y`: `reg(Y) = ∑_{Z ⊆ Y} (-1)^(dim Y - dim Z) μ(Y, Z)`. -/
def SZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y →
      (P2FSPL.reg cs Y : ℚ) = ∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y),
        (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ)

/-- **Lemma 6 (b), reduced**: -/
def LEM6B_SZ : Prop := P2FSPL.HCOXFACE → SZ → P2L6C.LEM6B

def UNIT_P2L6BS : Prop := LEM6B_SZ

end P2L6BS

namespace P2L6BA

/-- AFL: the alternating face identity on every flat `X`: `∑_{Y ⊆ X} (-1)^(dim X - dim Y) reg(Y) = 1`. -/
def AFL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X →
      ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X),
        (-1 : ℚ) ^ (Module.finrank ℝ X - Module.finrank ℝ Y) * (P2FSPL.reg cs Y : ℚ) = 1

/-- The alternating identity gives the signed region count. -/
def SZ_OF_AFL : Prop := AFL → P2L6BS.SZ

/-- **Lemma 6 (b), reduced**: -/
def LEM6B_AFL : Prop := P2FSPL.HCOXFACE → AFL → P2L6C.LEM6B

def UNIT_P2L6BA : Prop := SZ_OF_AFL ∧ LEM6B_AFL

end P2L6BA

namespace P2L6BF

/-- **Lemma 6 (b), reduced to the face identification alone.** -/
def LEM6B_FACE : Prop := P2FSPL.HCOXFACE → P2L6C.LEM6B

def UNIT_P2L6BF : Prop := P2L6BA.AFL ∧ LEM6B_FACE

end P2L6BF

namespace P2ALTF

open Module

section Proof

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem mem_zeroSp {n : ℕ} {X : Submodule ℝ E} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {σ : Fin n → SignType} {x : E} :
    x ∈ zeroSp X ℓ σ ↔ x ∈ X ∧ ∀ i, σ i = 0 → ℓ i x = 0 := by
  simp [zeroSp, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

theorem stratum_sub {n : ℕ} {X : Submodule ℝ E} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {σ : Fin n → SignType} {x : E}
    (hx : x ∈ stratum X ℓ σ) : x ∈ zeroSp X ℓ σ := by
  refine mem_zeroSp.mpr ⟨hx.1, fun i hi => ?_⟩
  have h := hx.2 i
  rw [hi] at h
  exact sign_eq_zero_iff.mp h

theorem sign_comb {c1 c2 p q : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) (h : SignType.sign p = SignType.sign q) :
    SignType.sign (c1 * p + c2 * q) = SignType.sign p := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have hq : q < 0 := by
      rw [sign_neg hp] at h
      exact sign_eq_neg_one_iff.mp h.symm
    rw [sign_neg hp, sign_neg (by nlinarith)]
  · have hq : q = 0 := by
      rw [hp, sign_zero] at h
      exact sign_eq_zero_iff.mp h.symm
    simp [hp, hq]
  · have hq : 0 < q := by
      rw [sign_pos hp] at h
      exact sign_eq_one_iff.mp h.symm
    rw [sign_pos hp, sign_pos (by nlinarith)]

/-- Openness: a stratum contains a small segment through each of its points in each direction of its space. -/
theorem open_line {n : ℕ} {X : Submodule ℝ E} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {σ : Fin n → SignType} {x y : E}
    (hx : x ∈ stratum X ℓ σ) (hy : y ∈ zeroSp X ℓ σ) :
    ∃ t : ℝ, 0 < t ∧ x + t • y ∈ stratum X ℓ σ ∧ x - t • y ∈ stratum X ℓ σ := by
  obtain ⟨hyX, hyK⟩ := mem_zeroSp.mp hy
  have key : ∀ i, ∀ᶠ t in nhds (0 : ℝ),
      SignType.sign (ℓ i x + t * ℓ i y) = σ i ∧ SignType.sign (ℓ i x - t * ℓ i y) = σ i := by
    intro i
    have hxi := hx.2 i
    have hT1 : Filter.Tendsto (fun t : ℝ => ℓ i x + t * ℓ i y) (nhds 0) (nhds (ℓ i x)) := by
      have := (tendsto_const_nhds (x := ℓ i x)).add
        ((Filter.tendsto_id (x := nhds (0 : ℝ))).mul (tendsto_const_nhds (x := ℓ i y)))
      simpa using this
    have hT2 : Filter.Tendsto (fun t : ℝ => ℓ i x - t * ℓ i y) (nhds 0) (nhds (ℓ i x)) := by
      have := (tendsto_const_nhds (x := ℓ i x)).sub
        ((Filter.tendsto_id (x := nhds (0 : ℝ))).mul (tendsto_const_nhds (x := ℓ i y)))
      simpa using this
    rcases lt_trichotomy (ℓ i x) 0 with h | h | h
    · have e1 := hT1.eventually (gt_mem_nhds h)
      have e2 := hT2.eventually (gt_mem_nhds h)
      filter_upwards [e1, e2] with t ht1 ht2
      rw [← hxi, sign_neg h, sign_neg ht1, sign_neg ht2]
      exact ⟨rfl, rfl⟩
    · have hs : σ i = 0 := by rw [← hxi, h, sign_zero]
      have hyi := hyK i hs
      refine Filter.Eventually.of_forall (fun t => ?_)
      simp [h, hyi, hs]
    · have e1 := hT1.eventually (lt_mem_nhds h)
      have e2 := hT2.eventually (lt_mem_nhds h)
      filter_upwards [e1, e2] with t ht1 ht2
      rw [← hxi, sign_pos h, sign_pos ht1, sign_pos ht2]
      exact ⟨rfl, rfl⟩
  have hall : ∀ᶠ t in nhds (0 : ℝ), ∀ i,
      SignType.sign (ℓ i x + t * ℓ i y) = σ i ∧ SignType.sign (ℓ i x - t * ℓ i y) = σ i :=
    Filter.eventually_all.mpr key
  obtain ⟨t, ht, htpos⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0))).exists
  refine ⟨t, htpos, ⟨X.add_mem hx.1 (X.smul_mem t hyX), fun i => ?_⟩,
    ⟨X.sub_mem hx.1 (X.smul_mem t hyX), fun i => ?_⟩⟩
  · rw [map_add, map_smul, smul_eq_mul]; exact (ht i).1
  · rw [map_sub, map_smul, smul_eq_mul]; exact (ht i).2

/-- Convexity: a form taking both strict signs on a stratum vanishes at a point of it. -/
theorem convex_zero {n : ℕ} {X : Submodule ℝ E} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {σ : Fin n → SignType}
    (l : E →ₗ[ℝ] ℝ) {x1 x2 : E} (h1 : x1 ∈ stratum X ℓ σ) (h2 : x2 ∈ stratum X ℓ σ)
    (ha : 0 < l x1) (hb : l x2 < 0) : ∃ z ∈ stratum X ℓ σ, l z = 0 := by
  set a := l x1
  set b := l x2
  have hab : 0 < a - b := by linarith
  have c1pos : 0 < -b / (a - b) := div_pos (by linarith) hab
  have c2pos : 0 < a / (a - b) := div_pos ha hab
  refine ⟨(-b / (a - b)) • x1 + (a / (a - b)) • x2,
    ⟨X.add_mem (X.smul_mem _ h1.1) (X.smul_mem _ h2.1), fun i => ?_⟩, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      sign_comb c1pos c2pos (by rw [h1.2 i, h2.2 i])]
    exact h1.2 i
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

theorem finrank_inf_ker [FiniteDimensional ℝ E] (K : Submodule ℝ E) (l : E →ₗ[ℝ] ℝ) {y : E} (hy : y ∈ K)
    (hly : l y ≠ 0) : finrank ℝ ↥(K ⊓ LinearMap.ker l) + 1 = finrank ℝ K := by
  have hsup : K ⊔ LinearMap.ker l = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (l v / l y) • y + (v - (l v / l y) • y) := by abel
    rw [hv]
    refine Submodule.add_mem_sup (K.smul_mem _ hy) ?_
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hrange : LinearMap.range l = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨(r / l y) • y, ?_⟩
    rw [map_smul, smul_eq_mul]
    field_simp
  have rn := LinearMap.finrank_range_add_finrank_ker l
  rw [hrange, finrank_top, Module.finrank_self] at rn
  have hs := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker l)
  rw [hsup, finrank_top] at hs
  omega

theorem mem_stratum_cons {n : ℕ} {X : Submodule ℝ E} {l : E →ₗ[ℝ] ℝ} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {s : SignType}
    {τ : Fin n → SignType} {x : E} :
    x ∈ stratum X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ)) (Fin.cons s τ : Fin (n + 1) → SignType) ↔
      x ∈ stratum X ℓ τ ∧ SignType.sign (l x) = s := by
  simp only [stratum, Set.mem_setOf_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  tauto

theorem zeroSp_cons_ne {n : ℕ} {X : Submodule ℝ E} {l : E →ₗ[ℝ] ℝ} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {s : SignType}
    (hs : s ≠ 0) (τ : Fin n → SignType) :
    zeroSp X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ)) (Fin.cons s τ : Fin (n + 1) → SignType) = zeroSp X ℓ τ := by
  ext x
  simp only [mem_zeroSp, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨hX, _, h⟩; exact ⟨hX, h⟩
  · rintro ⟨hX, h⟩; exact ⟨hX, fun h0 => absurd h0 hs, h⟩

theorem zeroSp_cons_zero {n : ℕ} {X : Submodule ℝ E} {l : E →ₗ[ℝ] ℝ} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {s : SignType}
    (hs : s = 0) (τ : Fin n → SignType) :
    zeroSp X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ)) (Fin.cons s τ : Fin (n + 1) → SignType) =
      zeroSp X ℓ τ ⊓ LinearMap.ker l := by
  ext x
  rw [Submodule.mem_inf, mem_zeroSp, mem_zeroSp, LinearMap.mem_ker, Fin.forall_fin_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  constructor
  · rintro ⟨hX, h0, h⟩; exact ⟨⟨hX, h⟩, h0 hs⟩
  · rintro ⟨⟨hX, h⟩, h0⟩; exact ⟨hX, fun _ => h0, h⟩

theorem sum_signType (f : SignType → ℤ) : ∑ s : SignType, f s = f 0 + f (-1) + f 1 := by
  have : (Finset.univ : Finset SignType) = {0, -1, 1} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

open Classical in
theorem fiber [FiniteDimensional ℝ E] {n : ℕ} (X : Submodule ℝ E) (l : E →ₗ[ℝ] ℝ) (ℓ : Fin n → (E →ₗ[ℝ] ℝ))
    (τ : Fin n → SignType) :
    (∑ s : SignType, if (stratum X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
        (Fin.cons s τ : Fin (n + 1) → SignType)).Nonempty then
        (-1 : ℤ) ^ finrank ℝ (zeroSp X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
          (Fin.cons s τ : Fin (n + 1) → SignType)) else 0) =
      if (stratum X ℓ τ).Nonempty then (-1 : ℤ) ^ finrank ℝ (zeroSp X ℓ τ) else 0 := by
  have hne : ∀ s : SignType, (stratum X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
      (Fin.cons s τ : Fin (n + 1) → SignType)).Nonempty ↔ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = s := by
    intro s
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, (mem_stratum_cons.mp hx).1, (mem_stratum_cons.mp hx).2⟩
    · rintro ⟨x, hx, hs⟩; exact ⟨x, mem_stratum_cons.mpr ⟨hx, hs⟩⟩
  have hsum : ∀ s : SignType, (if (stratum X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
        (Fin.cons s τ : Fin (n + 1) → SignType)).Nonempty then
        (-1 : ℤ) ^ finrank ℝ (zeroSp X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
          (Fin.cons s τ : Fin (n + 1) → SignType)) else 0) =
      if (∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = s) then
        (if s = 0 then (-1 : ℤ) ^ finrank ℝ ↥(zeroSp X ℓ τ ⊓ LinearMap.ker l) else (-1 : ℤ) ^ finrank ℝ (zeroSp X ℓ τ))
        else 0 := by
    intro s
    by_cases hF : (stratum X (Fin.cons l ℓ : Fin (n + 1) → (E →ₗ[ℝ] ℝ))
        (Fin.cons s τ : Fin (n + 1) → SignType)).Nonempty
    · rw [if_pos hF, if_pos ((hne s).mp hF)]
      by_cases hs : s = 0
      · rw [if_pos hs, zeroSp_cons_zero hs]
      · rw [if_neg hs, zeroSp_cons_ne hs]
    · rw [if_neg hF, if_neg (fun h => hF ((hne s).mpr h))]
  rw [Finset.sum_congr rfl (fun s _ => hsum s), sum_signType]
  have n1 : (-1 : SignType) ≠ 0 := by decide
  have n2 : (1 : SignType) ≠ 0 := by decide
  simp only [n1, n2, if_true, if_false, eq_self_iff_true]
  by_cases hF : (stratum X ℓ τ).Nonempty
  swap
  · have : ∀ s : SignType, ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = s :=
      fun s ⟨x, hx, _⟩ => hF ⟨x, hx⟩
    rw [if_neg (this 0), if_neg (this (-1)), if_neg (this 1), if_neg hF]
    ring
  rw [if_pos hF]
  obtain ⟨x0, hx0⟩ := hF
  set K := zeroSp X ℓ τ
  by_cases hA : ∀ y ∈ K, l y = 0
  · have hKle : K ⊓ LinearMap.ker l = K := inf_eq_left.mpr (fun y hy => (LinearMap.mem_ker).mpr (hA y hy))
    have h0 : ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 0 := ⟨x0, hx0, by rw [hA x0 (stratum_sub hx0), sign_zero]⟩
    have hm : ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = -1 := by
      rintro ⟨x, hx, h⟩; rw [hA x (stratum_sub hx), sign_zero] at h; exact absurd h (by decide)
    have hp : ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 1 := by
      rintro ⟨x, hx, h⟩; rw [hA x (stratum_sub hx), sign_zero] at h; exact absurd h (by decide)
    rw [if_pos h0, if_neg hm, if_neg hp, hKle]
    ring
  push_neg at hA
  obtain ⟨y, hyK, hly⟩ := hA
  have hdim := finrank_inf_ker K l hyK hly
  by_cases hB1 : ∃ x ∈ stratum X ℓ τ, l x = 0
  · obtain ⟨x, hx, hlx⟩ := hB1
    obtain ⟨t, htpos, hplus, hminus⟩ := open_line hx hyK
    have hlp : l (x + t • y) = t * l y := by rw [map_add, map_smul, smul_eq_mul, hlx, zero_add]
    have hlm : l (x - t • y) = -(t * l y) := by rw [map_sub, map_smul, smul_eq_mul, hlx, zero_sub]
    have h0 : ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 0 := ⟨x, hx, by rw [hlx, sign_zero]⟩
    have hboth : (∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = -1) ∧ (∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 1) := by
      rcases lt_or_gt_of_ne hly with hneg | hpos
      · exact ⟨⟨x + t • y, hplus, by rw [hlp, sign_neg (by nlinarith)]⟩,
          ⟨x - t • y, hminus, by rw [hlm, sign_pos (by nlinarith)]⟩⟩
      · exact ⟨⟨x - t • y, hminus, by rw [hlm, sign_neg (by nlinarith)]⟩,
          ⟨x + t • y, hplus, by rw [hlp, sign_pos (by nlinarith)]⟩⟩
    rw [if_pos h0, if_pos hboth.1, if_pos hboth.2, ← hdim, pow_succ]
    ring
  · push_neg at hB1
    have h0 : ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 0 := by
      rintro ⟨x, hx, h⟩; exact hB1 x hx (sign_eq_zero_iff.mp h)
    rw [if_neg h0]
    rcases lt_or_gt_of_ne (hB1 x0 hx0) with hneg | hpos
    · have hm : ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = -1 := ⟨x0, hx0, sign_neg hneg⟩
      have hp : ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 1 := by
        rintro ⟨x, hx, h⟩
        obtain ⟨z, hz, hlz⟩ := convex_zero l hx hx0 (sign_eq_one_iff.mp h) hneg
        exact hB1 z hz hlz
      rw [if_pos hm, if_neg hp]
      ring
    · have hp : ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = 1 := ⟨x0, hx0, sign_pos hpos⟩
      have hm : ¬ ∃ x ∈ stratum X ℓ τ, SignType.sign (l x) = -1 := by
        rintro ⟨x, hx, h⟩
        obtain ⟨z, hz, hlz⟩ := convex_zero l hx0 hx hpos (sign_eq_neg_one_iff.mp h)
        exact hB1 z hz hlz
      rw [if_neg hm, if_pos hp]
      ring

theorem span_stratum {n : ℕ} {X : Submodule ℝ E} {ℓ : Fin n → (E →ₗ[ℝ] ℝ)} {σ : Fin n → SignType}
    (hne : (stratum X ℓ σ).Nonempty) : Submodule.span ℝ (stratum X ℓ σ) = zeroSp X ℓ σ := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => stratum_sub hx)
  · intro y hy
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨t, htpos, hplus, _⟩ := open_line hx0 hy
    have hyeq : y = t⁻¹ • ((x0 + t • y) - x0) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    rw [hyeq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hplus) (Submodule.subset_span hx0))

open Classical in
theorem altSum_eq [FiniteDimensional ℝ E] : ∀ (n : ℕ) (X : Submodule ℝ E) (ℓ : Fin n → (E →ₗ[ℝ] ℝ)),
    altSum X ℓ = (-1 : ℤ) ^ finrank ℝ X := by
  intro n
  induction n with
  | zero =>
    intro X ℓ
    have hz : ∀ σ : Fin 0 → SignType, zeroSp X ℓ σ = X := by
      intro σ; ext x; simp [mem_zeroSp]
    have hn : ∀ σ : Fin 0 → SignType, (stratum X ℓ σ).Nonempty :=
      fun σ => ⟨0, X.zero_mem, fun i => i.elim0⟩
    unfold altSum
    rw [Fintype.sum_unique]
    rw [if_pos (hn _), hz]
  | succ n ih =>
    intro X ℓ
    rw [← Fin.cons_self_tail ℓ]
    unfold altSum
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => SignType)).sum_comp]
    rw [Fintype.sum_prod_type_right]
    have := ih X (Fin.tail ℓ)
    unfold altSum at this
    rw [← this]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    exact fiber X (ℓ 0) (Fin.tail ℓ) τ

end Proof

theorem unitProof_P2ALTF : UNIT_P2ALTF := by
  intro E _ _ _ n X ℓ
  exact ⟨fun σ hne => span_stratum hne, altSum_eq n X ℓ⟩

end P2ALTF

namespace HXP2L6BSAux

open P2L1F

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

open Classical in
/-- The dual Moebius recursion as a finite sum: -/
theorem collapse {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) {Z Z1 : S} (hZ : P2T1.IsFlat cs Z)
    (hZ1 : P2T1.IsFlat cs Z1) :
    ∑ Y ∈ HXP2L6AAux.Fl cs, (if Z ≤ Y ∧ Y ≤ Z1 then (μ Y Z : ℚ) else 0) = if Z = Z1 then 1 else 0 := by
  by_cases he : Z = Z1
  · subst he
    rw [if_pos rfl, Finset.sum_eq_single Z]
    · rw [if_pos ⟨le_rfl, le_rfl⟩, hμ.1 Z hZ]; simp
    · intro Y _ hYZ
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hYZ (le_antisymm h2 h1)
    · intro h
      exact absurd ((HXP2L6AAux.mem_Fl cs Z).2 hZ) h
  · rw [if_neg he]
    have h := HXP2MOBDAux.mobdual cs μ hμ Z Z1 hZ hZ1 he
    have e : (∑ᶠ (V : S) (_ : P2T1.IsFlat cs V ∧ Z ≤ V ∧ V ≤ Z1), μ V Z) =
        ∑ V ∈ HXP2L6AAux.Fl cs, if Z ≤ V ∧ V ≤ Z1 then μ V Z else 0 :=
      HXP2L6AAux.fsum cs (fun V => Z ≤ V ∧ V ≤ Z1) (fun V => μ V Z)
    rw [e] at h
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    simp only [Int.cast_sum, Int.cast_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun Y _ => ?_) h'
    split_ifs <;> simp

open Classical in
/-- **The signed sum** : `∑_{Y ⊆ X} (-1)^(dim Y) reg(Y) T(Y, X; -m) = ∑_{V ⊆ X} μ(X, V) (-1 - m h)^(dim V)`,
with `reg(Y) = ∑_{Z ⊆ Y} |μ(Y, Z)|`, from the sign rule of `μ`, Lemma 1 (1), (2), the dual recursion and `D B_(-m) D = B_m`. -/
theorem sigma (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) {μ : S → S → ℤ} {ν : Set W → S → S → ℤ} {a : S → S → ℚ}
    (hμ : P2T1.IsMobius cs μ)
    (hν : ∀ (Y : S) (C : Set W), P2T1.IsFlat cs Y → IsComp cs Y C → IsMobiusC cs C (ν C))
    (hsg : ∀ Y Z : S, P2T1.IsFlat cs Y → P2T1.IsFlat cs Z → Z ≤ Y →
      a Y Z = (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ))
    {X : S} (hX : P2T1.IsFlat cs X) (m : ℤ) :
    ∑ Y ∈ HXP2L6AAux.Fl cs, (if Y ≤ X then (-1 : ℚ) ^ Module.finrank ℝ Y *
        (∑ Z ∈ HXP2L6AAux.Fl cs, if Z ≤ Y then a Y Z else 0) * Tm cs ν Y X (-m) else 0) =
      ∑ V ∈ HXP2L6AAux.Fl cs, if V ≤ X then (μ X V : ℚ) * (-1 - (m : ℚ) * (P2L2.hC χ : ℚ)) ^ Module.finrank ℝ V
        else 0 := by
  have L := P2L1F.unitProof_P2L1F B W M cs χ hirr μ hμ ν hν
  have fl : ∀ Y ∈ HXP2L6AAux.Fl cs, P2T1.IsFlat cs Y := fun Y hY => (HXP2L6AAux.mem_Fl cs Y).1 hY
  set F := HXP2L6AAux.Fl cs with hF
  let G : S → ℚ := fun Z1 => ∑ Z2 ∈ F, if Z1 ≤ Z2 ∧ Z2 ≤ X then Bm cs Z1 Z2 (-m) * (μ X Z2 : ℚ) else 0
  have hT : ∀ Y ∈ F, Y ≤ X → Tm cs ν Y X (-m) = ∑ Z1 ∈ F, if Y ≤ Z1 ∧ Z1 ≤ X then G Z1 else 0 := by
    intro Y hY hYX
    rw [L.1 Y X (fl Y hY) hX hYX (-m)]
    have e := HXP2L6AAux.fsum cs (fun Z1 => Y ≤ Z1 ∧ Z1 ≤ X) (fun Z1 =>
      ∑ᶠ (Z₂ : S) (_ : P2T1.IsFlat cs Z₂ ∧ Z1 ≤ Z₂ ∧ Z₂ ≤ X), Bm cs Z1 Z₂ (-m) * (μ X Z₂ : ℚ))
    refine e.trans (Finset.sum_congr rfl fun Z1 _ => ?_)
    split_ifs
    · exact HXP2L6AAux.fsum cs (fun Z2 => Z1 ≤ Z2 ∧ Z2 ≤ X) (fun Z2 => Bm cs Z1 Z2 (-m) * (μ X Z2 : ℚ))
    · rfl
  have hin : ∀ Y ∈ F, (-1 : ℚ) ^ Module.finrank ℝ Y * (∑ Z ∈ F, if Z ≤ Y then a Y Z else 0) =
      ∑ Z ∈ F, if Z ≤ Y then (-1 : ℚ) ^ Module.finrank ℝ Z * (μ Y Z : ℚ) else 0 := by
    intro Y hY
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ => ?_
    split_ifs with hZY
    · rw [hsg Y Z (fl Y hY) (fl Z hZ) hZY]
      obtain ⟨a, ha⟩ : ∃ a, Module.finrank ℝ Y = a + Module.finrank ℝ Z :=
        ⟨_, (Nat.sub_add_cancel (Submodule.finrank_mono hZY)).symm⟩
      rw [ha, Nat.add_sub_cancel, pow_add]
      rcases neg_one_pow_eq_or ℚ a with h | h <;> rw [h] <;> ring
    · simp
  have hbs : ∀ Z ∈ F, ∀ Z2 ∈ F, Z ≤ Z2 →
      (-1 : ℚ) ^ Module.finrank ℝ Z * Bm cs Z Z2 (-m) = (-1 : ℚ) ^ Module.finrank ℝ Z2 * Bm cs Z Z2 m := by
    intro Z hZ Z2 hZ2 hle
    rw [P2BSIGN.unitProof_P2BSIGN B W M cs χ hirr Z Z2 (fl Z hZ) (fl Z2 hZ2) hle m]
    obtain ⟨a, ha⟩ : ∃ a, Module.finrank ℝ Z2 = a + Module.finrank ℝ Z :=
      ⟨_, (Nat.sub_add_cancel (Submodule.finrank_mono hle)).symm⟩
    rw [ha, Nat.add_sub_cancel, pow_add]
    ring
  have hc2 : ∀ Z2 ∈ F, (∑ Z ∈ F, if Z ≤ Z2 then Bm cs Z Z2 m else 0) =
      (1 + (m : ℚ) * (P2L2.hC χ : ℚ)) ^ Module.finrank ℝ Z2 := by
    intro Z2 hZ2
    rw [← L.2.1 Z2 (fl Z2 hZ2) m]
    exact (HXP2L6AAux.fsum cs (fun Z => Z ≤ Z2) (fun Z => Bm cs Z Z2 m)).symm
  calc _ = ∑ Y ∈ F, ∑ Z ∈ F, ∑ Z1 ∈ F, (if Y ≤ X ∧ Z ≤ Y ∧ Y ≤ Z1 ∧ Z1 ≤ X then
          (-1 : ℚ) ^ Module.finrank ℝ Z * (μ Y Z : ℚ) * G Z1 else 0) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        by_cases hYX : Y ≤ X
        · rw [if_pos hYX, hin Y hY, hT Y hY hYX, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z1 _ => ?_
          by_cases h1 : Z ≤ Y <;> by_cases h2 : Y ≤ Z1 ∧ Z1 ≤ X <;> simp [h1, h2, hYX]
        · rw [if_neg hYX]
          symm
          refine Finset.sum_eq_zero fun Z _ => Finset.sum_eq_zero fun Z1 _ => ?_
          rw [if_neg]
          exact fun h => hYX h.1
    _ = ∑ Z ∈ F, ∑ Z1 ∈ F, ∑ Y ∈ F, (if Y ≤ X ∧ Z ≤ Y ∧ Y ≤ Z1 ∧ Z1 ≤ X then
          (-1 : ℚ) ^ Module.finrank ℝ Z * (μ Y Z : ℚ) * G Z1 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Z _ => Finset.sum_comm
    _ = ∑ Z ∈ F, ∑ Z1 ∈ F, (if Z1 ≤ X then (-1 : ℚ) ^ Module.finrank ℝ Z * G Z1 *
          (if Z = Z1 then 1 else 0) else 0) := by
        refine Finset.sum_congr rfl fun Z hZ => Finset.sum_congr rfl fun Z1 hZ1 => ?_
        rw [← collapse cs hμ (fl Z hZ) (fl Z1 hZ1)]
        by_cases hZ1X : Z1 ≤ X
        · rw [if_pos hZ1X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases h1 : Z ≤ Y ∧ Y ≤ Z1
          · rw [if_pos ⟨h1.2.trans hZ1X, h1.1, h1.2, hZ1X⟩, if_pos h1]; ring
          · rw [if_neg (fun h => h1 ⟨h.2.1, h.2.2.1⟩), if_neg h1]; ring
        · rw [if_neg hZ1X]
          exact Finset.sum_eq_zero fun Y _ => if_neg fun h => hZ1X h.2.2.2
    _ = ∑ Z ∈ F, if Z ≤ X then (-1 : ℚ) ^ Module.finrank ℝ Z * G Z else 0 := by
        refine Finset.sum_congr rfl fun Z hZ => ?_
        rw [Finset.sum_eq_single Z]
        · by_cases hZX : Z ≤ X <;> simp [hZX]
        · intro Z1 _ hne
          rw [if_neg (Ne.symm hne)]; simp
        · intro h; exact absurd hZ h
    _ = ∑ Z ∈ F, ∑ Z2 ∈ F, (if Z ≤ Z2 ∧ Z2 ≤ X then
          (-1 : ℚ) ^ Module.finrank ℝ Z2 * Bm cs Z Z2 m * (μ X Z2 : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun Z hZ => ?_
        by_cases hZX : Z ≤ X
        · rw [if_pos hZX, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z2 hZ2 => ?_
          by_cases h1 : Z ≤ Z2 ∧ Z2 ≤ X
          · rw [if_pos h1, if_pos h1, ← mul_assoc, hbs Z hZ Z2 hZ2 h1.1]
          · rw [if_neg h1, if_neg h1, mul_zero]
        · rw [if_neg hZX]
          symm
          exact Finset.sum_eq_zero fun Z2 _ => if_neg fun h => hZX (h.1.trans h.2)
    _ = ∑ Z2 ∈ F, if Z2 ≤ X then (-1 : ℚ) ^ Module.finrank ℝ Z2 * (μ X Z2 : ℚ) *
          (∑ Z ∈ F, if Z ≤ Z2 then Bm cs Z Z2 m else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z2 _ => ?_
        by_cases hZ2X : Z2 ≤ X
        · rw [if_pos hZ2X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z _ => ?_
          by_cases h1 : Z ≤ Z2 <;> simp [h1, hZ2X] <;> ring
        · rw [if_neg hZ2X]
          exact Finset.sum_eq_zero fun Z _ => if_neg fun h => hZ2X h.2
    _ = _ := by
        refine Finset.sum_congr rfl fun Z2 hZ2 => ?_
        split_ifs
        · rw [hc2 Z2 hZ2, show (-1 - (m : ℚ) * (P2L2.hC χ : ℚ)) = (-1) * (1 + (m : ℚ) * (P2L2.hC χ : ℚ)) by ring,
            mul_pow]
          ring
        · rfl

end HXP2L6BSAux

namespace HXP2L6BSAux

open P2L1F F16

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

/-- `Y_U` is a flat. -/
theorem YU_flat (U : Finset B) : P2T1.IsFlat cs (P2L6C.YU cs U) := by
  classical
  refine ⟨(Finset.univ \ U).image cs.simple, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
    exact cs.isReflection_simple i
  · ext v
    simp only [P2L6C.YU, Submodule.mem_iInf, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro h t ⟨i, hi, rfl⟩
      exact h i hi
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩

/-- The orbit of `X` is carried to itself by every `u`. -/
theorem st_tr (X Z : S) (u : W) : P2L2.SameType cs X (HXP2L6AAux.tr cs u Z) ↔ P2L2.SameType cs X Z := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨u⁻¹ * v, ?_⟩
    have h := congrArg (HXP2L6AAux.tr cs u⁻¹) hv
    rw [HXP2L6AAux.tr_inv_tr] at h
    rw [h]
    exact (HXP2L6AAux.tr_mul cs u⁻¹ v X).symm
  · rintro ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    rw [hv]
    exact (HXP2L6AAux.tr_mul cs u v X).symm

open Classical in

theorem avg_W {ν : Set W → S → S → ℤ}
    (hν : ∀ (Y : S) (C : Set W), P2T1.IsFlat cs Y → IsComp cs Y C → IsMobiusC cs C (ν C))
    (X Y0 : S) (hY0 : P2T1.IsFlat cs Y0) (m : ℤ) :
    (Fintype.card W : ℚ) * (∑ X1 ∈ HXP2L6AAux.Fl cs, if P2L2.SameType cs X X1 ∧ Y0 ≤ X1 then Tm cs ν Y0 X1 m else 0) =
      ∑ u : W, ∑ X1 ∈ HXP2L6AAux.Fl cs, if P2L2.SameType cs X X1 ∧ HXP2L6AAux.tr cs u Y0 ≤ X1 then
        Tm cs ν (HXP2L6AAux.tr cs u Y0) X1 m else 0 := by
  have hu : ∀ u : W, (∑ X1 ∈ HXP2L6AAux.Fl cs, if P2L2.SameType cs X X1 ∧ HXP2L6AAux.tr cs u Y0 ≤ X1 then
        Tm cs ν (HXP2L6AAux.tr cs u Y0) X1 m else 0) =
      ∑ X1 ∈ HXP2L6AAux.Fl cs, if P2L2.SameType cs X X1 ∧ Y0 ≤ X1 then Tm cs ν Y0 X1 m else 0 := by
    intro u
    rw [← HXP2L6AAux.fsum cs (fun X1 => P2L2.SameType cs X X1 ∧ HXP2L6AAux.tr cs u Y0 ≤ X1)
        (fun X1 => Tm cs ν (HXP2L6AAux.tr cs u Y0) X1 m),
      ← HXP2L6AAux.fsum cs (fun X1 => P2L2.SameType cs X X1 ∧ Y0 ≤ X1) (fun X1 => Tm cs ν Y0 X1 m)]
    rw [HXP2L6AAux.sum_tr cs u (fun Z => P2L2.SameType cs X Z ∧ Y0 ≤ Z)
      (fun Z => P2L2.SameType cs X Z ∧ HXP2L6AAux.tr cs u Y0 ≤ Z)
      (fun Z => by simp only [st_tr, HXP2L6AAux.tr_le_iff])]
    apply finsum_mem_congr (s := {Z : S | P2T1.IsFlat cs Z ∧ P2L2.SameType cs X Z ∧ Y0 ≤ Z}) rfl
    intro Z hZ
    exact P2TINV.unitProof_P2TINV B W M cs ν hν Y0 Z hY0 hZ.1 u m
  rw [Finset.sum_congr rfl fun u _ => hu u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open Classical in
/-- Grouping the `u` by `Y = u Y_0`. -/
theorem fiber (Y0 : S) (hY0 : P2T1.IsFlat cs Y0) (h : S → ℚ) :
    ∑ u : W, h (HXP2L6AAux.tr cs u Y0) =
      ∑ Y ∈ HXP2L6AAux.Fl cs, ((Finset.univ.filter (fun u : W => Y0.map (CoxeterSystem.geometricRepresentation cs u) = Y)).card : ℚ) * h Y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := HXP2L6AAux.Fl cs)
    (g := fun u => HXP2L6AAux.tr cs u Y0) (fun u _ => (HXP2L6AAux.mem_Fl cs _).2 (HXP2L6AAux.tr_flat cs u hY0))]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]

end HXP2L6BSAux

open HXP2L6BSAux in
open Classical in
theorem P2L6BS.unitProof_P2L6BS : P2L6BS.UNIT_P2L6BS := by
  intro hcox hsz B W _ _ _ _ _ M cs χ μ ν hS X hX m
  obtain ⟨hirr, hμ, hν⟩ := hS
  let a : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℚ :=
    fun Y Z => (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ)
  have fl : ∀ Y ∈ HXP2L6AAux.Fl cs, P2T1.IsFlat cs Y := fun Y hY => (HXP2L6AAux.mem_Fl cs Y).1 hY
  have hW : (Fintype.card W : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNX := HXP2L6AAux.cardN_ne_zero cs X
  set F := HXP2L6AAux.Fl cs with hF
  set k := Module.finrank ℝ X with hk
  -- the count of the u with u Y_U = Y
  let cnt : Finset B → Submodule ℝ (B →₀ ℝ) → ℚ := fun U Y =>
    ((Finset.univ.filter (fun u : W => (P2L6C.YU cs U).map (F16.CoxeterSystem.geometricRepresentation cs u) = Y)).card : ℚ)
  have hsw : ∀ (U : Finset B) (Y : Submodule ℝ (B →₀ ℝ)),
      (-1 : ℚ) ^ U.card * cnt U Y = (-1 : ℚ) ^ Module.finrank ℝ Y * cnt U Y := by
    intro U Y
    by_cases hne : (Finset.univ.filter
        (fun u : W => (P2L6C.YU cs U).map (F16.CoxeterSystem.geometricRepresentation cs u) = Y)).Nonempty
    · obtain ⟨u, hu⟩ := hne
      have hu' := (Finset.mem_filter.1 hu).2
      have hd : Module.finrank ℝ Y = U.card := by
        rw [← hu']
        exact (HXP2L6AAux.finrank_tr cs u _).trans (P2DIMYU.unitProof_P2DIMYU B W M cs U)
      rw [hd]
    · simp only [cnt, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero, mul_zero]
  -- each U
  have hterm : ∀ U : Finset B, (-1 : ℚ) ^ (k + U.card) * P2L6C.KcircY cs ν (P2L6C.YU cs U) X (-m) =
      (-1 : ℚ) ^ k * ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
        ∑ X1 ∈ F, ∑ Y ∈ F, (if P2L2.SameType cs X X1 ∧ Y ≤ X1 then
          (-1 : ℚ) ^ Module.finrank ℝ Y * (cnt U Y / (P2T1.cardWX cs (P2L6C.YU cs U) : ℚ)) * P2L1F.Tm cs ν Y X1 (-m) else 0) := by
    intro U
    have hY0 := YU_flat cs U
    have hWY := HXP2L6AAux.cardWX_ne_zero cs (P2L6C.YU cs U)
    have eK : P2L6C.KcircY cs ν (P2L6C.YU cs U) X (-m) =
        ((P2T1.cardWX cs X : ℚ) / (P2T1.cardWX cs (P2L6C.YU cs U) : ℚ)) *
          ∑ X1 ∈ F, if P2L2.SameType cs X X1 ∧ P2L6C.YU cs U ≤ X1 then P2L1F.Tm cs ν (P2L6C.YU cs U) X1 (-m) else 0 := by
      unfold P2L6C.KcircY
      congr 1
      exact HXP2L6AAux.fsum cs (fun X1 => P2L2.SameType cs X X1 ∧ P2L6C.YU cs U ≤ X1)
        (fun X1 => P2L1F.Tm cs ν (P2L6C.YU cs U) X1 (-m))
    have hA := avg_W cs hν X (P2L6C.YU cs U) hY0 (-m)
    rw [← hF] at hA
    rw [Finset.sum_comm] at hA
    have hB : ∀ X1 ∈ F, (∑ u : W, if P2L2.SameType cs X X1 ∧ HXP2L6AAux.tr cs u (P2L6C.YU cs U) ≤ X1 then
          P2L1F.Tm cs ν (HXP2L6AAux.tr cs u (P2L6C.YU cs U)) X1 (-m) else 0) =
        ∑ Y ∈ F, cnt U Y * (if P2L2.SameType cs X X1 ∧ Y ≤ X1 then P2L1F.Tm cs ν Y X1 (-m) else 0) := fun X1 _ =>
      fiber cs (P2L6C.YU cs U) hY0 (fun Y => if P2L2.SameType cs X X1 ∧ Y ≤ X1 then P2L1F.Tm cs ν Y X1 (-m) else 0)
    rw [Finset.sum_congr rfl hB] at hA
    have hS0 : (∑ X1 ∈ F, if P2L2.SameType cs X X1 ∧ P2L6C.YU cs U ≤ X1 then P2L1F.Tm cs ν (P2L6C.YU cs U) X1 (-m) else 0) =
        (1 / (Fintype.card W : ℚ)) *
          ∑ X1 ∈ F, ∑ Y ∈ F, cnt U Y * (if P2L2.SameType cs X X1 ∧ Y ≤ X1 then P2L1F.Tm cs ν Y X1 (-m) else 0) := by
      rw [← hA, ← mul_assoc, one_div, inv_mul_cancel₀ hW, one_mul]
    rw [eK, hS0]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X1 _ => Finset.sum_congr rfl fun Y _ => ?_
    split_ifs
    · have h := hsw U Y
      rw [pow_add]
      linear_combination ((-1 : ℚ) ^ k * (P2T1.cardWX cs X : ℚ) * P2L1F.Tm cs ν Y X1 (-m) /
        ((P2T1.cardWX cs (P2L6C.YU cs U) : ℚ) * (Fintype.card W : ℚ))) * h
    · simp
  -- the face count and the signed sum
  have hreg : ∀ Y ∈ F, (∑ U : Finset B, cnt U Y / (P2T1.cardWX cs (P2L6C.YU cs U) : ℚ)) =
      ∑ Z ∈ F, if Z ≤ Y then a Y Z else 0 := by
    intro Y hY
    exact (hcox B W M cs Y (fl Y hY)).trans ((hsz B W M cs μ hμ Y (fl Y hY)).trans
      (HXP2L6AAux.fsum cs (fun Z => Z ≤ Y) (fun Z => a Y Z)))
  have hmu' : ∀ Y Z : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → P2T1.IsFlat cs Z → Z ≤ Y →
      a Y Z = (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ) :=
    fun _ _ _ _ _ => rfl
  set t : ℤ := -(m * (P2L2.hC χ : ℤ)) - 1 with ht
  have hchi : ∀ X1 ∈ F, P2L2.SameType cs X X1 →
      (∑ Y ∈ F, if Y ≤ X1 then (-1 : ℚ) ^ Module.finrank ℝ Y *
        (∑ Z ∈ F, if Z ≤ Y then a Y Z else 0) * P2L1F.Tm cs ν Y X1 (-m) else 0) = (P2T1.chiX cs μ X t : ℚ) := by
    intro X1 hX1 hst
    rw [sigma cs χ hirr hμ hν hmu' (fl X1 hX1) m]
    obtain ⟨u, rfl⟩ := hst
    have e5 : P2T1.chiX cs μ (HXP2L6AAux.tr cs u X) t = P2T1.chiX cs μ X t := by
      unfold P2T1.chiX
      exact HXP2L6AAux.sum_below_tr cs hμ u hX (fun a d => a * t ^ d)
    have e6 : P2T1.chiX cs μ (HXP2L6AAux.tr cs u X) t =
        ∑ V ∈ F, if V ≤ HXP2L6AAux.tr cs u X then μ (HXP2L6AAux.tr cs u X) V * t ^ Module.finrank ℝ V else 0 :=
      HXP2L6AAux.fsum cs (fun V => V ≤ HXP2L6AAux.tr cs u X)
        (fun V => μ (HXP2L6AAux.tr cs u X) V * t ^ Module.finrank ℝ V)
    rw [← e5, e6, Int.cast_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    split_ifs
    · rw [ht]; push_cast; ring
    · simp
  -- assembling
  have hQ : (∑ U : Finset B, (-1 : ℚ) ^ (k + U.card) * P2L6C.KcircY cs ν (P2L6C.YU cs U) X (-m)) =
      (-1 : ℚ) ^ k * ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
        ∑ X1 ∈ F, if P2L2.SameType cs X X1 then (P2T1.chiX cs μ X t : ℚ) else 0 := by
    rw [Finset.sum_congr rfl fun U _ => hterm U, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun X1 hX1 => ?_
    rw [Finset.sum_comm]
    by_cases hst : P2L2.SameType cs X X1
    · rw [if_pos hst, ← hchi X1 hX1 hst]
      refine Finset.sum_congr rfl fun Y hY => ?_
      by_cases hYX : Y ≤ X1
      · rw [if_pos hYX, ← hreg Y hY, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [if_pos ⟨hst, hYX⟩]
      · rw [if_neg hYX]
        exact Finset.sum_eq_zero fun U _ => if_neg fun h => hYX h.2
    · rw [if_neg hst]
      exact Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun U _ => if_neg fun h => hst h.1
  have hset : {Y : Submodule ℝ (B →₀ ℝ) | P2L2.SameType cs X Y} =
      ((F.filter (fun Y => P2L2.SameType cs X Y) : Finset _) : Set _) := by
    ext Y
    constructor
    · intro h
      have hYf : P2T1.IsFlat cs Y := by
        obtain ⟨u, rfl⟩ := h
        exact HXP2L6AAux.tr_flat cs u hX
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(HXP2L6AAux.mem_Fl cs Y).2 hYf, h⟩)
    · intro h
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
  have horb : (∑ X1 ∈ F, if P2L2.SameType cs X X1 then (P2T1.chiX cs μ X t : ℚ) else 0) =
      ({Y : Submodule ℝ (B →₀ ℝ) | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.chiX cs μ X t : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hset, Set.ncard_coe_finset]
  have ho : ({Y : Submodule ℝ (B →₀ ℝ) | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.cardN cs X : ℚ) =
      (Fintype.card W : ℚ) := by exact_mod_cast HXP2L6AAux.orbit_count cs X
  have hfin : (∑ U : Finset B, (-1 : ℚ) ^ (k + U.card) * P2L6C.KcircY cs ν (P2L6C.YU cs U) X (-m)) =
      (-1 : ℚ) ^ k * (P2T1.chiX cs μ X t : ℚ) * (P2T1.cardWX cs X : ℚ) / (P2T1.cardN cs X : ℚ) := by
    have hn : ({Y : Submodule ℝ (B →₀ ℝ) | P2L2.SameType cs X Y}.ncard : ℚ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at ho
      exact hW ho.symm
    rw [hQ, horb, ← ho]
    field_simp
  unfold P2L6C.Fcirc
  rw [show (-((m : ℂ) * (P2L2.hC χ : ℂ)) - 1) = ((t : ℤ) : ℂ) by rw [ht]; push_cast; ring,
    HXP2C2PFAux.chiPoly_eval cs μ X t, ← hk, hfin]
  push_cast
  ring

open Classical in
theorem P2L6BA.sz_of_afl : P2L6BA.SZ_OF_AFL := by
  intro haf B W _ _ _ _ _ M cs μ hμ Y hY
  set F := HXP2L6AAux.Fl cs with hF
  have fl : ∀ Z ∈ F, P2T1.IsFlat cs Z := fun Z hZ => (HXP2L6AAux.mem_Fl cs Z).1 hZ
  set g : Submodule ℝ (B →₀ ℝ) → ℚ := fun V => (-1 : ℚ) ^ Module.finrank ℝ V * (P2FSPL.reg cs V : ℚ) with hg
  have sgn : ∀ (V Z : Submodule ℝ (B →₀ ℝ)), V ≤ Z → ∀ c : ℚ,
      (-1 : ℚ) ^ Module.finrank ℝ Z * ((-1 : ℚ) ^ (Module.finrank ℝ Z - Module.finrank ℝ V) * c) =
        (-1 : ℚ) ^ Module.finrank ℝ V * c := by
    intro V Z hVZ c
    obtain ⟨a, ha⟩ : ∃ a, Module.finrank ℝ Z = a + Module.finrank ℝ V :=
      ⟨_, (Nat.sub_add_cancel (Submodule.finrank_mono hVZ)).symm⟩
    rw [ha, Nat.add_sub_cancel, pow_add]
    have h2 : ((-1 : ℚ) ^ a) * (-1) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination ((-1 : ℚ) ^ Module.finrank ℝ V * c) * h2
  -- the alternating identity, multiplied out: ∑_{V ⊆ Z} (-1)^(dim V) reg(V) = (-1)^(dim Z)
  have hA : ∀ Z, P2T1.IsFlat cs Z →
      (∑ V ∈ F, if V ≤ Z then g V else 0) = (-1 : ℚ) ^ Module.finrank ℝ Z := by
    intro Z hZ
    have h : (∑ V ∈ F, if V ≤ Z then (-1 : ℚ) ^ (Module.finrank ℝ Z - Module.finrank ℝ V) * (P2FSPL.reg cs V : ℚ)
        else 0) = 1 :=
      (HXP2L6AAux.fsum cs (fun V => V ≤ Z)
        (fun V => (-1 : ℚ) ^ (Module.finrank ℝ Z - Module.finrank ℝ V) * (P2FSPL.reg cs V : ℚ))).symm.trans
        (haf B W M cs Z hZ)
    have e : ∀ V ∈ F, (if V ≤ Z then g V else 0) = (-1 : ℚ) ^ Module.finrank ℝ Z *
        (if V ≤ Z then (-1 : ℚ) ^ (Module.finrank ℝ Z - Module.finrank ℝ V) * (P2FSPL.reg cs V : ℚ) else 0) := by
      intro V _
      split_ifs with hVZ
      · exact (sgn V Z hVZ _).symm
      · rw [mul_zero]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h, mul_one]
  -- the Moebius recursion as a finite sum
  have hM : ∀ V ∈ F, V ≤ Y → (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) else 0) = if V = Y then 1 else 0 := by
    intro V hV hVY
    by_cases hVeq : V = Y
    · rw [if_pos hVeq, Finset.sum_eq_single Y]
      · rw [if_pos ⟨hVY, le_rfl⟩, hμ.1 Y hY]; norm_num
      · intro Z _ hZY
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hZY (le_antisymm h2 (by rw [← hVeq]; exact h1))
      · intro h; exact absurd ((HXP2L6AAux.mem_Fl cs Y).2 hY) h
    · rw [if_neg hVeq]
      have h0 := hμ.2 Y V hY (fl V hV) hVY hVeq
      have h1 : (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then μ Y Z else 0) = 0 :=
        (HXP2L6AAux.fsum cs (fun Z => V ≤ Z ∧ Z ≤ Y) (fun Z => μ Y Z)).symm.trans h0
      have h2 : (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) else 0) =
          ((∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then μ Y Z else 0 : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun Z _ => ?_)
        split_ifs <;> simp
      rw [h2, h1, Int.cast_zero]
  have hfin : (∑ᶠ (Z : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y),
      (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ)) =
      ∑ Z ∈ F, if Z ≤ Y then (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ) else 0 :=
    HXP2L6AAux.fsum cs (fun Z => Z ≤ Y)
      (fun Z => (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ))
  rw [hfin]
  have hpos : (-1 : ℚ) ^ Module.finrank ℝ Y ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hpos
  rw [Finset.mul_sum]
  have e1 : ∀ Z ∈ F, (-1 : ℚ) ^ Module.finrank ℝ Y *
      (if Z ≤ Y then (-1 : ℚ) ^ (Module.finrank ℝ Y - Module.finrank ℝ Z) * (μ Y Z : ℚ) else 0) =
      ∑ V ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) * g V else 0 := by
    intro Z hZ
    split_ifs with hZY
    · rw [sgn Z Y hZY, ← hA Z (fl Z hZ), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun V _ => ?_)
      by_cases hVZ : V ≤ Z
      · rw [if_pos hVZ, if_pos ⟨hVZ, hZY⟩]; ring
      · rw [if_neg hVZ, if_neg (fun h => hVZ h.1)]; ring
    · rw [mul_zero]; symm
      apply Finset.sum_eq_zero
      intro V _
      rw [if_neg (fun h => hZY h.2)]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ V ∈ F, (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) * g V else 0) = if V = Y then g V else 0 := by
    intro V hV
    have hs : (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) * g V else 0) =
        (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) else 0) * g V := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun Z _ => ?_)
      split_ifs <;> ring
    rw [hs]
    by_cases hVY : V ≤ Y
    · rw [hM V hV hVY]; split_ifs <;> ring
    · have hz : (∑ Z ∈ F, if V ≤ Z ∧ Z ≤ Y then (μ Y Z : ℚ) else 0) = 0 :=
        Finset.sum_eq_zero (fun Z _ => if_neg (fun h => hVY (h.1.trans h.2)))
      rw [hz, zero_mul, if_neg (fun h => hVY (le_of_eq h))]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq', if_pos ((HXP2L6AAux.mem_Fl cs Y).2 hY)]

theorem P2L6BA.unitProof_P2L6BA : P2L6BA.UNIT_P2L6BA :=
  ⟨P2L6BA.sz_of_afl, fun hc ha => P2L6BS.unitProof_P2L6BS hc (P2L6BA.sz_of_afl ha)⟩

namespace HXP2L6BFAux

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

theorem rep_inv_apply (w : W) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The fixed space of the reflection `w s_i w⁻¹` is the hyperplane of the root `σ(w) α_i`. -/
theorem mem_fixSp_conj (w : W) (i : B) (x : B →₀ ℝ) :
    x ∈ PRINTBR.fixSp cs (w * cs.simple i * w⁻¹) ↔
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x = 0 := by
  have hB : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w⁻¹ x) =
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w, rep_inv_apply]
  have hact : F16.CoxeterSystem.geometricRepresentation cs (w * cs.simple i * w⁻¹) x =
      x - (2 * F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)) x) •
        F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) := by
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, rep_inv_apply, hB]
  have hne : F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i) ≠ 0 := by
    intro h
    have h1 := F16.Glue.geometricForm_root_self cs w i
    rw [h] at h1
    simp at h1
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hact, sub_sub_cancel_left, neg_eq_zero,
    smul_eq_zero]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hne
  · intro h; left; rw [h, mul_zero]

theorem root_refl {β : B →₀ ℝ} (hβ : β ∈ F16.roots cs) :
    ∃ t : W, cs.IsReflection t ∧ ∀ x, x ∈ PRINTBR.fixSp cs t ↔ F16.CoxeterMatrix.geometricForm M β x = 0 := by
  obtain ⟨w, i, rfl⟩ := hβ
  exact ⟨w * cs.simple i * w⁻¹, ⟨w, i, rfl⟩, mem_fixSp_conj cs w i⟩

theorem refl_root {t : W} (ht : cs.IsReflection t) :
    ∃ β ∈ F16.roots cs, ∀ x, x ∈ PRINTBR.fixSp cs t ↔ F16.CoxeterMatrix.geometricForm M β x = 0 := by
  obtain ⟨w, i, rfl⟩ := ht
  exact ⟨_, ⟨w, i, rfl⟩, mem_fixSp_conj cs w i⟩

end Bridge

end HXP2L6BFAux

open Classical in
theorem P2L6BF.afl : P2L6BA.AFL := by
  intro B W _ _ _ _ _ M cs X hX
  set R : Finset (B →₀ ℝ) := (F70.Ncp.roots_finite cs).toFinset with hR
  have memR : ∀ β, β ∈ R ↔ β ∈ F16.roots cs := fun β => Set.Finite.mem_toFinset _
  set e : Fin R.card ≃ R := R.equivFin.symm with he
  set ℓ : Fin R.card → ((B →₀ ℝ) →ₗ[ℝ] ℝ) := fun j => F16.CoxeterMatrix.geometricForm M (e j).1 with hℓ
  have eroot : ∀ j, (e j).1 ∈ F16.roots cs := fun j => (memR _).1 (e j).2
  -- a reflection for each root form
  have hTex : ∀ j, ∃ t : W, cs.IsReflection t ∧
      ∀ x, x ∈ PRINTBR.fixSp cs t ↔ F16.CoxeterMatrix.geometricForm M (e j).1 x = 0 :=
    fun j => HXP2L6BFAux.root_refl cs (eroot j)
  choose T hT using hTex

  have C1 : ∀ σ : Fin R.card → SignType, P2T1.IsFlat cs (P2ALTF.zeroSp X ℓ σ) := by
    intro σ
    obtain ⟨A, hA, hXA⟩ := hX
    refine ⟨A ∪ (Finset.univ.filter (fun j => σ j = 0)).image T, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_union.1 ht with h | h
      · exact hA t h
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact (hT j).1
    · ext x
      rw [P2ALTF.mem_zeroSp, hXA]
      simp only [Submodule.mem_iInf, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1, h2⟩ t (ht | ⟨j, hj, rfl⟩)
        · exact h1 t ht
        · exact ((hT j).2 x).2 (h2 j hj)
      · intro h
        exact ⟨fun t ht => h t (Or.inl ht), fun j hj => ((hT j).2 x).1 (h (T j) (Or.inr ⟨j, hj, rfl⟩))⟩

  have eSymm : ∀ j, e.symm ⟨(e j).1, (e j).2⟩ = j := fun j => by simp
  have C2 : ∀ Y, P2T1.IsFlat cs Y → Y ≤ X → (Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty ∧ P2ALTF.zeroSp X ℓ σ = Y)).card = P2FSPL.reg cs Y := by
    intro Y hY hYX
    let Φ : (Fin R.card → SignType) → ((B →₀ ℝ) → SignType) := fun σ β =>
      if h : β ∈ R ∧ P2FSPL.CutsY cs Y β then σ (e.symm ⟨β, h.1⟩) else 0
    have hle : ∀ σ ∈ (Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty ∧ P2ALTF.zeroSp X ℓ σ = Y)), ∀ x ∈ P2ALTF.stratum X ℓ σ, x ∈ Y := by
      intro σ hσ x hx
      have := P2ALTF.stratum_sub hx
      rw [(Finset.mem_filter.1 hσ).2.2] at this
      exact this
    -- a root that does not cut Y vanishes on Y
    have nocut : ∀ β ∈ F16.roots cs, ¬ P2FSPL.CutsY cs Y β → ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M β y = 0 := by
      intro β hβ hc
      by_contra h
      exact hc ⟨hβ, h⟩
    have himg : P2FSPL.regionSigns cs Y = ((Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty ∧ P2ALTF.zeroSp X ℓ σ = Y)).image Φ : Set ((B →₀ ℝ) → SignType)) := by
      ext f
      rw [P2FSPL.regionSigns, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image]
      constructor
      · rintro ⟨x, hxY, hgen, hf⟩
        refine ⟨fun j => SignType.sign (ℓ j x), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ⟨x, hYX hxY, fun i => rfl⟩, ?_⟩
          ext y
          rw [P2ALTF.mem_zeroSp]
          constructor
          · rintro ⟨_, h2⟩
            obtain ⟨AY, hAY, hYA⟩ := hY
            rw [hYA] at hxY ⊢
            simp only [Submodule.mem_iInf] at hxY ⊢
            intro t ht
            have hxt := hxY t ht
            obtain ⟨β, hβ, hfix⟩ := HXP2L6BFAux.refl_root cs (hAY t ht)
            have hxβ : F16.CoxeterMatrix.geometricForm M β x = 0 := (hfix x).1 hxt
            set j := e.symm ⟨β, (memR β).2 hβ⟩ with hj
            have hej : (e j).1 = β := by rw [hj, Equiv.apply_symm_apply]
            have hyj : ℓ j y = 0 := h2 j (by
              show SignType.sign (F16.CoxeterMatrix.geometricForm M (e j).1 x) = 0
              rw [hej, hxβ, sign_zero])
            exact (hfix y).2 (by rw [← hej]; exact hyj)
          · intro hy
            refine ⟨hYX hy, fun i hi => ?_⟩
            have hx0 : ℓ i x = 0 := sign_eq_zero_iff.mp hi
            have hc : ¬ P2FSPL.CutsY cs Y (e i).1 := fun hc => hgen _ hc hx0
            exact nocut _ (eroot i) hc y hy
        · funext β
          rw [hf β]
          show (if h : β ∈ R ∧ P2FSPL.CutsY cs Y β then
            SignType.sign (ℓ (e.symm ⟨β, h.1⟩) x) else 0) = _
          by_cases hc : P2FSPL.CutsY cs Y β
          · have hβR : β ∈ R := (memR β).2 hc.1
            rw [dif_pos ⟨hβR, hc⟩, if_pos hc]
            show SignType.sign (F16.CoxeterMatrix.geometricForm M (e (e.symm ⟨β, hβR⟩)).1 x) = _
            rw [Equiv.apply_symm_apply]
          · rw [dif_neg (fun h => hc h.2), if_neg hc]
      · rintro ⟨σ, hσ, rfl⟩
        rw [Finset.mem_coe] at hσ
        obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hσ).2.1
        have hxY := hle σ hσ x hx
        refine ⟨x, hxY, ?_, ?_⟩
        · intro β hc hx0
          set j := e.symm ⟨β, (memR β).2 hc.1⟩ with hj
          have hej : (e j).1 = β := by rw [hj, Equiv.apply_symm_apply]
          have hσj : σ j = 0 := by
            rw [← hx.2 j]
            show SignType.sign (F16.CoxeterMatrix.geometricForm M (e j).1 x) = 0
            rw [hej, hx0, sign_zero]
          apply hc.2
          intro y hy
          rw [← (Finset.mem_filter.1 hσ).2.2] at hy
          have := (P2ALTF.mem_zeroSp.1 hy).2 j hσj
          rw [← hej]; exact this
        · intro β
          by_cases hc : P2FSPL.CutsY cs Y β
          · have hβR : β ∈ R := (memR β).2 hc.1
            show (if h : β ∈ R ∧ P2FSPL.CutsY cs Y β then σ (e.symm ⟨β, h.1⟩) else 0) = _
            rw [dif_pos ⟨hβR, hc⟩, if_pos hc, ← hx.2 (e.symm ⟨β, hβR⟩)]
            show SignType.sign (F16.CoxeterMatrix.geometricForm M (e (e.symm ⟨β, hβR⟩)).1 x) = _
            rw [Equiv.apply_symm_apply]
          · show (if h : β ∈ R ∧ P2FSPL.CutsY cs Y β then σ (e.symm ⟨β, h.1⟩) else 0) = _
            rw [dif_neg (fun h => hc h.2), if_neg hc]
    have hinj : Set.InjOn Φ ((Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty ∧ P2ALTF.zeroSp X ℓ σ = Y) : Finset (Fin R.card → SignType)) : Set (Fin R.card → SignType)) := by
      intro σ1 h1 σ2 h2 hΦ
      rw [Finset.mem_coe] at h1 h2
      obtain ⟨x1, hx1⟩ := (Finset.mem_filter.1 h1).2.1
      obtain ⟨x2, hx2⟩ := (Finset.mem_filter.1 h2).2.1
      funext j
      by_cases hc : P2FSPL.CutsY cs Y (e j).1
      · have := congrFun hΦ (e j).1
        simp only [Φ, dif_pos (And.intro (e j).2 hc)] at this
        rwa [eSymm j] at this
      · have v1 := nocut _ (eroot j) hc x1 (hle σ1 h1 x1 hx1)
        have v2 := nocut _ (eroot j) hc x2 (hle σ2 h2 x2 hx2)
        rw [← hx1.2 j, ← hx2.2 j]
        show SignType.sign (F16.CoxeterMatrix.geometricForm M (e j).1 x1) =
          SignType.sign (F16.CoxeterMatrix.geometricForm M (e j).1 x2)
        rw [v1, v2]
    unfold P2FSPL.reg
    rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

  have alt := P2ALTF.altSum_eq R.card X ℓ
  unfold P2ALTF.altSum at alt
  rw [← Finset.sum_filter] at alt
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty),
      P2ALTF.zeroSp X ℓ σ ∈ (HXP2L6AAux.Fl cs).filter (fun Y => Y ≤ X) := by
    intro σ _
    rw [Finset.mem_filter, HXP2L6AAux.mem_Fl]
    exact ⟨C1 σ, inf_le_left⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at alt
  have inner : ∀ Y ∈ (HXP2L6AAux.Fl cs).filter (fun Y => Y ≤ X),
      (∑ σ ∈ (Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty)).filter
        (fun σ => P2ALTF.zeroSp X ℓ σ = Y), (-1 : ℤ) ^ Module.finrank ℝ (P2ALTF.zeroSp X ℓ σ)) =
        (P2FSPL.reg cs Y : ℤ) * (-1 : ℤ) ^ Module.finrank ℝ Y := by
    intro Y hY
    obtain ⟨hYF, hYX⟩ := Finset.mem_filter.1 hY
    rw [Finset.filter_filter]
    have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Fin R.card → SignType => (P2ALTF.stratum X ℓ σ).Nonempty ∧ P2ALTF.zeroSp X ℓ σ = Y),
        (-1 : ℤ) ^ Module.finrank ℝ (P2ALTF.zeroSp X ℓ σ) = (-1 : ℤ) ^ Module.finrank ℝ Y := by
      intro σ hσ; rw [(Finset.mem_filter.1 hσ).2.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast C2 Y ((HXP2L6AAux.mem_Fl cs Y).1 hYF) hYX
  rw [Finset.sum_congr rfl inner] at alt
  -- the printed form
  have hfs := HXP2L6AAux.fsum cs (fun Y => Y ≤ X)
    (fun Y => (-1 : ℚ) ^ (Module.finrank ℝ X - Module.finrank ℝ Y) * (P2FSPL.reg cs Y : ℚ))
  refine hfs.trans ?_
  rw [← Finset.sum_filter]
  have hsg : ∀ Y ∈ (HXP2L6AAux.Fl cs).filter (fun Y => Y ≤ X),
      (-1 : ℚ) ^ (Module.finrank ℝ X - Module.finrank ℝ Y) * (P2FSPL.reg cs Y : ℚ) =
        (-1 : ℚ) ^ Module.finrank ℝ X * (((P2FSPL.reg cs Y : ℤ) * (-1 : ℤ) ^ Module.finrank ℝ Y : ℤ) : ℚ) := by
    intro Y hY
    have hYX := (Finset.mem_filter.1 hY).2
    obtain ⟨a, ha⟩ : ∃ a, Module.finrank ℝ X = a + Module.finrank ℝ Y :=
      ⟨_, (Nat.sub_add_cancel (Submodule.finrank_mono hYX)).symm⟩
    rw [ha, Nat.add_sub_cancel, pow_add]
    push_cast
    have h2 : ((-1 : ℚ) ^ Module.finrank ℝ Y) * (-1) ^ Module.finrank ℝ Y = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(-1 : ℚ) ^ a * (P2FSPL.reg cs Y : ℚ)) * h2
  rw [Finset.sum_congr rfl hsg, ← Finset.mul_sum, ← Int.cast_sum, alt]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

theorem P2L6BF.unitProof_P2L6BF : P2L6BF.UNIT_P2L6BF :=
  ⟨P2L6BF.afl, fun hc => (P2L6BA.unitProof_P2L6BA).2 hc P2L6BF.afl⟩

namespace P2CFD

/-- **Fundamental domain**: every `W`-orbit meets the closed fundamental chamber `{x | ∀ i, 0 ≤ B(α_i, x)}`. -/
def FD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (x : B →₀ ℝ), ∃ u : W, ∀ i : B,
      0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs u x)

def UNIT_P2CFD : Prop := FD

end P2CFD

namespace P2CSTAB

/-- **Stabiliser of a point of the closed chamber**: for `x` in the closed chamber, a `W`-translate of `x` that lies in the
closed chamber is `x` itself, and `w x = x` iff `w` lies in the standard parabolic subgroup on `{i | B(α_i, x) = 0}`. -/
def STAB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (x : B →₀ ℝ),
      (∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x) →
      (∀ w : W, (∀ i : B, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
          (F16.CoxeterSystem.geometricRepresentation cs w x)) → F16.CoxeterSystem.geometricRepresentation cs w x = x) ∧
      ∀ w : W, F16.CoxeterSystem.geometricRepresentation cs w x = x ↔
        w ∈ F16.parabolic cs {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x = 0}

def UNIT_P2CSTAB : Prop := STAB

end P2CSTAB

namespace P2CFACE

def UNIT_P2CFACE : Prop := P2FSPL.HCOXFACE

end P2CFACE

namespace HXP2CFACEAux

open Finset

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

omit [Group W] in
theorem bf_expand (v y : B →₀ ℝ) : Bf v y = v.sum (fun j c => c * Bf (α j) y) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

omit [Group W] in
theorem bf_nonneg (v y : B →₀ ℝ) (hv : ∀ j, 0 ≤ v j) (hy : ∀ j, 0 ≤ Bf (α j) y) : 0 ≤ Bf v y := by
  rw [bf_expand]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hy j))

omit [Group W] in
theorem bf_zero_supp (v y : B →₀ ℝ) (hv : ∀ j, 0 ≤ v j) (hy : ∀ j, 0 ≤ Bf (α j) y) (h0 : Bf v y = 0)
    (j : B) (hj : v j ≠ 0) : Bf (α j) y = 0 := by
  rw [bf_expand, Finsupp.sum] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hv k) (hy k))).mp h0
  have := hall j (Finsupp.mem_support_iff.mpr hj)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hj
  · exact h

/-- Every root is nonnegative or nonpositive. -/
theorem root_sign (w : W) (i : B) :
    F16.IsNonneg (σ w (α i)) ∨ F16.IsNonneg (-(σ w (α i))) := by
  rcases cs.length_mul_simple w i with h | h
  · left; exact F16.Glue.nonneg_of_length_lt cs w i (by omega)
  · right
    have h2 : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]; omega
    have := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i h2
    rwa [F16.Glue.geometricRepresentation_mul_simple_simpleRoot] at this

theorem root_sign' {γ : B →₀ ℝ} (hγ : γ ∈ F16.roots cs) :
    ∃ v : B →₀ ℝ, (∀ j, 0 ≤ v j) ∧ (γ = v ∨ γ = -v) := by
  obtain ⟨w, i, rfl⟩ := hγ
  rcases root_sign cs w i with h | h
  · exact ⟨_, h, Or.inl rfl⟩
  · exact ⟨_, h, Or.inr (by rw [neg_neg])⟩

/-- `p` lies in the face `C_U` of the closed chamber. -/
def InC (U : Finset B) (p : B →₀ ℝ) : Prop :=
  ∀ j, (j ∈ U → 0 < Bf (α j) p) ∧ (j ∉ U → Bf (α j) p = 0)

omit [Group W] in
theorem InC.nonneg {U : Finset B} {p : B →₀ ℝ} (hp : InC (M := M) U p) (j : B) : 0 ≤ Bf (α j) p := by
  by_cases hj : j ∈ U
  · exact le_of_lt ((hp j).1 hj)
  · exact le_of_eq ((hp j).2 hj).symm

omit [Group W] in
theorem zero_iff {U : Finset B} {p v : B →₀ ℝ} (hp : InC (M := M) U p) (hv : ∀ j, 0 ≤ v j) :
    Bf v p = 0 ↔ ∀ j ∈ U, v j = 0 := by
  constructor
  · intro h0 j hj
    by_contra hne
    have := bf_zero_supp v p hv hp.nonneg h0 j hne
    exact absurd this (ne_of_gt ((hp j).1 hj))
  · intro h
    rw [bf_expand, Finsupp.sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ U
    · rw [h j hj, zero_mul]
    · rw [(hp j).2 hj, mul_zero]

/-- Sign constancy on a face `C_U`. -/
theorem sign_const {U : Finset B} {p q γ : B →₀ ℝ} (hp : InC (M := M) U p) (hq : InC (M := M) U q)
    (hγ : γ ∈ F16.roots cs) : SignType.sign (Bf γ p) = SignType.sign (Bf γ q) := by
  obtain ⟨v, hv, hγv⟩ := root_sign' cs hγ
  have key : SignType.sign (Bf v p) = SignType.sign (Bf v q) := by
    have h1 := bf_nonneg v p hv hp.nonneg
    have h2 := bf_nonneg v q hv hq.nonneg
    by_cases hz : ∀ j ∈ U, v j = 0
    · rw [(zero_iff hp hv).mpr hz, (zero_iff hq hv).mpr hz]
    · have hp0 : Bf v p ≠ 0 := fun h => hz ((zero_iff hp hv).mp h)
      have hq0 : Bf v q ≠ 0 := fun h => hz ((zero_iff hq hv).mp h)
      rw [sign_pos (lt_of_le_of_ne h1 (Ne.symm hp0)), sign_pos (lt_of_le_of_ne h2 (Ne.symm hq0))]
  rcases hγv with rfl | rfl
  · exact key
  · simp only [map_neg, LinearMap.neg_apply]
    rw [Left.sign_neg, Left.sign_neg, key]

/-- Root support: a root vanishing at a point of `C_U` vanishes on `Y_U`. -/
theorem root_supp {U : Finset B} {p γ : B →₀ ℝ} (hp : InC (M := M) U p) (hγ : γ ∈ F16.roots cs)
    (h0 : Bf γ p = 0) (y : B →₀ ℝ) (hy : ∀ j, j ∉ U → Bf (α j) y = 0) : Bf γ y = 0 := by
  obtain ⟨v, hv, hγv⟩ := root_sign' cs hγ
  have hv0 : Bf v p = 0 := by
    rcases hγv with rfl | rfl
    · exact h0
    · simpa using h0
  have hz := (zero_iff hp hv).mp hv0
  have hvy : Bf v y = 0 := by
    rw [bf_expand, Finsupp.sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases hj : j ∈ U
    · rw [hz j hj, zero_mul]
    · rw [hy j hj, mul_zero]
  rcases hγv with rfl | rfl
  · exact hvy
  · simp [hvy]

include cs in
/-- Positive definiteness gives a point with prescribed values on the simple roots. -/
theorem exists_dual [Fintype B] [Finite W] (c : B → ℝ) : ∃ p : B →₀ ℝ, ∀ i, Bf (α i) p = c i := by
  classical
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi (fun i => Bf (α i))
  have hL : ∀ v i, L v i = Bf (α i) v := fun v i => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs v hne
    have hz : ∀ i, Bf (α i) v = 0 := fun i => by rw [← hL, hv]; rfl
    have : Bf v v = 0 := by
      rw [bf_expand, Finsupp.sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [hz j, mul_zero])
    linarith
  have hsurj : Function.Surjective L := by
    have hdim : Module.finrank ℝ (B →₀ ℝ) = Module.finrank ℝ (B → ℝ) := by
      rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨p, hp⟩ := hsurj c
  exact ⟨p, fun i => by rw [← hL, hp]⟩

/-- **Fundamental domain.** -/
theorem fd [Fintype B] [Fintype W] (x : B →₀ ℝ) : ∃ u : W, ∀ i, 0 ≤ Bf (α i) (σ u x) := by
  obtain ⟨ρ, hρ⟩ := exists_dual cs (fun _ => (1 : ℝ))
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (fun u : W => Bf ρ (σ u x)) Finset.univ_nonempty
  refine ⟨u, fun i => ?_⟩
  have h := hu (cs.simple i * u) (Finset.mem_univ _)
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply,
    map_sub, map_smul, smul_eq_mul] at h
  have hr : Bf ρ (α i) = 1 := by rw [F16.Glue.geometricForm_comm]; exact hρ i
  rw [hr] at h
  linarith

/-- **Stabiliser**, by induction on the length. -/
theorem stab_aux (x : B →₀ ℝ) (hx : ∀ i, 0 ≤ Bf (α i) x) :
    ∀ n, ∀ w : W, cs.length w = n → (∀ i, 0 ≤ Bf (α i) (σ w x)) →
      σ w x = x ∧ w ∈ F16.parabolic cs {i | Bf (α i) x = 0} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hw
  by_cases h1 : w = 1
  · subst h1
    exact ⟨F16.Glue.geometricRepresentation_one_apply cs x, Subgroup.one_mem _⟩
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h1
  have hi' : cs.length (w * cs.simple i) < cs.length w := hi
  have hww : w = (w * cs.simple i) * cs.simple i := by
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  have hlen : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
    rw [← hww]; exact hi'
  have hnn := F16.Glue.nonneg_of_length_lt cs (w * cs.simple i) i hlen
  have hwα : σ w (α i) = -(σ (w * cs.simple i) (α i)) := by
    conv_lhs => rw [hww]
    rw [F16.Glue.geometricRepresentation_mul_simple_simpleRoot]
  have hle : Bf (α i) x ≤ 0 := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w (α i) x, hwα, map_neg, LinearMap.neg_apply]
    have := bf_nonneg (σ (w * cs.simple i) (α i)) (σ w x) hnn hw
    linarith
  have h0 : Bf (α i) x = 0 := le_antisymm hle (hx i)
  have hsx : σ (cs.simple i) x = x := by
    rw [F16.Glue.geometricRepresentation_simple_apply, h0]; simp
  have hw'x : σ (w * cs.simple i) x = σ w x := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hsx]
  have hlt : cs.length (w * cs.simple i) < n := hn ▸ hi'
  obtain ⟨e1, e2⟩ := ih _ hlt (w * cs.simple i) rfl (by rw [hw'x]; exact hw)
  refine ⟨by rw [← hw'x]; exact e1, ?_⟩
  rw [hww]
  exact Subgroup.mul_mem _ e2 (F16.Glue.simple_mem_parabolic cs (show i ∈ {i | Bf (α i) x = 0} from h0))

/-- The pointwise fixer of a set as a subgroup. -/
def fixer (S : Set (B →₀ ℝ)) : Subgroup W where
  carrier := {w | ∀ y ∈ S, σ w y = y}
  mul_mem' := by
    intro a b ha hb y hy
    rw [F16.Glue.geometricRepresentation_mul_apply, hb y hy, ha y hy]
  one_mem' := fun y _ => F16.Glue.geometricRepresentation_one_apply cs y
  inv_mem' := by
    intro a ha y hy
    have h := ha y hy
    conv_lhs => rw [← h]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs a y

theorem stab (x : B →₀ ℝ) (hx : ∀ i, 0 ≤ Bf (α i) x) :
    (∀ w : W, (∀ i, 0 ≤ Bf (α i) (σ w x)) → σ w x = x) ∧
      ∀ w : W, σ w x = x ↔ w ∈ F16.parabolic cs {i | Bf (α i) x = 0} := by
  refine ⟨fun w hw => (stab_aux cs x hx _ w rfl hw).1, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (stab_aux cs x hx _ w rfl (by rw [h]; exact hx)).2
  · have hle : F16.parabolic cs {i | Bf (α i) x = 0} ≤ fixer cs {x} := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      show ∀ y ∈ ({x} : Set (B →₀ ℝ)), σ (cs.simple i) y = y
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [F16.Glue.geometricRepresentation_simple_apply]
      have : Bf (α i) y = 0 := hi
      rw [this]; simp
    exact hle h x rfl

theorem mem_fixer {S : Set (B →₀ ℝ)} {v : W} : v ∈ fixer cs S ↔ ∀ y ∈ S, σ v y = y := Iff.rfl

theorem bf_inv (u : W) (β y : B →₀ ℝ) : Bf (σ u⁻¹ β) y = Bf β (σ u y) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs u (σ u⁻¹ β) y
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

theorem bf_inv' (u : W) (β y : B →₀ ℝ) : Bf (σ u β) y = Bf β (σ u⁻¹ y) := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs u β (σ u⁻¹ y)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h

theorem mem_fixSp_simple (i : B) (y : B →₀ ℝ) :
    y ∈ PRINTBR.fixSp cs (cs.simple i) ↔ Bf (α i) y = 0 := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_simple_apply,
    sub_sub_cancel_left, neg_eq_zero, smul_eq_zero]
  simp [F16.Glue.simpleRoot_ne_zero]

theorem mem_fixSp_conj (w : W) (k : B) (y : B →₀ ℝ) :
    y ∈ PRINTBR.fixSp cs (w * cs.simple k * w⁻¹) ↔ Bf (σ w (α k)) y = 0 := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, F16.Glue.geometricRepresentation_conj_apply,
    sub_sub_cancel_left, neg_eq_zero, smul_eq_zero]
  have hne : σ w (α k) ≠ 0 := F16.Glue.root_ne_zero cs ⟨w, k, rfl⟩
  simp [hne]

theorem mem_YU (U : Finset B) (y : B →₀ ℝ) : y ∈ P2FCS.YU cs U ↔ ∀ i, i ∉ U → Bf (α i) y = 0 := by
  unfold P2FCS.YU
  simp only [Submodule.mem_iInf, mem_fixSp_simple]

theorem flat_mem {Y : Submodule ℝ (B →₀ ℝ)} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (hY : P2T1.IsFlat cs Y) {x z : B →₀ ℝ} (hx : x ∈ Y)
    (h : ∀ β ∈ F16.roots cs, Bf β x = 0 → Bf β z = 0) : z ∈ Y := by
  obtain ⟨A, hA, rfl⟩ := hY
  simp only [Submodule.mem_iInf] at hx ⊢
  intro t ht
  obtain ⟨w, k, rfl⟩ := hA t ht
  have hx1 := hx _ ht
  rw [mem_fixSp_conj] at hx1 ⊢
  exact h _ ⟨w, k, rfl⟩ hx1

theorem InC_iff_sign {U : Finset B} {p : B →₀ ℝ} (hp : InC (M := M) U p) (j : B) :
    j ∈ U ↔ SignType.sign (Bf (α j) p) = 1 := by
  by_cases hj : j ∈ U
  · simp only [hj, true_iff]; exact sign_pos ((hp j).1 hj)
  · simp only [hj, false_iff]; rw [(hp j).2 hj, sign_zero]; decide

open Classical in
/-- A point of the face `C_U`. -/
noncomputable def pt [Fintype B] [Finite W] (U : Finset B) : B →₀ ℝ :=
  Classical.choose (exists_dual cs (fun i => if i ∈ U then (1 : ℝ) else 0))

open Classical in
theorem pt_InC [Fintype B] [Finite W] (U : Finset B) : InC (M := M) U (pt cs U) := by
  have h := Classical.choose_spec (exists_dual cs (fun i => if i ∈ U then (1 : ℝ) else 0))
  intro j
  constructor
  · intro hj; rw [pt, h j, if_pos hj]; exact one_pos
  · intro hj; rw [pt, h j, if_neg hj]

theorem pt_mem [Fintype B] [Finite W] (U : Finset B) : pt cs U ∈ P2FCS.YU cs U :=
  (mem_YU cs U _).mpr (fun j hj => (pt_InC cs U j).2 hj)

open Classical in
/-- The sign vector on the roots cutting `Y`. -/
noncomputable def sv (Y : Submodule ℝ (B →₀ ℝ)) (x : B →₀ ℝ) : (B →₀ ℝ) → SignType :=
  fun β => if P2FSPL.CutsY cs Y β then SignType.sign (Bf β x) else 0

open Classical in
noncomputable def Pset [Fintype B] [Fintype W] (Y : Submodule ℝ (B →₀ ℝ)) : Finset (Finset B × W) :=
  Finset.univ.filter (fun p => (P2FCS.YU cs p.1).map (σ p.2) = Y)

noncomputable def Phi [Fintype B] [Finite W] (Y : Submodule ℝ (B →₀ ℝ)) (p : Finset B × W) : (B →₀ ℝ) → SignType :=
  sv cs Y (σ p.2 (pt cs p.1))

open Classical in
theorem mem_Pset [Fintype B] [Fintype W] (Y : Submodule ℝ (B →₀ ℝ)) (p : Finset B × W) :
    p ∈ Pset cs Y ↔ (P2FCS.YU cs p.1).map (σ p.2) = Y := by
  simp [Pset]

theorem inY_of [Fintype B] [Finite W] {Y : Submodule ℝ (B →₀ ℝ)} {U : Finset B} {u : W}
    (hm : (P2FCS.YU cs U).map (σ u) = Y) : σ u (pt cs U) ∈ Y := by
  rw [← hm]; exact Submodule.mem_map_of_mem (pt_mem cs U)

theorem map_mul_fix {S : Submodule ℝ (B →₀ ℝ)} {u v : W} (hv : v ∈ fixer cs (S : Set (B →₀ ℝ))) :
    S.map (σ (u * v)) = S.map (σ u) := by
  ext z
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [F16.Glue.geometricRepresentation_mul_apply, (mem_fixer cs).mp hv y hy]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by rw [F16.Glue.geometricRepresentation_mul_apply, (mem_fixer cs).mp hv y hy]⟩

theorem gen_of {Y : Submodule ℝ (B →₀ ℝ)} {U : Finset B} {u : W} {p : B →₀ ℝ} (hp : InC (M := M) U p)
    (hm : (P2FCS.YU cs U).map (σ u) = Y) (β : B →₀ ℝ) (hβ : P2FSPL.CutsY cs Y β) : Bf β (σ u p) ≠ 0 := by
  intro h0
  apply hβ.2
  intro z hz
  rw [← hm, Submodule.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rw [← bf_inv] at h0
  have := root_supp cs hp (F16.Glue.geometricRepresentation_mem_roots cs _ hβ.1) h0 y ((mem_YU cs U y).mp hy)
  rwa [bf_inv] at this

theorem map_eq [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] {Y : Submodule ℝ (B →₀ ℝ)}
    (hY : P2T1.IsFlat cs Y) {x x0 : B →₀ ℝ} {U : Finset B} {u : W}
    (hx0 : InC (M := M) U x0) (hxx : x = σ u x0) (hx : x ∈ Y)
    (hgen : ∀ β, P2FSPL.CutsY cs Y β → Bf β x ≠ 0) : (P2FCS.YU cs U).map (σ u) = Y := by
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply flat_mem cs hY hx
    intro β hβ h0
    rw [hxx, ← bf_inv] at h0
    have := root_supp cs hx0 (F16.Glue.geometricRepresentation_mem_roots cs _ hβ) h0 y ((mem_YU cs U y).mp hy)
    rwa [bf_inv] at this
  · intro hz
    refine ⟨σ u⁻¹ z, (mem_YU cs U _).mpr (fun i hi => ?_), F16.Glue.geometricRepresentation_apply_inv_apply cs u z⟩
    rw [← bf_inv']
    have hroot : σ u (α i) ∈ F16.roots cs := ⟨u, i, rfl⟩
    have h0 : Bf (σ u (α i)) x = 0 := by
      rw [hxx, bf_inv', F16.Glue.geometricRepresentation_inv_apply_apply]; exact (hx0 i).2 hi
    by_contra hne
    exact hgen _ ⟨hroot, fun hall => hne (hall z hz)⟩ h0

theorem sign_all {Y : Submodule ℝ (B →₀ ℝ)} {a b : B →₀ ℝ} (ha : a ∈ Y) (hb : b ∈ Y) (h : sv cs Y a = sv cs Y b) :
    ∀ β ∈ F16.roots cs, SignType.sign (Bf β a) = SignType.sign (Bf β b) := by
  intro β hβ
  by_cases hc : P2FSPL.CutsY cs Y β
  · have := congrFun h β
    simpa [sv, hc] using this
  · have hall : ∀ y ∈ Y, Bf β y = 0 := by
      by_contra hn; exact hc ⟨hβ, hn⟩
    rw [hall a ha, hall b hb]

theorem fiber_eq [Fintype B] [Fintype W] {U U' : Finset B} {u u' : W}
    (hs : ∀ β ∈ F16.roots cs, SignType.sign (Bf β (σ u (pt cs U))) = SignType.sign (Bf β (σ u' (pt cs U')))) :
    U = U' ∧ u'⁻¹ * u ∈ fixer cs (P2FCS.YU cs U : Set (B →₀ ℝ)) := by
  have hp := pt_InC cs U
  have hp' := pt_InC cs U'
  have hsi : ∀ i, SignType.sign (Bf (α i) (σ (u'⁻¹ * u) (pt cs U))) = SignType.sign (Bf (α i) (pt cs U')) := by
    intro i
    have h := hs (σ u' (α i)) ⟨u', i, rfl⟩
    rw [bf_inv', bf_inv', F16.Glue.geometricRepresentation_inv_apply_apply] at h
    rw [F16.Glue.geometricRepresentation_mul_apply]
    exact h
  have hD : ∀ i, 0 ≤ Bf (α i) (σ (u'⁻¹ * u) (pt cs U)) := by
    intro i
    have h2 : 0 ≤ SignType.sign (Bf (α i) (pt cs U')) := sign_nonneg_iff.mpr (hp'.nonneg i)
    rw [← hsi i] at h2
    exact sign_nonneg_iff.mp h2
  obtain ⟨hfix, hpar⟩ := stab cs (pt cs U) hp.nonneg
  have hv : σ (u'⁻¹ * u) (pt cs U) = pt cs U := hfix _ hD
  have hmem := (hpar (u'⁻¹ * u)).mp hv
  constructor
  · ext j
    rw [InC_iff_sign hp j, InC_iff_sign hp' j, ← hsi j, hv]
  · have hle : F16.parabolic cs {i | Bf (α i) (pt cs U) = 0} ≤ fixer cs (P2FCS.YU cs U : Set (B →₀ ℝ)) := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      rw [mem_fixer]
      intro y hy
      have hiU : i ∉ U := fun h => absurd (show Bf (α i) (pt cs U) = 0 from hi) (ne_of_gt ((hp i).1 h))
      rw [F16.Glue.geometricRepresentation_simple_apply, (mem_YU cs U y).mp hy i hiU]
      simp
    exact hle hmem

open Classical in

theorem face [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] (Y : Submodule ℝ (B →₀ ℝ))
    (hY : P2T1.IsFlat cs Y) :
    ∑ U : Finset B, (((Finset.univ.filter
        (fun u : W => (P2FCS.YU cs U).map (F16.CoxeterSystem.geometricRepresentation cs u) = Y)).card : ℚ) /
          (P2T1.cardWX cs (P2FCS.YU cs U) : ℚ)) = (P2FSPL.reg cs Y : ℚ) := by
  have step3 : ∀ f ∈ (Pset cs Y).image (Phi cs Y),
      ∑ p ∈ (Pset cs Y).filter (fun p => Phi cs Y p = f), (1 : ℚ) / (P2T1.cardWX cs (P2FCS.YU cs p.1) : ℚ) = 1 := by
    intro f hf
    obtain ⟨⟨U0, u0⟩, hp0, rfl⟩ := Finset.mem_image.mp hf
    have hm0 := (mem_Pset cs Y _).mp hp0
    have hfib : (Pset cs Y).filter (fun p => Phi cs Y p = Phi cs Y (U0, u0)) =
        (Finset.univ.filter (fun v : W => v ∈ fixer cs (P2FCS.YU cs U0 : Set (B →₀ ℝ)))).image
          (fun v => (U0, u0 * v)) := by
      ext ⟨U, u⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, mem_Pset]
      constructor
      · rintro ⟨hm, hΦ⟩
        have hs := sign_all cs (inY_of cs hm0) (inY_of cs hm) hΦ.symm
        obtain ⟨hU, hfx⟩ := fiber_eq cs hs
        refine ⟨u0⁻¹ * u, ?_, hU, mul_inv_cancel_left u0 u⟩
        have := (fixer cs (P2FCS.YU cs U0 : Set (B →₀ ℝ))).inv_mem hfx
        simpa [mul_inv_rev] using this
      · rintro ⟨v, hv, rfl, rfl⟩
        refine ⟨by rw [map_mul_fix cs hv]; exact hm0, ?_⟩
        show sv cs Y (σ (u0 * v) (pt cs U0)) = sv cs Y (σ u0 (pt cs U0))
        rw [F16.Glue.geometricRepresentation_mul_apply, (mem_fixer cs).mp hv _ (pt_mem cs U0)]
    rw [hfib, Finset.sum_image (fun a _ b _ h => mul_left_cancel (Prod.mk.inj h).2)]
    have hcard : (((Finset.univ.filter (fun v : W => v ∈ fixer cs (P2FCS.YU cs U0 : Set (B →₀ ℝ)))).card : ℕ) : ℤ)
        = P2T1.cardWX cs (P2FCS.YU cs U0) := by
      rw [P2T1.cardWX, ← Set.ncard_coe_finset]
      congr 2
      ext v
      simp [mem_fixer]
    have hpos : (((Finset.univ.filter (fun v : W => v ∈ fixer cs (P2FCS.YU cs U0 : Set (B →₀ ℝ)))).card : ℕ) : ℚ)
        ≠ 0 := by
      have h1 : (1 : W) ∈ Finset.univ.filter (fun v : W => v ∈ fixer cs (P2FCS.YU cs U0 : Set (B →₀ ℝ))) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Subgroup.one_mem _
      exact_mod_cast (Finset.card_pos.mpr ⟨1, h1⟩).ne'
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
    push_cast
    rw [mul_one_div, div_self hpos]
  have step4 : (((Pset cs Y).image (Phi cs Y) : Finset ((B →₀ ℝ) → SignType)) : Set ((B →₀ ℝ) → SignType)) =
      P2FSPL.regionSigns cs Y := by
    ext f
    rw [Finset.coe_image, Set.mem_image]
    simp only [Finset.mem_coe, P2FSPL.regionSigns, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨U, u⟩, hp, rfl⟩
      have hm := (mem_Pset cs Y _).mp hp
      exact ⟨σ u (pt cs U), inY_of cs hm, fun β hβ => gen_of cs (pt_InC cs U) hm β hβ, fun β => rfl⟩
    · rintro ⟨x, hx, hgen, hf⟩
      obtain ⟨u', hu'⟩ := fd cs x
      have hC : InC (M := M) (Finset.univ.filter (fun j => Bf (α j) (σ u' x) ≠ 0)) (σ u' x) := by
        intro j
        constructor
        · intro hj
          have := (Finset.mem_filter.mp hj).2
          exact lt_of_le_of_ne (hu' j) (Ne.symm this)
        · intro hj
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hxx : x = σ u'⁻¹ (σ u' x) := (F16.Glue.geometricRepresentation_inv_apply_apply cs u' x).symm
      have hm := map_eq cs hY hC hxx hx hgen
      refine ⟨(Finset.univ.filter (fun j => Bf (α j) (σ u' x) ≠ 0), u'⁻¹), (mem_Pset cs Y _).mpr hm, ?_⟩
      funext β
      rw [hf β]
      show sv cs Y (σ u'⁻¹ (pt cs (Finset.univ.filter (fun j => Bf (α j) (σ u' x) ≠ 0)))) β = _
      simp only [sv]
      split_ifs with hc
      · conv_rhs => rw [hxx]
        rw [← bf_inv, ← bf_inv, sign_const cs (pt_InC cs _) hC (F16.Glue.geometricRepresentation_mem_roots cs _ hc.1)]
      · rfl
  calc _ = ∑ p ∈ Pset cs Y, (1 : ℚ) / (P2T1.cardWX cs (P2FCS.YU cs p.1) : ℚ) := by
          rw [Pset, Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun U _ => ?_)
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          dsimp only
          split_ifs <;> simp
    _ = ∑ f ∈ (Pset cs Y).image (Phi cs Y), ∑ p ∈ (Pset cs Y).filter (fun p => Phi cs Y p = f),
          (1 : ℚ) / (P2T1.cardWX cs (P2FCS.YU cs p.1) : ℚ) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (Phi cs Y) hp) _).symm
    _ = ∑ f ∈ (Pset cs Y).image (Phi cs Y), (1 : ℚ) := Finset.sum_congr rfl step3
    _ = (P2FSPL.reg cs Y : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, P2FSPL.reg, ← step4, Set.ncard_coe_finset]

end HXP2CFACEAux

theorem P2CFD.unitProof_P2CFD : P2CFD.UNIT_P2CFD := by
  intro B W _ _ _ _ _ M cs x
  exact HXP2CFACEAux.fd cs x

theorem P2CSTAB.unitProof_P2CSTAB : P2CSTAB.UNIT_P2CSTAB := by
  intro B W _ _ _ _ _ M cs x hx
  exact HXP2CFACEAux.stab cs x hx

theorem P2CFACE.unitProof_P2CFACE : P2CFACE.UNIT_P2CFACE := by
  intro B W _ _ _ _ _ M cs Y hY
  exact HXP2CFACEAux.face cs Y hY

theorem P2L6BN.unitProof_P2L6BN : P2L6BN.UNIT_P2L6BN := by
  exact P2L6BF.unitProof_P2L6BF.2 P2CFACE.unitProof_P2CFACE
