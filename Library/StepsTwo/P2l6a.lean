/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2c2pf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L6C

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `K°(W, X; m) = χ(X, m h + 1) / [N(X) : W_X]`. -/
noncomputable def Kcirc (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (X : Submodule ℝ (B →₀ ℝ)) (m : ℤ) : ℚ :=
  (P2T1.chiX cs μ X (m * (P2L2.hC χ : ℤ) + 1) : ℚ) * (P2T1.cardWX cs X : ℚ) / (P2T1.cardN cs X : ℚ)

/-- `K°(W_Y, X; m) = (|W_X| / |W_Y|) ∑_{X_1} T(Y, X_1; m)`, the sum over the flats `X_1 ⊇ Y` in the `W`-orbit of `X`. -/
noncomputable def KcircY (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℤ) : ℚ :=
  ((P2T1.cardWX cs X : ℚ) / (P2T1.cardWX cs Y : ℚ)) *
    ∑ᶠ (X1 : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X1 ∧ P2L2.SameType cs X X1 ∧ Y ≤ X1), P2L1F.Tm cs ν Y X1 m

/-- `F°(X; m) = (-1)^k χ(X, -m h - 1) / [N(X) : W_X]`, as a polynomial function of `m` (complex `m`). -/
noncomputable def Fcirc (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (X : Submodule ℝ (B →₀ ℝ)) (m : ℂ) : ℂ :=
  (-1) ^ Module.finrank ℝ X * (P2PF.chiPoly cs μ X).eval (-(m * (P2L2.hC χ : ℂ)) - 1) *
    (P2T1.cardWX cs X : ℂ) / (P2T1.cardN cs X : ℂ)

/-- `Y_U`: the intersection of the fixed hyperplanes of the simple reflections `s_i`, `i ∉ U` (`W_(S - U) = W_(Y_U)`). -/
noncomputable def YU (cs : CoxeterSystem M W) (U : Finset B) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ (i : B) (_ : i ∉ U), PRINTBR.fixSp cs (cs.simple i)

end Defs

/-- The common setting: a finite irreducible Coxeter group, a bicolouring, `μ` the Möbius function of its lattice of flats and
`ν C` that of each component `C` of each `W_Y`. -/
def SETTING {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) : Prop :=
  F26.IsIrreducible M ∧ P2T1.IsMobius cs μ ∧
    ∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)

/-- **Lemma 6 (a)** (open goal, not proved here). -/
def LEM6A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) μ ν, SETTING cs μ ν →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → ∀ a b : ℤ,
      Kcirc cs χ μ X (a + b) =
        ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs Y),
          ((P2T1.cardN cs Y : ℚ) / (Fintype.card W : ℚ)) * KcircY cs ν Y X a * Kcirc cs χ μ Y b

/-- **Lemma 6 (b)** (open goal, not proved here). -/
def LEM6B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) μ ν, SETTING cs μ ν →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → ∀ m : ℤ,
      (((∑ U : Finset B, (-1 : ℚ) ^ (Module.finrank ℝ X + U.card) * KcircY cs ν (YU cs U) X (-m)) : ℚ) : ℂ) =
        Fcirc cs χ μ X (m : ℂ)

/-- **Lemma 6 (c)**: if `k ≥ 1`, `F°(X; -2 / h) = 0`. -/
def LEM6C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) μ ν, SETTING cs μ ν →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → 1 ≤ Module.finrank ℝ X →
      Fcirc cs χ μ X (-2 / (P2L2.hC χ : ℂ)) = 0

/-- Lemma 6 (c), no hypothesis. -/
def UNIT_P2L6C : Prop := LEM6C

end P2L6C

namespace P2L6A

/-- Lemma 6 (a), no hypothesis. -/
def UNIT_P2L6A : Prop := P2L6C.LEM6A

end P2L6A

namespace HXP2L6AAux

open P2L1F

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => HXPRINTBR.sg cs

/-- `u X`: the image of a subspace under `σ(u)`. -/
noncomputable abbrev tr (g : W) (F : S) : S := F.map (σ g)

theorem tr_mul (a b : W) (F : S) : tr cs (a * b) F = tr cs a (tr cs b F) := by
  unfold tr
  rw [← Submodule.map_comp, HXPRINTBR.sg]
  rw [map_mul]
  rfl

theorem tr_one (F : S) : tr cs 1 F = F := by
  unfold tr HXPRINTBR.sg
  rw [map_one]
  exact Submodule.map_id _

theorem tr_inv_tr (g : W) (F : S) : tr cs g⁻¹ (tr cs g F) = F := by
  rw [← tr_mul, inv_mul_cancel, tr_one]

theorem tr_tr_inv (g : W) (F : S) : tr cs g (tr cs g⁻¹ F) = F := by
  rw [← tr_mul, mul_inv_cancel, tr_one]

theorem tr_injective (g : W) : Function.Injective (tr cs g) := fun A B h => by
  rw [← tr_inv_tr cs g A, h, tr_inv_tr]

theorem tr_le_iff (g : W) (A B : S) : tr cs g A ≤ tr cs g B ↔ A ≤ B := by
  constructor
  · intro h
    have h2 : tr cs g⁻¹ (tr cs g A) ≤ tr cs g⁻¹ (tr cs g B) := Submodule.map_mono h
    rwa [tr_inv_tr, tr_inv_tr] at h2
  · intro h
    exact Submodule.map_mono h

theorem mem_tr_iff (g : W) (z : B →₀ ℝ) (F : S) : z ∈ tr cs g F ↔ σ g⁻¹ z ∈ F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change σ g⁻¹ (σ g v) ∈ F
    rw [HXPRINTBR.sg_inv_sg]
    exact hv
  · intro h
    exact ⟨_, h, HXPRINTBR.sg_sg_inv cs g z⟩

theorem conj_fix_mem (g t : W) (z : B →₀ ℝ) :
    z ∈ PRINTBR.fixSp cs (g * t * g⁻¹) ↔ σ g⁻¹ z ∈ PRINTBR.fixSp cs t := by
  simp only [HXPRINTBR.mem_fix, HXPRINTBR.sg_mul]
  constructor
  · intro h
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) h
  · intro h
    rw [h, HXPRINTBR.sg_sg_inv]

theorem tr_flat (g : W) {F : S} (hF : P2T1.IsFlat cs F) : P2T1.IsFlat cs (tr cs g F) := by
  classical
  obtain ⟨A, hA, hF⟩ := hF
  refine ⟨A.image (fun t => g * t * g⁻¹), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact HXPRINTBR.isRefl_conj cs g (hA t ht)
  · ext z
    rw [mem_tr_iff, hF]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (conj_fix_mem cs g t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs g t z).1 (h _ (Finset.mem_image_of_mem _ ht))

/-- `σ(g)` as a linear equivalence. -/
noncomputable def sgE (g : W) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofLinear (σ g) (σ g⁻¹)
    (LinearMap.ext fun v => HXPRINTBR.sg_sg_inv cs g v) (LinearMap.ext fun v => HXPRINTBR.sg_inv_sg cs g v)

theorem finrank_tr (g : W) (F : S) : Module.finrank ℝ (tr cs g F) = Module.finrank ℝ F :=
  LinearEquiv.finrank_map_eq (sgE cs g) F

/-- Reindexing a sum over flats by `F ↦ g F`. -/
theorem sum_tr {R : Type*} [AddCommMonoid R] (g : W) (p q : S → Prop)
    (hpq : ∀ Z, q (tr cs g Z) ↔ p Z) (f : S → R) :
    (∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ q Z), f Z) = ∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ p Z), f (tr cs g Z) := by
  symm
  refine finsum_mem_eq_of_bijOn (s := {Z : S | P2T1.IsFlat cs Z ∧ p Z}) (t := {Z : S | P2T1.IsFlat cs Z ∧ q Z})
    (tr cs g) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro Z hZ
    exact ⟨tr_flat cs g hZ.1, (hpq Z).2 hZ.2⟩
  · intro A _ B _ h
    exact tr_injective cs g h
  · intro Z hZ
    refine ⟨tr cs g⁻¹ Z, ⟨tr_flat cs g⁻¹ hZ.1, ?_⟩, tr_tr_inv cs g Z⟩
    have := (hpq (tr cs g⁻¹ Z)).1
    rw [tr_tr_inv] at this
    exact this hZ.2

theorem mobius_tr {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W) :
    P2T1.IsMobius cs (fun X Y => μ (tr cs g X) (tr cs g Y)) := by
  refine ⟨fun X hX => hμ.1 _ (tr_flat cs g hX), ?_⟩
  intro X Y hX hY hYX hne
  have h0 := hμ.2 (tr cs g X) (tr cs g Y) (tr_flat cs g hX) (tr_flat cs g hY) ((tr_le_iff cs g Y X).2 hYX)
    (fun h => hne (tr_injective cs g h))
  exact (sum_tr cs g (fun Z => Y ≤ Z ∧ Z ≤ X) (fun Z => tr cs g Y ≤ Z ∧ Z ≤ tr cs g X)
    (fun Z => by simp only [tr_le_iff]) (fun Z => μ (tr cs g X) Z)).symm.trans h0

theorem mu_tr {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W) {X Y : S}
    (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y) (hYX : Y ≤ X) :
    μ (tr cs g X) (tr cs g Y) = μ X Y :=
  (HXP2L1FAux.mobius_agrees cs hμ (mobius_tr cs hμ g) hY hX hYX).symm

theorem sum_below_tr {R : Type*} [AddCommMonoid R] {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W)
    {X : S} (hX : P2T1.IsFlat cs X) (f : ℤ → ℕ → R) :
    (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ Y ≤ tr cs g X), f (μ (tr cs g X) Y) (Module.finrank ℝ Y)) =
      ∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X), f (μ X Y) (Module.finrank ℝ Y) := by
  refine (sum_tr cs g (fun Z => Z ≤ X) (fun Z => Z ≤ tr cs g X) (fun Z => tr_le_iff cs g Z X)
    (fun Y => f (μ (tr cs g X) Y) (Module.finrank ℝ Y))).trans ?_
  apply finsum_mem_congr (s := {Y : S | P2T1.IsFlat cs Y ∧ Y ≤ X}) rfl
  intro Y hY
  show f (μ (tr cs g X) (tr cs g Y)) (Module.finrank ℝ (tr cs g Y)) = f (μ X Y) (Module.finrank ℝ Y)
  rw [mu_tr cs hμ g hX hY.1 hY.2, finrank_tr]

theorem orbit_count (X : S) :
    ({Y : S | P2L2.SameType cs X Y}.ncard : ℤ) * P2T1.cardN cs X = (Fintype.card W : ℤ) := by
  classical
  have hO : {Y : S | P2L2.SameType cs X Y} = ((Finset.univ.image (fun g : W => tr cs g X) : Finset S) : Set S) := by
    ext Y
    simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    constructor <;> rintro ⟨u, hu⟩ <;> exact ⟨u, hu.symm⟩
  have hN : P2T1.cardN cs X = ((Finset.univ.filter (fun u : W => tr cs u X = X)).card : ℤ) := by
    unfold P2T1.cardN
    rw [← Set.ncard_coe_finset]
    congr 2
    ext u
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] <;> exact Iff.rfl
  have hfib : ∀ Z ∈ Finset.univ.image (fun g : W => tr cs g X),
      (Finset.univ.filter (fun g : W => tr cs g X = Z)).card =
        (Finset.univ.filter (fun u : W => tr cs u X = X)).card := by
    intro Z hZ
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hZ
    refine Finset.card_bij' (fun g _ => b⁻¹ * g) (fun u _ => b * u) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [tr_mul, hg, tr_inv_tr]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [tr_mul, hu]
    · intro g _
      simp
    · intro u _
      simp
  have hcard : Fintype.card W = (Finset.univ.image (fun g : W => tr cs g X)).card *
      (Finset.univ.filter (fun u : W => tr cs u X = X)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun g : W => tr cs g X) Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [hO, Set.ncard_coe_finset, hN, hcard]
  push_cast
  ring

/-- The finite set of the flats. -/
noncomputable def Fl : Finset S := (HXP2L1FAux.finite_flats cs).toFinset

theorem mem_Fl (Y : S) : Y ∈ Fl cs ↔ P2T1.IsFlat cs Y := by
  unfold Fl
  rw [Set.Finite.mem_toFinset]
  rfl

theorem fsum {R : Type*} [AddCommMonoid R] (P : S → Prop) [DecidablePred P] (f : S → R) :
    (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ P Y), f Y) = ∑ Y ∈ Fl cs, if P Y then f Y else 0 := by
  have hs : {Y : S | P2T1.IsFlat cs Y ∧ P Y} = (((Fl cs).filter P : Finset S) : Set S) := by
    ext Y
    constructor
    · rintro ⟨h1, h2⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_Fl cs Y).2 h1, h2⟩)
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h)
      exact ⟨(mem_Fl cs Y).1 h1, h2⟩
  calc (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ P Y), f Y) = ∑ᶠ Y ∈ {Y : S | P2T1.IsFlat cs Y ∧ P Y}, f Y := rfl
    _ = ∑ Y ∈ (Fl cs).filter P, f Y := by rw [hs, finsum_mem_coe_finset]
    _ = _ := Finset.sum_filter _ _

theorem fsum0 {R : Type*} [AddCommMonoid R] (f : S → R) :
    (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y), f Y) = ∑ Y ∈ Fl cs, f Y := by
  have hs : {Y : S | P2T1.IsFlat cs Y} = ((Fl cs : Finset S) : Set S) := by
    ext Y
    rw [Finset.mem_coe, mem_Fl]
    rfl
  calc (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y), f Y) = ∑ᶠ Y ∈ {Y : S | P2T1.IsFlat cs Y}, f Y := rfl
    _ = _ := by rw [hs, finsum_mem_coe_finset]

theorem cardN_ne_zero (Y : S) : (P2T1.cardN cs Y : ℚ) ≠ 0 := by
  have pos : 0 < {u : W | tr cs u Y = Y}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, tr_one cs Y⟩
  unfold P2T1.cardN
  exact_mod_cast pos.ne'

theorem cardWX_ne_zero (Y : S) : (P2T1.cardWX cs Y : ℚ) ≠ 0 := by
  have pos : 0 < {u : W | ∀ x ∈ Y, σ u x = x}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, fun x _ => HXPRINTBR.sg_one cs x⟩
  unfold P2T1.cardWX
  exact_mod_cast pos.ne'

theorem chi_eq_Tm {μ : S → S → ℤ} {ν : Set W → S → S → ℤ} (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs)
    (hμ : P2T1.IsMobius cs μ) (hν : IsMobiusC cs (reflsOf cs ⊥) (ν (reflsOf cs ⊥)))
    {Y : S} (hY : P2T1.IsFlat cs Y) (m : ℤ) :
    ((P2T1.chiX cs μ Y (m * (P2L2.hC χ : ℤ) + 1) : ℤ) : ℚ) = Tm cs ν ⊥ Y m := by
  classical
  rw [HXP2L1FAux.Tm_bot cs hirr χ hμ hν hY m]
  have e1 : P2T1.chiX cs μ Y (m * (P2L2.hC χ : ℤ) + 1) =
      ∑ Z ∈ Fl cs, if Z ≤ Y then μ Y Z * (m * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Z else 0 :=
    fsum cs (fun Z => Z ≤ Y) (fun Z => μ Y Z * (m * (P2L2.hC χ : ℤ) + 1) ^ Module.finrank ℝ Z)
  have e2 : (∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ Z ≤ Y), (μ Y Z : ℚ) * (1 + (m : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ Z) =
      ∑ Z ∈ Fl cs, if Z ≤ Y then (μ Y Z : ℚ) * (1 + (m : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ Z else 0 :=
    fsum cs (fun Z => Z ≤ Y) (fun Z => (μ Y Z : ℚ) * (1 + (m : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ Z)
  rw [e1, e2, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro Z _
  split_ifs <;> push_cast <;> ring

theorem lem6a {μ : S → S → ℤ} {ν : Set W → S → S → ℤ} (χ : F16.Bicolouring cs) (hS : P2L6C.SETTING cs μ ν)
    {X : S} (hX : P2T1.IsFlat cs X) (a b : ℤ) :
    P2L6C.Kcirc cs χ μ X (a + b) =
      ∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y),
        ((P2T1.cardN cs Y : ℚ) / (Fintype.card W : ℚ)) * P2L6C.KcircY cs ν Y X a * P2L6C.Kcirc cs χ μ Y b := by
  classical
  obtain ⟨hirr, hμ, hν⟩ := hS
  have hbot : P2T1.IsFlat cs ⊥ := HXP2L1FAux.bot_isFlat cs χ
  have hνb : IsMobiusC cs (reflsOf cs ⊥) (ν (reflsOf cs ⊥)) :=
    hν ⊥ _ hbot ((HXP2L1FAux.isComp_bot_iff cs hirr _).2 rfl)
  have hG : (Fintype.card W : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have L1 := P2L1F.unitProof_P2L1F
  unfold P2L1F.UNIT_P2L1F P2L1F.LEM1F at L1
  have c3 := (L1 B W M cs χ hirr μ hμ ν hν).2.2
  -- the terms
  have hterm : ∀ Y ∈ Fl cs,
      ((P2T1.cardN cs Y : ℚ) / (Fintype.card W : ℚ)) * P2L6C.KcircY cs ν Y X a * P2L6C.Kcirc cs χ μ Y b =
        ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) * (Tm cs ν ⊥ Y b *
          ∑ X1 ∈ Fl cs, if P2L2.SameType cs X X1 ∧ Y ≤ X1 then Tm cs ν Y X1 a else 0) := by
    intro Y hY
    have hYf : P2T1.IsFlat cs Y := (mem_Fl cs Y).1 hY
    have hN := cardN_ne_zero cs Y
    have hW := cardWX_ne_zero cs Y
    have eK : P2L6C.Kcirc cs χ μ Y b = Tm cs ν ⊥ Y b * (P2T1.cardWX cs Y : ℚ) / (P2T1.cardN cs Y : ℚ) := by
      unfold P2L6C.Kcirc
      rw [chi_eq_Tm cs hirr χ hμ hνb hYf b]
    have eKY : P2L6C.KcircY cs ν Y X a = ((P2T1.cardWX cs X : ℚ) / (P2T1.cardWX cs Y : ℚ)) *
        ∑ X1 ∈ Fl cs, if P2L2.SameType cs X X1 ∧ Y ≤ X1 then Tm cs ν Y X1 a else 0 := by
      unfold P2L6C.KcircY
      congr 1
      exact fsum cs (fun X1 => P2L2.SameType cs X X1 ∧ Y ≤ X1) (fun X1 => Tm cs ν Y X1 a)
    rw [eK, eKY]
    field_simp
  -- the swap and the semigroup law of Lemma 1
  have hswap : (∑ Y ∈ Fl cs, Tm cs ν ⊥ Y b *
        ∑ X1 ∈ Fl cs, if P2L2.SameType cs X X1 ∧ Y ≤ X1 then Tm cs ν Y X1 a else 0) =
      ∑ X1 ∈ Fl cs, if P2L2.SameType cs X X1 then Tm cs ν ⊥ X1 (a + b) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X1 hX1
    have hX1f : P2T1.IsFlat cs X1 := (mem_Fl cs X1).1 hX1
    by_cases hst : P2L2.SameType cs X X1
    · have e3 : Tm cs ν ⊥ X1 (a + b) =
          ∑ Z ∈ Fl cs, if ⊥ ≤ Z ∧ Z ≤ X1 then Tm cs ν ⊥ Z b * Tm cs ν Z X1 a else 0 :=
        (c3 ⊥ X1 hbot hX1f bot_le a b).trans
          (fsum cs (fun Z => ⊥ ≤ Z ∧ Z ≤ X1) (fun Z => Tm cs ν ⊥ Z b * Tm cs ν Z X1 a))
      rw [if_pos hst, e3]
      apply Finset.sum_congr rfl
      intro Z _
      by_cases hz : Z ≤ X1 <;> simp [hst, hz]
    · rw [if_neg hst]
      apply Finset.sum_eq_zero
      intro Z _
      simp [hst]
  -- the orbit
  have horbit : (∑ X1 ∈ Fl cs, if P2L2.SameType cs X X1 then Tm cs ν ⊥ X1 (a + b) else 0) =
      ({Y : S | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.chiX cs μ X ((a + b) * (P2L2.hC χ : ℤ) + 1) : ℚ) := by
    have h1 : ∀ X1 ∈ Fl cs, (if P2L2.SameType cs X X1 then Tm cs ν ⊥ X1 (a + b) else 0) =
        if P2L2.SameType cs X X1 then (P2T1.chiX cs μ X ((a + b) * (P2L2.hC χ : ℤ) + 1) : ℚ) else 0 := by
      intro X1 _
      split_ifs with hst
      · obtain ⟨u, rfl⟩ := hst
        have e4 := chi_eq_Tm cs hirr χ hμ hνb (Y := tr cs u X)
          (tr_flat cs u hX) (a + b)
        have e5 : P2T1.chiX cs μ (tr cs u X) ((a + b) * (P2L2.hC χ : ℤ) + 1) =
            P2T1.chiX cs μ X ((a + b) * (P2L2.hC χ : ℤ) + 1) := by
          unfold P2T1.chiX
          exact sum_below_tr cs hμ u hX (fun a' d => a' * ((a + b) * (P2L2.hC χ : ℤ) + 1) ^ d)
        rw [← e4, e5]
      · rfl
    have hset : {Y : S | P2L2.SameType cs X Y} = (((Fl cs).filter (fun Y => P2L2.SameType cs X Y) : Finset S) : Set S) := by
      ext Y
      constructor
      · intro h
        have hYf : P2T1.IsFlat cs Y := by
          obtain ⟨u, rfl⟩ := h
          exact tr_flat cs u hX
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(mem_Fl cs Y).2 hYf, h⟩)
      · intro h
        exact (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hset, Set.ncard_coe_finset]
  -- the orbit count
  have ho := orbit_count cs X
  have ho' : ({Y : S | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.cardN cs X : ℚ) = (Fintype.card W : ℚ) := by
    exact_mod_cast ho
  have hNX := cardN_ne_zero cs X
  have hn : ({Y : S | P2L2.SameType cs X Y}.ncard : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at ho'
    exact hG ho'.symm
  have hfinal : P2L6C.Kcirc cs χ μ X (a + b) = ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
      (({Y : S | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.chiX cs μ X ((a + b) * (P2L2.hC χ : ℤ) + 1) : ℚ)) := by
    unfold P2L6C.Kcirc
    rw [← ho']
    field_simp
  calc P2L6C.Kcirc cs χ μ X (a + b)
      = ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
          (({Y : S | P2L2.SameType cs X Y}.ncard : ℚ) * (P2T1.chiX cs μ X ((a + b) * (P2L2.hC χ : ℤ) + 1) : ℚ)) := hfinal
    _ = ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
          ∑ X1 ∈ Fl cs, (if P2L2.SameType cs X X1 then Tm cs ν ⊥ X1 (a + b) else 0) := by rw [horbit]
    _ = ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) *
          ∑ Y ∈ Fl cs, Tm cs ν ⊥ Y b *
            ∑ X1 ∈ Fl cs, (if P2L2.SameType cs X X1 ∧ Y ≤ X1 then Tm cs ν Y X1 a else 0) := by rw [hswap]
    _ = ∑ Y ∈ Fl cs, ((P2T1.cardWX cs X : ℚ) / (Fintype.card W : ℚ)) * (Tm cs ν ⊥ Y b *
            ∑ X1 ∈ Fl cs, (if P2L2.SameType cs X X1 ∧ Y ≤ X1 then Tm cs ν Y X1 a else 0)) := by rw [Finset.mul_sum]
    _ = ∑ Y ∈ Fl cs, ((P2T1.cardN cs Y : ℚ) / (Fintype.card W : ℚ)) * P2L6C.KcircY cs ν Y X a *
          P2L6C.Kcirc cs χ μ Y b := (Finset.sum_congr rfl hterm).symm
    _ = _ := (fsum0 cs _).symm

end HXP2L6AAux

namespace P2L6A

theorem unitProof_P2L6A : UNIT_P2L6A := by
  intro B W _ _ _ _ _ M cs χ μ ν hS X hX a b
  exact HXP2L6AAux.lem6a cs χ hS hX a b

end P2L6A
