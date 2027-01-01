/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2c2pf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2TINV

open Finset F1 F16

/-- **W-invariance of `T(Y, X; m)`.** -/
def TINV : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ),
    (∀ (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W), P2T1.IsFlat cs Y → P2L1F.IsComp cs Y C → P2L1F.IsMobiusC cs C (ν C)) →
    ∀ (Y X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y → P2T1.IsFlat cs X → ∀ (u : W) (m : ℤ),
      P2L1F.Tm cs ν (Y.map (CoxeterSystem.geometricRepresentation cs u)) (X.map (CoxeterSystem.geometricRepresentation cs u)) m =
        P2L1F.Tm cs ν Y X m

/-- the W-invariance of T, no hypothesis. -/
def UNIT_P2TINV : Prop := TINV

end P2TINV

namespace HXP2TINVAux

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

theorem fix_conj (u t : W) : PRINTBR.fixSp cs (u * t * u⁻¹) = tr cs u (PRINTBR.fixSp cs t) := by
  ext z
  rw [conj_fix_mem, mem_tr_iff]

/-- Conjugation of a set of group elements by `u`. -/
def cj (u : W) (A : Set W) : Set W := (fun t => u * t * u⁻¹) '' A

theorem conj_inv (u t : W) : u⁻¹ * (u * t * u⁻¹) * u⁻¹⁻¹ = t := by group

theorem conj_inv' (u t : W) : u * (u⁻¹ * t * u⁻¹⁻¹) * u⁻¹ = t := by group

theorem cj_cj (u : W) (A : Set W) : cj u⁻¹ (cj u A) = A := by
  ext t
  constructor
  · rintro ⟨_, ⟨t0, ht0, rfl⟩, rfl⟩
    show u⁻¹ * (u * t0 * u⁻¹) * u⁻¹⁻¹ ∈ A
    rw [conj_inv]
    exact ht0
  · intro ht
    exact ⟨u * t * u⁻¹, ⟨t, ht, rfl⟩, conj_inv u t⟩

theorem cj_cj' (u : W) (A : Set W) : cj u (cj u⁻¹ A) = A := by
  have h := cj_cj u⁻¹ A
  rwa [inv_inv] at h

theorem interH_cj (u : W) (A : Set W) : interH cs (cj u A) = tr cs u (interH cs A) := by
  ext z
  rw [mem_tr_iff]
  simp only [interH, Submodule.mem_iInf]
  constructor
  · intro h t ht
    exact (conj_fix_mem cs u t z).1 (h _ ⟨t, ht, rfl⟩)
  · rintro h _ ⟨t, ht, rfl⟩
    exact (conj_fix_mem cs u t z).2 (h t ht)

theorem cflat_tr (u : W) {C : Set W} {F : S} (hF : IsCFlat cs C F) : IsCFlat cs (cj u C) (tr cs u F) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hF
  refine ⟨A.image (fun t => u * t * u⁻¹), ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    exact ⟨t, hA t ht, rfl⟩
  · ext z
    rw [mem_tr_iff]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h t' ht'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
      exact (conj_fix_mem cs u t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs u t z).1 (h _ (Finset.mem_image_of_mem _ ht))

theorem cflat_tr_iff (u : W) (C : Set W) (F : S) : IsCFlat cs (cj u C) (tr cs u F) ↔ IsCFlat cs C F := by
  constructor
  · intro h
    have h2 := cflat_tr cs u⁻¹ h
    rwa [cj_cj, tr_inv_tr] at h2
  · exact cflat_tr cs u

theorem mem_reflsOf_conj (u t : W) (Y : S) : u * t * u⁻¹ ∈ reflsOf cs (tr cs u Y) ↔ t ∈ reflsOf cs Y := by
  constructor
  · rintro ⟨hr, hle⟩
    refine ⟨?_, ?_⟩
    · have h2 := HXPRINTBR.isRefl_conj cs u⁻¹ hr
      rwa [conj_inv] at h2
    · rw [fix_conj, tr_le_iff] at hle
      exact hle
  · rintro ⟨hr, hle⟩
    refine ⟨HXPRINTBR.isRefl_conj cs u hr, ?_⟩
    rw [fix_conj, tr_le_iff]
    exact hle

theorem linked_conj (u : W) (Y : S) {t t' : W} (h : linked cs Y t t') :
    linked cs (tr cs u Y) (u * t * u⁻¹) (u * t' * u⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(mem_reflsOf_conj cs u t Y).2 h1, (mem_reflsOf_conj cs u t' Y).2 h2, ?_⟩
  intro he
  apply h3
  have e1 : u⁻¹ * ((u * t * u⁻¹) * (u * t' * u⁻¹)) * u = t * t' := by group
  have e2 : u⁻¹ * ((u * t' * u⁻¹) * (u * t * u⁻¹)) * u = t' * t := by group
  rw [← e1, ← e2, he]

theorem eqv_conj (u : W) (Y : S) {a b : W} (h : Relation.EqvGen (linked cs Y) a b) :
    Relation.EqvGen (linked cs (tr cs u Y)) (u * a * u⁻¹) (u * b * u⁻¹) := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (linked_conj cs u Y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem comp_tr (u : W) {Y : S} {C : Set W} (hC : IsComp cs Y C) : IsComp cs (tr cs u Y) (cj u C) := by
  obtain ⟨t0, ht0, rfl⟩ := hC
  refine ⟨u * t0 * u⁻¹, (mem_reflsOf_conj cs u t0 Y).2 ht0, ?_⟩
  ext s
  constructor
  · rintro ⟨t, ⟨ht, he⟩, rfl⟩
    exact ⟨(mem_reflsOf_conj cs u t Y).2 ht, eqv_conj cs u Y he⟩
  · rintro ⟨hs, he⟩
    refine ⟨u⁻¹ * s * u⁻¹⁻¹, ⟨?_, ?_⟩, conj_inv' u s⟩
    · have h2 : u * (u⁻¹ * s * u⁻¹⁻¹) * u⁻¹ ∈ reflsOf cs (tr cs u Y) := by
        rw [conj_inv']
        exact hs
      exact (mem_reflsOf_conj cs u _ Y).1 h2
    · have h3 := eqv_conj cs u⁻¹ (tr cs u Y) he
      rw [tr_inv_tr, conj_inv] at h3
      exact h3

theorem ncard_cj (u : W) (A : Set W) : (cj u A).ncard = A.ncard :=
  Set.ncard_image_of_injective A (fun a b h => by simpa using h)

theorem rankC_cj (u : W) (C : Set W) : rankC cs (cj u C) = rankC cs C := by
  unfold rankC
  rw [interH_cj, finrank_tr]

theorem coxNumC_cj (u : W) (C : Set W) : coxNumC cs (cj u C) = coxNumC cs C := by
  unfold coxNumC
  rw [ncard_cj, rankC_cj]

theorem PC_cj (u : W) (C : Set W) (X : S) : PC cs (cj u C) (tr cs u X) = tr cs u (PC cs C X) := by
  unfold PC
  rw [← interH_cj]
  congr 1
  ext t'
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hle⟩
    have hle' : tr cs u X ≤ tr cs u (PRINTBR.fixSp cs t) := by
      rw [← fix_conj]
      exact hle
    exact ⟨t, ⟨ht, (tr_le_iff cs u X _).1 hle'⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hle⟩, rfl⟩
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    show tr cs u X ≤ PRINTBR.fixSp cs (u * t * u⁻¹)
    rw [fix_conj]
    exact (tr_le_iff cs u X _).2 hle

theorem finite_cflats (C : Set W) : {F : S | IsCFlat cs C F}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro F ⟨A, _, hF⟩
  exact ⟨A, hF.symm⟩

theorem mobC_agrees {C : Set W} {a b : S → S → ℤ} (ha : IsMobiusC cs C a) (hb : IsMobiusC cs C b) :
    ∀ (n : ℕ) (X Y : S), IsCFlat cs C X → IsCFlat cs C Y → Y ≤ X →
      Module.finrank ℝ X - Module.finrank ℝ Y ≤ n → a X Y = b X Y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hX hY hYX hd
  by_cases he : Y = X
  · subst he
    rw [ha.1 _ hX, hb.1 _ hX]
  have hs : {Z : S | IsCFlat cs C Z ∧ Y ≤ Z ∧ Z ≤ X}.Finite := (finite_cflats cs C).subset (fun Z h => h.1)
  have hYs : Y ∈ hs.toFinset := hs.mem_toFinset.2 ⟨hY, le_rfl, hYX⟩
  have sa : ∑ᶠ Z ∈ {Z : S | IsCFlat cs C Z ∧ Y ≤ Z ∧ Z ≤ X}, a X Z = 0 := ha.2 X Y hX hY hYX he
  have sb : ∑ᶠ Z ∈ {Z : S | IsCFlat cs C Z ∧ Y ≤ Z ∧ Z ≤ X}, b X Z = 0 := hb.2 X Y hX hY hYX he
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.add_sum_erase _ _ hYs] at sa sb
  have hrest : ∑ Z ∈ hs.toFinset.erase Y, a X Z = ∑ Z ∈ hs.toFinset.erase Y, b X Z := by
    apply Finset.sum_congr rfl
    intro Z hZ
    obtain ⟨hZY, hZs⟩ := Finset.mem_erase.1 hZ
    have hZ' := hs.mem_toFinset.1 hZs
    have hne : Y ≠ Z := fun h => hZY h.symm
    have hYZ : Y < Z := lt_of_le_of_ne hZ'.2.1 hne
    have hfr : Module.finrank ℝ Y < Module.finrank ℝ Z := Submodule.finrank_lt_finrank_of_lt hYZ
    have hfX : Module.finrank ℝ Z ≤ Module.finrank ℝ X := Submodule.finrank_mono hZ'.2.2
    exact ih (Module.finrank ℝ X - Module.finrank ℝ Z) (by omega) X Z hX hZ'.1 hZ'.2.2 le_rfl
  linarith

theorem sumC {R : Type*} [AddCommMonoid R] (u : W) (C : Set W) (p q : S → Prop)
    (hpq : ∀ Z, q (tr cs u Z) ↔ p Z) (f : S → R) :
    (∑ᶠ (Z : S) (_ : IsCFlat cs (cj u C) Z ∧ q Z), f Z) = ∑ᶠ (Z : S) (_ : IsCFlat cs C Z ∧ p Z), f (tr cs u Z) := by
  symm
  refine finsum_mem_eq_of_bijOn (s := {Z : S | IsCFlat cs C Z ∧ p Z}) (t := {Z : S | IsCFlat cs (cj u C) Z ∧ q Z})
    (tr cs u) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro Z hZ
    exact ⟨(cflat_tr_iff cs u C Z).2 hZ.1, (hpq Z).2 hZ.2⟩
  · intro A _ B _ h
    exact tr_injective cs u h
  · intro Z hZ
    refine ⟨tr cs u⁻¹ Z, ⟨?_, ?_⟩, tr_tr_inv cs u Z⟩
    · rw [← cflat_tr_iff cs u C, tr_tr_inv]
      exact hZ.1
    · have h2 := (hpq (tr cs u⁻¹ Z)).1
      rw [tr_tr_inv] at h2
      exact h2 hZ.2

theorem mobC_tr {C : Set W} {a : S → S → ℤ} (u : W) (ha : IsMobiusC cs (cj u C) a) :
    IsMobiusC cs C (fun X Y => a (tr cs u X) (tr cs u Y)) := by
  refine ⟨fun X hX => ha.1 _ ((cflat_tr_iff cs u C X).2 hX), ?_⟩
  intro X Y hX hY hYX hne
  have h0 := ha.2 (tr cs u X) (tr cs u Y) ((cflat_tr_iff cs u C X).2 hX) ((cflat_tr_iff cs u C Y).2 hY)
    ((tr_le_iff cs u Y X).2 hYX) (fun h => hne (tr_injective cs u h))
  exact (sumC cs u C (fun Z => Y ≤ Z ∧ Z ≤ X) (fun Z => tr cs u Y ≤ Z ∧ Z ≤ tr cs u X)
    (fun Z => by simp only [tr_le_iff]) (fun Z => a (tr cs u X) Z)).symm.trans h0

theorem chiC_tr (u : W) {C : Set W} {a b : S → S → ℤ} (ha : IsMobiusC cs (cj u C) a) (hb : IsMobiusC cs C b)
    {P : S} (hP : IsCFlat cs C P) (t : ℚ) : chiC cs (cj u C) a (tr cs u P) t = chiC cs C b P t := by
  unfold chiC
  refine (sumC cs u C (fun F => F ≤ P) (fun F => F ≤ tr cs u P) (fun F => tr_le_iff cs u F P)
    (fun F => (a (tr cs u P) F : ℚ) * t ^ (Module.finrank ℝ F - (Fintype.card B - rankC cs (cj u C))))).trans ?_
  apply finsum_mem_congr (s := {F : S | IsCFlat cs C F ∧ F ≤ P}) rfl
  intro F hF
  show (a (tr cs u P) (tr cs u F) : ℚ) * t ^ (Module.finrank ℝ (tr cs u F) - (Fintype.card B - rankC cs (cj u C))) =
    (b P F : ℚ) * t ^ (Module.finrank ℝ F - (Fintype.card B - rankC cs C))
  have hag : a (tr cs u P) (tr cs u F) = b P F := mobC_agrees cs (mobC_tr cs u ha) hb _ P F hP hF.1 hF.2 le_rfl
  rw [finrank_tr, rankC_cj, hag]

theorem Tm_tr {ν : Set W → S → S → ℤ}
    (hν : ∀ (Y : S) (C : Set W), P2T1.IsFlat cs Y → IsComp cs Y C → IsMobiusC cs C (ν C))
    {Y : S} (X : S) (hY : P2T1.IsFlat cs Y) (u : W) (m : ℤ) :
    Tm cs ν (tr cs u Y) (tr cs u X) m = Tm cs ν Y X m := by
  classical
  unfold Tm
  by_cases h : Y ≤ X
  · rw [if_pos ((tr_le_iff cs u Y X).2 h), if_pos h]
    symm
    refine finprod_mem_eq_of_bijOn (s := {C : Set W | IsComp cs Y C}) (t := {C : Set W | IsComp cs (tr cs u Y) C})
      (cj u) ⟨?_, ?_, ?_⟩ ?_
    · intro C hC
      exact comp_tr cs u hC
    · intro C1 _ C2 _ h12
      rw [← cj_cj u C1, h12, cj_cj]
    · intro C' hC'
      refine ⟨cj u⁻¹ C', ?_, cj_cj' u C'⟩
      have h2 := comp_tr cs u⁻¹ hC'
      rwa [tr_inv_tr] at h2
    · intro C hC
      have hC' : IsComp cs (tr cs u Y) (cj u C) := comp_tr cs u hC
      rw [coxNumC_cj, PC_cj]
      exact (chiC_tr cs u (hν _ _ (tr_flat cs u hY) hC') (hν _ _ hY hC)
        (HXP2L1FAux.interH_isCFlat cs C {t | t ∈ C ∧ X ≤ PRINTBR.fixSp cs t} (fun t ht => ht.1)) _).symm
  · rw [if_neg (fun h' => h ((tr_le_iff cs u Y X).1 h')), if_neg h]

end HXP2TINVAux

namespace P2TINV

theorem unitProof_P2TINV : UNIT_P2TINV := by
  intro B W _ _ _ _ _ M cs ν hν Y X hY hX u m
  exact HXP2TINVAux.Tm_tr cs hν X hY u m

end P2TINV
