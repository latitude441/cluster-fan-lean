/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.Steps.P1ex22
public import Mathlib
public import Library.Steps.P1ex22b
public import Library.Steps.P1blcz
public import Library.Steps.Oc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option autoImplicit false

namespace P7TAB1

open F1 F16 FUSS P1OF Polynomial

attribute [local instance] FUSS.FussVtx.linearOrder

open Classical in
/-- `W_X` is the residual group of the block `B(C, uG)`, `G = W_{X_D}`, with the base flat `X = u X_D`: `W_X = u G u⁻¹`, and `W_X` is the stabiliser of the block. -/
def ResidualAt {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : Prop :=
  ∀ w : W, (w ∈ P1EQF.WX cs (P1BLC.spanPts (pf χ D u)) ↔ ∃ g ∈ P1C53B.WF cs χ D, w = u * g * u⁻¹) ∧
    (w ∈ P1EQF.WX cs (P1BLC.spanPts (pf χ D u)) ↔
      (P1BLK.parkBlock cs χ D C u).image (fun S => S.image (P1BLK.actVtx cs w)) = P1BLK.parkBlock cs χ D C u)

open Classical in
/-- **Table 1 of the earlier paper on parabolic geometry and homology**: the columns "Residual group" and "One block", and the row "h-polynomial". -/
def UNIT_P7TAB1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs), Fintype.card B = 2 → (∀ i j : B, i ≠ j → M i j = 3) →
      -- the residual group `W_X` of the flat `X`: `W` for the origin, `{1, t}` with one reflection `t` for a line, `1` for the plane
      (P1EQF.WX cs (⊥ : Submodule ℝ (B →₀ ℝ)) = ⊤ ∧ Nat.card W = 6) ∧
      (∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → Module.finrank ℝ X = 1 →
        ∃ t : W, cs.IsReflection t ∧ X = PRINTBR.fixSp cs t ∧ ((P1EQF.WX cs X : Subgroup W) : Set W) = {1, t}) ∧
      P1EQF.WX cs (⊤ : Submodule ℝ (B →₀ ℝ)) = ⊥ ∧
      ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ 1 ρ → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) 1 ρ' →
        -- `W_X` is the residual group of each block with the base flat `X`, in both complexes
        (∀ C u, IsCl χ 1 C → ResidualAt cs χ (Dset χ 1 ρ C) C u) ∧
        (∀ C u, IsCl χ 1 C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ResidualAt cs χ (P1BLK.Dpos χ 1 ρ' C) C u) ∧
        -- the polynomial of one block with the base flat `X`, in both complexes
        (∀ X : Submodule ℝ (B →₀ ℝ), ∀ b, b ∈ P1BLC.blkF cs χ 1 ρ (fun Y => Y = X) ∨ b ∈ P1BLC.blkP cs χ 1 ρ' (fun Y => Y = X) →
          (X = ⊥ → P1OD3.hX b 2 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2) ∧
          (Module.finrank ℝ X = 1 → P1OD3.hX b 2 = Polynomial.X + Polynomial.X ^ 2) ∧
          (X = ⊤ → P1OD3.hX b 2 = Polynomial.X ^ 2)) ∧
        -- the `h`-polynomials of the two complexes
        P1OD3.hX (cpfL cs χ 1) 2 = 1 + 13 * Polynomial.X + 16 * Polynomial.X ^ 2 ∧
        P1OD3.hX (P1T51B.cpfPos cs χ 1) 2 = 1 + 7 * Polynomial.X + 4 * Polynomial.X ^ 2

end P7TAB1

namespace HXP7TAB1

open F1 F16 FUSS P1OF Classical P7TAB1 F16.Glue Polynomial

attribute [local instance] FUSS.FussVtx.linearOrder

open private HXP1EX22Aux.OrderedNodes HXP1EX22Aux.OrderedNodes.a HXP1EX22Aux.OrderedNodes.b HXP1EX22Aux.frame_exists HXP1EX22Aux.order_three HXP1EX22Aux.plane HXP1EX22Aux.plane_a
  HXP1EX22Aux.plane_b HXP1EX22Aux.expand HXP1EX22Aux.point HXP1EX22Aux.point_inj HXP1EX22Aux.action HXP1EX22Aux.all_actions HXP1EX22Aux.reflectBlack HXP1EX22Aux.reflectWhite from Library.Steps.P1ex22
open private HXP1EX22BAux.irreducible HXP1EX22BAux.group_card HXP1EX22BAux.counts_from_flat_sums from Library.Steps.P1ex22b
open private HXP1K57BAux.finrankPF HXP1K57BAux.faceSpan HXP1K57BAux.spanPF_flat from Library.Steps.P1k57
open private HXP1EQFAux.cluster_base_flat from Library.Steps.P1eqf
open private HXP1BLCAAux.flatsBelow HXP1BLCAAux.memFlatsBelow HXP1BLCAAux.characteristicSum from Library.Steps.P1blc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : Bicolouring cs}

local notation "Sp" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => (B →₀ ℝ) × ℕ

theorem finrank_V (hc : Fintype.card B = 2) : Module.finrank ℝ (B →₀ ℝ) = 2 := by
  rw [Module.finrank_finsupp_self, hc]

/-- the coefficients of an element of `W` on the two simple roots -/
theorem act_plane (F : HXP1EX22Aux.OrderedNodes χ) (w : W) : ∃ k : Fin 6, (∀ z : ℤ × ℤ, CoxeterSystem.geometricRepresentation cs w (HXP1EX22Aux.point F z) =
      HXP1EX22Aux.point F (HXP1EX22Aux.action k z)) ∧
    ∀ v : B →₀ ℝ, CoxeterSystem.geometricRepresentation cs w v = v →
      v (HXP1EX22Aux.OrderedNodes.a F) = v (HXP1EX22Aux.OrderedNodes.a F) * (HXP1EX22Aux.action k (1, 0)).1 + v (HXP1EX22Aux.OrderedNodes.b F) * (HXP1EX22Aux.action k (0, 1)).1 ∧
      v (HXP1EX22Aux.OrderedNodes.b F) = v (HXP1EX22Aux.OrderedNodes.a F) * (HXP1EX22Aux.action k (1, 0)).2 + v (HXP1EX22Aux.OrderedNodes.b F) * (HXP1EX22Aux.action k (0, 1)).2 := by
  obtain ⟨k, hk⟩ := HXP1EX22Aux.all_actions F w
  refine ⟨k, hk, fun v hv => ?_⟩
  have h1 : v = v (HXP1EX22Aux.OrderedNodes.a F) • HXP1EX22Aux.point F (1, 0) + v (HXP1EX22Aux.OrderedNodes.b F) • HXP1EX22Aux.point F (0, 1) := by
    conv_lhs => rw [← HXP1EX22Aux.expand F v]
    simp [HXP1EX22Aux.point, HXP1EX22Aux.plane]
  have h2 := hv
  rw [h1, map_add, map_smul, map_smul, hk, hk, ← h1] at h2
  constructor
  · have := congrArg (fun x : B →₀ ℝ => x (HXP1EX22Aux.OrderedNodes.a F)) h2
    simpa [HXP1EX22Aux.point] using this.symm
  · have := congrArg (fun x : B →₀ ℝ => x (HXP1EX22Aux.OrderedNodes.b F)) h2
    simpa [HXP1EX22Aux.point] using this.symm

theorem eq_of_code (F : HXP1EX22Aux.OrderedNodes χ) {g t : W} {k : Fin 6}
    (hg : ∀ z : ℤ × ℤ, CoxeterSystem.geometricRepresentation cs g (HXP1EX22Aux.point F z) = HXP1EX22Aux.point F (HXP1EX22Aux.action k z))
    (ht : ∀ z : ℤ × ℤ, CoxeterSystem.geometricRepresentation cs t (HXP1EX22Aux.point F z) = HXP1EX22Aux.point F (HXP1EX22Aux.action k z)) : g = t := by
  refine geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)
  have h1 : v = v (HXP1EX22Aux.OrderedNodes.a F) • HXP1EX22Aux.point F (1, 0) + v (HXP1EX22Aux.OrderedNodes.b F) • HXP1EX22Aux.point F (0, 1) := by
    conv_lhs => rw [← HXP1EX22Aux.expand F v]
    simp [HXP1EX22Aux.point, HXP1EX22Aux.plane]
  rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hg, hg, ht, ht]

/-- two elements that fix a common non-zero vector: the first one is `1` or the second one, when the second one is not `1` -/
theorem eq_one_or_eq (F : HXP1EX22Aux.OrderedNodes χ) {g t : W} (ht1 : t ≠ 1) {v : B →₀ ℝ} (hv : v ≠ 0)
    (hg : CoxeterSystem.geometricRepresentation cs g v = v) (ht : CoxeterSystem.geometricRepresentation cs t v = v) : g = 1 ∨ g = t := by
  obtain ⟨k, hk, hk'⟩ := act_plane F g
  obtain ⟨l, hl, hl'⟩ := act_plane F t
  have h1 : ∀ z : ℤ × ℤ, CoxeterSystem.geometricRepresentation cs (1 : W) (HXP1EX22Aux.point F z) = HXP1EX22Aux.point F (HXP1EX22Aux.action 0 z) := by
    intro z
    rw [map_one]
    rfl
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact ht1 (eq_of_code F hl h1)
  by_cases hk0 : k = 0
  · subst hk0
    exact Or.inl (eq_of_code F hk h1)
  · right
    have hkl : k = l := by
      have hne : ¬ (v (HXP1EX22Aux.OrderedNodes.a F) = 0 ∧ v (HXP1EX22Aux.OrderedNodes.b F) = 0) := by
        rintro ⟨h2, h3⟩
        apply hv
        rw [← HXP1EX22Aux.expand F v, h2, h3]
        simp [HXP1EX22Aux.plane]
      have h2 := hk' v hg
      have h3 := hl' v ht
      clear hk hl hk' hl' h1
      by_contra hne'
      apply hne
      fin_cases k <;> fin_cases l <;> simp [HXP1EX22Aux.action, HXP1EX22Aux.reflectBlack, HXP1EX22Aux.reflectWhite] at h2 h3 hk0 hl0 hne' ⊢ <;>
        constructor <;> grind
    exact eq_of_code F hk (hkl ▸ hl)

theorem refl_ne_one {t : W} (ht : cs.IsReflection t) : t ≠ 1 := by
  rintro rfl
  have h := ht.odd_length
  rw [cs.length_one] at h
  exact absurd h (by decide)

/-- the residual group of a line -/
theorem line_stab (hc : Fintype.card B = 2) (F : HXP1EX22Aux.OrderedNodes χ) {X : Sp} (hX : P2T1.IsFlat cs X) (hd : Module.finrank ℝ X = 1) :
    ∃ t : W, cs.IsReflection t ∧ X = PRINTBR.fixSp cs t ∧ ((P1EQF.WX cs X : Subgroup W) : Set W) = {1, t} := by
  obtain ⟨A, hA, hAX⟩ := hX
  have hV := finrank_V (B := B) hc
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.notMem_empty, iInf_false, iInf_top] at hAX
    rw [hAX, finrank_top, hV] at hd
    omega
  obtain ⟨t, htA⟩ := hne
  have ht : cs.IsReflection t := hA t htA
  have hle : X ≤ PRINTBR.fixSp cs t := by
    rw [hAX]
    exact iInf₂_le t htA
  have hmem : ∀ x, x ∈ PRINTBR.fixSp cs t ↔ CoxeterSystem.geometricRepresentation cs t x = x := fun x => by
    unfold PRINTBR.fixSp
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have htop : PRINTBR.fixSp cs t ≠ ⊤ := by
    intro h
    refine refl_ne_one ht (geometricRepresentation_injective cs (LinearMap.ext fun x => ?_))
    rw [(hmem x).1 (h ▸ Submodule.mem_top), map_one]
    rfl
  have hlt : Module.finrank ℝ (PRINTBR.fixSp cs t) < 2 := hV ▸ Submodule.finrank_lt htop
  have hEq : X = PRINTBR.fixSp cs t := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨t, ht, hEq, Set.ext fun g => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := X) (by rintro rfl; rw [finrank_bot] at hd; omega)
  constructor
  · intro hg
    exact eq_one_or_eq F (refl_ne_one ht) hv0 (hg v hv) ((hmem v).1 (hle hv))
  · rintro (rfl | rfl)
    · exact (P1EQF.WX cs X).one_mem
    · exact fun x hx => (hmem x).1 (hle hx)

theorem bot_stab : P1EQF.WX cs (⊥ : Sp) = ⊤ := by
  rw [eq_top_iff]
  rintro g - x hx
  rw [(Submodule.mem_bot ℝ).1 hx, map_zero]

theorem top_stab : P1EQF.WX cs (⊤ : Sp) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  refine Subgroup.mem_bot.2 (geometricRepresentation_injective cs (LinearMap.ext fun x => ?_))
  rw [hg x Submodule.mem_top, map_one]
  rfl

/-- the order of the residual group by the dimension of the flat -/
def ord : ℕ → ℕ := fun d => if d = 0 then 6 else if d = 1 then 2 else 1

theorem card_WX (hc : Fintype.card B = 2) (F : HXP1EX22Aux.OrderedNodes χ) {X : Sp} (hX : P2T1.IsFlat cs X) :
    Nat.card (P1EQF.WX cs X) = ord (Module.finrank ℝ X) := by
  have hV := finrank_V (B := B) hc
  have hle : Module.finrank ℝ X ≤ 2 := hV ▸ Submodule.finrank_le X
  have h3 : Module.finrank ℝ X = 0 ∨ Module.finrank ℝ X = 1 ∨ Module.finrank ℝ X = 2 := by omega
  rcases h3 with h | h | h
  · rw [h, Submodule.finrank_eq_zero.1 h, bot_stab, Subgroup.card_top, Nat.card_eq_fintype_card, HXP1EX22BAux.group_card F]
    rfl
  · rw [h]
    obtain ⟨t, ht, -, hs⟩ := line_stab hc F hX h
    have : Nat.card (P1EQF.WX cs X) = ({1, t} : Set W).ncard := by rw [← hs]; rfl
    rw [this, Set.ncard_pair (refl_ne_one ht).symm]
    rfl
  · rw [h, Submodule.eq_top_of_finrank_eq (h.trans hV.symm), top_stab, Subgroup.card_bot]
    rfl

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem mem_WF0 [Finite W] (f : Finset Λ) (w : W) : w ∈ P1C53B.WF cs χ f ↔ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w (lamL χ a) = lamL χ a :=
  Iff.trans (@Finset.mem_filter _ _ _ _ _) (and_iff_right (@Finset.mem_univ W (Fintype.ofFinite W) w))

theorem mem_WF (f : Finset Λ) (w : W) : w ∈ P1C53B.WF cs χ f ↔ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w (lamL χ a) = lamL χ a :=
  mem_WF0 f w

theorem WF_eq (f : Finset Λ) (w : W) : w ∈ P1C53B.WF cs χ f ↔ w ∈ P1EQF.WX cs (Submodule.span ℝ (f.image (lamL χ) : Set (B →₀ ℝ))) := by
  rw [mem_WF]
  constructor
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact h a ha
    | zero => exact map_zero _
    | add x y _ _ h1 h2 => rw [map_add, h1, h2]
    | smul c x _ h1 => rw [map_smul, h1]
  · exact fun h a ha => h _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha)))

theorem card_WF (hc : Fintype.card B = 2) (hirr : F16.IsIrreducible M) (F : HXP1EX22Aux.OrderedNodes χ) {C f : Finset Λ} (hC : IsCl χ 1 C) (hf : f ⊆ C) :
    (P1C53B.WF cs χ f).card = ord f.card := by
  obtain ⟨h1, h2⟩ := HXP1EQFAux.cluster_base_flat cs χ hirr le_rfl hC hf
  rw [← h2, ← card_WX hc F h1]
  have h3 : ((P1C53B.WF cs χ f : Finset W) : Set W) = (P1EQF.WX cs (Submodule.span ℝ (f.image (lamL χ) : Set (B →₀ ℝ))) : Set W) :=
    Set.ext fun w => WF_eq (χ := χ) f w
  rw [← Set.ncard_coe_finset, h3]
  rfl

/-! ### The polynomial of one block -/

theorem mem_parkBlock {D C : Finset Λ} {u : W} {S : Finset (FussVtx B)} :
    S ∈ P1BLK.parkBlock cs χ D C u ↔ ∃ f g, (f ⊆ C ∧ D ⊆ f) ∧ g ∈ P1C53B.WF cs χ D ∧ pf χ f (u * g) = S := by
  unfold P1BLK.parkBlock
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Prod.exists]
  constructor
  · rintro ⟨f, g, ⟨h1, h2⟩, h3⟩
    exact ⟨f, g, h1, h2, h3⟩
  · rintro ⟨f, g, h1, h2, h3⟩
    exact ⟨f, g, ⟨h1, h2⟩, h3⟩

/-- the labels of a parking face -/
theorem labels_pf (f : Finset Λ) (z : W) : (pf χ f z).image (fun v => (v.root, v.colour)) = f := by
  unfold pf
  rw [Finset.image_image]
  exact Finset.image_id'

theorem pf_iff (f : Finset Λ) (z z' : W) : pf χ f z = pf χ f z' ↔ z⁻¹ * z' ∈ P1C53B.WF cs χ f := by
  rw [mem_WF]
  constructor
  · intro h a ha
    have h1 := ((HXP1T51BAux.P1MIN3.pf_sub_iff2 χ f f z z').1 h.subset).2 a ha
    rw [geometricRepresentation_mul_apply, h1, ← geometricRepresentation_mul_apply, inv_mul_cancel, map_one]
    rfl
  · intro h
    unfold pf
    refine Finset.image_congr fun a ha => ?_
    have h1 := h a ha
    have h2 : CoxeterSystem.geometricRepresentation cs z (lamL χ a) = CoxeterSystem.geometricRepresentation cs z' (lamL χ a) := by
      conv_lhs => rw [← h1, ← geometricRepresentation_mul_apply, mul_inv_cancel_left]
    simp only [h2]

/-- the number of the faces of a block with one set of labels -/
theorem card_translates {D f : Finset Λ} (hDf : D ⊆ f) (u : W) :
    ((P1C53B.WF cs χ D).image fun g => pf χ f (u * g)).card * (P1C53B.WF cs χ f).card = (P1C53B.WF cs χ D).card := by
  rw [Finset.card_eq_sum_card_image (fun g => pf χ f (u * g)) (P1C53B.WF cs χ D), Finset.sum_const_nat (m := (P1C53B.WF cs χ f).card)]
  intro S hS
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hS
  symm
  refine Finset.card_bij (fun g _ => g0 * g) (fun g hg => ?_) (fun g _ g' _ h => mul_left_cancel h) (fun g hg => ?_)
  · refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_WF] at hg hg0 ⊢
      intro a ha
      rw [geometricRepresentation_mul_apply, hg a (hDf ha), hg0 a ha]
    · refine ((pf_iff f _ _).2 ?_).symm
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    refine ⟨g0⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    have h3 := (pf_iff f _ _).1 h2.symm
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h3

/-- the polynomial of one block by the size of its least face -/
noncomputable def hh : ℕ → ℤ[X] := fun d => if d = 0 then 1 + 4 * X + X ^ 2 else if d = 1 then X + X ^ 2 else X ^ 2

theorem hX_block (hc : Fintype.card B = 2) (hirr : F16.IsIrreducible M) (F : HXP1EX22Aux.OrderedNodes χ) {C D : Finset Λ} (hC : IsCl χ 1 C) (hD : D ⊆ C) (u : W) :
    P1OD3.hX (P1BLK.parkBlock cs χ D C u) 2 = hh D.card := by
  have hC2 : C.card = 2 := hC.2.trans hc
  have hDle : D.card ≤ 2 := hC2 ▸ Finset.card_le_card hD
  have e : P1BLK.parkBlock cs χ D C u = (Finset.Icc D C).biUnion fun f => (P1C53B.WF cs χ D).image fun g => pf χ f (u * g) := by
    ext S
    rw [mem_parkBlock]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.le_iff_subset]
    constructor
    · rintro ⟨f, g, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨f, ⟨h2, h1⟩, g, h3, h4⟩
    · rintro ⟨f, ⟨h2, h1⟩, g, h3, h4⟩
      exact ⟨f, g, ⟨h1, h2⟩, h3, h4⟩
  have hdis : ((Finset.Icc D C : Finset (Finset Λ)) : Set (Finset Λ)).PairwiseDisjoint fun f => (P1C53B.WF cs χ D).image fun g => pf χ f (u * g) := by
    intro f _ f' _ hne
    refine Finset.disjoint_left.2 fun S h1 h2 => hne ?_
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨g', -, h3⟩ := Finset.mem_image.1 h2
    rw [← labels_pf (χ := χ) f (u * g), ← h3, labels_pf]
  have hterm : ∀ f ∈ Finset.Icc D C, (∑ S ∈ (P1C53B.WF cs χ D).image fun g => pf χ f (u * g), (X : ℤ[X]) ^ S.card * (1 - X) ^ (2 - S.card)) =
      (fun k => ((ord D.card / ord k : ℕ) : ℤ[X]) * (X ^ k * (1 - X) ^ (2 - k))) f.card := by
    intro f hf
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hf
    rw [Finset.sum_congr rfl (g := fun _ => (X : ℤ[X]) ^ f.card * (1 - X) ^ (2 - f.card)), Finset.sum_const, nsmul_eq_mul]
    · have h3 := card_translates (χ := χ) h1 u
      rw [card_WF hc hirr F hC h2, card_WF hc hirr F hC hD] at h3
      have h4 : 0 < ord f.card := by unfold ord; split_ifs <;> norm_num
      simp only
      rw [← h3, Nat.mul_div_cancel _ h4]
    · intro S hS
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hS
      rw [P1FCP.pf_card]
  unfold P1OD3.hX
  rw [e, Finset.sum_biUnion hdis, Finset.sum_congr rfl hterm, Finset.Icc_eq_image_powerset hD, Finset.sum_image]
  · have h5 : ∀ s ∈ (C \ D).powerset, (D ∪ s).card = D.card + s.card := fun s hs =>
      Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun a h1 h2 => (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hs h2)).2 h1)
    refine (Finset.sum_congr rfl fun s hs => congrArg (fun k => ((ord D.card / ord k : ℕ) : ℤ[X]) * (X ^ k * (1 - X) ^ (2 - k))) (h5 s hs)).trans ?_
    rw [Finset.sum_powerset_apply_card (fun k => (fun k => ((ord D.card / ord k : ℕ) : ℤ[X]) * (X ^ k * (1 - X) ^ (2 - k))) (D.card + k)),
      Finset.card_sdiff_of_subset hD, hC2]
    have h6 : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
    rcases h6 with h | h | h <;> rw [h] <;> simp [Finset.sum_range_succ, ord, hh, Nat.choose] <;> ring
  · intro s hs s' hs' h
    have h1 := Finset.mem_powerset.1 (Finset.mem_coe.1 hs)
    have h2 := Finset.mem_powerset.1 (Finset.mem_coe.1 hs')
    have h3 : ∀ t : Finset Λ, t ⊆ C \ D → (D ∪ t) \ D = t := fun t ht => by
      rw [Finset.union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
      exact Finset.disjoint_left.2 fun a h1 h2 => (Finset.mem_sdiff.1 (ht h1)).2 h2
    have h' : D ∪ s = D ∪ s' := h
    rw [← h3 s h1, h', h3 s' h2]

/-! ### The partition into blocks -/

section Family

/-- the blocks with the base flat `X` -/
def bl (χ : Bicolouring cs) (fam : Finset Λ → Prop) (D : Finset Λ → Finset Λ) (X : Sp) : Set (Finset (Finset (FussVtx B))) :=
  {S | ∃ (C : Finset Λ) (u : W), fam C ∧ S = P1BLK.parkBlock cs χ (D C) C u ∧ P1BLC.spanPts (pf χ (D C) u) = X}

/-- the clauses of the block theorem that are used -/
structure Part (χ : Bicolouring cs) (fam : Finset Λ → Prop) (D : Finset Λ → Finset Λ) (K : Finset (Finset (FussVtx B))) : Prop where
  cl : ∀ C, fam C → IsCl χ 1 C
  sub : ∀ C, fam C → D C ⊆ C
  inK : ∀ C u, fam C → P1BLK.parkBlock cs χ (D C) C u ⊆ K
  cov : ∀ S ∈ K, ∃ C u, fam C ∧ S ∈ P1BLK.parkBlock cs χ (D C) C u
  uniq : ∀ C C' u u' S, fam C → fam C' → S ∈ P1BLK.parkBlock cs χ (D C) C u → S ∈ P1BLK.parkBlock cs χ (D C') C' u' →
    C = C' ∧ P1BLK.parkBlock cs χ (D C) C u = P1BLK.parkBlock cs χ (D C') C' u'
  same : ∀ C u u', fam C → (P1BLK.parkBlock cs χ (D C) C u = P1BLK.parkBlock cs χ (D C) C u' ↔ u⁻¹ * u' ∈ P1C53B.WF cs χ (D C))
  act : ∀ C u w, fam C → P1BLK.parkBlock cs χ (D C) C (w * u) = (P1BLK.parkBlock cs χ (D C) C u).image fun S => S.image (P1BLK.actVtx cs w)

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem Dpos_sub [Finite W] (ρ' : Λ → ℕ) (C : Finset Λ) : P1BLK.Dpos χ 1 ρ' C ⊆ C := fun _ ha =>
  (Iff.trans (Iff.refl _) (@Finset.mem_filter _ _ _ _ _)).1 ha |>.1

theorem residual {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hP : Part χ fam D K) {C : Finset Λ} (u : W) (hC : fam C) : ResidualAt cs χ (D C) C u := by
  intro w
  have h1 : w ∈ P1EQF.WX cs (P1BLC.spanPts (pf χ (D C) u)) ↔ ∃ g ∈ P1C53B.WF cs χ (D C), w = u * g * u⁻¹ := by
    have h := HXP1BLSAux.span_stabilizer_pf χ (D C) u w
    refine Iff.trans ?_ h
    have e : P1BLC.spanPts (pf χ (D C) u) = Submodule.span ℝ (((pf χ (D C) u).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
      unfold P1BLC.spanPts
      congr!
    rw [e]
    exact Iff.rfl
  refine ⟨h1, h1.trans ?_⟩
  have h2 := hP.same C u (w * u) hC
  rw [hP.act C u w hC] at h2
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine (h2.2 ?_).symm
    simpa [mul_assoc] using hg
  · intro h
    exact ⟨u⁻¹ * (w * u), h2.1 h.symm, by group⟩

theorem bl_rank {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hirr : F16.IsIrreducible M) (hP : Part χ fam D K) {C : Finset Λ} (u : W) (hC : fam C) :
    Module.finrank ℝ (P1BLC.spanPts (pf χ (D C) u)) = (D C).card :=
  HXP1K57BAux.finrankPF cs χ hirr le_rfl (P1FCP.gammaP_sub χ 1 (hP.cl C hC).1 (hP.sub C hC)) u

theorem bl_flat {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hirr : F16.IsIrreducible M) (hP : Part χ fam D K) {C : Finset Λ} (u : W) (hC : fam C) :
    P2T1.IsFlat cs (P1BLC.spanPts (pf χ (D C) u)) :=
  HXP1K57BAux.spanPF_flat cs χ hirr le_rfl (hP.cl C hC) (hP.sub C hC) u

theorem bl_poly {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hc : Fintype.card B = 2) (hirr : F16.IsIrreducible M) (F : HXP1EX22Aux.OrderedNodes χ) (hP : Part χ fam D K) {X : Sp}
    {b : Finset (Finset (FussVtx B))} (hb : b ∈ bl χ fam D X) : P1OD3.hX b 2 = hh (Module.finrank ℝ X) := by
  obtain ⟨C, u, hC, rfl, rfl⟩ := hb
  rw [bl_rank hirr hP u hC, hX_block hc hirr F (hP.cl C hC) (hP.sub C hC) u]

theorem bl_uniq {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hP : Part χ fam D K) {X X' : Sp} {b b' : Finset (Finset (FussVtx B))} {S : Finset (FussVtx B)} (hb : b ∈ bl χ fam D X)
    (hb' : b' ∈ bl χ fam D X') (hS : S ∈ b) (hS' : S ∈ b') : X = X' ∧ b = b' := by
  obtain ⟨C, u, hC, rfl, rfl⟩ := hb
  obtain ⟨C', u', hC', rfl, rfl⟩ := hb'
  obtain ⟨rfl, h2⟩ := hP.uniq C C' u u' S hC hC' hS hS'
  exact ⟨congrArg P1BLC.spanPts ((pf_iff _ _ _).2 ((hP.same C u u' hC).1 h2)), h2⟩

theorem bl_fin {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hP : Part χ fam D K) (X : Sp) : (bl χ fam D X).Finite := by
  refine (Finset.finite_toSet K.powerset).subset ?_
  rintro b ⟨C, u, hC, rfl, -⟩
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hP.inK C u hC))

theorem hX_sum {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hc : Fintype.card B = 2) (hirr : F16.IsIrreducible M) (F : HXP1EX22Aux.OrderedNodes χ) (hP : Part χ fam D K) :
    P1OD3.hX K 2 = ∑ Z ∈ HXP1BLCAAux.flatsBelow cs (⊤ : Sp), ((bl χ fam D Z).ncard : ℤ[X]) * hh (Module.finrank ℝ Z) := by
  let J := (HXP1BLCAAux.flatsBelow cs (⊤ : Sp)).sigma fun X => (bl_fin hP X).toFinset
  have hJ : ∀ p ∈ J, p.2 ∈ bl χ fam D p.1 := fun p hp => (Set.Finite.mem_toFinset _).1 (Finset.mem_sigma.1 hp).2
  have hK : K = J.biUnion fun p => p.2 := by
    ext S
    rw [Finset.mem_biUnion]
    constructor
    · intro hS
      obtain ⟨C, u, hC, h1⟩ := hP.cov S hS
      exact ⟨⟨P1BLC.spanPts (pf χ (D C) u), _⟩, Finset.mem_sigma.2 ⟨(HXP1BLCAAux.memFlatsBelow cs _ _).2 ⟨bl_flat hirr hP u hC, le_top⟩,
        (Set.Finite.mem_toFinset _).2 ⟨C, u, hC, rfl, rfl⟩⟩, h1⟩
    · rintro ⟨p, hp, hS⟩
      obtain ⟨C, u, hC, h1, -⟩ := hJ p hp
      exact hP.inK C u hC (h1 ▸ hS)
  have hdis : (J : Set (Σ _ : Sp, Finset (Finset (FussVtx B)))).PairwiseDisjoint fun p => p.2 := by
    rintro ⟨X, b⟩ hp ⟨X', b'⟩ hp' hne
    refine Finset.disjoint_left.2 fun S h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := bl_uniq hP (hJ _ (Finset.mem_coe.1 hp)) (hJ _ (Finset.mem_coe.1 hp')) h1 h2
    simp only at h3 h4
    rw [h3, h4]
  calc P1OD3.hX K 2 = ∑ p ∈ J, P1OD3.hX p.2 2 := by
        unfold P1OD3.hX
        conv_lhs => rw [hK]
        exact Finset.sum_biUnion hdis
    _ = ∑ p ∈ J, hh (Module.finrank ℝ p.1) := Finset.sum_congr rfl fun p hp => bl_poly hc hirr F hP (hJ p hp)
    _ = _ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun X _ => ?_
        change (∑ _ ∈ (bl_fin hP X).toFinset, hh (Module.finrank ℝ X)) = _
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ (bl_fin hP X)]

end Family

/-- the flats in dimension 2: the origin, the lines, the plane -/
theorem flats_split {R : Type} [AddCommMonoid R] (hc : Fintype.card B = 2) (hb : P2T1.IsFlat cs (⊥ : Sp)) (ht : P2T1.IsFlat cs (⊤ : Sp)) (g : Sp → R) :
    ∑ Z ∈ HXP1BLCAAux.flatsBelow cs (⊤ : Sp), g Z =
      g ⊥ + (∑ Z ∈ (HXP1BLCAAux.flatsBelow cs (⊤ : Sp)).filter (fun Z : Sp => Module.finrank ℝ Z = 1), g Z + g ⊤) := by
  have hV := finrank_V (B := B) hc
  have e : HXP1BLCAAux.flatsBelow cs (⊤ : Sp) = insert ⊥ (insert ⊤ ((HXP1BLCAAux.flatsBelow cs (⊤ : Sp)).filter fun X : Sp => Module.finrank ℝ X = 1)) := by
    ext X
    simp only [Finset.mem_insert, Finset.mem_filter, HXP1BLCAAux.memFlatsBelow]
    constructor
    · rintro ⟨hX, -⟩
      have h1 : Module.finrank ℝ X ≤ 2 := hV ▸ Submodule.finrank_le X
      have h2 : Module.finrank ℝ X = 0 ∨ Module.finrank ℝ X = 1 ∨ Module.finrank ℝ X = 2 := by omega
      rcases h2 with h | h | h
      · exact Or.inl (Submodule.finrank_eq_zero.1 h)
      · exact Or.inr (Or.inr ⟨⟨hX, le_top⟩, h⟩)
      · exact Or.inr (Or.inl (Submodule.eq_top_of_finrank_eq (h.trans hV.symm)))
    · rintro (rfl | rfl | h)
      · exact ⟨hb, bot_le⟩
      · exact ⟨ht, le_rfl⟩
      · exact h.1
  have hbt : (⊥ : Sp) ≠ ⊤ := by
    intro h
    have h2 := congrArg (fun X : Sp => Module.finrank ℝ X) h
    simp only [finrank_bot, finrank_top, hV] at h2
    omega
  conv_lhs => rw [e]
  rw [Finset.sum_insert, Finset.sum_insert, add_comm (g ⊤)]
  · simp only [Finset.mem_filter, finrank_top, hV]
    omega
  · simp only [Finset.mem_insert, Finset.mem_filter, finrank_bot, not_or]
    exact ⟨hbt, by omega⟩

theorem bot_flat (χ : Bicolouring cs) (hc : Fintype.card B = 2) (hm : ∀ i j : B, i ≠ j → M i j = 3) (hirr : F16.IsIrreducible M) : P2T1.IsFlat cs (⊥ : Sp) := by
  have hn : ((gammaP χ 2).filter (IsCl χ 2)).Nonempty := by
    apply Finset.card_pos.mp
    rw [(P1EX22.unitProof_P1EX22 B W M cs χ hc hm).1]
    decide
  obtain ⟨C, hC⟩ := hn
  have hf := HXP1EQFAux.cluster_base_flat cs χ hirr (by decide : 1 ≤ (2 : ℕ)) (Finset.mem_filter.mp hC).2 (Finset.empty_subset C)
  simpa using hf.1

theorem top_flat : P2T1.IsFlat cs (⊤ : Sp) := ⟨∅, by simp, by simp⟩

theorem line_count (hc : Fintype.card B = 2) (hm : ∀ i j : B, i ≠ j → M i j = 3) (hb : P2T1.IsFlat cs (⊥ : Sp)) (χ : Bicolouring cs) :
    ((HXP1BLCAAux.flatsBelow cs (⊤ : Sp)).filter (fun Z : Sp => Module.finrank ℝ Z = 1)).card = 3 := by
  obtain ⟨ρ, hρ⟩ := Paper53.exists_wordOrder cs χ 2
  obtain ⟨ρ', hρ'⟩ := Paper53.exists_wordOrder cs (P1T51B.swapC χ) 2
  have h1 := (P1EX22B.unitProof_P1EX22B B W M cs χ hc hm).2.2 ρ hρ ρ' hρ'
  have h2 := h1.2.1
  have hmem : ∀ Z : Sp, Z ∈ HXP1BLCAAux.flatsBelow cs ⊤ ↔ P2T1.IsFlat cs Z := fun Z => by
    simp only [HXP1BLCAAux.memFlatsBelow, le_top, and_true]
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => (hmem Z).symm), flats_split hc hb top_flat,
    Finset.sum_congr rfl (g := fun _ => 6) fun X hX => ((h1.1 X ((hmem X).1 (Finset.mem_filter.1 hX).1)).2.1 (Finset.mem_filter.1 hX).2).1,
    Finset.sum_const, ((h1.1 ⊥ hb).1 (finrank_bot ℝ _)).1, ((h1.1 ⊤ top_flat).2.2 (by rw [finrank_top, finrank_V hc])).1, smul_eq_mul] at h2
  omega

theorem hX_value (hc : Fintype.card B = 2) (hm : ∀ i j : B, i ≠ j → M i j = 3) (hirr : F16.IsIrreducible M) (F : HXP1EX22Aux.OrderedNodes χ)
    {fam : Finset Λ → Prop} {D : Finset Λ → Finset Λ} {K : Finset (Finset (FussVtx B))} (hP : Part χ fam D K) (t : ℕ)
    (h : ∀ Y : Sp, P2T1.IsFlat cs Y → ∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, (bl χ fam D Z).ncard = t ^ Module.finrank ℝ Y) :
    P1OD3.hX K 2 = hh 0 + (((3 * (t - 1) : ℕ) : ℤ[X]) * hh 1 + ((t ^ 2 - 1 - 3 * (t - 1) : ℕ) : ℤ[X]) * hh 2) := by
  have hb : P2T1.IsFlat cs (⊥ : Sp) := bot_flat χ hc hm hirr
  have hV := finrank_V (B := B) hc
  have hT : Module.finrank ℝ (⊤ : Sp) = 2 := by rw [finrank_top, hV]
  obtain ⟨h1, -⟩ := HXP1EX22BAux.counts_from_flat_sums (cs := cs) hc (fun X => (bl χ fam D X).ncard) t hb top_flat h
  have hmem : ∀ Z : Sp, Z ∈ HXP1BLCAAux.flatsBelow cs ⊤ ↔ P2T1.IsFlat cs Z := fun Z => by
    simp only [HXP1BLCAAux.memFlatsBelow, le_top, and_true]
  have h3 : ∀ Z ∈ (HXP1BLCAAux.flatsBelow cs (⊤ : Sp)).filter (fun Z : Sp => Module.finrank ℝ Z = 1), (bl χ fam D Z).ncard = t - 1 := fun X hX =>
    (h1 X ((hmem X).1 (Finset.mem_filter.1 hX).1)).2.1 (Finset.mem_filter.1 hX).2
  have h4 := h ⊤ top_flat
  have h5 : (bl χ fam D (⊥ : Sp)).ncard = 1 := (h1 ⊥ hb).1 (finrank_bot ℝ _)
  rw [flats_split hc hb top_flat, Finset.sum_congr rfl h3, Finset.sum_const, line_count hc hm hb χ, h5, hT, smul_eq_mul] at h4
  have h6 : (bl χ fam D (⊤ : Sp)).ncard = t ^ 2 - 1 - 3 * (t - 1) := by omega
  rw [hX_sum hc hirr F hP, flats_split hc hb top_flat, h5, h6, hT, finrank_bot,
    Finset.sum_congr rfl (g := fun _ => ((t - 1 : ℕ) : ℤ[X]) * hh 1) fun X hX => by rw [h3 X hX, (Finset.mem_filter.1 hX).2],
    Finset.sum_const, line_count hc hm hb χ, nsmul_eq_mul, Nat.cast_mul]
  ring

set_option maxHeartbeats 1000000 in
theorem main : UNIT_P7TAB1 := by
  intro B W _ _ M _ _ _ cs χ hc hm
  obtain ⟨F⟩ := HXP1EX22Aux.frame_exists χ hc hm
  have hirr : F16.IsIrreducible M := HXP1EX22BAux.irreducible F hm
  have hV := finrank_V (B := B) hc
  refine ⟨⟨bot_stab, ?_⟩, fun X hX hd => line_stab hc F hX hd, top_stab, fun ρ hρ ρ' hρ' => ?_⟩
  · rw [Nat.card_eq_fintype_card, HXP1EX22BAux.group_card F]
  have hPF : Part χ (IsCl χ 1) (Dset χ 1 ρ) (cpfL cs χ 1) := by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ 1 le_rfl ρ hρ
    exact ⟨fun _ h => h, fun C _ => P1F3R.Dset_sub' χ 1 ρ C, h1, h2, h3, h4, h5⟩
  have hPP : Part χ (fun C => IsCl χ 1 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ 1 ρ') (P1T51B.cpfPos cs χ 1) := by
    obtain ⟨-, -, h1, h2, h3, h4, h5, -⟩ := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ 1 le_rfl ρ' hρ'
    exact ⟨fun _ h => h.1, fun C _ => Dpos_sub ρ' C, h1, h2, h3, h4, h5⟩
  obtain ⟨μ, hμ, hsum⟩ := HXP1BLCAAux.characteristicSum cs
  have hCox : P2L2.hC χ = 3 := HXP1EX22Aux.order_three F
  have hc53 := P1BLCZ.unitProof_P1BLCZ.1.1 B W M cs hirr χ 1 le_rfl ρ hρ ρ' hρ' μ hμ
  have counts (Z : Submodule ℝ (B →₀ ℝ)) (hZ : P2T1.IsFlat cs Z) :
      ((bl χ (IsCl χ 1) (Dset χ 1 ρ) Z).ncard : ℤ) = P2T1.chiX cs μ Z 4 ∧
      ((bl χ (fun C => IsCl χ 1 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ 1 ρ') Z).ncard : ℤ) = P2T1.chiX cs μ Z 2 := by
    have h := hc53 Z hZ
    norm_num [hCox] at h
    exact h
  have sumF : ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → ∑ X ∈ HXP1BLCAAux.flatsBelow cs Y, (bl χ (IsCl χ 1) (Dset χ 1 ρ) X).ncard = 4 ^ Module.finrank ℝ Y := by
    intro Y hY
    have he : (∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, ((bl χ (IsCl χ 1) (Dset χ 1 ρ) Z).ncard : ℤ)) = 4 ^ Module.finrank ℝ Y := by
      rw [← hsum Y hY 4]
      exact Finset.sum_congr rfl fun Z hZ => (counts Z ((HXP1BLCAAux.memFlatsBelow cs Z Y).1 hZ).1).1
    exact_mod_cast he
  have sumP : ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
      ∑ X ∈ HXP1BLCAAux.flatsBelow cs Y, (bl χ (fun C => IsCl χ 1 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ 1 ρ') X).ncard = 2 ^ Module.finrank ℝ Y := by
    intro Y hY
    have he : (∑ Z ∈ HXP1BLCAAux.flatsBelow cs Y, ((bl χ (fun C => IsCl χ 1 C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) (P1BLK.Dpos χ 1 ρ') Z).ncard : ℤ)) = 2 ^ Module.finrank ℝ Y := by
      rw [← hsum Y hY 2]
      exact Finset.sum_congr rfl fun Z hZ => (counts Z ((HXP1BLCAAux.memFlatsBelow cs Z Y).1 hZ).1).2
    exact_mod_cast he
  refine ⟨fun C u hC => residual hPF u hC, fun C u hC hp => residual hPP u ⟨hC, hp⟩, fun X b hb => ?_, ?_, ?_⟩
  · have h1 : P1OD3.hX b 2 = hh (Module.finrank ℝ X) := by
      rcases hb with hb | hb
      · exact bl_poly hc hirr F hPF hb
      · exact bl_poly hc hirr F hPP hb
    refine ⟨?_, fun hd => ?_, ?_⟩
    · rintro rfl
      rw [h1, finrank_bot]
      simp [hh]
    · rw [h1, hd]
      simp [hh]
    · rintro rfl
      rw [h1, finrank_top, hV]
      simp [hh]
  · rw [hX_value hc hm hirr F hPF 4 sumF]
    norm_num [hh]
    ring
  · rw [hX_value hc hm hirr F hPP 2 sumP]
    norm_num [hh]
    ring

end HXP7TAB1

theorem P7TAB1.unitProof_P7TAB1 : P7TAB1.UNIT_P7TAB1 := HXP7TAB1.main
