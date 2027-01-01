/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsTwo.P2t1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FLM

/-- `β` cuts the localised restriction `(A^Y)_X`: a root whose hyperplane contains `X` and does not contain `Y`. -/
def CutsXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ))
    (β : B →₀ ℝ) : Prop :=
  β ∈ F16.roots cs ∧ (∀ x ∈ X, F16.CoxeterMatrix.geometricForm M β x = 0) ∧
    ¬ ∀ y ∈ Y, F16.CoxeterMatrix.geometricForm M β y = 0

open Classical in
/-- The regions of `(A^Y)_X`, each given by its sign vector: the sign functions realised by the points `y ∈ Y` on none of its
hyperplanes (`β ↦ sign B(β, y)` on the roots that cut, `0` elsewhere). -/
def regionSignsXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ)) :
    Set ((B →₀ ℝ) → SignType) :=
  {f | ∃ y ∈ Y, (∀ β, CutsXY cs X Y β → F16.CoxeterMatrix.geometricForm M β y ≠ 0) ∧
    ∀ β, f β = if CutsXY cs X Y β then SignType.sign (F16.CoxeterMatrix.geometricForm M β y) else 0}

/-- `r((A^Y)_X)`: the number of regions of the arrangement in `Y` of the hyperplanes of `A^Y` that contain `X`. -/
noncomputable def rXY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ)) :
    ℕ :=
  (regionSignsXY cs X Y).ncard

/-- HKZ (named, cited hypothesis; Kung's characteristic-polynomial identity at `s = -1` with Zaslavsky's region formula, in the
form of Douvropoulos and Josuat-Vergès 2025, equations (33)-(34); Zaslavsky 1975): for every flat `Y` and every integer `t`,
`(-1)^(dim Y) χ(A^Y, -t) = ∑_{X ⊆ Y} χ(A^X, t) r((A^Y)_X)`. -/
def HKZ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (Y : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs Y → ∀ t : ℤ,
      (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-t) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), P2T1.chiX cs μ X t * (rXY cs X Y : ℤ)

/-- `F_Y = ∑_{X ⊆ Y} b_X r((A^Y)_X)` for every flat `Y`. -/
def HTRI {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (b F : Submodule ℝ (B →₀ ℝ) → ℤ) : Prop :=
  ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y →
    F Y = ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), b X * (rXY cs X Y : ℤ)

/-- `F_Y |W_Y| = cnt(Y) |N(Y)|` for every flat `Y`. -/
def HTYPE {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (F : Submodule ℝ (B →₀ ℝ) → ℤ) (cnt : Submodule ℝ (B →₀ ℝ) → ℕ) : Prop :=
  ∀ Y : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs Y → F Y * P2T1.cardWX cs Y = (cnt Y : ℤ) * P2T1.cardN cs Y

/-- **Theorem 5.3 (flat multiplicities) with equation (14)**, both frames, from the block premises. -/
def THM53 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs), F26.IsIrreducible M →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (b F bp Fp : Submodule ℝ (B →₀ ℝ) → ℤ),
      HTRI cs b F → HTYPE cs F (fun Y => P2L3.Fall cs χ Y m) →
      HTRI cs bp Fp → HTYPE cs Fp (fun Y => P2L2.Fpos cs χ Y m) →
      ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
        F X = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) ∧
        b X = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
        Fp X = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) ∧
        bp X = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)

/-- Theorem 5.3 with equation (14), relative to the named cited hypothesis HKZ. -/
def UNIT_P1FLM : Prop := HKZ → THM53

end P1FLM

namespace HXP1FLMAux

/-- The flats form a finite set: each is the intersection of the fixed spaces of a finite set of elements of the finite
group `W`. -/
theorem flats_finite {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : {Z : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs Z}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro Z ⟨A, -, rfl⟩
  exact ⟨A, rfl⟩

/-- `|W_X| ≠ 0`: the identity fixes every point of `X`. -/
theorem cardWX_ne_zero {B W : Type} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (X : Submodule ℝ (B →₀ ℝ)) : P2T1.cardWX cs X ≠ 0 := by
  unfold P2T1.cardWX
  have hne : ({u : W | ∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs u x = x}).Nonempty := by
    refine ⟨1, ?_⟩
    intro x _
    show F16.CoxeterSystem.geometricRepresentation cs 1 x = x
    rw [map_one, Module.End.one_apply]
  have h := (Set.ncard_pos (Set.toFinite _)).mpr hne
  exact_mod_cast h.ne'

/-- `r((A^Y)_Y) = 1`: no root cuts, and the one sign vector is `0`. -/
theorem rXY_self {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) :
    P1FLM.rXY cs Y Y = 1 := by
  classical
  have hc : ∀ β, ¬ P1FLM.CutsXY cs Y Y β := fun β h => h.2.2 h.2.1
  have hs : P1FLM.regionSignsXY cs Y Y = {fun _ => 0} := by
    ext f
    simp only [P1FLM.regionSignsXY, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, -, -, hf⟩
      funext β
      rw [hf β, if_neg (hc β)]
    · rintro rfl
      exact ⟨0, Y.zero_mem, fun β hb => (hc β hb).elim, fun β => by rw [if_neg (hc β)]⟩
  unfold P1FLM.rXY
  rw [hs, Set.ncard_singleton]

/-- Unitriangular inversion over the flats: if `∑_{X ⊆ Y} b_X R(X, Y) = ∑_{X ⊆ Y} c_X R(X, Y)` for every flat `Y` and
`R(Y, Y) = 1`, then `b = c` on the flats (induction on the dimension). -/
theorem inv {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (R : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (b c : Submodule ℝ (B →₀ ℝ) → ℤ) (hR : ∀ Y, P2T1.IsFlat cs Y → R Y Y = 1)
    (h : ∀ Y, P2T1.IsFlat cs Y →
      (∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), b X * R X Y) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X ∧ X ≤ Y), c X * R X Y) :
    ∀ X, P2T1.IsFlat cs X → b X = c X := by
  classical
  suffices H : ∀ n : ℕ, ∀ X : Submodule ℝ (B →₀ ℝ), Module.finrank ℝ X = n → P2T1.IsFlat cs X → b X = c X from
    fun X hX => H _ X rfl hX
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Y hYn hY
    have hfin : {X : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs X ∧ X ≤ Y}.Finite :=
      (flats_finite cs).subset (fun X hX => hX.1)
    have hd := finsum_mem_sub_distrib (fun X => b X * R X Y) (fun X => c X * R X Y) hfin
    have h0 : (∑ᶠ X ∈ {X : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs X ∧ X ≤ Y}, (b X * R X Y - c X * R X Y)) = 0 := by
      rw [hd]
      exact sub_eq_zero.mpr (h Y hY)
    have h1 : (∑ᶠ X ∈ {X : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs X ∧ X ≤ Y}, (b X * R X Y - c X * R X Y)) =
        b Y * R Y Y - c Y * R Y Y := by
      rw [finsum_eq_single _ Y]
      · rw [finsum_eq_if, if_pos (show Y ∈ {X : Submodule ℝ (B →₀ ℝ) | P2T1.IsFlat cs X ∧ X ≤ Y} from ⟨hY, le_rfl⟩)]
      · intro X hXY
        rw [finsum_eq_if]
        split_ifs with hX
        · have hX' : P2T1.IsFlat cs X ∧ X ≤ Y := hX
          have hlt : X < Y := lt_of_le_of_ne hX'.2 hXY
          have hr : Module.finrank ℝ X < n := by
            rw [← hYn]
            exact Submodule.finrank_lt_finrank_of_lt hlt
          rw [ih _ hr X rfl hX'.1, sub_self]
        · rfl
    rw [h1, hR Y hY, mul_one, mul_one] at h0
    exact sub_eq_zero.mp h0

end HXP1FLMAux

theorem P1FLM.unitProof_P1FLM : P1FLM.UNIT_P1FLM := by
  intro hKZ B W _ _ _ _ _ M cs χ hirr μ hμ m hm b F bp Fp htri htype htrip htypep
  have hface : ∀ Y, P2T1.IsFlat cs Y →
      F Y = (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) := by
    intro Y hY
    have hT := (P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ Y hY m hm).2.1
    have h1 : F Y * P2T1.cardWX cs Y = (P2L3.Fall cs χ Y m : ℤ) * P2T1.cardN cs Y := htype Y hY
    rw [show -((m : ℤ) * (P2L2.hC χ : ℤ) + 1) = -((m : ℤ) * (P2L2.hC χ : ℤ)) - 1 by ring]
    exact mul_right_cancel₀ (HXP1FLMAux.cardWX_ne_zero cs Y) (h1.trans hT)
  have hfacep : ∀ Y, P2T1.IsFlat cs Y →
      Fp Y = (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) := by
    intro Y hY
    have hT := (P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ Y hY m hm).2.2
    have h1 : Fp Y * P2T1.cardWX cs Y = (P2L2.Fpos cs χ Y m : ℤ) * P2T1.cardN cs Y := htypep Y hY
    rw [show -((m : ℤ) * (P2L2.hC χ : ℤ) - 1) = 1 - (m : ℤ) * (P2L2.hC χ : ℤ) by ring]
    exact mul_right_cancel₀ (HXP1FLMAux.cardWX_ne_zero cs Y) (h1.trans hT)
  have hR : ∀ Y, P2T1.IsFlat cs Y → (fun X Y => (P1FLM.rXY cs X Y : ℤ)) Y Y = 1 := by
    intro Y _
    simp only [HXP1FLMAux.rXY_self, Nat.cast_one]
  have hinv := HXP1FLMAux.inv cs (fun X Y => (P1FLM.rXY cs X Y : ℤ)) b
    (fun X => P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) hR (by
      intro Y hY
      rw [← htri Y hY, hface Y hY]
      exact hKZ B W M cs μ hμ Y hY _)
  have hinvp := HXP1FLMAux.inv cs (fun X Y => (P1FLM.rXY cs X Y : ℤ)) bp
    (fun X => P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) hR (by
      intro Y hY
      rw [← htrip Y hY, hfacep Y hY]
      exact hKZ B W M cs μ hμ Y hY _)
  intro X hX
  exact ⟨hface X hX, hinv X hX, hfacep X hX, hinvp X hX⟩

/-- Non-vacuity of the block premises, given HKZ: -/
theorem HXP1FLMAux.nonvac (hKZ : P1FLM.HKZ) (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ b F : Submodule ℝ (B →₀ ℝ) → ℤ, P1FLM.HTRI cs b F ∧ P1FLM.HTYPE cs F (fun Y => P2L3.Fall cs χ Y m) := by
  refine ⟨fun X => P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1),
    fun Y => (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)), ?_, ?_⟩
  · intro Y hY
    exact hKZ B W M cs μ hμ Y hY _
  · intro Y hY
    have hT := (P2T1.unitProof_P2T1 B W M cs χ hirr μ hμ Y hY m hm).2.1
    show (-1) ^ Module.finrank ℝ Y * P2T1.chiX cs μ Y (-((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) * P2T1.cardWX cs Y =
      (P2L3.Fall cs χ Y m : ℤ) * P2T1.cardN cs Y
    rw [hT, show -((m : ℤ) * (P2L2.hC χ : ℤ) + 1) = -((m : ℤ) * (P2L2.hC χ : ℤ)) - 1 by ring]
