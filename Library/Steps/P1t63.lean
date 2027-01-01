/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1blcz
public import Library.Steps.P1h12c
public import Library.Steps.P1k57
public import Library.Steps.P1l24e
public import Library.Steps.P1c53b

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1T63

open F1 F16 FUSS P1OF

/-- `π(C) = γ u(D(C))⁻¹`, `γ = c_K c_J`, `u` the product of the reflections of the labels in increasing order. -/
noncomputable def piC {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : W :=
  P1L61.gam χ * (P1L61.uf cs ρ (Dset χ m ρ C))⁻¹

/-- `π ∈ NC(W, γ)`: `ℓ_T(π) + ℓ_T(π⁻¹ γ) = ℓ_T(γ)`. -/
def InNC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (π : W) :
    Prop :=
  F9.reflLength cs π + F9.reflLength cs (π⁻¹ * P1L61.gam χ) = F9.reflLength cs (P1L61.gam χ)

open Classical in
/-- `φ_m(π)`: the number of the `m`-clusters `C` with `π(C) = π`. -/
noncomputable def phi {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (π : W) : ℕ :=
  ((gammaP χ m).filter fun C => IsCl χ m C ∧ piC cs χ m ρ C = π).card

/-- The `W`-orbit of `X`. -/
def orb {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) :
    Set (Submodule ℝ (B →₀ ℝ)) :=
  {Y | ∃ u : W, Y = X.map (CoxeterSystem.geometricRepresentation cs u)}

open Classical in
/-- The `m`-clusters `C` with `Fix(π(C))` in the `W`-orbit of `X`. -/
noncomputable def clO {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (X : Submodule ℝ (B →₀ ℝ)) : Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (gammaP χ m).filter fun C => IsCl χ m C ∧ PRINTBR.fixSp cs (piC cs χ m ρ C) ∈ orb cs X

open Classical in
/-- `D'(HC)`: the set `D` of the image of `C` under the half-step, in the exchanged colouring `(K, J)`. -/
noncomputable def Dex {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : Finset ((B →₀ ℝ) × ℕ) :=
  Dset (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m))

open Classical in
/-- The positive `m`-clusters `C` for which `X'_{D'(HC)}`, the span of the vectors `λ'` of `D'(HC)` in the exchanged colouring, is
in the `W`-orbit of `X`. -/
noncomputable def clP {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (X : Submodule ℝ (B →₀ ℝ)) : Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (gammaP χ m).filter fun C => (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧
    Submodule.span ℝ (lamL (P1T51B.swapC χ) '' (↑(Dex cs χ m ρ' C) : Set ((B →₀ ℝ) × ℕ))) ∈ orb cs X

/-- `[W : W_X]`, `W_X` the pointwise stabiliser of `X`. -/
noncomputable def idx {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Nat.card W / {u : W | ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs u x = x}.ncard

/-- `b` gives the exponents of the flats: `χ(A^X, t) = ∏_i (t - b_i^X)` for every flat `X` and every integer `t`. -/
def IsExp {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ) : Prop :=
  ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X → ∀ t : ℤ,
    P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (b X i : ℤ))

open Classical in
/-- **Theorem 6.2 of the earlier paper on shellings**, (a), (b) and (c). -/
def T62 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      (∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C →
        -- (a)
        (InNC cs χ (piC cs χ m ρ C) ∧
          F9.reflLength cs (piC cs χ m ρ C) + (Dset χ m ρ C).card = Fintype.card B) ∧
        -- (b)
        (PRINTBR.fixSp cs (piC cs χ m ρ C) =
            Submodule.span ℝ (P1L61.xv χ '' (↑(Dset χ m ρ C) : Set ((B →₀ ℝ) × ℕ))) ∧
          PRINTBR.fixSp cs (piC cs χ m ρ C) =
            (Submodule.span ℝ (lamL χ '' (↑(Dset χ m ρ C) : Set ((B →₀ ℝ) × ℕ)))).map
              (CoxeterSystem.geometricRepresentation cs (χ.prod false)) ∧
          ∀ g : W, (∀ x ∈ PRINTBR.fixSp cs (piC cs χ m ρ C), CoxeterSystem.geometricRepresentation cs g x = x) ↔
            ∃ v ∈ P1C53B.WF cs χ (Dset χ m ρ C), g = χ.prod false * v * χ.prod false) ∧
        -- (c), one cluster
        (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
            (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
          Polynomial.X ^ (Fintype.card B - F9.reflLength cs (piC cs χ m ρ C)) *
            ((idx cs (PRINTBR.fixSp cs (piC cs χ m ρ C)) : Polynomial ℤ) *
              P1H12.DesX cs (PRINTBR.fixSp cs (piC cs χ m ρ C)))) ∧
      -- (c), the sum over the noncrossing lattice
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ π ∈ Finset.univ.filter (InNC cs χ), (phi cs χ m ρ π : Polynomial ℤ) *
          (Polynomial.X ^ (Fintype.card B - F9.reflLength cs π) *
            ((idx cs (PRINTBR.fixSp cs π) : Polynomial ℤ) * P1H12.DesX cs (PRINTBR.fixSp cs π)))

open Classical in
/-- **Theorem 6.3 of the earlier paper on shellings with `χ(A^X, m h + 1)` in place of the product over the exponents**; no exponents. -/
def T63X : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ((∑ C ∈ clO cs χ m ρ X, Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : ℤ) =
        ((orb cs X).ncard : ℤ) * P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
      ∑ C ∈ clO cs χ m ρ X, (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
          (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
        ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ orb cs X),
          Polynomial.C (P2T1.chiX cs μ Y ((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) * Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y ∧
      ((∑ π ∈ Finset.univ.filter (fun π : W => InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ orb cs X), phi cs χ m ρ π : ℕ) : ℚ) =
        (P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) : ℚ) / ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))

open Classical in
/-- **Theorem 6.3 of the earlier paper on shellings**, for exponents `b` of the flats, with no cited face count. -/
def T63 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, IsExp cs μ b →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ((∑ C ∈ clO cs χ m ρ X, Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : ℤ) =
        ((orb cs X).ncard : ℤ) * ∏ i : Fin (Module.finrank ℝ X), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b X i : ℤ)) ∧
      ∑ C ∈ clO cs χ m ρ X, (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
          (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
        ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ orb cs X),
          Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) + 1 - (b Y i : ℤ))) *
            Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y ∧
      ((∑ π ∈ Finset.univ.filter (fun π : W => InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ orb cs X), phi cs χ m ρ π : ℕ) : ℚ) =
        (∏ i : Fin (Module.finrank ℝ X), ((m : ℚ) * (P2L2.hC χ : ℚ) + 1 - (b X i : ℚ))) /
          ((P2T1.cardN cs X : ℚ) / (P2T1.cardWX cs X : ℚ))

open Classical in
/-- **The positive part** (the text after Theorem 6.3): the same two equalities with `m h - 1`, over the positive `m`-clusters. -/
def T63P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
    ∀ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, IsExp cs μ b →
    ∀ X : Submodule ℝ (B →₀ ℝ), P2T1.IsFlat cs X →
      ((∑ C ∈ clP cs χ m ρ' X, Nat.card W / (P1C53B.WF cs (P1T51B.swapC χ) (Dex cs χ m ρ' C)).card : ℕ) : ℤ) =
        ((orb cs X).ncard : ℤ) * ∏ i : Fin (Module.finrank ℝ X), ((m : ℤ) * (P2L2.hC χ : ℤ) - 1 - (b X i : ℤ)) ∧
      ∑ C ∈ clP cs χ m ρ' X, (Polynomial.X : Polynomial ℤ) ^ (Dex cs χ m ρ' C).card *
          (((Nat.card W / (P1C53B.WF cs (P1T51B.swapC χ) (Dex cs χ m ρ' C)).card : ℕ) : Polynomial ℤ) *
            P1C53B.DesF cs (P1T51B.swapC χ) (Dex cs χ m ρ' C)) =
        ∑ᶠ (Y : Submodule ℝ (B →₀ ℝ)) (_ : Y ∈ orb cs X),
          Polynomial.C (∏ i : Fin (Module.finrank ℝ Y), ((m : ℤ) * (P2L2.hC χ : ℤ) - 1 - (b Y i : ℤ))) *
            Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y

/-- Theorem 6.2 and Theorem 6.3 of the earlier paper on shellings, with the sentence on the positive part. -/
def UNIT_P1T63 : Prop := T62 ∧ T63X ∧ T63 ∧ T63P

end P1T63

namespace HXP1T63Aux

open F1 F16 F16.Glue FUSS P1OF P1T63

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open private HXP1K57AAux.map_group_mul HXP1K57AAux.map_group_one HXP1K57AAux.same_type_iff HXP1K57AAux.same_type_map
  HXP1K57AAux.fixes_span from Library.Steps.P1k57
open private HXP1BLCAAux.memWF from Library.Steps.P1blc

section Group

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

/-- The pointwise stabiliser of a subspace. -/
def fixG (X : Submodule ℝ V) : Subgroup W where
  carrier := {u | ∀ x ∈ X, σ u x = x}
  one_mem' := fun x _ => geometricRepresentation_one_apply cs x
  mul_mem' := fun {a b} ha hb x hx => by rw [geometricRepresentation_mul_apply, hb x hx, ha x hx]
  inv_mem' := fun {a} ha x hx => by
    conv_lhs => rw [← ha x hx]
    exact geometricRepresentation_inv_apply_apply cs a x

/-- `|W_X|` as a natural number. -/
noncomputable def wX (X : Submodule ℝ V) : ℕ := {u : W | ∀ x ∈ X, σ u x = x}.ncard

/-- `|N(X)|` as a natural number. -/
noncomputable def nX (X : Submodule ℝ V) : ℕ := {u : W | X.map (σ u) = X}.ncard

theorem wX_eq (X : Submodule ℝ V) : wX cs X = Nat.card (fixG cs X) := (Nat.card_coe_set_eq _).symm

theorem wX_dvd (X : Submodule ℝ V) : wX cs X ∣ Nat.card W := by
  rw [wX_eq]; exact Subgroup.card_subgroup_dvd_card _

theorem wX_pos (X : Submodule ℝ V) : 0 < wX cs X := by
  rw [wX_eq]; exact Nat.card_pos

theorem mem_map_iff (X : Submodule ℝ V) (u : W) (y : V) : y ∈ X.map (σ u) ↔ σ u⁻¹ y ∈ X := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [geometricRepresentation_inv_apply_apply]
  · intro h
    exact ⟨_, h, geometricRepresentation_apply_inv_apply cs u y⟩

theorem fix_map_iff' (X : Submodule ℝ V) (u g : W) :
    (∀ x ∈ X.map (σ u), σ g x = x) ↔ ∀ x ∈ X, σ (u⁻¹ * g * u) x = x := by
  constructor
  · intro h x hx
    rw [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply, h _ (Submodule.mem_map_of_mem hx),
      geometricRepresentation_inv_apply_apply]
  · rintro h _ ⟨x, hx, rfl⟩
    have e := congrArg (σ u) (h x hx)
    rwa [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply,
      geometricRepresentation_apply_inv_apply] at e

theorem conj_ncard (u : W) (S T : Set W) (h : ∀ g, g ∈ T ↔ u⁻¹ * g * u ∈ S) : T.ncard = S.ncard := by
  have e : T = (fun g => u * g * u⁻¹) '' S := by
    ext g
    rw [h]
    constructor
    · intro hg
      exact ⟨_, hg, by group⟩
    · rintro ⟨s, hs, rfl⟩
      have : u⁻¹ * (u * s * u⁻¹) * u = s := by group
      rwa [this]
  rw [e]
  apply Set.ncard_image_of_injective
  intro a b hab
  exact mul_left_cancel (mul_right_cancel hab)

theorem wX_map (X : Submodule ℝ V) (u : W) : wX cs (X.map (σ u)) = wX cs X :=
  conj_ncard u _ _ fun g => fix_map_iff' cs X u g

theorem nX_map (X : Submodule ℝ V) (u : W) : nX cs (X.map (σ u)) = nX cs X := by
  refine conj_ncard u _ _ fun g => ?_
  change (X.map (σ u)).map (σ g) = X.map (σ u) ↔ X.map (σ (u⁻¹ * g * u)) = X
  rw [HXP1K57AAux.map_group_mul, mul_assoc, ← HXP1K57AAux.map_group_mul cs X (g * u) u⁻¹]
  constructor
  · intro h
    rw [h, HXP1K57AAux.map_group_mul, inv_mul_cancel, HXP1K57AAux.map_group_one]
  · intro h
    have e := congrArg (fun Z : Submodule ℝ V => Z.map (σ u)) h
    simpa only [HXP1K57AAux.map_group_mul, mul_inv_cancel_left] using e

theorem orb_mul (X : Submodule ℝ V) : (orb cs X).ncard * nX cs X = Nat.card W := by
  letI act : MulAction W (Submodule ℝ V) :=
    { smul := fun w Y => Y.map (σ w)
      one_smul := fun Y => HXP1K57AAux.map_group_one cs Y
      mul_smul := fun a b Y => (HXP1K57AAux.map_group_mul cs Y b a).symm }
  have h := Subgroup.index_mul_card (MulAction.stabilizer W X)
  rw [MulAction.index_stabilizer] at h
  have e1 : MulAction.orbit W X = orb cs X := by
    ext Y
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  have e2 : Nat.card (MulAction.stabilizer W X) = nX cs X := Nat.card_coe_set_eq _
  rw [e1, e2] at h
  exact h

theorem orb_fin (X : Submodule ℝ V) : (orb cs X).Finite := by
  have : orb cs X = Set.range fun u : W => X.map (σ u) := by
    ext Y
    exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
  rw [this]
  exact Set.finite_range _

theorem nX_pos (X : Submodule ℝ V) : 0 < nX cs X := by
  have h := orb_mul cs X
  have h0 : 0 < Nat.card W := Nat.card_pos
  rcases Nat.eq_zero_or_pos (nX cs X) with e | e
  · rw [e, mul_zero] at h; omega
  · exact e

theorem finrank_orb {X Y : Submodule ℝ V} (h : Y ∈ orb cs X) : Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨u, rfl⟩ := h
  exact (Submodule.equivMapOfInjective (σ u) (geometricRepresentation_apply_injective cs u) X).finrank_eq.symm

/-- The counting step: with `c |W_X| = |N(X)| Q`, `Q [W : W_X] = |O| c`. -/
theorem count_step (X : Submodule ℝ V) (Q : ℕ) (c : ℤ) (hc : c * (wX cs X : ℤ) = (nX cs X : ℤ) * (Q : ℤ)) :
    ((Q * (Nat.card W / wX cs X) : ℕ) : ℤ) = ((orb cs X).ncard : ℤ) * c := by
  obtain ⟨k, hk⟩ := wX_dvd cs X
  have hw := wX_pos cs X
  have hn := nX_pos cs X
  have ho := orb_mul cs X
  rw [hk, Nat.mul_div_cancel_left _ hw]
  rw [hk] at ho
  have ho' : ((orb cs X).ncard : ℤ) * (nX cs X : ℤ) = (wX cs X : ℤ) * (k : ℤ) := by exact_mod_cast ho
  have hw' : (wX cs X : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  have hn' : (nX cs X : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ (mul_ne_zero hw' hn')
  push_cast
  linear_combination (-(nX cs X : ℤ) * (orb cs X).ncard) * hc - (nX cs X : ℤ) * Q * ho'

end Group

section Core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

theorem wf_card (ψ : Bicolouring cs) (D : Finset Λ) :
    (P1C53B.WF cs ψ D).card = wX cs (Submodule.span ℝ (lamL ψ '' (↑D : Set Λ))) := by
  have e : {u : W | ∀ x ∈ Submodule.span ℝ (lamL ψ '' (↑D : Set Λ)), σ u x = x} = ↑(P1C53B.WF cs ψ D) := by
    ext g
    rw [Set.mem_ofPred_eq, HXP1K57AAux.fixes_span, Finset.mem_coe, HXP1BLCAAux.memWF]
    exact ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, fun h x ⟨a, ha, e⟩ => e ▸ h a ha⟩
  unfold wX
  rw [e, Set.ncard_coe_finset]

theorem span_finrank (hir : IsIrreducible M) (ψ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {D : Finset Λ} (hD : D ∈ gammaP ψ m) :
    Module.finrank ℝ (Submodule.span ℝ (lamL ψ '' (↑D : Set Λ))) = D.card := by
  have h := (P1L44S.unitProof_P1L44S B W M cs hir ψ m hm).1 D hD
  have e : lamL ψ '' (↑D : Set Λ) = Set.range (fun a : D => lamL ψ (a : Λ)) := by
    ext x; simp
  rw [e, finrank_span_eq_card h]
  simp

theorem core (hir : IsIrreducible M) (ψ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (X : Submodule ℝ V)
    {ι : Type} (I : Finset ι) (D : ι → Finset Λ) (hD : ∀ i ∈ I, D i ∈ gammaP ψ m)
    (hT : ∀ i ∈ I, Submodule.span ℝ (lamL ψ '' (↑(D i) : Set Λ)) ∈ orb cs X)
    (c : Submodule ℝ V → ℤ) (hcO : ∀ Y ∈ orb cs X, c Y = c X)
    (hc : c X * (wX cs X : ℤ) = (nX cs X : ℤ) * (I.card : ℤ)) :
    ((∑ i ∈ I, Nat.card W / (P1C53B.WF cs ψ (D i)).card : ℕ) : ℤ) = ((orb cs X).ncard : ℤ) * c X ∧
    ∑ i ∈ I, (Polynomial.X : Polynomial ℤ) ^ (D i).card *
        (((Nat.card W / (P1C53B.WF cs ψ (D i)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs ψ (D i)) =
      ∑ᶠ (Y : Submodule ℝ V) (_ : Y ∈ orb cs X),
        Polynomial.C (c Y) * Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y := by
  have hw : ∀ i ∈ I, (P1C53B.WF cs ψ (D i)).card = wX cs X := by
    intro i hi
    obtain ⟨u, hu⟩ := hT i hi
    rw [wf_card, hu, wX_map]
  have hdes : ∀ Y ∈ orb cs X, P1H12.DesX cs Y = P1H12.DesX cs X := by
    rintro Y ⟨u, rfl⟩
    exact (HXP1H12CAux.desX_map cs ψ hir X u).symm
  have key := count_step cs X I.card (c X) hc
  constructor
  · rw [Finset.sum_congr rfl fun i hi => by rw [hw i hi], Finset.sum_const, smul_eq_mul]
    exact key
  · have hl : ∀ i ∈ I, (Polynomial.X : Polynomial ℤ) ^ (D i).card *
        (((Nat.card W / (P1C53B.WF cs ψ (D i)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs ψ (D i)) =
        Polynomial.X ^ Module.finrank ℝ X * (((Nat.card W / wX cs X : ℕ) : Polynomial ℤ) * P1H12.DesX cs X) := by
      intro i hi
      rw [hw i hi, ← span_finrank cs hir ψ hm (hD i hi), finrank_orb cs (hT i hi), ← HXP1H12CAux.desX_labelSpan cs ψ (D i),
        hdes _ (hT i hi)]
    have hr : ∀ Y ∈ orb cs X, Polynomial.C (c Y) * Polynomial.X ^ Module.finrank ℝ Y * P1H12.DesX cs Y =
        Polynomial.C (c X) * Polynomial.X ^ Module.finrank ℝ X * P1H12.DesX cs X := by
      intro Y hY
      rw [hcO Y hY, finrank_orb cs hY, hdes Y hY]
    rw [Finset.sum_congr rfl hl, Finset.sum_const, finsum_mem_congr rfl hr,
      finsum_mem_eq_finite_toFinset_sum _ (orb_fin cs X), Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (orb_fin cs X)]
    have k2 := congrArg (Polynomial.C : ℤ → Polynomial ℤ) key
    simp only [Nat.cast_mul, map_mul, map_natCast] at k2
    simp only [nsmul_eq_mul]
    linear_combination (Polynomial.X ^ Module.finrank ℝ X * P1H12.DesX cs X) * k2

end Core

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs

omit [DecidableEq W] in
theorem face_down (χ : Bicolouring cs) (m : ℕ) {f C : Finset Λ} (hC : C ∈ gammaP χ m) (hf : f ⊆ C) : f ∈ gammaP χ m := by
  unfold gammaP at hC ⊢
  have h := P1FCP.mem_filter_any.1 hC
  exact P1FCP.mem_filter_any.2 ⟨Finset.mem_powerset.2 (hf.trans (Finset.mem_powerset.1 h.1)),
    fun a ha b hb hab => h.2 a (hf ha) b (hf hb) hab⟩

omit [DecidableEq W] in
theorem dset_mem (χ : Bicolouring cs) (m : ℕ) (ρ : Λ → ℕ) {C : Finset Λ} (hC : IsCl χ m C) : Dset χ m ρ C ∈ gammaP χ m :=
  face_down cs χ m hC.1 (P1F3R.Dset_sub' χ m ρ C)

omit [DecidableEq W] in
/-- Theorem 6.2 (b): `Fix(π(C)) = span x(D(C))`. -/
theorem fix_piC (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset Λ} (hC : IsCl χ m C) :
    PRINTBR.fixSp cs (piC cs χ m ρ C) = Submodule.span ℝ (P1L61.xv χ '' (↑(Dset χ m ρ C) : Set Λ)) :=
  P1L24E.unitProof_P1L24E B W M cs hir χ m hm ρ hρ _ (dset_mem cs χ m ρ hC)

omit [DecidableEq W] in
/-- Theorem 6.2 (b): `Fix(π(C)) = c_K X_{D(C)}`. -/
theorem fix_piC' (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset Λ} (hC : IsCl χ m C) :
    PRINTBR.fixSp cs (piC cs χ m ρ C) =
      (Submodule.span ℝ (lamL χ '' (↑(Dset χ m ρ C) : Set Λ))).map (σ (χ.prod false)) := by
  rw [fix_piC cs hir χ hm hρ hC, Submodule.map_span, Set.image_image]
  rfl

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem orb_map_iff (X Y : Submodule ℝ V) (v : W) : Y.map (σ v) ∈ orb cs X ↔ Y ∈ orb cs X := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨v⁻¹ * u, ?_⟩
    rw [← HXP1K57AAux.map_group_mul, ← hu, HXP1K57AAux.map_group_mul, inv_mul_cancel, HXP1K57AAux.map_group_one]
  · rintro ⟨u, hu⟩
    exact ⟨v * u, by rw [hu, HXP1K57AAux.map_group_mul]⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem orb_eq {X Y : Submodule ℝ V} (h : Y ∈ orb cs X) : orb cs Y = orb cs X := by
  obtain ⟨u, rfl⟩ := h
  ext Z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v * u, HXP1K57AAux.map_group_mul cs X u v⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v * u⁻¹, by rw [HXP1K57AAux.map_group_mul, inv_mul_cancel_right]⟩

omit [DecidableEq W] in
theorem mem_clO (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    (X : Submodule ℝ V) (C : Finset Λ) :
    C ∈ clO cs χ m ρ X ↔ IsCl χ m C ∧ Submodule.span ℝ (lamL χ '' (↑(Dset χ m ρ C) : Set Λ)) ∈ orb cs X := by
  unfold clO
  rw [P1FCP.mem_filter_any]
  constructor
  · rintro ⟨_, hC, h⟩
    rw [fix_piC' cs hir χ hm hρ hC, orb_map_iff] at h
    exact ⟨hC, h⟩
  · rintro ⟨hC, h⟩
    refine ⟨hC.1, hC, ?_⟩
    rwa [fix_piC' cs hir χ hm hρ hC, orb_map_iff]

omit [DecidableEq W] in
theorem card_clO (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    (X : Submodule ℝ V) : (clO cs χ m ρ X).card = P1K57.QF cs χ m ρ X := by
  classical
  rw [← Set.ncard_coe_finset]
  unfold P1K57.QF
  congr 1
  ext C
  rw [Finset.mem_coe, mem_clO cs hir χ hm hρ]
  simp only [Finset.coe_image]
  rfl

omit [DecidableEq W] in
theorem dex_eq (χ : Bicolouring cs) (m : ℕ) (ρ' : Λ → ℕ) (C : Finset Λ) (d : DecidableEq Λ) :
    Dex cs χ m ρ' C = Dset (P1T51B.swapC χ) m ρ' (@Finset.image _ _ d (P1T51B.H χ m) C) := by
  unfold Dex
  congr 1
  ext x
  rw [P1FCP.mem_image_any, P1FCP.mem_image_any]

omit [DecidableEq W] in
theorem card_clP (χ : Bicolouring cs) (m : ℕ) (ρ' : Λ → ℕ) (X : Submodule ℝ V) :
    (clP cs χ m ρ' X).card = P1K57.QP cs χ m ρ' X := by
  classical
  rw [← Set.ncard_coe_finset]
  unfold P1K57.QP clP
  congr 1
  ext C
  rw [Finset.mem_coe, P1FCP.mem_filter_any]
  simp only [Finset.coe_image]
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨h, (congrArg (fun D : Finset Λ => Submodule.span ℝ (lamL (P1T51B.swapC χ) '' (↑D : Set Λ)) ∈ orb cs X)
      (dex_eq cs χ m ρ' C _)).mp h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h.1.1, h, (congrArg (fun D : Finset Λ => Submodule.span ℝ (lamL (P1T51B.swapC χ) '' (↑D : Set Λ)) ∈ orb cs X)
      (dex_eq cs χ m ρ' C _)).mpr h'⟩

/-- The two counts of blocks over a flat with the cosets divided out. -/
theorem counts (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ ρ' : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    (hρ' : IsLabOrd cs (P1T51B.swapC χ) m ρ') {μ : Submodule ℝ V → Submodule ℝ V → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ V} (hX : P2T1.IsFlat cs X) :
    P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) * (wX cs X : ℤ) = (nX cs X : ℤ) * ((clO cs χ m ρ X).card : ℤ) ∧
    P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) * (wX cs X : ℤ) = (nX cs X : ℤ) * ((clP cs χ m ρ' X).card : ℤ) := by
  have h1 := P1BLCZ.unitProof_P1BLCZ.1.1 B W M cs hir χ m hm ρ hρ ρ' hρ' μ hμ X hX
  have h2 := P1K57.unitProof_P1K57.1 B W M cs hir χ m hm ρ hρ ρ' hρ' X hX
  rw [← h1.1, ← h1.2, card_clO cs hir χ hm hρ, card_clP cs χ m ρ' X]
  change _ * P2T1.cardWX cs X = P2T1.cardN cs X * _ ∧ _ * P2T1.cardWX cs X = P2T1.cardN cs X * _
  simp only [Finset.coe_image] at h2
  simpa only [P1BLC.blkF, P1BLC.blkP, P1BLC.spanPts, Finset.coe_image] using h2

theorem flat_map {X : Submodule ℝ V} (hX : P2T1.IsFlat cs X) {Y : Submodule ℝ V} (h : Y ∈ orb cs X) : P2T1.IsFlat cs Y := by
  classical
  obtain ⟨u, rfl⟩ := h
  obtain ⟨A, hA, rfl⟩ := hX
  refine ⟨A.image fun t => u * t * u⁻¹, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact (hA s hs).conj u
  · have hf (w : W) (x : V) : x ∈ PRINTBR.fixSp cs w ↔ σ w x = x := by
      change x ∈ LinearMap.ker (σ w - LinearMap.id) ↔ _
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    ext y
    rw [mem_map_iff]
    simp only [Submodule.mem_iInf, hf, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun t _ => ?_
    rw [geometricRepresentation_mul_apply, geometricRepresentation_mul_apply]
    constructor
    · intro h
      rw [h, geometricRepresentation_apply_inv_apply]
    · intro h
      have e := congrArg (σ u⁻¹) h
      rwa [geometricRepresentation_inv_apply_apply] at e

theorem chi_orb (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
    {μ : Submodule ℝ V → Submodule ℝ V → ℤ} (hμ : P2T1.IsMobius cs μ) {X Y : Submodule ℝ V} (hX : P2T1.IsFlat cs X)
    (hY : Y ∈ orb cs X) :
    P2T1.chiX cs μ Y ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) ∧
    P2T1.chiX cs μ Y ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) = P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1) := by
  obtain ⟨ρ, hρ⟩ := HXP1H12CAux.label_order_exists cs χ m
  obtain ⟨ρ', hρ'⟩ := HXP1H12CAux.label_order_exists cs (P1T51B.swapC χ) m
  have h1 := counts cs hir χ hm hρ hρ' hμ hX
  have h2 := counts cs hir χ hm hρ hρ' hμ (flat_map cs hX hY)
  have e1 : clO cs χ m ρ Y = clO cs χ m ρ X := by unfold clO; rw [orb_eq cs hY]
  have e2 : clP cs χ m ρ' Y = clP cs χ m ρ' X := by unfold clP; rw [orb_eq cs hY]
  obtain ⟨u, rfl⟩ := hY
  rw [e1, e2, wX_map, nX_map, ← h1.1, ← h1.2] at h2
  have hw : (wX cs X : ℤ) ≠ 0 := by exact_mod_cast (wX_pos cs X).ne'
  exact ⟨mul_right_cancel₀ hw h2.1, mul_right_cancel₀ hw h2.2⟩

omit [DecidableEq W] in
/-- Theorem 6.2 (a). -/
theorem nc_piC (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset Λ} (hC : IsCl χ m C) :
    InNC cs χ (piC cs χ m ρ C) ∧ F9.reflLength cs (piC cs χ m ρ C) + (Dset χ m ρ C).card = Fintype.card B := by
  have hD := dset_mem cs χ m ρ hC
  have hfix : Module.finrank ℝ (PRINTBR.fixSp cs (piC cs χ m ρ C)) = (Dset χ m ρ C).card := by
    rw [fix_piC' cs hir χ hm hρ hC, finrank_orb cs ⟨_, rfl⟩, span_finrank cs hir χ hm hD]
  have hcarter : F48.reflLength cs (piC cs χ m ρ C) + Module.finrank ℝ (PRINTBR.fixSp cs (piC cs χ m ρ C)) = Fintype.card B :=
    F48.RlApi.reflLength_add_finrank_ker cs _
  have hcox : F48.reflLength cs (P1L61.gam χ) = Fintype.card B := by
    have h := F48.Ncc.reflLength_cox cs (P1T51B.swapC χ)
    rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod] at h
    simpa [P1L61.gam] using h
  have hinv : (piC cs χ m ρ C)⁻¹ * P1L61.gam χ = P1L61.uf cs ρ (Dset χ m ρ C) := by
    unfold piC; group
  have hle : F48.reflLength cs (P1L61.uf cs ρ (Dset χ m ρ C)) ≤ (Dset χ m ρ C).card := by
    let l := (Dset χ m ρ C).toList.mergeSort (fun a b => decide (ρ a ≤ ρ b))
    have hts : ∀ t ∈ l.map (fun a => rootRefl cs a.1), cs.IsReflection t := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      have haf : a ∈ Dset χ m ρ C := Finset.mem_toList.1 ((List.mergeSort_perm _ _).mem_iff.1 ha)
      exact F48.RootApi.isReflection_rootRefl cs
        (HXP1L24EAux.label_root cs (HXP1T51BAux.P1MIN3.cl_sub_labels hC (P1F3R.Dset_sub' χ m ρ C haf)))
    have h := F48.RlApi.reflLength_le_length cs _ hts
    simpa [P1L61.uf, l, List.length_mergeSort] using h
  have htri : F48.reflLength cs (P1L61.gam χ) ≤
      F48.reflLength cs (piC cs χ m ρ C) + F48.reflLength cs (P1L61.uf cs ρ (Dset χ m ρ C)) := by
    have h := F48.RlApi.reflLength_mul_le cs (piC cs χ m ρ C) (P1L61.uf cs ρ (Dset χ m ρ C))
    simpa [piC] using h
  constructor
  · unfold InNC
    rw [hinv]
    change F48.reflLength cs _ + F48.reflLength cs _ = F48.reflLength cs _
    omega
  · change F48.reflLength cs _ + _ = _
    omega

omit [DecidableEq W] in
/-- Theorem 6.2 (c) for one cluster. -/
theorem term_piC (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset Λ} (hC : IsCl χ m C) :
    (Polynomial.X : Polynomial ℤ) ^ (Dset χ m ρ C).card *
        (((Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card : ℕ) : Polynomial ℤ) * P1C53B.DesF cs χ (Dset χ m ρ C)) =
      Polynomial.X ^ (Fintype.card B - F9.reflLength cs (piC cs χ m ρ C)) *
        ((idx cs (PRINTBR.fixSp cs (piC cs χ m ρ C)) : Polynomial ℤ) *
          P1H12.DesX cs (PRINTBR.fixSp cs (piC cs χ m ρ C))) := by
  have h := (nc_piC cs hir χ hm hρ hC).2
  have e : Fintype.card B - F9.reflLength cs (piC cs χ m ρ C) = (Dset χ m ρ C).card := by omega
  have ei : idx cs (PRINTBR.fixSp cs (piC cs χ m ρ C)) = Nat.card W / (P1C53B.WF cs χ (Dset χ m ρ C)).card := by
    change Nat.card W / wX cs _ = _
    rw [fix_piC' cs hir χ hm hρ hC, wX_map, wf_card]
  rw [e, ei, fix_piC' cs hir χ hm hρ hC, ← HXP1H12CAux.desX_map cs χ hir, HXP1H12CAux.desX_labelSpan]

theorem t62 : T62 := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ
  refine ⟨fun C hC => ⟨nc_piC cs hir χ hm hρ hC, ⟨fix_piC cs hir χ hm hρ hC, fix_piC' cs hir χ hm hρ hC, fun g => ?_⟩,
    term_piC cs hir χ hm hρ hC⟩, ?_⟩
  · have kk : χ.prod false * χ.prod false = 1 := HXP1T51BAux.Half.prod_mul_self χ false
    have ki : (χ.prod false)⁻¹ = χ.prod false := inv_eq_of_mul_eq_one_right kk
    rw [fix_piC' cs hir χ hm hρ hC, fix_map_iff', HXP1K57AAux.fixes_span, ki]
    have e : (∀ x ∈ lamL χ '' (↑(Dset χ m ρ C) : Set ((B →₀ ℝ) × ℕ)),
        CoxeterSystem.geometricRepresentation cs (χ.prod false * g * χ.prod false) x = x) ↔
        χ.prod false * g * χ.prod false ∈ P1C53B.WF cs χ (Dset χ m ρ C) := by
      rw [HXP1BLCAAux.memWF]
      exact ⟨fun h a ha => h _ ⟨a, ha, rfl⟩, fun h x ⟨a, ha, e⟩ => e ▸ h a ha⟩
    rw [e]
    constructor
    · intro h
      refine ⟨_, h, ?_⟩
      calc g = (χ.prod false * χ.prod false) * g * (χ.prod false * χ.prod false) := by rw [kk]; simp
        _ = _ := by group
    · rintro ⟨v, hv, rfl⟩
      have : χ.prod false * (χ.prod false * v * χ.prod false) * χ.prod false =
          (χ.prod false * χ.prod false) * v * (χ.prod false * χ.prod false) := by group
      rwa [this, kk, one_mul, mul_one]
  · rw [P1C53B.unitProof_P1C53B B W M cs hir χ m hm ρ hρ]
    rw [Finset.sum_congr rfl fun C hC => term_piC cs hir χ hm hρ (Finset.mem_filter.1 hC).2]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (InNC cs χ)) (g := piC cs χ m ρ)
      (fun C hC => Finset.mem_filter.2 ⟨Finset.mem_univ _, (nc_piC cs hir χ hm hρ (Finset.mem_filter.1 hC).2).1⟩)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_congr rfl fun C hC => by rw [(Finset.mem_filter.1 hC).2], Finset.sum_const, nsmul_eq_mul]
    congr 2
    unfold phi
    rw [Finset.filter_filter]
    congr 2

theorem phi_sum (hir : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    (X : Submodule ℝ V) (dp : DecidablePred fun π : W => InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ orb cs X) :
    ∑ π ∈ Finset.univ.filter (fun π : W => InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ orb cs X), phi cs χ m ρ π =
      (clO cs χ m ρ X).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := piC cs χ m ρ)
    (t := Finset.univ.filter (fun π : W => InNC cs χ π ∧ PRINTBR.fixSp cs π ∈ orb cs X))]
  · refine Finset.sum_congr rfl fun π hπ => ?_
    have h := (Finset.mem_filter.1 hπ).2.2
    unfold phi clO
    congr 1
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h3 ▸ h⟩, h3⟩
    · rintro ⟨⟨h1, h2, _⟩, h3⟩
      exact ⟨h1, h2, h3⟩
  · intro C hC
    have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hC)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (nc_piC cs hir χ hm hρ h.1).1, h.2⟩)

theorem t63x : T63X := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ μ hμ X hX
  obtain ⟨ρ', hρ'⟩ := HXP1H12CAux.label_order_exists cs (P1T51B.swapC χ) m
  have hc := (counts cs hir χ hm hρ hρ' hμ hX).1
  have h := core cs hir χ hm X (clO cs χ m ρ X) (Dset χ m ρ)
    (fun C hC => dset_mem cs χ m ρ ((mem_clO cs hir χ hm hρ X C).1 hC).1)
    (fun C hC => ((mem_clO cs hir χ hm hρ X C).1 hC).2)
    (fun Y => P2T1.chiX cs μ Y ((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) (fun Y hY => (chi_orb cs hir χ hm hμ hX hY).1) hc
  refine ⟨h.1, h.2, ?_⟩
  rw [phi_sum cs hir χ hm hρ X]
  have hw : (wX cs X : ℚ) ≠ 0 := by exact_mod_cast (wX_pos cs X).ne'
  have hn : (nX cs X : ℚ) ≠ 0 := by exact_mod_cast (nX_pos cs X).ne'
  have e1 : (P2T1.cardN cs X : ℚ) = nX cs X := by unfold P2T1.cardN nX; norm_cast
  have e2 : (P2T1.cardWX cs X : ℚ) = wX cs X := by unfold P2T1.cardWX wX; norm_cast
  have hq : (P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1) : ℚ) * wX cs X = nX cs X * (clO cs χ m ρ X).card := by
    exact_mod_cast hc
  rw [e1, e2]
  field_simp
  linarith

theorem t63 : T63 := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ hρ μ hμ b hb X hX
  obtain ⟨h1, h2, h3⟩ := t63x B W M cs hir χ m hm ρ hρ μ hμ X hX
  refine ⟨by rw [h1, hb X hX], ?_, ?_⟩
  · rw [h2]
    refine finsum_mem_congr rfl fun Y hY => ?_
    rw [hb Y (flat_map cs hX hY)]
  · rw [h3, hb X hX]
    push_cast
    rfl

theorem t63p : T63P := by
  classical
  intro B W _ _ M _ _ _ cs hir χ m hm ρ' hρ' μ hμ b hb X hX
  obtain ⟨ρ, hρ⟩ := HXP1H12CAux.label_order_exists cs χ m
  have hc := (counts cs hir χ hm hρ hρ' hμ hX).2
  have h := core cs hir (P1T51B.swapC χ) hm X (clP cs χ m ρ' X) (Dex cs χ m ρ')
    (fun C hC => by
      have hC' := (Finset.mem_filter.1 hC).2.1.1
      unfold Dex
      refine dset_mem cs (P1T51B.swapC χ) m ρ' ?_
      convert (HXP1T51BAux.halfStep_cluster_iff χ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hC')).2 hC')
    (fun C hC => (Finset.mem_filter.1 hC).2.2)
    (fun Y => P2T1.chiX cs μ Y ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) (fun Y hY => (chi_orb cs hir χ hm hμ hX hY).2) hc
  refine ⟨by rw [h.1, hb X hX], ?_⟩
  rw [h.2]
  refine finsum_mem_congr rfl fun Y hY => ?_
  rw [hb Y (flat_map cs hX hY)]

end Main

end HXP1T63Aux

theorem P1T63.unitProof_P1T63 : P1T63.UNIT_P1T63 :=
  ⟨HXP1T63Aux.t62, HXP1T63Aux.t63x, HXP1T63Aux.t63, HXP1T63Aux.t63p⟩
