/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1blk
public import Library.Steps.Cap11cx
public import Library.Steps.Euclv
public import Library.Steps.Cap12cw
public import Library.Steps.Cap14a
public import Library.Steps.Cap14w
public import Library.Steps.Cap14p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7DICT

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `gamma = c_{J'} c_J`, `J` the black class (colour `true`), `J'` the white class (colour `false`). -/
noncomputable def gamC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W := χ.prod false * χ.prod true

/-- `E(x, y) = (B x, y) = (x, T y)`. -/
def IsAdjB (cs : CoxeterSystem M W) (γ : W) (T : Module.End ℝ (B →₀ ℝ)) : Prop :=
  ∀ x y : B →₀ ℝ, CAP11CX.Eform cs γ x y = F16.CoxeterMatrix.geometricForm M x (T y)

open Classical in

noncomputable def Bstar (cs : CoxeterSystem M W) (γ : W) : Module.End ℝ (B →₀ ℝ) :=
  Classical.epsilon (IsAdjB cs γ)

/-- The pointwise stabiliser in `W` of a subspace `X`. -/
def ptStab (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {g | ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs g x = x}

/-- `X_f = span {x(a) : a ∈ f}`, `x(a) = B* a`, the roots being the first components of the labels. -/
noncomputable def xSpan [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) :
    Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ ((f.image fun a => Bstar cs (gamC χ) a.1 : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))

open Classical in
/-- The face `[f, z] = {(a, z x(a)) : a ∈ f}` of this paper (a vertex being (root, colour, point)). -/
noncomputable def capFace [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    Finset (FussVtx B) :=
  f.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (Bstar cs (gamC χ) a.1)⟩ : FussVtx B)

open Classical in
/-- The block `B(C, zG) = {[f, z v] : its base flat (the span of the points of `[D, z]`) is `z X_D`; its stabiliser in `W` is `z G z⁻¹`. -/
def BlockDict [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (D C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Prop :=
  ({S | ∃ f ⊆ C, D ⊆ f ∧ ∃ v ∈ ptStab cs (xSpan χ D), S = capFace χ f (z * v)} : Set (Finset (FussVtx B))) =
      ((P1BLK.parkBlock cs χ D C (z * χ.prod false) : Finset (Finset (FussVtx B))) : Set (Finset (FussVtx B))) ∧
    Submodule.span ℝ (((capFace χ D z).image FussVtx.pt : Finset (B →₀ ℝ)) : Set (B →₀ ℝ)) =
      (xSpan χ D).map (CoxeterSystem.geometricRepresentation cs z) ∧
    {w : W | (P1BLK.parkBlock cs χ D C (z * χ.prod false)).image (fun S => S.image (P1BLK.actVtx cs w)) =
        P1BLK.parkBlock cs χ D C (z * χ.prod false)} =
      (fun v => z * v * z⁻¹) '' ptStab cs (xSpan χ D)

end Defs

open Classical in
/-- (i) `B*` is the adjoint of `B` (and the only one), and `x(a) = B* a = c_{J'} λ(a)` for every label `a`. -/
def DICT1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      IsAdjB cs (gamC χ) (Bstar cs (gamC χ)) ∧ (∀ T : Module.End ℝ (B →₀ ℝ), IsAdjB cs (gamC χ) T → T = Bstar cs (gamC χ)) ∧
      ∀ a ∈ labelsM cs m,
        Bstar cs (gamC χ) a.1 = CoxeterSystem.geometricRepresentation cs (χ.prod false) (lamL χ a)

open Classical in
/-- (ii) the face `[f, z]` of this paper is the face `[f, z c_{J'}]` of the earlier paper on shellings, a face of `CPF^(m)`. -/
def DICT2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ f ∈ gammaP χ m, ∀ z : W,
        capFace χ f z = pf χ f (z * χ.prod false) ∧ pf χ f (z * χ.prod false) ∈ cpfL cs χ m

open Classical in
/-- (iii) `X_f = c_{J'} span λ(f)` and `W_{X_f} = c_{J'} W_f c_{J'}⁻¹`. -/
def DICT3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ f ∈ gammaP χ m,
        xSpan χ f = (Submodule.span ℝ ((f.image (lamL χ) : Finset (B →₀ ℝ)) : Set (B →₀ ℝ))).map
            (CoxeterSystem.geometricRepresentation cs (χ.prod false)) ∧
        ptStab cs (xSpan χ f) =
          (fun g => χ.prod false * g * (χ.prod false)⁻¹) '' ((P1C53B.WF cs χ f : Finset W) : Set W)

open Classical in
/-- (iv), the full complex: -/
def DICT4F : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → ∀ z : W, BlockDict χ (Dset χ m ρ C) C z

open Classical in
/-- (iv), the positive complex (original point model, `D = D⁺(C) = H⁻¹ D'(HC)`): the same. -/
def DICT4P : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ,
      IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      ∀ C : Finset ((B →₀ ℝ) × ℕ), IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∀ z : W,
        BlockDict χ (P1BLK.Dpos χ m ρ' C) C z

open Classical in
/-- The base flat is the fixed space of `Kr_D = γ u(D)⁻¹`: for a face `D` whose roots in the word order `ρ0` are E-triangular,
`X_D = Fix(γ u(D)⁻¹)`, `u(D)` the product of the reflections of the roots of `D` in the order of the listing. -/
def DICTFIX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ0 : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ0 →
      ∀ D ∈ gammaP χ m,
        (∀ a ∈ D, ∀ b ∈ D, ρ0 a < ρ0 b → CAP11CX.Eform cs (gamC χ) a.1 b.1 = 0) →
        ∀ l : List ((B →₀ ℝ) × ℕ), l.Pairwise (fun a b => ρ0 a < ρ0 b) → l.toFinset = D →
          ∀ t : (B →₀ ℝ) × ℕ → W, (∀ a ∈ D, F9.IsRootReflection cs a.1 (t a)) →
            xSpan χ D = LinearMap.ker (CoxeterSystem.geometricRepresentation cs (gamC χ * ((l.map t).prod)⁻¹) - LinearMap.id)

/-- **The frame dictionary of the earlier paper on parabolic geometry and homology** (appendix; rows 2.5 and the frame of Theorem A): (i), (ii), (iii), (iv) for both complexes, and the fixed space. -/
def UNIT_P7DICT : Prop := DICT1 ∧ DICT2 ∧ DICT3 ∧ DICT4F ∧ DICT4P ∧ DICTFIX

end P7DICT

namespace HXP7DICTAux

open F1 F16 FUSS P1OF P7DICT
open F16.Glue (geometricRepresentation_mul_apply geometricRepresentation_one_apply
  geometricRepresentation_inv_apply_apply geometricRepresentation_apply_inv_apply
  geometricForm_geometricRepresentation geometricForm_pos)
open scoped InnerProductSpace

attribute [local instance] FUSS.FussVtx.linearOrder

section

variable {B W : Type} [Fintype B] [Group W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "V" => (B →₀ ℝ)
local notation "Λ" => ((B →₀ ℝ) × ℕ)
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => CoxeterMatrix.geometricForm M
local notation "κ" => χ.prod false

private theorem inv_colour (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := by
  calc
    (χ.prod b)⁻¹ = (χ.prod b)⁻¹ * (χ.prod b * χ.prod b) := by
      rw [HXP1T51BAux.Half.prod_mul_self χ b, mul_one]
    _ = χ.prod b := by group

private theorem gamma_inv : (gamC χ)⁻¹ = χ.prod true * κ := by
  rw [gamC, mul_inv_rev, inv_colour χ true, inv_colour χ false]

variable [Finite W]

private theorem no_fixed_inv (x : V) (hx : σ ((gamC χ)⁻¹) x = x) : x = 0 :=
  F16.Glue.lemma0_fix cs χ x (by simpa only [gamma_inv χ] using hx)

private theorem no_fixed (x : V) (hx : σ (gamC χ) x = x) : x = 0 := by
  have h := congrArg (σ ((gamC χ)⁻¹)) hx
  rw [geometricRepresentation_inv_apply_apply] at h
  exact no_fixed_inv χ x h.symm

omit [Finite W] in
private theorem unit_sub (g : W) (h : ∀ x : V, σ g x = x → x = 0) :
    IsUnit ((LinearMap.id : Module.End ℝ V) - σ g) := by
  apply (LinearMap.isUnit_iff_ker_eq_bot _).2
  apply LinearMap.ker_eq_bot'.2
  intro x hx
  change x - σ g x = 0 at hx
  exact h x (sub_eq_zero.mp hx).symm

omit [Fintype B] in
private theorem inverse_apply_right (A : Module.End ℝ V) (hA : IsUnit A) (x : V) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel A hA, Module.End.one_apply]

private theorem adjoint_unique {g : W} {T U : Module.End ℝ V}
    (hT : IsAdjB cs g T) (hU : IsAdjB cs g U) : T = U := by
  apply LinearMap.ext
  intro y
  by_contra hne
  let d := T y - U y
  have hzero : β d d = 0 := by
    change β d (T y - U y) = 0
    rw [map_sub, ← hT d y, ← hU d y, sub_self]
  exact (ne_of_gt (geometricForm_pos cs d (sub_ne_zero.mpr hne))) hzero

private theorem adjoint_inverse :
    IsAdjB cs (gamC χ) (Ring.inverse (LinearMap.id - σ ((gamC χ)⁻¹))) := by
  intro x y
  let A : Module.End ℝ V := LinearMap.id - σ (gamC χ)
  let A' : Module.End ℝ V := LinearMap.id - σ ((gamC χ)⁻¹)
  let p := Ring.inverse A x
  let q := Ring.inverse A' y
  have hx : A p = x := inverse_apply_right A (unit_sub _ (no_fixed χ)) x
  have hy : A' q = y := inverse_apply_right A' (unit_sub _ (no_fixed_inv χ)) y
  have hinv := geometricForm_geometricRepresentation cs (gamC χ) p (σ ((gamC χ)⁻¹) q)
  rw [geometricRepresentation_apply_inv_apply] at hinv
  change β p y = β x q
  rw [← hx, ← hy]
  change β p (q - σ ((gamC χ)⁻¹) q) = β (p - σ (gamC χ) p) q
  simp only [map_sub, LinearMap.sub_apply, hinv]

private theorem bstar_spec : IsAdjB cs (gamC χ) (Bstar cs (gamC χ)) :=
  Classical.epsilon_spec ⟨_, adjoint_inverse χ⟩

private theorem bstar_lam (a : Λ) : Bstar cs (gamC χ) a.1 = σ κ (lamL χ a) := by
  classical
  let A' : Module.End ℝ V := LinearMap.id - σ ((gamC χ)⁻¹)
  have hunit : IsUnit A' := unit_sub _ (no_fixed_inv χ)
  have heq : Ring.inverse A' = Bstar cs (gamC χ) :=
    adjoint_unique (adjoint_inverse χ) (bstar_spec χ)
  have h : A' (σ κ (lamL χ a)) = a.1 := by
    have hγ : (gamC χ)⁻¹ * κ = χ.prod true := by
      rw [gamma_inv χ, mul_assoc, HXP1T51BAux.Half.prod_mul_self χ false, mul_one]
    change σ κ (lamL χ a) - σ ((gamC χ)⁻¹) (σ κ (lamL χ a)) = a.1
    rw [← geometricRepresentation_mul_apply, hγ]
    exact II2.unitProof_II2.1 B W M cs χ a.1
  rw [← heq]
  calc
    Ring.inverse A' a.1 = Ring.inverse A' (A' (σ κ (lamL χ a))) := congrArg _ h.symm
    _ = _ := by
      change (Ring.inverse A' * A') (σ κ (lamL χ a)) = _
      rw [Ring.inverse_mul_cancel A' hunit, Module.End.one_apply]

private theorem face_eq (f : Finset Λ) (z : W) :
    capFace χ f z = pf χ f (z * κ) := by
  classical
  unfold capFace pf
  apply Finset.image_congr
  intro a _
  simp only [bstar_lam χ, geometricRepresentation_mul_apply]

private theorem span_eq [DecidableEq B] (f : Finset Λ) :
    xSpan χ f = (Submodule.span ℝ ((f.image (lamL χ) : Finset V) : Set V)).map (σ κ) := by
  classical
  simp only [xSpan, Submodule.map_span, Finset.coe_image, Set.image_image, bstar_lam χ]

private theorem mem_wf {f : Finset Λ} {v : W} :
    v ∈ P1C53B.WF cs χ f ↔ ∀ a ∈ f, σ v (lamL χ a) = lamL χ a := by
  classical
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

private theorem mem_stab_iff {f : Finset Λ} {v : W} :
    v ∈ ptStab cs (xSpan χ f) ↔ κ⁻¹ * v * κ ∈ P1C53B.WF cs χ f := by
  classical
  rw [mem_wf χ]
  constructor
  · intro h a ha
    have hx : Bstar cs (gamC χ) a.1 ∈ xSpan χ f := by
      unfold xSpan
      exact Submodule.subset_span (P1FCP.mem_image_any.2 ⟨a, ha, rfl⟩)
    have hv : σ v (σ κ (lamL χ a)) = σ κ (lamL χ a) := by
      simpa only [bstar_lam χ] using h _ hx
    simp only [geometricRepresentation_mul_apply, hv, geometricRepresentation_inv_apply_apply]
  · intro h
    change Set.EqOn (σ v) (LinearMap.id : Module.End ℝ V) (xSpan χ f : Set V)
    unfold xSpan
    apply LinearMap.eqOn_span'
    intro x hx
    rw [Finset.mem_coe] at hx
    obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.1 hx
    rw [LinearMap.id_apply, bstar_lam χ]
    have he := congrArg (σ κ) (h a ha)
    simpa only [geometricRepresentation_mul_apply, geometricRepresentation_apply_inv_apply] using he

private theorem stab_eq (f : Finset Λ) :
    ptStab cs (xSpan χ f) =
      (fun g => κ * g * κ⁻¹) '' ((P1C53B.WF cs χ f : Finset W) : Set W) := by
  ext v
  rw [mem_stab_iff χ]
  constructor
  · intro hv
    exact ⟨κ⁻¹ * v * κ, hv, by group⟩
  · rintro ⟨g, hg, rfl⟩
    rwa [show κ⁻¹ * (κ * g * κ⁻¹) * κ = g by group]

private theorem block_dict (D C : Finset Λ) (z : W)
    (hcoset : ∀ u u' : W, P1BLK.parkBlock cs χ D C u = P1BLK.parkBlock cs χ D C u' ↔
      u⁻¹ * u' ∈ P1C53B.WF cs χ D)
    (hact : ∀ u w : W, P1BLK.parkBlock cs χ D C (w * u) =
      (P1BLK.parkBlock cs χ D C u).image fun S => S.image (P1BLK.actVtx cs w)) :
    BlockDict χ D C z := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext S
    change (∃ f ⊆ C, D ⊆ f ∧ ∃ v ∈ ptStab cs (xSpan χ D), S = capFace χ f (z * v)) ↔
      S ∈ P1BLK.parkBlock cs χ D C (z * κ)
    simp only [P1BLK.parkBlock, P1FCP.mem_image_any, Finset.mem_product,
      P1FCP.mem_filter_any, Finset.mem_powerset]
    constructor
    · rintro ⟨f, hf, hD, v, hv, rfl⟩
      refine ⟨(f, κ⁻¹ * v * κ), ⟨⟨hf, hD⟩, (mem_stab_iff χ).1 hv⟩, ?_⟩
      change pf χ f ((z * κ) * (κ⁻¹ * v * κ)) = capFace χ f (z * v)
      rw [face_eq χ, show (z * κ) * (κ⁻¹ * v * κ) = z * v * κ by group]
    · rintro ⟨⟨f, g⟩, ⟨⟨hf, hD⟩, hg⟩, rfl⟩
      refine ⟨f, hf, hD, κ * g * κ⁻¹, (mem_stab_iff χ).2 ?_, ?_⟩
      · rwa [show κ⁻¹ * (κ * g * κ⁻¹) * κ = g by group]
      · change pf χ f ((z * κ) * g) = capFace χ f (z * (κ * g * κ⁻¹))
        rw [face_eq χ, show z * (κ * g * κ⁻¹) * κ = (z * κ) * g by group]
  · rw [xSpan, Submodule.map_span]
    simp only [capFace, Finset.image_image, Finset.coe_image, Set.image_image]
    rfl
  · ext w
    let u := z * κ
    change (P1BLK.parkBlock cs χ D C u).image (fun S => S.image (P1BLK.actVtx cs w)) =
        P1BLK.parkBlock cs χ D C u ↔
      w ∈ (fun v => z * v * z⁻¹) '' ptStab cs (xSpan χ D)
    rw [← hact u w]
    calc
      _ ↔ u⁻¹ * (w * u) ∈ P1C53B.WF cs χ D :=
        eq_comm.trans (hcoset u (w * u))
      _ ↔ _ := by
        rw [show u⁻¹ * (w * u) = κ⁻¹ * (z⁻¹ * w * z) * κ by dsimp [u]; group,
          ← mem_stab_iff χ]
        constructor
        · intro hw
          exact ⟨z⁻¹ * w * z, hw, by group⟩
        · rintro ⟨v, hv, rfl⟩
          rwa [show z⁻¹ * (z * v * z⁻¹) * z = v by group]

private theorem fixed_space [DecidableEq B] (hirr : IsIrreducible M)
    (rank : Λ → ℕ) (D : Finset Λ)
    (htri : ∀ a ∈ D, ∀ b ∈ D, rank a < rank b → CAP11CX.Eform cs (gamC χ) a.1 b.1 = 0)
    (l : List Λ) (horder : l.Pairwise (fun a b => rank a < rank b)) (hl : l.toFinset = D)
    (t : Λ → W) (ht : ∀ a ∈ D, F9.IsRootReflection cs a.1 (t a)) :
    xSpan χ D = LinearMap.ker (σ (gamC χ * ((l.map t).prod)⁻¹) - LinearMap.id) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  obtain ⟨core, hcore, _⟩ := EUCLV.unitProof_EUCLV Q
  let : InnerProductSpace.Core ℝ V := core
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  have hinner (x y : V) : ⟪x, y⟫_ℝ = β x y := hcore x y
  let R : W →* (V ≃ₗᵢ[ℝ] V) :=
    { toFun := fun w =>
        { toLinearEquiv :=
            { toFun := σ w
              invFun := σ w⁻¹
              left_inv := geometricRepresentation_inv_apply_apply cs w
              right_inv := geometricRepresentation_apply_inv_apply cs w
              map_add' := (σ w).map_add
              map_smul' := (σ w).map_smul }
          norm_map' := by
            intro x
            change ‖σ w x‖ = ‖x‖
            rw [norm_eq_sqrt_real_inner (σ w x), norm_eq_sqrt_real_inner x, hinner, hinner,
              geometricForm_geometricRepresentation] }
      map_one' := LinearIsometryEquiv.ext (geometricRepresentation_one_apply cs)
      map_mul' := fun w v => LinearIsometryEquiv.ext (geometricRepresentation_mul_apply cs w v) }
  have hrep (w : W) (x : V) : R w x = σ w x := rfl
  have hres : RSV2.resolvent (R (gamC χ)) = CAP11CX.Bres cs (gamC χ) := rfl
  have hadj : IsAdjB cs (gamC χ) (LinearMap.adjoint (RSV2.resolvent (R (gamC χ)))) := by
    intro x y
    simpa only [hinner, hres, CAP11CX.Eform] using
      (LinearMap.adjoint_inner_right (RSV2.resolvent (R (gamC χ))) x y).symm
  have hadj_eq := adjoint_unique hadj (bstar_spec χ)
  have hroot {a : V} {g : W} (hg : F9.IsRootReflection cs a g) : β a a = 1 := by
    change F16.IsRootReflection cs a g at hg
    obtain ⟨w, i, rfl, _⟩ := hg
    exact F16.Glue.geometricForm_root_self cs w i
  have hreflection {a : V} {g : W} (hg : F9.IsRootReflection cs a g) :
      RSV2.tR a = R g := by
    have hnorm : ‖a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner, hroot hg]
    change F16.IsRootReflection cs a g at hg
    obtain ⟨w, i, rfl, rfl⟩ := hg
    apply LinearIsometryEquiv.ext
    intro x
    rw [RSV2.tR_apply, hinner, hnorm, div_one, hrep, F16.Glue.geometricRepresentation_conj_apply]
  let b : Fin l.length → V := fun i => (l.get i).1
  have hmem (i : Fin l.length) : l.get i ∈ D := by
    rw [← hl, List.mem_toFinset]
    exact List.get_mem l i
  have hb (i : Fin l.length) : b i ≠ 0 := by
    intro hi
    have hh : β (b i) (b i) = 1 := hroot (ht _ (hmem i))
    rw [hi, map_zero] at hh
    exact zero_ne_one hh
  have hE (i j : Fin l.length) (hij : i < j) : RSV2.eulerForm (R (gamC χ)) (b i) (b j) = 0 := by
    rw [RSV2.eulerForm, hinner, hres]
    exact htri _ (hmem i) _ (hmem j) (List.pairwise_iff_get.1 horder i j hij)
  have hprod : RSV2.prodR b = R (l.map t).prod := by
    unfold RSV2.prodR
    have he : (fun i => RSV2.tR (b i)) = (fun i => R (t (l.get i))) :=
      funext fun i => hreflection (ht _ (hmem i))
    rw [he]
    change (List.ofFn fun i : Fin l.length => R (t l[i.val])).prod = _
    rw [List.ofFn_getElem_eq_map l (fun a => R (t a))]
    simpa only [List.map_map, Function.comp_def] using List.prod_hom (l.map t) R
  have hrange : Set.range b = (fun a : Λ => a.1) '' (D : Set Λ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨l.get i, hmem i, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have hm : a ∈ l := List.mem_toFinset.1 (by rwa [hl])
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      exact ⟨i, congrArg Prod.fst hi⟩
  have hspan : (Submodule.span ℝ (Set.range b)).map (Bstar cs (gamC χ)) = xSpan χ D := by
    simp only [Submodule.map_span, hrange, Set.image_image, xSpan, Finset.coe_image]
  have hfix := (RSV2.unitProof_RSV2 V (R (gamC χ)) l.length b (no_fixed χ) hb hE).2.2.2.2.2.2
  rw [hprod, ← R.map_inv, ← R.map_mul, hadj_eq, hspan] at hfix
  exact hfix.symm

end

private theorem dict1 : DICT1 := by
  intro B W _ _ M _ _ cs _ χ m _
  exact ⟨bstar_spec χ, fun _ hT => adjoint_unique hT (bstar_spec χ), fun a _ => bstar_lam χ a⟩

private theorem dict2 : DICT2 := by
  intro B W _ _ M _ _ cs _ χ m _ f hf z
  classical
  refine ⟨face_eq χ f z, ?_⟩
  unfold cpfL
  exact P1FCP.mem_image_any.2
    ⟨(f, z * χ.prod false), Finset.mem_product.2 ⟨hf, P1FCP.mem_univ_any _⟩, rfl⟩

private theorem dict3 : DICT3 := by
  intro B W _ _ M _ _ cs _ χ m _ f _
  exact ⟨span_eq χ f, stab_eq χ f⟩

private theorem dict4f : DICT4F := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C hC z
  have h := P1BLK.unitProof_P1BLK.2.1 B W M cs hirr χ m hm ρ hρ
  exact block_dict χ _ C z (fun u u' => h.2.2.2.1 C u u' hC)
    (fun u w => h.2.2.2.2.1 C u w hC)

private theorem dict4p : DICT4P := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C hC hpos z
  have h := P1BLK.unitProof_P1BLK.2.2 B W M cs hirr χ m hm ρ hρ
  exact block_dict χ _ C z (fun u u' => h.2.2.2.2.2.1 C u u' ⟨hC, hpos⟩)
    (fun u w => h.2.2.2.2.2.2.1 C u w ⟨hC, hpos⟩)

private theorem dictfix : DICTFIX := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ D hD htri l horder hl t ht
  exact fixed_space χ hirr ρ D htri l horder hl t ht

end HXP7DICTAux

theorem P7DICT.unitProof_P7DICT : P7DICT.UNIT_P7DICT := by
  exact ⟨HXP7DICTAux.dict1, HXP7DICTAux.dict2, HXP7DICTAux.dict3,
    HXP7DICTAux.dict4f, HXP7DICTAux.dict4p, HXP7DICTAux.dictfix⟩
