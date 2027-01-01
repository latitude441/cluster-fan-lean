/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1t51brs
public import Library.Steps.P1c53b
public import Library.Steps.P1blk
public import Library.Steps.P1c43

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1HOM

open F1 F16 FUSS P1OF

/-- The label of a vertex `(a, y)`. -/
def labV {B : Type} (x : FussVtx B) : (B →₀ ℝ) × ℕ := (x.root, x.colour)

open Classical in
/-- The orientation sign of the vertex `x` in the face `S` (faces oriented by the label order `ρ`). -/
noncomputable def sgnV {B : Type} (ρ : (B →₀ ℝ) × ℕ → ℕ) (S : Finset (FussVtx B)) (x : FussVtx B) : ℚ :=
  (-1 : ℚ) ^ (S.filter fun y => ρ (labV y) < ρ (labV x)).card

open Classical in

noncomputable def bdCh {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun T => ∑ S ∈ cpfL cs κ m, ∑ x ∈ S, if S.erase x = T then sgnV ρ S x * c S else 0

/-- The squared Euclidean norm of a chain, the faces as an orthonormal basis. -/
noncomputable def nrm {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (c : Finset (FussVtx B) → ℚ) : ℚ :=
  ∑ S ∈ cpfL cs κ m, c S ^ 2

open Classical in
/-- The action of `w ∈ W` on chains: `(w c)(S) = c(w⁻¹ S)`. -/
noncomputable def actCh {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)
    (c : Finset (FussVtx B) → ℚ) : Finset (FussVtx B) → ℚ :=
  fun S => c (S.image fun x => (⟨x.root, x.colour, CoxeterSystem.geometricRepresentation cs w⁻¹ x.pt⟩ : FussVtx B))

/-- The facets of `Σ_{i-1}` for `C = C_i`: the `[C', z]` with `C'` in the family and before `C` in LEX. -/
def facBefore {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (κ : Bicolouring cs)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) (C : Finset ((B →₀ ℝ) × ℕ)) : Set (Finset (FussVtx B)) :=
  {S | ∃ (C' : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam C' ∧ lexLt ρ C' C ∧ S = pf κ C' z}

open Classical in
/-- `a_B = Σ_{z ∈ uG} det(z) [C, z]`, `G = W_{D(C)}`, `det(z) = (-1)^ℓ(z)`. -/
noncomputable def aB {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) : Finset (FussVtx B) → ℚ :=
  fun S => ∑ z ∈ (P1C53B.WF cs κ (Dset κ m ρ C)).image (fun v => u * v),
    if S = pf κ C z then (-1 : ℚ) ^ cs.length z else 0

/-- `c` is a correction chain of the block `B(C, uG)`: supported on facets of `Σ_{i-1}`, with `∂c = -∂a_B`. -/
def IsCorr {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (c : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, c S ≠ 0 → S ∈ facBefore κ ρ Fam C) ∧ bdCh cs κ m ρ c = fun T => -(bdCh cs κ m ρ (aB cs κ m ρ C u) T)

/-- `c` is a correction chain of minimum norm. -/
def IsMinCorr {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (c : Finset (FussVtx B) → ℚ) : Prop :=
  IsCorr cs κ m ρ Fam C u c ∧ ∀ c', IsCorr cs κ m ρ Fam C u c' → nrm cs κ m c ≤ nrm cs κ m c'

/-- A top cycle of the complex of the family: supported on its facets `[C, z]`, with boundary `0`. -/
def IsTopCyc {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop)
    (c : Finset (FussVtx B) → ℚ) : Prop :=
  (∀ S, c S ≠ 0 → ∃ (C : Finset ((B →₀ ℝ) × ℕ)) (z : W), Fam C ∧ S = pf κ C z) ∧ bdCh cs κ m ρ c = 0

/-- **Theorem 7.3** for one family `(κ, ρ, Fam)`. -/
def BAS73 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  -- a unique correction chain of minimum norm
  (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C → ∃! c, IsMinCorr cs κ m ρ Fam C u c) ∧
  -- it is 0 for the first cluster
  (∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W) (c : Finset (FussVtx B) → ℚ), Fam C →
    (∀ C', Fam C' → ¬ lexLt ρ C' C) → IsMinCorr cs κ m ρ Fam C u c → c = 0) ∧
  -- beta_B = a_B + c_B: cycles, the law, a basis indexed by the blocks
  ∀ c : Finset ((B →₀ ℝ) × ℕ) → W → Finset (FussVtx B) → ℚ,
    (∀ C u, Fam C → IsMinCorr cs κ m ρ Fam C u (c C u)) →
    (∀ C u, Fam C → bdCh cs κ m ρ (aB cs κ m ρ C u + c C u) = 0) ∧
    (∀ C u (w : W), Fam C →
      actCh cs w (aB cs κ m ρ C u + c C u) = (-1 : ℚ) ^ cs.length w • (aB cs κ m ρ C (w * u) + c C (w * u))) ∧
    (∀ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
      (∀ p ∈ s, Fam p.1) →
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ P1C53B.WF cs κ (Dset κ m ρ p.1))) →
      ∑ p ∈ s, x p • (aB cs κ m ρ p.1 p.2 + c p.1 p.2) = 0 → ∀ p ∈ s, x p = 0) ∧
    (∀ z, IsTopCyc cs κ m ρ Fam z →
      ∃ (s : Finset (Finset ((B →₀ ℝ) × ℕ) × W)) (x : Finset ((B →₀ ℝ) × ℕ) × W → ℚ),
        (∀ p ∈ s, Fam p.1) ∧ z = ∑ p ∈ s, x p • (aB cs κ m ρ p.1 p.2 + c p.1 p.2))

/-- **Proposition 7.1 (2)** for one family: `∂a_B` is a chain of `Σ_{i-1}`, and `w a_B = det(w) a_{wB}`. -/
def REL712 {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ (C : Finset ((B →₀ ℝ) × ℕ)) (u : W), Fam C →
    (∀ T, bdCh cs κ m ρ (aB cs κ m ρ C u) T ≠ 0 → ∃ S ∈ facBefore κ ρ Fam C, T ⊆ S) ∧
    ∀ w : W, actCh cs w (aB cs κ m ρ C u) = (-1 : ℚ) ^ cs.length w • aB cs κ m ρ C (w * u)

/-- The positive family in the exchanged frame: the images `HC` of the positive m-clusters `C`. -/
def Fam {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) : Finset ((B →₀ ℝ) × ℕ) → Prop :=
  fun C' => ∃ C, (IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧ C' = C.image (P1T51B.H χ m)

/-- **Theorem 7.3**, both complexes. -/
def THM73 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      BAS73 cs χ m ρ (IsCl χ m) ∧ BAS73 cs (P1T51B.swapC χ) m ρ' (Fam χ m)

/-- **Proposition 7.1 (2)**, both complexes. -/
def PROP712 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      REL712 cs χ m ρ (IsCl χ m) ∧ REL712 cs (P1T51B.swapC χ) m ρ' (Fam χ m)

/-- Theorem 7.3 and Proposition 7.1 (2). -/
def UNIT_P1HOM : Prop := THM73 ∧ PROP712

end P1HOM

namespace HXP1HOMAux

open F1 F16 F16.Glue FUSS P1OF P1HOM
open scoped BigOperators

noncomputable section

attribute [local instance] FUSS.FussVtx.linearOrder
set_option linter.unusedSectionVars false

private theorem sign_sq (n : ℕ) : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
  rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem sign_mod (n : ℕ) : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  norm_num [pow_add, pow_mul]

section Geometry

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "ε" => fun w : W => (-1 : ℚ) ^ cs.length w

private theorem det_mul (x y : W) :
    (-1 : ℚ) ^ cs.length (x * y) = (-1 : ℚ) ^ cs.length x * (-1 : ℚ) ^ cs.length y := by
  rw [← pow_add, sign_mod (cs.length (x * y)), cs.length_mul_mod_two, ← sign_mod]

private theorem det_conj_simple (z : W) (i : B) : ε (z * cs.simple i * z⁻¹) = -1 := by
  change (-1 : ℚ) ^ cs.length (z * cs.simple i * z⁻¹) = -1
  rw [det_mul (z * cs.simple i) z⁻¹, det_mul z (cs.simple i)]
  change ((-1 : ℚ) ^ cs.length z * (-1 : ℚ) ^ cs.length (cs.simple i)) *
    (-1 : ℚ) ^ cs.length z⁻¹ = -1
  rw [cs.length_simple, cs.length_inv, pow_one, mul_right_comm, sign_sq]
  norm_num

private theorem wf_mem {f : Finset Λ} {v : W} :
    v ∈ P1C53B.WF cs κ f ↔ ∀ a ∈ f, σ v (lamL κ a) = lamL κ a := by
  classical
  simp only [P1C53B.WF, P1FCP.mem_filter_any, P1FCP.mem_univ_any, true_and]

private theorem wf_one (f : Finset Λ) : (1 : W) ∈ P1C53B.WF cs κ f :=
  wf_mem.mpr fun a _ => geometricRepresentation_one_apply cs (lamL κ a)

private theorem wf_mul {f : Finset Λ} {v w : W}
    (hv : v ∈ P1C53B.WF cs κ f) (hw : w ∈ P1C53B.WF cs κ f) :
    v * w ∈ P1C53B.WF cs κ f := by
  apply wf_mem.mpr
  intro a ha
  rw [geometricRepresentation_mul_apply, wf_mem.mp hw a ha, wf_mem.mp hv a ha]

private theorem wf_inv {f : Finset Λ} {v : W} (hv : v ∈ P1C53B.WF cs κ f) :
    v⁻¹ ∈ P1C53B.WF cs κ f := by
  apply wf_mem.mpr
  intro a ha
  conv_lhs => rw [← wf_mem.mp hv a ha]
  exact geometricRepresentation_inv_apply_apply cs v _

private theorem wf_mono {f g : Finset Λ} (h : f ⊆ g) :
    P1C53B.WF cs κ g ⊆ P1C53B.WF cs κ f :=
  fun _ hv => wf_mem.mpr fun a ha => wf_mem.mp hv a (h ha)

private theorem pf_le {f g : Finset Λ} {x y : W} :
    pf κ f x ⊆ pf κ g y ↔ f ⊆ g ∧ x⁻¹ * y ∈ P1C53B.WF cs κ f := by
  rw [HXP1T51BAux.P1MIN3.pf_sub_iff2, wf_mem]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h a ha
    rw [geometricRepresentation_mul_apply, h a ha, geometricRepresentation_inv_apply_apply]
  · intro h a ha
    have e := congrArg (σ x) (h a ha)
    rwa [geometricRepresentation_mul_apply, geometricRepresentation_apply_inv_apply] at e

private theorem pf_labels {f g : Finset Λ} {x y : W} (h : pf κ f x = pf κ g y) :
    f = g :=
  Finset.Subset.antisymm (pf_le.mp (le_of_eq h)).1 (pf_le.mp (le_of_eq h.symm)).1

private theorem pf_mul_right {f : Finset Λ} {r : W} (h : r ∈ P1C53B.WF cs κ f) (z : W) :
    pf κ f (z * r) = pf κ f z := by
  apply Finset.Subset.antisymm
  · exact pf_le.mpr ⟨Finset.Subset.refl _, by simpa [mul_inv_rev, mul_assoc] using wf_inv h⟩
  · exact pf_le.mpr ⟨Finset.Subset.refl _, by simpa using h⟩

private theorem pf_mem {f : Finset Λ} (hf : f ∈ gammaP κ m) (z : W) :
    pf κ f z ∈ cpfL cs κ m := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  exact ⟨(f, z), hf, rfl⟩

private theorem act_apply (w : W) (c : Chain) (S : Face) :
    actCh cs w c S = c (S.image (P1FCP.tk cs w⁻¹)) := by
  unfold actCh
  congr 1
  ext x
  simp only [P1FCP.mem_image_any, P1FCP.tk]

private theorem pf_act (w : W) (c : Chain) (f : Finset Λ) (z : W) :
    actCh cs w c (pf κ f z) = c (pf κ f (w⁻¹ * z)) := by
  rw [act_apply, ← P1FCP.pf_mul]

private theorem vertex_injective (z : W) : Function.Injective (P1FCP.vtxL cs κ z) :=
  P1FCP.pf_inj κ z

private theorem erase_pf (C : Finset Λ) (z : W) (a : Λ) :
    (pf κ C z).erase (P1FCP.vtxL cs κ z a) = pf κ (C.erase a) z := by
  classical
  have h := Finset.image_erase (vertex_injective (κ := κ) z) C a
  convert h.symm using 1 <;> ext x <;> simp only [pf, P1FCP.vtxL, P1FCP.mem_image_any, Finset.mem_erase]

private theorem sgn_pf (ρ : Λ → ℕ) (C : Finset Λ) (z : W) (a : Λ) :
    sgnV ρ (pf κ C z) (P1FCP.vtxL cs κ z a) = (-1 : ℚ) ^ (C.filter fun b => ρ b < ρ a).card := by
  classical
  unfold sgnV
  have he : ((pf κ C z).filter fun y => ρ (labV y) < ρ (labV (P1FCP.vtxL cs κ z a))) =
      (C.filter fun b => ρ b < ρ a).image (P1FCP.vtxL cs κ z) := by
    ext y
    simp only [pf, Finset.mem_filter, P1FCP.mem_image_any]
    change (∃ b ∈ C, P1FCP.vtxL cs κ z b = y) ∧ ρ (labV y) < ρ a ↔ _
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, ⟨hb, h⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, h⟩
  rw [he, Finset.card_image_of_injective _ (vertex_injective z)]

private def Admissible (ρ : Λ → ℕ) (family : Finset Λ → Prop) : Prop :=
  (∀ C, family C → IsCl κ m C) ∧
    ∀ C f, family C → f ⊆ C → ∃ A, family A ∧ IsFirst κ m ρ A f

variable [DecidableEq B]

private theorem full_admissible (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) : Admissible (κ := κ) (m := m) ρ (IsCl κ m) := by
  refine ⟨fun _ h => h, ?_⟩
  intro C f hC hf
  obtain ⟨A, hA⟩ := HXP1T51BAux.first_cluster κ hirr hm hρ (P1FCP.gammaP_sub κ m hC.1 hf)
  exact ⟨A, hA.1, hA⟩

private theorem positive_admissible (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (P1T51B.swapC κ) m ρ) :
    Admissible (κ := P1T51B.swapC κ) (m := m) ρ (Fam κ m) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro C ⟨A, ⟨hA, _⟩, rfl⟩
    have h := (HXP1T51BAux.halfStep_cluster_iff κ hm (HXP1T51BAux.P1MIN3.cl_sub_labels hA)).2 hA
    convert h using 2
  · rintro C f ⟨A, ⟨hA, hpos⟩, rfl⟩ hf
    let g := A.filter fun a => P1T51B.H κ m a ∈ f
    have hg : g ⊆ A := Finset.filter_subset _ _
    have he : g.image (P1T51B.H κ m) = f := by
      ext a
      constructor
      · intro ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hb).2
      · intro ha
        obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp (hf ha)
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩, rfl⟩
    obtain ⟨D, hD, hpD, _, hfirst⟩ := HXP1T51BAux.firstPositiveLift κ hirr hm hρ
      (P1FCP.gammaP_sub κ m hA.1 hg) (fun a ha => hpos a (hg ha))
    refine ⟨D.image (P1T51B.H κ m), ⟨D, ⟨hD, hpD⟩, ?_⟩, ?_⟩
    · ext x
      simp only [P1FCP.mem_image_any]
    · rw [← he]
      convert hfirst using 2

private theorem earlier_from_D {ρ : Λ → ℕ} {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) {C : Finset Λ}
    (hC : family C) {a : Λ} (ha : a ∈ Dset κ m ρ C) :
    ∃ A, family A ∧ lexLt ρ A C ∧ C.erase a ⊆ A := by
  classical
  obtain ⟨_, A₀, hA₀, hf₀, hlt₀⟩ := (P1FCP.mem_filter_any.mp ha)
  obtain ⟨A, hA, hfirst⟩ := hfamily.2 C (C.erase a) hC (Finset.erase_subset _ _)
  have hne : C ≠ A := by
    intro heq
    subst A
    have hn : A₀ ≠ C := fun e => HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ (e ▸ hlt₀) (e ▸ hlt₀)
    apply HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlt₀ (hfirst.2.2 A₀ hA₀ ?_ hn)
    intro b hb
    apply hf₀
    simpa only [Finset.mem_erase] using hb
  exact ⟨A, hA, hfirst.2.2 C (hfamily.1 C hC) (Finset.erase_subset _ _) hne, hfirst.2.1⟩

private theorem D_subset {ρ : Λ → ℕ} {C : Finset Λ} : Dset κ m ρ C ⊆ C := by
  classical
  exact Finset.filter_subset _ _

local notation "G" => P1C53B.WF cs κ

private theorem wf_cluster (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {C : Finset Λ} (hC : IsCl κ m C)
    {z : W} (hz : z ∈ G C) : z = 1 := by
  have h := HXP1BLKAux.cor32g B W M cs hirr κ m hm ρ hρ C C hC D_subset (Finset.Subset.refl _)
  have hz' : z ∈ (P1BLK.stdPar cs κ C (C \ C) : Set W) := h ▸ hz
  simpa [P1BLK.stdPar] using hz'

private theorem pf_facet_injective (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {C : Finset Λ} (hC : IsCl κ m C) :
    Function.Injective (pf κ C) := by
  intro x y he
  exact inv_mul_eq_one.mp (wf_cluster hirr hm hρ hC (pf_le.mp (le_of_eq he)).2)

private theorem free_reflection (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {C : Finset Λ}
    (hC : IsCl κ m C) {a : Λ} (ha : a ∈ C) (hf : a ∉ Dset κ m ρ C) :
    ∃ r : W, r ∈ G (C.erase a) ∧ ε r = -1 ∧ r * r = 1 ∧
      ∀ v, v ∈ G (C.erase a) → v = 1 ∨ v = r := by
  classical
  let f := C.erase a
  let root := wallR cs (lamL κ) C a
  let r := rootRefl cs root
  have hD : Dset κ m ρ C ⊆ f :=
    fun b hb => Finset.mem_erase.mpr ⟨fun e => hf (e ▸ hb), D_subset hb⟩
  have hmiss : C \ f = {a} := by
    ext b
    simp only [f, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    by_cases e : b = a <;> simp [e, ha]
  have hroot : root ∈ roots cs := by
    have hd := (HXP1T51BAux.P1MIN5.minimal_cluster_data hirr κ hm hρ hC
      (Finset.erase_subset a C) (P1F3R.minimal_of_D κ m ρ hρ C f hC hD)).2.2.1
    exact (hd a (by rw [hmiss]; simp)).1.1
  have hlen : F16.CoxeterMatrix.geometricForm M root root = 1 := by
    obtain ⟨w, i, he⟩ := hroot
    rw [← he, geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  have href : ∀ v, P1BLK.IsReflIn cs root v ↔ v = r := by
    intro v
    constructor
    · intro hv
      apply geometricRepresentation_injective cs
      apply LinearMap.ext
      intro x
      rw [hv x, hlen, div_one, F44.Vert.rootRefl_apply cs hroot]
    · rintro rfl x
      rw [hlen, div_one]
      exact F44.Vert.rootRefl_apply cs hroot x
  have hwf := HXP1BLKAux.cor32g B W M cs hirr κ m hm ρ hρ C f hC hD (Finset.erase_subset a C)
  rw [hmiss] at hwf
  have hgen : {v : W | ∃ b ∈ ({a} : Finset Λ), P1BLK.IsReflIn cs (wallR cs (lamL κ) C b) v} =
      {r} := by
    ext v
    simp [root, href]
  unfold P1BLK.stdPar at hwf
  rw [hgen] at hwf
  have hr2 : r * r = 1 := F44.Vert.rootRefl_mul_self cs hroot
  have hdet : ε r = -1 := by
    obtain ⟨w, i, he⟩ := hroot
    have hex : ∃ t : W, IsRootReflection cs root t := ⟨w * cs.simple i * w⁻¹, w, i, he, rfl⟩
    obtain ⟨v, j, _, hj⟩ := Classical.epsilon_spec hex
    change r = v * cs.simple j * v⁻¹ at hj
    rw [hj]
    exact det_conj_simple v j
  refine ⟨r, ?_, hdet, hr2, ?_⟩
  · change r ∈ (G f : Set W)
    rw [hwf]
    exact Subgroup.subset_closure (Set.mem_singleton r)
  · intro v hv
    change v ∈ (G f : Set W) at hv
    rw [hwf] at hv
    have hinv : r⁻¹ = r := by
      calc
        r⁻¹ = r⁻¹ * (r * r) := by rw [hr2, mul_one]
        _ = r := inv_mul_cancel_left r r
    induction hv using Subgroup.closure_induction with
    | mem v hv => exact Or.inr hv
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy => rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hr2]
    | inv x _ hx => rcases hx with rfl | rfl <;> simp [hinv]

private def coset (f : Finset Λ) (u : W) : Finset W := by
  classical
  exact (G f).image (fun v => u * v)

private theorem coset_mem {f : Finset Λ} {u z : W} :
    z ∈ coset (κ := κ) f u ↔ u⁻¹ * z ∈ G f := by
  classical
  rw [coset, P1FCP.mem_image_any]
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa using hv
  · intro hz
    exact ⟨u⁻¹ * z, hz, by simp⟩

private theorem aB_support {ρ : Λ → ℕ} {C : Finset Λ} {u : W} {S : Face}
    (h : aB cs κ m ρ C u S ≠ 0) : ∃ z ∈ coset (κ := κ) (Dset κ m ρ C) u, S = pf κ C z := by
  classical
  by_contra! hn
  apply h
  unfold aB
  exact Finset.sum_eq_zero fun z hz => if_neg (hn z hz)

open Classical in
private theorem aB_sum (ρ : Λ → ℕ) (C : Finset Λ) (u : W) (S : Face) :
    aB cs κ m ρ C u S = ∑ z ∈ coset (κ := κ) (Dset κ m ρ C) u,
      if S = pf κ C z then ε z else 0 := by
  classical
  unfold aB coset
  apply Finset.sum_congr
  · ext z
    simp only [P1FCP.mem_image_any]
  · intro z _
    by_cases h : S = pf κ C z <;> simp [h]

open Classical in
private theorem aB_on_facet (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {C : Finset Λ} (hC : IsCl κ m C) (u z : W) :
    aB cs κ m ρ C u (pf κ C z) =
      if u⁻¹ * z ∈ G (Dset κ m ρ C) then ε z else 0 := by
  classical
  rw [aB_sum]
  simp only [(pf_facet_injective hirr hm hρ hC).eq_iff, eq_comm (a := z)]
  simp [coset_mem]

private theorem act_aB (ρ : Λ → ℕ) (C : Finset Λ) (u w : W) :
    actCh cs w (aB cs κ m ρ C u) = ε w • aB cs κ m ρ C (w * u) := by
  classical
  funext S
  simp only [act_apply, Pi.smul_apply, smul_eq_mul, aB_sum]
  have reindex (v : W) : (∑ z ∈ coset (κ := κ) (Dset κ m ρ C) v,
      if S = pf κ C z then ε z else 0) =
      ∑ t ∈ G (Dset κ m ρ C), if S = pf κ C (v * t) then ε (v * t) else 0 := by
    unfold coset
    exact Finset.sum_image fun x _ y _ e => mul_left_cancel e
  rw [reindex, Finset.mul_sum]
  unfold coset
  rw [Finset.sum_image (fun x _ y _ e => mul_left_cancel e)]
  apply Finset.sum_congr rfl
  intro t _
  have he : S.image (P1FCP.tk cs w⁻¹) = pf κ C (u * t) ↔ S = pf κ C ((w * u) * t) := by
    have hback : (pf κ C (w * (u * t))).image (P1FCP.tk cs w⁻¹) = pf κ C (u * t) := by
      rw [← P1FCP.pf_mul, inv_mul_cancel_left]
    rw [mul_assoc, ← hback]
    exact (Finset.image_injective (P1FCP.tk_inj cs w⁻¹)).eq_iff
  by_cases h : S = pf κ C ((w * u) * t)
  · simp only [if_pos h, if_pos (he.mpr h)]
    rw [mul_assoc, det_mul w (u * t), ← mul_assoc, sign_sq, one_mul]
  · simp only [if_neg h, if_neg (mt he.mp h), mul_zero]

private def boundary (ρ : Λ → ℕ) : Chain →ₗ[ℚ] Chain where
  toFun := bdCh cs κ m ρ
  map_add' x y := by
    classical
    funext T
    simp only [bdCh, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  map_smul' q x := by
    classical
    funext T
    simp only [bdCh, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring

private def atom (S : Face) : Chain := fun T => if T = S then 1 else 0

private theorem boundary_atom (ρ : Λ → ℕ) {S : Face} (hS : S ∈ cpfL cs κ m) (T : Face) :
    bdCh cs κ m ρ (atom S) T = ∑ x ∈ S, if S.erase x = T then sgnV ρ S x else 0 := by
  classical
  unfold bdCh
  rw [Finset.sum_eq_single_of_mem S hS]
  · apply Finset.sum_congr rfl
    intro x _
    simp only [atom, ite_self, if_pos rfl, mul_one]
    congr 1
    · apply congrArg (fun U : Face => U = T)
      ext y
      simp only [Finset.mem_erase]
    · simp
  · intro U _ hU
    simp [atom, hU]

private theorem boundary_aB (ρ : Λ → ℕ) {C : Finset Λ} (hC : IsCl κ m C) (u : W) (T : Face) :
    bdCh cs κ m ρ (aB cs κ m ρ C u) T =
      ∑ a ∈ C, ∑ z ∈ coset (κ := κ) (Dset κ m ρ C) u,
        if pf κ (C.erase a) z = T then (-1 : ℚ) ^ (C.filter fun b => ρ b < ρ a).card * ε z else 0 := by
  classical
  let s := coset (κ := κ) (Dset κ m ρ C) u
  have he : aB cs κ m ρ C u = ∑ z ∈ s, ε z • atom (pf κ C z) := by
    funext U
    simp only [aB, s, coset, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atom]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp
  rw [he]
  change (boundary (κ := κ) (m := m) ρ (∑ z ∈ s, ε z • atom (pf κ C z))) T = _
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  change ε z * bdCh cs κ m ρ (atom (pf κ C z)) T = _
  rw [boundary_atom ρ (pf_mem hC.1 z), Finset.mul_sum]
  have hpf : pf κ C z = C.image (P1FCP.vtxL cs κ z) := rfl
  rw [hpf, Finset.sum_image (fun x _ y _ e => vertex_injective z e)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← hpf]
  simp only [erase_pf, sgn_pf, mul_ite, mul_zero]
  rw [mul_comm (ε z)]
  congr 1
  apply congrArg (fun f : Finset Λ => pf κ f z = T)
  ext b
  simp only [Finset.mem_erase]

theorem relative_boundary (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) : REL712 cs κ m ρ family := by
  classical
  intro C u hC
  refine ⟨?_, act_aB ρ C u⟩
  intro T hT
  by_contra! ht
  apply hT
  rw [boundary_aB ρ (hfamily.1 C hC)]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hd : a ∈ Dset κ m ρ C
  · obtain ⟨A, hA, hlt, hf⟩ := earlier_from_D hfamily hC hd
    apply Finset.sum_eq_zero
    intro z _
    split_ifs with e
    · exact (ht (pf κ A z) ⟨A, z, hA, hlt, rfl⟩ (e ▸ (P1FCP.pf_sub_iff κ _ _ z).2 hf)).elim
    · rfl
  · obtain ⟨r, hr, hsign, hr2, _⟩ := free_reflection hirr hm hρ (hfamily.1 C hC) ha hd
    have hne : r ≠ 1 := by
      intro e
      have hh := hsign
      rw [e] at hh
      norm_num at hh
    have hsub : Dset κ m ρ C ⊆ C.erase a := fun b hb => Finset.mem_erase.mpr
      ⟨fun e => hd (e ▸ hb), D_subset hb⟩
    have hrD := wf_mono hsub hr
    refine Finset.sum_involution (fun z _ => z * r) ?_ ?_ ?_ ?_
    · intro z _
      simp only [pf_mul_right hr z, det_mul, hsign]
      by_cases h : pf κ (C.erase a) z = T <;> simp [h]
    · intro z _ _ e
      apply hne
      exact mul_left_cancel (e.trans (mul_one z).symm)
    · intro z hz
      apply coset_mem.mpr
      rw [← mul_assoc]
      exact wf_mul (coset_mem.mp hz) hrD
    · intro z _
      simp [mul_assoc, hr2]

private def incidence (ρ : Λ → ℕ) (S T : Face) : ℚ :=
  ∑ x ∈ S, if S.erase x = T then sgnV ρ S x else 0

private theorem incidence_erase (ρ : Λ → ℕ) {S : Face} {x : FussVtx B} (hx : x ∈ S) :
    incidence ρ S (S.erase x) = sgnV ρ S x := by
  unfold incidence
  rw [Finset.sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hn
    exact if_neg (fun h => hn (S.erase_injOn hy hx h))

private theorem incidence_witness (ρ : Λ → ℕ) {S T : Face} (h : incidence ρ S T ≠ 0) :
    ∃ x ∈ S, S.erase x = T := by
  by_contra! hn
  exact h (Finset.sum_eq_zero fun x hx => if_neg (hn x hx))

private theorem boundary_incidence (ρ : Λ → ℕ) (z : Chain) (T : Face) :
    bdCh cs κ m ρ z T = ∑ S ∈ cpfL cs κ m, incidence ρ S T * z S := by
  classical
  unfold bdCh
  apply Finset.sum_congr rfl
  intro S _
  rw [incidence, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul, zero_mul]
  congr 1
  apply congrArg (fun U : Face => U = T)
  ext y
  simp only [Finset.mem_erase]

private theorem boundary_restrict (ρ : Λ → ℕ) (z : Chain) {s : Finset Face}
    (hs : s ⊆ cpfL cs κ m) (hz : ∀ S, z S ≠ 0 → S ∈ s) (T : Face) :
    bdCh cs κ m ρ z T = ∑ S ∈ s, incidence ρ S T * z S := by
  rw [boundary_incidence]
  symm
  apply Finset.sum_subset hs
  intro S _ hn
  simp [not_ne_iff.mp (mt (hz S) hn)]

private theorem boundary_atom_eq (ρ : Λ → ℕ) {S : Face} (hS : S ∈ cpfL cs κ m) (T : Face) :
    bdCh cs κ m ρ (atom S) T = incidence ρ S T := boundary_atom ρ hS T

private theorem incidence_sign_swap (ρ : Λ → ℕ) {S : Face} {x y : FussVtx B}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : ρ (labV x) ≠ ρ (labV y)) :
    sgnV ρ (S.erase x) y * sgnV ρ S x = -(sgnV ρ (S.erase y) x * sgnV ρ S y) := by
  classical
  have erase_lt {a b : FussVtx B} (ha : a ∈ S) (h : ρ (labV a) < ρ (labV b)) :
      ((S.erase a).filter fun t => ρ (labV t) < ρ (labV b)).card + 1 =
        (S.filter fun t => ρ (labV t) < ρ (labV b)).card := by
    rw [Finset.filter_erase]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, h⟩)
  have erase_ge {a b : FussVtx B} (h : ¬ ρ (labV a) < ρ (labV b)) :
      ((S.erase a).filter fun t => ρ (labV t) < ρ (labV b)).card =
        (S.filter fun t => ρ (labV t) < ρ (labV b)).card := by
    have ha : a ∉ S.filter (fun t => ρ (labV t) < ρ (labV b)) :=
      fun he => h (Finset.mem_filter.mp he).2
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem ha]
  unfold sgnV
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [erase_ge (not_lt_of_ge h.le), ← erase_lt hx h, pow_succ]
    ring
  · rw [erase_ge (not_lt_of_ge h.le), ← erase_lt hy h, pow_succ]
    ring

private theorem rank_inj {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {S : Face}
    (hS : S ∈ cpfL cs κ m) : Set.InjOn (fun x => ρ (labV x)) (S : Set (FussVtx B)) := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true] at hS
  obtain ⟨⟨f, z⟩, hf, rfl⟩ := hS
  have hfl : f ⊆ labelsM cs m := by
    unfold gammaP at hf
    exact Finset.mem_powerset.mp (P1FCP.mem_filter_any.mp hf).1
  intro x hx y hy e
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hx
  obtain ⟨b, hb, rfl⟩ := P1FCP.mem_image_any.mp hy
  have he : a = b := hρ.1 (hfl ha) (hfl hb) e
  rw [he]

private theorem boundary_square_atom {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {S : Face}
    (hS : S ∈ cpfL cs κ m) :
    bdCh cs κ m ρ (bdCh cs κ m ρ (atom S)) = 0 := by
  classical
  funext T
  let faces := S.image S.erase
  have hfaces : faces ⊆ cpfL cs κ m := by
    intro U hU
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU
    exact (P1FCP.cpfL_isComplex cs κ m).2 S hS _ (Finset.erase_subset _ _)
  rw [boundary_restrict ρ _ hfaces]
  · unfold faces
    rw [Finset.sum_image (fun x hx y hy h => S.erase_injOn hx hy h)]
    simp only [boundary_atom_eq ρ hS, Pi.zero_apply]
    have hrow (x : FussVtx B) (hx : x ∈ S) :
        incidence ρ (S.erase x) T * incidence ρ S (S.erase x) =
          ∑ y ∈ S, if y ≠ x ∧ (S.erase x).erase y = T
            then sgnV ρ (S.erase x) y * sgnV ρ S x else 0 := by
      rw [incidence_erase ρ hx, incidence, Finset.sum_mul]
      let f (y : FussVtx B) := if y ≠ x ∧ (S.erase x).erase y = T
        then sgnV ρ (S.erase x) y * sgnV ρ S x else 0
      change _ = ∑ y ∈ S, f y
      rw [← Finset.sum_erase_add S f hx]
      simp only [f, ne_eq, not_true_eq_false, false_and, if_false, add_zero]
      apply Finset.sum_congr rfl
      intro y hy
      have hn := (Finset.mem_erase.mp hy).1
      by_cases h : (S.erase x).erase y = T <;> simp [h, hn]
    rw [Finset.sum_congr rfl hrow]
    let term (p : FussVtx B × FussVtx B) :=
      if p.2 ≠ p.1 ∧ (S.erase p.1).erase p.2 = T
        then sgnV ρ (S.erase p.1) p.2 * sgnV ρ S p.1 else 0
    change (∑ x ∈ S, ∑ y ∈ S, term (x, y)) = 0
    rw [← Finset.sum_product]
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      by_cases he : x = y
      · subst y
        simp [term]
      · have hh : ρ (labV x) ≠ ρ (labV y) := fun e => he (rank_inj hρ hS hx hy e)
        have hswap := incidence_sign_swap ρ hx hy hh
        by_cases ht : (S.erase x).erase y = T
        · have ht' : (S.erase y).erase x = T := Finset.erase_right_comm.trans ht
          simp [term, he, Ne.symm he, ht, ht', hswap]
        · have ht' : (S.erase y).erase x ≠ T := fun e => ht (Finset.erase_right_comm.trans e)
          simp [term, he, Ne.symm he, ht, ht']
    · rintro ⟨x, y⟩ _ hn eq
      obtain rfl : y = x := congrArg Prod.fst eq
      exact hn (by simp [term])
    · rintro ⟨x, y⟩ hp
      exact Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
    · rintro ⟨x, y⟩ _
      rfl
  · intro U h
    rw [boundary_atom_eq ρ hS] at h
    obtain ⟨x, hx, rfl⟩ := incidence_witness ρ h
    exact Finset.mem_image_of_mem _ hx

private theorem boundary_square {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) (z : Chain) :
    bdCh cs κ m ρ (bdCh cs κ m ρ z) = 0 := by
  classical
  let K := cpfL cs κ m
  let d := boundary (κ := κ) (m := m) ρ
  have he : d z = ∑ S ∈ K, z S • d (atom S) := by
    funext T
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change bdCh cs κ m ρ z T = ∑ S ∈ K, z S * bdCh cs κ m ρ (atom S) T
    rw [boundary_incidence]
    apply Finset.sum_congr rfl
    intro S hS
    rw [boundary_atom_eq ρ hS, mul_comm]
  change d (d z) = 0
  rw [he, map_sum]
  apply Finset.sum_eq_zero
  intro S hS
  rw [map_smul]
  change z S • bdCh cs κ m ρ (bdCh cs κ m ρ (atom S)) = 0
  rw [boundary_square_atom hρ hS, smul_zero]

private theorem lex_self (ρ : Λ → ℕ) (C : Finset Λ) : ¬ lexLt ρ C C :=
  fun h => HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ h h

private theorem lex_trans {ρ : Λ → ℕ} {A C D : Finset Λ}
    (h : lexLt ρ A C) (g : lexLt ρ C D) : lexLt ρ A D := by
  unfold lexLt at *
  exact List.lex_lt.mpr ((List.lex_lt.mp h).trans (List.lex_lt.mp g))

private theorem prefix_intervals (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) (C : Finset Λ)
    (hK : ∃ S, S ∈ facBefore κ ρ family C)
    (K : Finset Face)
    (memK : ∀ S, S ∈ K ↔ ∃ U ∈ facBefore κ ρ family C, S ⊆ U) :
    SHL.IvShell K (Fintype.card B) := by
  classical
  let Γ := (gammaP κ m).filter fun A => family A ∧ lexLt ρ A C
  have memΓ (A : Finset Λ) : A ∈ Γ ↔ family A ∧ lexLt ρ A C := by
    simp only [Γ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hfamily.1 A h.1).1, h⟩⟩
  letI : Fintype W := Fintype.ofFinite W
  let I := (↥Γ) × W
  let F (p : I) := pf κ p.1.1 p.2
  let R (p : I) := pf κ (Tset cs κ m ρ p.1.1 p.2) p.2
  let key (p : I) : List ℕ ×ₗ ℕ := toLex ((p.1.1.image ρ).sort (· ≤ ·), cs.length p.2)
  have inK (S : Face) : S ∈ K ↔ ∃ p : I, S ⊆ F p := by
    rw [memK]
    constructor
    · rintro ⟨_, ⟨A, z, hA, hlt, rfl⟩, hS⟩
      exact ⟨(⟨A, (memΓ A).2 ⟨hA, hlt⟩⟩, z), hS⟩
    · rintro ⟨p, hp⟩
      have h := (memΓ p.1.1).1 p.1.2
      exact ⟨F p, ⟨p.1.1, p.2, h.1, h.2, rfl⟩, hp⟩
  have complex : IsComplex K := by
    obtain ⟨S, hS⟩ := hK
    exact ⟨(memK ∅).2 ⟨S, hS, Finset.empty_subset _⟩, fun S hS T hTS => by
      obtain ⟨U, hU, hSU⟩ := (memK S).1 hS
      exact (memK T).2 ⟨U, hU, hTS.trans hSU⟩⟩
  have cl (p : I) : IsCl κ m p.1.1 := hfamily.1 _ ((memΓ _).1 p.1.2).1
  have lex_key {p q : I} (h : lexLt ρ p.1.1 q.1.1) : key p < key q :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (List.lex_lt.1 h))
  have len_key {p q : I} (hC : p.1.1 = q.1.1) (h : cs.length p.2 < cs.length q.2) :
      key p < key q :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hC], h⟩)
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs κ hirr
  apply P1MK.shell_of_key K complex _ F R key
  · exact fun p => (P1FCP.pf_card κ _ _).trans (cl p).2
  · exact fun p => (inK _).2 ⟨p, Finset.Subset.rfl⟩
  · exact fun p => (P1FCP.pf_sub_iff κ _ _ _).2 (P1FCP.Tset_sub cs κ m ρ _ _)
  · exact fun S => (inK S).1
  · intro p S hS hR
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ _ _ S hS
    have hp := (memΓ _).1 p.1.2
    obtain ⟨A, hA, hfirst⟩ := hfamily.2 _ f hp.1 hf
    by_cases e : p.1.1 = A
    · have hneg : ¬ ∀ r ∈ PhiP cs κ f, σ p.2 r ∈ positiveRoots cs := by
        intro hpos
        apply hR
        exact (P1FCP.pf_sub_iff κ _ _ _).2
          ((HXP1T51BAux.restriction_criterion κ hirr hm hρ (cl p) hf p.2).1 ⟨e.symm ▸ hfirst, hpos⟩)
      push Not at hneg
      obtain ⟨r, hr, hn⟩ := hneg
      let q : I := (p.1, p.2 * rootRefl cs r)
      refine ⟨q, len_key rfl (HXFUSS.shorter Q p.2 hr.1 hn), ?_⟩
      apply (HXP1T51BAux.P1MIN3.pf_sub_iff2 κ _ _ _ _).2
      refine ⟨hf, fun a ha => ?_⟩
      change HXRF.grp Q (p.2 * rootRefl cs r) (lamL κ a) = HXRF.grp Q p.2 (lamL κ a)
      rw [HXFUSS.grp_mul Q, HXFUSS.refl_fix Q hr.1 (hr.2 a ha)]
    · have hlt := hfirst.2.2 _ (cl p) hf e
      let q : I := (⟨A, (memΓ A).2 ⟨hA, lex_trans hlt hp.2⟩⟩, p.2)
      exact ⟨q, lex_key hlt, (P1FCP.pf_sub_iff κ _ _ _).2 hfirst.2.1⟩
  · intro p S hS hR q hq
    obtain ⟨f, hf, rfl⟩ := P1FCP.sub_pf κ _ _ S hS
    have ht := (P1FCP.pf_sub_iff κ _ _ _).1 hR
    obtain ⟨hfirst, hpos⟩ := (HXP1T51BAux.restriction_criterion κ hirr hm hρ (cl p) hf p.2).2 ht
    obtain ⟨hfq, hagree⟩ := (HXP1T51BAux.P1MIN3.pf_sub_iff2 κ _ _ _ _).1 hq
    by_cases e : p.1.1 = q.1.1
    · have hsheet := HXFUSS.coset_min Q ((lamL κ) '' (↑f : Set Λ)) p.2
        (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩)
        q.2 (by rintro x ⟨a, ha, rfl⟩; exact hagree a ha)
      rcases hsheet with h | h
      · exact Or.inl (Prod.ext (Subtype.ext e.symm) h)
      · exact Or.inr (len_key e h)
    · exact Or.inr (lex_key (hfirst.2.2 _ (cl q) hfq (Ne.symm e)))

private theorem erase_pair (S : Face) (a b : FussVtx B) :
    (S.erase a).erase b = (S.erase b).erase a := by
  ext x
  simp only [Finset.mem_erase]
  tauto

private theorem erase_contains {S : Face} {R : Face} {x : FussVtx B}
    (hR : R ⊆ S) (hx : x ∉ R) : R ⊆ S.erase x :=
  fun a ha => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ ha), hR ha⟩

private theorem shell_fill {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ)
    {N n : ℕ} (F R : ℕ → Face)
    (hF : ∀ i < N, F i ∈ cpfL cs κ m)
    (hcard : ∀ i < N, (F i).card = n)
    (hrows : ∀ i < N, ∀ S, S ⊆ F i →
      ((∀ j < i, ¬ S ⊆ F j) ↔ R i ⊆ S)) :
    ∀ k ≤ N, ∀ z : Chain,
      (∀ S, z S ≠ 0 → S.card + 1 = n ∧ ∃ i < k, S ⊆ F i) →
      bdCh cs κ m ρ z = 0 →
      ∃ d : Chain, (∀ S, d S ≠ 0 → ∃ i < k, S = F i) ∧ bdCh cs κ m ρ d = z := by
  classical
  let dmap := boundary (κ := κ) (m := m) ρ
  intro k
  induction k with
  | zero =>
    intro _ z hz _
    have e : z = 0 := by
      funext S
      by_contra h
      obtain ⟨_, i, hi, _⟩ := hz S h
      omega
    subst z
    exact ⟨0, by simp, dmap.map_zero⟩
  | succ k ih =>
    intro hk z hz hdz
    have hkN : k < N := by omega
    let S := F k
    have hS := hF k hkN
    have cardS : S.card = n := hcard k hkN
    let New := fun x : FussVtx B => x ∈ S ∧ R k ⊆ S.erase x
    by_cases hnew : ∃ x, New x
    · obtain ⟨x, hx, hRx⟩ := hnew
      let q := sgnV ρ S x * z (S.erase x)
      have signs (a : FussVtx B) : sgnV ρ S a * sgnV ρ S a = 1 := sign_sq _
      have row (y : FussVtx B) (hy : y ∈ S) (hRy : R k ⊆ S.erase y) :
          z (S.erase y) = q * sgnV ρ S y := by
        by_cases he : y = x
        · subst y
          change z (S.erase x) = (sgnV ρ S x * z (S.erase x)) * sgnV ρ S x
          rw [mul_right_comm, signs, one_mul]
        have hxy : x ∉ R k := fun h => Finset.notMem_erase _ _ (hRx h)
        let T := (S.erase x).erase y
        have hRT : R k ⊆ T := erase_contains hRx (fun h => Finset.notMem_erase _ _ (hRy h))
        have htS : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hold := (hrows k hkN T htS).2 hRT
        have hmem : S.erase x ∈ cpfL cs κ m ∧ S.erase y ∈ cpfL cs κ m :=
          ⟨(P1FCP.cpfL_isComplex cs κ m).2 S hS _ (Finset.erase_subset _ _),
            (P1FCP.cpfL_isComplex cs κ m).2 S hS _ (Finset.erase_subset _ _)⟩
        have hpair : {S.erase x, S.erase y} ⊆ cpfL cs κ m := by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hmem
        have hf (U : Face) (hU : U ∉ ({S.erase x, S.erase y} : Finset Face)) :
            incidence ρ U T * z U = 0 := by
          by_contra hn
          obtain ⟨hcU, j, hj, hsub⟩ := hz U (right_ne_zero_of_mul hn)
          obtain ⟨a, ha, ea⟩ := incidence_witness ρ (left_ne_zero_of_mul hn)
          have hTU : T ⊆ U := ea ▸ Finset.erase_subset _ _
          have hjk : j = k := by
            by_contra hne
            exact hold j (by omega) (hTU.trans hsub)
          subst j
          have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun e => by rw [e, cardS] at hcU; omega⟩
          obtain ⟨b, hbS, hbU⟩ := Finset.exists_of_ssubset hproper
          have hu : U = S.erase b := Finset.eq_of_subset_of_card_le
            (fun a ha => Finset.mem_erase.mpr ⟨fun e => hbU (e ▸ ha), hsub ha⟩)
            (by have hb := Finset.card_erase_add_one hbS; omega)
          have hbT : b ∉ T := fun hb => hbU (hTU hb)
          have hbxy : b = x ∨ b = y := by
            by_contra! hh
            exact hbT (Finset.mem_erase.mpr ⟨hh.2, Finset.mem_erase.mpr ⟨hh.1, hbS⟩⟩)
          rcases hbxy with rfl | rfl <;> exact hU (by simp [hu])
        have hbd := congrFun hdz T
        rw [boundary_incidence, ← Finset.sum_subset hpair (fun U _ hU => hf U hU)] at hbd
        have hyx : S.erase x ≠ S.erase y := fun h => he (S.erase_injOn hx hy h).symm
        rw [Finset.sum_insert (by simpa using hyx), Finset.sum_singleton] at hbd
        have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨he, hy⟩
        have hx' : x ∈ S.erase y := Finset.mem_erase.mpr ⟨Ne.symm he, hx⟩
        have heT : (S.erase y).erase x = T := erase_pair S y x
        change incidence ρ (S.erase x) T * z (S.erase x) +
          incidence ρ (S.erase y) T * z (S.erase y) = 0 at hbd
        rw [show incidence ρ (S.erase x) T = sgnV ρ (S.erase x) y from incidence_erase ρ hy',
          show incidence ρ (S.erase y) T = sgnV ρ (S.erase y) x from heT ▸ incidence_erase ρ hx'] at hbd
        have hsw := incidence_sign_swap ρ hx hy (fun h => he ((rank_inj hρ hS hx hy h).symm))
        have hsne : sgnV ρ (S.erase y) x ≠ 0 := pow_ne_zero _ (by norm_num)
        apply mul_left_cancel₀ hsne
        calc
          _ = -(sgnV ρ (S.erase x) y * z (S.erase x)) := by linarith
          _ = sgnV ρ (S.erase y) x * (q * sgnV ρ S y) := by
            dsimp [q]
            linear_combination
              -(sgnV ρ S x * z (S.erase x)) * hsw +
              (sgnV ρ (S.erase x) y * z (S.erase x)) * signs x
      let v := q • atom S
      let z' := z - dmap v
      have hdz' : bdCh cs κ m ρ z' = 0 := by
        change dmap (z - dmap (q • atom S)) = 0
        rw [map_sub, map_smul, map_smul]
        change bdCh cs κ m ρ z - q • bdCh cs κ m ρ (bdCh cs κ m ρ (atom S)) = 0
        rw [hdz, boundary_square_atom hρ hS, smul_zero, sub_zero]
      have hsupp : ∀ U, z' U ≠ 0 → U.card + 1 = n ∧ ∃ i < k, U ⊆ F i := by
        intro U hU
        have hv : (dmap v) U = q * incidence ρ S U := by
          change dmap (q • atom S) U = _
          rw [map_smul]
          exact congrArg (q * ·) (boundary_atom_eq ρ hS U)
        have hor : z U ≠ 0 ∨ incidence ρ S U ≠ 0 := by
          by_contra! hn
          exact hU (by change z U - (dmap v) U = 0; simp [hv, hn.1, hn.2])
        obtain ⟨hcardU, j, hj, hsub⟩ :
            U.card + 1 = n ∧ ∃ j < k + 1, U ⊆ F j := by
          rcases hor with h | h
          · exact hz U h
          · obtain ⟨a, ha, rfl⟩ := incidence_witness ρ h
            exact ⟨(Finset.card_erase_add_one ha).trans cardS, k, by omega, Finset.erase_subset _ _⟩
        refine ⟨hcardU, ?_⟩
        by_cases h : j < k
        · exact ⟨j, h, hsub⟩
        have ej : j = k := by omega
        subst j
        by_contra! hh
        have hRU := (hrows k hkN U hsub).1 hh
        have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun e => by rw [e, cardS] at hcardU; omega⟩
        obtain ⟨a, haS, haU⟩ := Finset.exists_of_ssubset hproper
        have he : U = S.erase a := Finset.eq_of_subset_of_card_le
          (fun b hb => Finset.mem_erase.mpr ⟨fun e => haU (e ▸ hb), hsub hb⟩)
          (by have ha := Finset.card_erase_add_one haS; omega)
        subst U
        apply hU
        change z (S.erase a) - (dmap v) (S.erase a) = 0
        rw [hv, incidence_erase ρ haS, row a haS hRU, sub_self]
      obtain ⟨a, ha, hda⟩ := ih (by omega) z' hsupp hdz'
      refine ⟨a + v, ?_, ?_⟩
      · intro U hU
        by_cases eU : U = S
        · exact ⟨k, by omega, eU⟩
        have h : a U ≠ 0 := by simpa [v, atom, eU] using hU
        obtain ⟨j, hj, hUj⟩ := ha U h
        exact ⟨j, by omega, hUj⟩
      · change dmap (a + v) = z
        rw [map_add, show dmap a = z' from hda, sub_add_cancel]
    · have hz' (U : Face) (hU : z U ≠ 0) : U.card + 1 = n ∧ ∃ i < k, U ⊆ F i := by
        obtain ⟨hcardU, i, hi, hsub⟩ := hz U hU
        refine ⟨hcardU, ?_⟩
        by_cases h : i < k
        · exact ⟨i, h, hsub⟩
        have ei : i = k := by omega
        subst i
        by_contra! hh
        have hRU := (hrows k hkN U hsub).1 hh
        have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun e => by rw [e, cardS] at hcardU; omega⟩
        obtain ⟨a, haS, haU⟩ := Finset.exists_of_ssubset hproper
        exact hnew ⟨a, haS, hRU.trans fun b hb => Finset.mem_erase.mpr ⟨fun e => haU (e ▸ hb), hsub hb⟩⟩
      obtain ⟨a, ha, hda⟩ := ih (by omega) z hz' hdz
      exact ⟨a, fun U hU => by obtain ⟨i, hi, hUi⟩ := ha U hU; exact ⟨i, by omega, hUi⟩, hda⟩

private theorem correction_exists (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family)
    {C : Finset Λ} (hC : family C) (u : W) :
    ∃ c, IsCorr cs κ m ρ family C u c := by
  classical
  let K := (cpfL cs κ m).filter fun S => ∃ U ∈ facBefore κ ρ family C, S ⊆ U
  let z : Chain := -bdCh cs κ m ρ (aB cs κ m ρ C u)
  have memK (S : Face) : S ∈ K ↔ ∃ U ∈ facBefore κ ρ family C, S ⊆ U := by
    simp only [K, Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨U, ⟨A, v, hA, hlt, rfl⟩, hS⟩
    exact ⟨(P1FCP.cpfL_isComplex cs κ m).2 _ (pf_mem (hfamily.1 A hA).1 v) S hS,
      pf κ A v, ⟨A, v, hA, hlt, rfl⟩, hS⟩
  have hzK (S : Face) (hS : z S ≠ 0) : S ∈ K := by
    exact (memK S).2 ((relative_boundary hirr hm hρ hfamily C u hC).1 S
      (fun e => hS (by simp [z, e])))
  by_cases hnon : ∃ U, U ∈ facBefore κ ρ family C
  · obtain ⟨N, F, R, rows, cover⟩ := prefix_intervals hirr hm hρ hfamily C hnon K memK
    have fK (i : ℕ) (hi : i < N) : F i ∈ K :=
      ((rows i hi).2.2 _ (Finset.Subset.refl _)).2 (rows i hi).2.1 |>.1
    have hzcard (S : Face) (hS : z S ≠ 0) : S.card + 1 = Fintype.card B := by
      have hn : bdCh cs κ m ρ (aB cs κ m ρ C u) S ≠ 0 := fun e => hS (by simp [z, e])
      rw [boundary_incidence] at hn
      obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      obtain ⟨v, _, rfl⟩ := aB_support (right_ne_zero_of_mul hU)
      obtain ⟨a, ha, rfl⟩ := incidence_witness ρ (left_ne_zero_of_mul hU)
      exact (Finset.card_erase_add_one ha).trans ((P1FCP.pf_card κ C v).trans (hfamily.1 C hC).2)
    have hdz : bdCh cs κ m ρ z = 0 := by
      let d := boundary (κ := κ) (m := m) ρ
      change d (-(d (aB cs κ m ρ C u))) = 0
      rw [map_neg]
      exact neg_eq_zero.mpr (boundary_square hρ _)
    obtain ⟨c, hc, hdc⟩ := shell_fill hρ F R
      (fun i hi => Finset.filter_subset _ _ (fK i hi)) (fun i hi => (rows i hi).1)
      (fun i hi S hs => ⟨fun hn => ((rows i hi).2.2 S hs).1
        ⟨(memK S).2 (by
            obtain ⟨U, hU, hsub⟩ := (memK (F i)).1 (fK i hi)
            exact ⟨U, hU, hs.trans hsub⟩), hn⟩,
        fun hr => (((rows i hi).2.2 S hs).2 hr).2⟩)
      N le_rfl z (fun S hS => ⟨hzcard S hS, cover S (hzK S hS)⟩) hdz
    refine ⟨c, ?_, hdc⟩
    intro S hS
    obtain ⟨i, hi, rfl⟩ := hc S hS
    obtain ⟨U, ⟨A, v, hA, hlt, rfl⟩, hsub⟩ := (memK (F i)).1 (fK i hi)
    have he : F i = pf κ A v := Finset.eq_of_subset_of_card_le hsub
      (by rw [(P1FCP.pf_card κ _ _).trans (hfamily.1 A hA).2, (rows i hi).1])
    exact ⟨A, v, hA, hlt, he⟩
  · refine ⟨0, by simp, ?_⟩
    have he : z = 0 := by
      funext S
      by_contra hs
      obtain ⟨U, hU, _⟩ := (memK S).1 (hzK S hs)
      exact hnon ⟨U, hU⟩
    exact (boundary (κ := κ) (m := m) ρ).map_zero.trans he.symm

end Geometry

section LeastNorm

variable {ι E F : Type} [Fintype ι] [AddCommGroup E] [Module ℚ E]
  [AddCommGroup F] [Module ℚ F]

private def dotForm (coordinates : E →ₗ[ℚ] (ι → ℚ)) : LinearMap.BilinForm ℚ E where
  toFun x :=
    { toFun := fun y => ∑ i, coordinates x i * coordinates y i
      map_add' := fun y z => by
        simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem minimum_fiber (coordinates : E →ₗ[ℚ] (ι → ℚ)) (hinj : Function.Injective coordinates)
    (L : E →ₗ[ℚ] F) (d : E) :
    ∃! c, L c = L d ∧ ∀ e, L e = L d → (∑ i, coordinates c i ^ 2) ≤ ∑ i, coordinates e i ^ 2 := by
  classical
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_injective coordinates hinj
  let Q := dotForm coordinates
  let Z := LinearMap.ker L
  have sym (x y : E) : Q x y = Q y x :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have nonneg (x : E) : 0 ≤ Q x x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have zero_imp (x : E) (hx : Q x x = 0) : x = 0 := by
    apply hinj
    rw [map_zero]
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => coordinates x j * coordinates x j)
      (s := Finset.univ) (fun j _ => mul_self_nonneg _)).mp hx i (Finset.mem_univ _)
    simpa using h
  have hdisj : Disjoint Z (Q.orthogonal Z) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    exact zero_imp x (LinearMap.BilinForm.mem_orthogonal_iff.mp hx' x hx)
  have hcompl : IsCompl Z (Q.orthogonal Z) :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (fun x y e => (sym y x).trans e)).mpr hdisj
  obtain ⟨z, hz, c, hc, e⟩ := Submodule.mem_sup.mp (show d ∈ Z ⊔ Q.orthogonal Z by
    rw [hcompl.sup_eq_top]; trivial)
  have hLc : L c = L d := by
    rw [← e, map_add, LinearMap.mem_ker.mp hz, zero_add]
  have norm_eq (x : E) : (∑ i, coordinates x i ^ 2) = Q x x := by
    change _ = ∑ i, coordinates x i * coordinates x i
    simp [pow_two]
  have pyth (x : E) (hx : L x = L d) : Q x x = Q c c + Q (x - c) (x - c) := by
    have hxZ : x - c ∈ Z := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hx, hLc, sub_self]
    have h₁ := LinearMap.BilinForm.mem_orthogonal_iff.mp hc _ hxZ
    have h₂ := (sym c (x - c)).trans h₁
    conv_lhs => rw [show x = c + (x - c) by abel]
    simp only [map_add, LinearMap.add_apply, h₁, h₂, zero_add, add_zero]
  refine ⟨c, ⟨hLc, ?_⟩, ?_⟩
  · intro x hx
    rw [norm_eq, norm_eq, pyth x hx]
    exact le_add_of_nonneg_right (nonneg (x - c))
  · intro x ⟨hx, hmin⟩
    have hle := hmin c hLc
    rw [norm_eq, norm_eq, pyth x hx] at hle
    have hzero : Q (x - c) (x - c) = 0 := le_antisymm (by linarith) (nonneg _)
    exact sub_eq_zero.mp (zero_imp (x - c) hzero)

end LeastNorm

section Corrections

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ
local notation "ε" => fun w : W => (-1 : ℚ) ^ cs.length w
local notation "G" => P1C53B.WF cs κ

theorem minimum_correction {ρ : Λ → ℕ} {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family)
    (C : Finset Λ) (u : W) (hex : ∃ c, IsCorr cs κ m ρ family C u c) :
    ∃! c, IsMinCorr cs κ m ρ family C u c := by
  classical
  let K := cpfL cs κ m
  let E : Submodule ℚ Chain :=
    { carrier := {c | ∀ S, S ∉ facBefore κ ρ family C → c S = 0}
      zero_mem' := by intro S _; rfl
      add_mem' := by intro x y hx hy S hS; simp [hx S hS, hy S hS]
      smul_mem' := by intro a x hx S hS; simp [hx S hS] }
  have hmem (c : Chain) : c ∈ E ↔ ∀ S, c S ≠ 0 → S ∈ facBefore κ ρ family C := by
    change (∀ S, S ∉ facBefore κ ρ family C → c S = 0) ↔ _
    exact ⟨fun h S he => by_contra fun hs => he (h S hs),
      fun h S hs => by_contra fun he => hs (h S he)⟩
  let coordinates : E →ₗ[ℚ] (K → ℚ) :=
    { toFun := fun c i => c.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcoord : Function.Injective coordinates := by
    intro a b e
    apply Subtype.ext
    funext S
    by_cases hS : S ∈ K
    · exact congrFun e ⟨S, hS⟩
    · have hn : S ∉ facBefore κ ρ family C := by
        rintro ⟨A, v, hA, _, rfl⟩
        exact hS (pf_mem (hfamily.1 A hA).1 v)
      change a.val S = b.val S
      rw [show a.val S = 0 from a.property S hn, show b.val S = 0 from b.property S hn]
  let L := (boundary (κ := κ) (m := m) ρ).comp E.subtype
  obtain ⟨d, hd⟩ := hex
  let x₀ : E := ⟨d, (hmem d).2 hd.1⟩
  have equiv_corr (x : E) : L x = L x₀ ↔ IsCorr cs κ m ρ family C u x.val := by
    change bdCh cs κ m ρ x.val = bdCh cs κ m ρ d ↔ _
    rw [hd.2]
    exact ⟨fun h => ⟨(hmem _).1 x.property, h⟩, And.right⟩
  have norm_eq (x : E) : (∑ i, coordinates x i ^ 2) = nrm cs κ m x.val :=
    Finset.sum_coe_sort K fun i => x.val i ^ 2
  obtain ⟨x, hx, unique⟩ := minimum_fiber coordinates hcoord L x₀
  refine ⟨x.val, ⟨(equiv_corr x).1 hx.1, ?_⟩, ?_⟩
  · intro e he
    let y : E := ⟨e, (hmem e).2 he.1⟩
    rw [← norm_eq x, show nrm cs κ m e = _ from (norm_eq y).symm]
    exact hx.2 y ((equiv_corr y).2 he)
  · intro e he
    let y : E := ⟨e, (hmem e).2 he.1.1⟩
    have hy : y = x := unique y ⟨(equiv_corr y).2 he.1, fun a ha => by
      rw [norm_eq, norm_eq]
      exact he.2 _ ((equiv_corr a).1 ha)⟩
    exact congrArg Subtype.val hy

private def move (w : W) (S : Face) : Face := S.image (P1FCP.tk cs w)

private theorem move_pf (w z : W) (f : Finset Λ) : move (cs := cs) w (pf κ f z) = pf κ f (w * z) :=
  (P1FCP.pf_mul cs κ f w z).symm

private theorem move_inv (w : W) (S : Face) : move (cs := cs) w⁻¹ (move (cs := cs) w S) = S := by
  unfold move
  rw [Finset.image_image]
  calc
    _ = S.image id := by
      apply Finset.image_congr
      intro x _
      simp only [Function.comp_apply, P1FCP.tk, id_eq]
      rw [geometricRepresentation_inv_apply_apply]
    _ = S := Finset.image_id

private theorem move_injective (w : W) : Function.Injective (move (cs := cs) w) :=
  Finset.image_injective (P1FCP.tk_inj cs w)

private theorem move_complex (w : W) : (cpfL cs κ m).image (move (cs := cs) w) = cpfL cs κ m := by
  classical
  ext S
  rw [Finset.mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact (P1FCP.cpfL_tk cs κ m w U).1 hU
  · intro hS
    refine ⟨move (cs := cs) w⁻¹ S, (P1FCP.cpfL_tk cs κ m w⁻¹ S).1 hS, ?_⟩
    simpa only [inv_inv] using move_inv (cs := cs) w⁻¹ S

private theorem sign_move (ρ : Λ → ℕ) (w : W) (S : Face) (x : FussVtx B) :
    sgnV ρ (move (cs := cs) w S) (P1FCP.tk cs w x) = sgnV ρ S x := by
  classical
  unfold sgnV
  have he : ((move (cs := cs) w S).filter
      (fun y => ρ (labV y) < ρ (labV (P1FCP.tk cs w x)))) =
    (S.filter (fun y => ρ (labV y) < ρ (labV x))).image (P1FCP.tk cs w) := by
    ext y
    simp only [move, P1FCP.mem_image_any, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ⟨ha, h⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, h⟩
  rw [he, Finset.card_image_of_injective _ (P1FCP.tk_inj cs w)]

private theorem incidence_move (ρ : Λ → ℕ) (w : W) (S T : Face) :
    incidence ρ (move (cs := cs) w S) T = incidence ρ S (move (cs := cs) w⁻¹ T) := by
  classical
  unfold incidence
  rw [move, Finset.sum_image (P1FCP.tk_inj cs w).injOn]
  apply Finset.sum_congr rfl
  intro x _
  change (if (move (cs := cs) w S).erase (P1FCP.tk cs w x) = T
      then sgnV ρ (move (cs := cs) w S) (P1FCP.tk cs w x) else 0) = _
  have e : (move (cs := cs) w S).erase (P1FCP.tk cs w x) = move (cs := cs) w (S.erase x) :=
    (Finset.image_erase (P1FCP.tk_inj cs w) S x).symm
  have he : (move (cs := cs) w S).erase (P1FCP.tk cs w x) = T ↔ S.erase x = move (cs := cs) w⁻¹ T := by
    rw [e]
    constructor
    · intro h
      rw [← h, move_inv]
    · intro h
      rw [h]
      simpa only [inv_inv] using move_inv (cs := cs) w⁻¹ T
  by_cases h : S.erase x = move (cs := cs) w⁻¹ T
  · rw [if_pos h, if_pos (he.mpr h), sign_move]
  · rw [if_neg h, if_neg (mt he.mp h)]

private theorem bd_act (ρ : Λ → ℕ) (w : W) (z : Chain) :
    bdCh cs κ m ρ (actCh cs w z) = actCh cs w (bdCh cs κ m ρ z) := by
  classical
  funext T
  simp only [act_apply, boundary_incidence]
  conv_lhs => rw [← move_complex (κ := κ) (m := m) w]
  rw [Finset.sum_image (move_injective (cs := cs) w).injOn]
  apply Finset.sum_congr rfl
  intro S _
  rw [incidence_move]
  change _ * z (move (cs := cs) w⁻¹ (move (cs := cs) w S)) = _
  rw [move_inv]
  rfl

private theorem norm_twist (w : W) (z : Chain) :
    nrm cs κ m (ε w • actCh cs w z) = nrm cs κ m z := by
  classical
  unfold nrm
  conv_lhs => rw [← move_complex (κ := κ) (m := m) w]
  rw [Finset.sum_image (move_injective (cs := cs) w).injOn]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.smul_apply, smul_eq_mul, act_apply]
  change (ε w * z (move (cs := cs) w⁻¹ (move (cs := cs) w S))) ^ 2 = z S ^ 2
  rw [move_inv, mul_pow, pow_two (ε w), sign_sq, one_mul]

private theorem twist_corr {ρ : Λ → ℕ} {family : Finset Λ → Prop} {C : Finset Λ} {u : W}
    (w : W) {z : Chain} (hz : IsCorr cs κ m ρ family C u z) :
    IsCorr cs κ m ρ family C (w * u) (ε w • actCh cs w z) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    have h : z (move (cs := cs) w⁻¹ S) ≠ 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, act_apply] at hS
      exact right_ne_zero_of_mul hS
    obtain ⟨A, v, hA, hlt, he⟩ := hz.1 _ h
    refine ⟨A, w * v, hA, hlt, ?_⟩
    rw [← move_pf, ← he]
    simpa only [inv_inv] using (move_inv (cs := cs) w⁻¹ S).symm
  · let d := boundary (κ := κ) (m := m) ρ
    change d (ε w • actCh cs w z) = -d (aB cs κ m ρ C (w * u))
    rw [map_smul]
    change ε w • bdCh cs κ m ρ (actCh cs w z) = _
    rw [bd_act, hz.2]
    change ε w • (-actCh cs w (bdCh cs κ m ρ (aB cs κ m ρ C u))) = _
    rw [← bd_act, act_aB]
    change ε w • (-d (ε w • aB cs κ m ρ C (w * u))) = _
    rw [map_smul, smul_neg, smul_smul, sign_sq, one_smul]

private theorem twist_min {ρ : Λ → ℕ} {family : Finset Λ → Prop} {C : Finset Λ} {u : W}
    (w : W) {z : Chain} (hz : IsMinCorr cs κ m ρ family C u z) :
    IsMinCorr cs κ m ρ family C (w * u) (ε w • actCh cs w z) := by
  refine ⟨twist_corr w hz.1, ?_⟩
  intro a ha
  have h := twist_corr w⁻¹ ha
  rw [inv_mul_cancel_left] at h
  have hle := hz.2 _ h
  rw [norm_twist] at hle ⊢
  exact hle

private theorem later_facet_zero {ρ : Λ → ℕ} {family : Finset Λ → Prop} {C A : Finset Λ}
    {c : Chain} (hc : ∀ S, c S ≠ 0 → S ∈ facBefore κ ρ family C) (v : W)
    (h : ¬ lexLt ρ A C) : c (pf κ A v) = 0 := by
  by_contra hn
  obtain ⟨D, t, _, hD, he⟩ := hc _ hn
  exact h (show lexLt ρ A C by rw [pf_labels he]; exact hD)

private theorem aB_other_cluster {ρ : Λ → ℕ} {A C : Finset Λ}
    (h : A ≠ C) (u v : W) : aB cs κ m ρ C u (pf κ A v) = 0 := by
  by_contra hn
  obtain ⟨w, _, he⟩ := aB_support hn
  exact h (pf_labels he)

private theorem cycle_sum {ρ : Λ → ℕ} {family : Finset Λ → Prop} {C : Finset Λ} {u : W}
    {c : Chain} (hc : IsCorr cs κ m ρ family C u c) :
    bdCh cs κ m ρ (aB cs κ m ρ C u + c) = 0 := by
  let d := boundary (κ := κ) (m := m) ρ
  change d (aB cs κ m ρ C u + c) = 0
  rw [map_add]
  change bdCh cs κ m ρ (aB cs κ m ρ C u) + bdCh cs κ m ρ c = 0
  exact congrArg (_ + ·) hc.2 |>.trans (add_neg_cancel _)

private theorem beta_action {ρ : Λ → ℕ} {family : Finset Λ → Prop} {C : Finset Λ} (u w : W)
    (c : Finset Λ → W → Chain) (hu : IsMinCorr cs κ m ρ family C u (c C u))
    (hunique : ∃! x, IsMinCorr cs κ m ρ family C (w * u) x)
    (hw : IsMinCorr cs κ m ρ family C (w * u) (c C (w * u))) :
    actCh cs w (aB cs κ m ρ C u + c C u) =
      ε w • (aB cs κ m ρ C (w * u) + c C (w * u)) := by
  obtain ⟨x, _, hx⟩ := hunique
  have h := (hx _ (twist_min w hu)).trans (hx _ hw).symm
  have he : actCh cs w (c C u) = ε w • c C (w * u) := by
    rw [← h, smul_smul, sign_sq, one_smul]
  change actCh cs w (aB cs κ m ρ C u) + actCh cs w (c C u) = _
  rw [act_aB, he, smul_add]

private def lexKey (ρ : Λ → ℕ) (C : Finset Λ) : List ℕ :=
  (C.image ρ).sort (· ≤ ·)

private theorem lexKey_iff {ρ : Λ → ℕ} {A C : Finset Λ} :
    lexLt ρ A C ↔ lexKey ρ A < lexKey ρ C := List.lex_lt

private theorem independent_blocks (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) (c : Finset Λ → W → Chain)
    (hc : ∀ C u, family C → IsMinCorr cs κ m ρ family C u (c C u))
    (s : Finset (Finset Λ × W)) (a : Finset Λ × W → ℚ)
    (hs : ∀ p ∈ s, family p.1)
    (hd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ¬ (p.1 = q.1 ∧ p.2⁻¹ * q.2 ∈ G (Dset κ m ρ p.1)))
    (hzero : ∑ p ∈ s, a p • (aB cs κ m ρ p.1 p.2 + c p.1 p.2) = 0) :
    ∀ p ∈ s, a p = 0 := by
  classical
  intro p hp
  by_contra hne
  let t := s.filter fun q => a q ≠ 0
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image t (fun q => lexKey ρ q.1)
    ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩⟩
  have hqs := (Finset.mem_filter.mp hq).1
  have hqa := (Finset.mem_filter.mp hq).2
  have he := congrFun hzero (pf κ q.1 q.2)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem q hqs] at he
  · have hz := later_facet_zero (hc q.1 q.2 (hs q hqs)).1.1 q.2 (lex_self ρ q.1)
    rw [hz, add_zero, aB_on_facet hirr hm hρ (hfamily.1 _ (hs q hqs))] at he
    simp only [inv_mul_cancel, if_pos (wf_one (Dset κ m ρ q.1))] at he
    exact hqa ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (by norm_num)))
  · intro r hrs hrq
    by_cases hn : a r = 0
    · simp [hn]
    have hlt : ¬ lexLt ρ q.1 r.1 := fun h =>
      (not_lt_of_ge (hmax r (Finset.mem_filter.mpr ⟨hrs, hn⟩))) (lexKey_iff.mp h)
    have hz := later_facet_zero (hc r.1 r.2 (hs r hrs)).1.1 q.2 hlt
    have ha : aB cs κ m ρ r.1 r.2 (pf κ q.1 q.2) = 0 := by
      by_cases eq : r.1 = q.1
      · rw [eq, aB_on_facet hirr hm hρ (hfamily.1 _ (hs q hqs))]
        have h := fun hh => hd r hrs q hqs hrq ⟨eq, by rwa [eq]⟩
        exact if_neg h
      · exact aB_other_cluster (Ne.symm eq) r.2 q.2
    simp [hz, ha]

private theorem relative_coefficients [Fintype W] (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) {C : Finset Λ} (hC : family C) (b : Chain)
    (hsupp : ∀ S, b S ≠ 0 → ∃ A v, family A ∧ ¬ lexLt ρ C A ∧ S = pf κ A v)
    (hb : bdCh cs κ m ρ b = 0) :
    ∃ a : W → ℚ, ∀ v, b (pf κ C v) = ∑ u : W, a u * aB cs κ m ρ C u (pf κ C v) := by
  classical
  let D := Dset κ m ρ C
  let k (v : W) := ε v * b (pf κ C v)
  have hcl := hfamily.1 C hC
  have hstep (a : Λ) (ha : a ∈ C) (haD : a ∉ D)
      (v : W) (hv : v ∈ G (C.erase a)) (z : W) : k (z * v) = k z := by
    obtain ⟨r, hr, hsign, hr2, hcases⟩ := free_reflection hirr hm hρ hcl ha haD
    rcases hcases v hv with h | h
    · rw [h, mul_one]
    subst v
    let T := pf κ (C.erase a) z
    have hEqR : pf κ (C.erase a) (z * r) = T := pf_mul_right hr z
    have hrne : r ≠ 1 := by
      intro he
      subst r
      norm_num at hsign
    have htwo : pf κ C z ≠ pf κ C (z * r) := by
      intro he
      apply hrne
      exact mul_left_cancel ((pf_facet_injective hirr hm hρ hcl he).symm.trans (mul_one z).symm)
    have hpair : {pf κ C z, pf κ C (z * r)} ⊆ cpfL cs κ m := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨pf_mem hcl.1 z, pf_mem hcl.1 (z * r)⟩
    have other (U : Face) (hU : U ∉ ({pf κ C z, pf κ C (z * r)} : Finset Face)) :
        incidence ρ U T * b U = 0 := by
      by_contra hn
      obtain ⟨A, y, hA, hlt, rfl⟩ := hsupp U (right_ne_zero_of_mul hn)
      obtain ⟨x, hx, he⟩ := incidence_witness ρ (left_ne_zero_of_mul hn)
      have hface : T ⊆ pf κ A y := he ▸ Finset.erase_subset x _
      obtain ⟨hsub, hWF⟩ := pf_le.mp hface
      have heq : A = C := by
        by_contra hAC
        have hAC' := (HXP1T51BAux.P1MIN3.lexLt_total hρ
          (HXP1T51BAux.P1MIN3.cl_sub_labels (hfamily.1 A hA))
          (HXP1T51BAux.P1MIN3.cl_sub_labels hcl) hAC).resolve_right hlt
        apply haD
        refine P1FCP.mem_filter_any.mpr ⟨ha, A, hfamily.1 A hA, ?_, hAC'⟩
        intro q hq
        exact hsub (by simpa only [Finset.mem_erase] using hq)
      subst A
      rcases hcases (z⁻¹ * y) hWF with h | h
      · have hy : y = z := (inv_mul_eq_one.mp h).symm
        exact hU (by simp [hy])
      · have hy : y = z * r := by rw [← h, mul_inv_cancel_left]
        exact hU (by simp [hy])
    have hi (u : W) (hu : pf κ (C.erase a) u = T) :
        incidence ρ (pf κ C u) T = (-1 : ℚ) ^ (C.filter fun y => ρ y < ρ a).card := by
      have hErase : (pf κ C u).erase (P1FCP.vtxL cs κ u a) = pf κ (C.erase a) u := by
        refine (erase_pf (κ := κ) C u a).trans ?_
        congr 1 <;> ext b <;> simp only [Finset.mem_erase]
      rw [← hu, ← hErase, incidence_erase, sgn_pf]
      exact P1FCP.mem_image_any.mpr ⟨a, ha, rfl⟩
    have hbd := congrFun hb T
    rw [boundary_incidence, ← Finset.sum_subset hpair (fun U _ hn => other U hn),
      Finset.sum_insert (by simpa using htwo), Finset.sum_singleton, hi z rfl, hi _ hEqR] at hbd
    change _ * b (pf κ C z) + _ * b (pf κ C (z * r)) = 0 at hbd
    rw [← mul_add] at hbd
    have hz := (mul_eq_zero.mp hbd).resolve_left (pow_ne_zero _ (by norm_num))
    have hz' : b (pf κ C (z * r)) = - b (pf κ C z) := by linarith
    dsimp [k]
    rw [det_mul, show (-1 : ℚ) ^ cs.length r = -1 from hsign, hz']
    ring
  have invariant (v : W) (hv : v ∈ G D) : ∀ z, k (z * v) = k z := by
    change v ∈ (G D : Set W) at hv
    rw [HXP1BLKAux.cor32g B W M cs hirr κ m hm ρ hρ C D hcl
      (Finset.Subset.refl _) D_subset] at hv
    unfold P1BLK.stdPar at hv
    induction hv using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨a, ha, hvr⟩ := hv
      have ha' := Finset.mem_sdiff.mp ha
      have hv' : v ∈ G (C.erase a) := by
        change v ∈ (G (C.erase a) : Set W)
        have hsub : D ⊆ C.erase a := fun x hx => Finset.mem_erase.mpr
          ⟨fun e => ha'.2 (e ▸ hx), D_subset hx⟩
        rw [HXP1BLKAux.cor32g B W M cs hirr κ m hm ρ hρ C (C.erase a) hcl hsub
          (Finset.erase_subset _ _)]
        apply Subgroup.subset_closure
        exact ⟨a, Finset.mem_sdiff.mpr ⟨ha'.1, Finset.notMem_erase _ _⟩, hvr⟩
      exact hstep a ha'.1 ha'.2 v hv'
    | one => simp
    | mul x y _ _ hx hy => intro z; rw [← mul_assoc, hy, hx]
    | inv x _ hx =>
      intro z
      have h := hx (z * x⁻¹)
      simpa [mul_assoc] using h.symm
  let ν : ℚ := (G D).card
  have hν : ν ≠ 0 := by
    have hn : (G D).card ≠ 0 := Finset.card_ne_zero.mpr ⟨1, wf_one D⟩
    exact Nat.cast_ne_zero.mpr hn
  refine ⟨fun u => k u / ν, ?_⟩
  intro z
  have hcos (u : W) : u ∈ coset (κ := κ) D z ↔ u⁻¹ * z ∈ G D := by
    rw [coset_mem]
    exact ⟨fun h => by simpa [mul_inv_rev] using wf_inv h,
      fun h => by simpa [mul_inv_rev] using wf_inv h⟩
  have card : (coset (κ := κ) D z).card = (G D).card := by
    unfold coset
    exact Finset.card_image_of_injective _ (fun _ _ => mul_left_cancel)
  let f (u : W) := (k u / ν) * aB cs κ m ρ C u (pf κ C z)
  change b (pf κ C z) = ∑ u, f u
  have he : (∑ u, f u) = ∑ u ∈ coset (κ := κ) D z, f u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hn := mt (hcos u).mpr hu
    simp [f, aB_on_facet hirr hm hρ hcl, show u⁻¹ * z ∉ G (Dset κ m ρ C) from hn]
  rw [he]
  calc
    _ = k z * ε z := by dsimp [k]; rw [mul_right_comm, sign_sq, one_mul]
    _ = ν * (k z / ν * ε z) := by field_simp
    _ = ∑ _u ∈ coset (κ := κ) D z, k z / ν * ε z := by
      rw [Finset.sum_const, nsmul_eq_mul, card]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      have hk := invariant (z⁻¹ * u) (coset_mem.mp hu) z
      rw [mul_inv_cancel_left] at hk
      have hmem : u⁻¹ * z ∈ G (Dset κ m ρ C) := (hcos u).mp hu
      have hval : aB cs κ m ρ C u (pf κ C z) = ε z :=
        (aB_on_facet hirr hm hρ hcl u z).trans (if_pos hmem)
      change k z / ν * ε z = k u / ν * aB cs κ m ρ C u (pf κ C z)
      rw [hval, hk]

private theorem spanning_blocks (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) (c : Finset Λ → W → Chain)
    (hc : ∀ C u, family C → IsMinCorr cs κ m ρ family C u (c C u))
    (b : Chain) (hb : IsTopCyc cs κ m ρ family b) :
    ∃ (s : Finset (Finset Λ × W)) (x : Finset Λ × W → ℚ),
      (∀ p ∈ s, family p.1) ∧ b = ∑ p ∈ s, x p • (aB cs κ m ρ p.1 p.2 + c p.1 p.2) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let P := {p : Finset Λ × W // family p.1}
  let β (p : P) : Chain := aB cs κ m ρ p.val.1 p.val.2 + c p.val.1 p.val.2
  let V := Submodule.span ℚ (Set.range β)
  let d := boundary (κ := κ) (m := m) ρ
  have run (Γ : Finset (Finset Λ)) : ∀ y : Chain,
      (∀ C ∈ Γ, family C) →
      (∀ C ∈ Γ, ∀ A, family A → lexLt ρ A C → A ∈ Γ) →
      (∀ S, y S ≠ 0 → ∃ C ∈ Γ, ∃ v, S = pf κ C v) →
      d y = 0 → y ∈ V := by
    induction Γ using Finset.strongInduction with
    | H Γ ih =>
      intro y hΓ hinit hy hdy
      by_cases hnon : Γ.Nonempty
      · obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image Γ (lexKey ρ) hnon
        have hcF := hΓ C hC
        have hbound (A : Finset Λ) (hA : A ∈ Γ) : ¬ lexLt ρ C A :=
          fun h => (not_lt_of_ge (hmax A hA)) (lexKey_iff.mp h)
        obtain ⟨x, hx⟩ := relative_coefficients hirr hm hρ hfamily hcF y
          (fun S hS => by
            obtain ⟨A, hA, v, he⟩ := hy S hS
            exact ⟨A, v, hΓ A hA, hbound A hA, he⟩) hdy
        let Y : Chain := ∑ u : W, x u • β ⟨(C, u), hcF⟩
        have hY : Y ∈ V := Submodule.sum_mem V fun u _ =>
          Submodule.smul_mem V (x u) (Submodule.subset_span ⟨⟨(C, u), hcF⟩, rfl⟩)
        have hdY : d Y = 0 := by
          unfold Y
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro v _
          rw [map_smul, show d (β ⟨(C, v), hcF⟩) = 0 from cycle_sum (hc C v hcF).1, smul_zero]
        have heq (v : W) : (y - Y) (pf κ C v) = 0 := by
          have hzero (u : W) : c C u (pf κ C v) = 0 :=
            later_facet_zero (hc C u hcF).1.1 v (lex_self ρ C)
          unfold Y
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, β, Pi.add_apply]
          simp only [hzero, add_zero]
          rw [hx, sub_self]
        have hsupp (S : Face) (hS : (y - Y) S ≠ 0) :
            ∃ A ∈ Γ.erase C, ∃ v, S = pf κ A v := by
          have hAf : ∃ A ∈ Γ, ∃ v, S = pf κ A v := by
            by_cases he : y S ≠ 0
            · exact hy S he
            have hYne : Y S ≠ 0 := by
              intro hh
              exact hS (by simp [not_ne_iff.mp he, hh])
            have hyne : (∑ u : W, x u * β ⟨(C, u), hcF⟩ S) ≠ 0 := by
              simpa only [Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hYne
            obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyne
            have hu' : aB cs κ m ρ C u S + c C u S ≠ 0 := right_ne_zero_of_mul hu
            by_cases h : aB cs κ m ρ C u S ≠ 0
            · obtain ⟨v, _, hv⟩ := aB_support h
              exact ⟨C, hC, v, hv⟩
            · have hcc : c C u S ≠ 0 := by simpa [not_ne_iff.mp h] using hu'
              obtain ⟨A, v, hA, hlt, he⟩ := (hc C u hcF).1.1 S hcc
              exact ⟨A, hinit C hC A hA hlt, v, he⟩
          obtain ⟨A, hA, v, rfl⟩ := hAf
          have hAC : A ≠ C := fun e => hS (e ▸ heq v)
          exact ⟨A, Finset.mem_erase.mpr ⟨hAC, hA⟩, v, rfl⟩
        have hsmaller : y - Y ∈ V := by
          apply ih (Γ.erase C) (Finset.erase_ssubset hC) (y - Y)
          · exact fun A hA => hΓ A (Finset.mem_of_mem_erase hA)
          · intro A hA D hD hlt
            have hAΓ := Finset.mem_of_mem_erase hA
            exact Finset.mem_erase.mpr ⟨fun e => hbound A hAΓ (e ▸ hlt), hinit A hAΓ D hD hlt⟩
          · exact hsupp
          · rw [map_sub, hdy, hdY, sub_self]
        have ht := Submodule.add_mem V hsmaller hY
        rwa [sub_add_cancel] at ht
      · have he : y = 0 := by
          funext S
          by_contra hn
          obtain ⟨C, hC, _, _⟩ := hy S hn
          exact hnon ⟨C, hC⟩
        rw [he]
        exact Submodule.zero_mem V
  let Γ := (gammaP κ m).filter family
  have memΓ (C : Finset Λ) : C ∈ Γ ↔ family C := by
    simp only [Γ, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(hfamily.1 C h).1, h⟩⟩
  have hV := run Γ b (fun C hC => (memΓ C).1 hC) (fun _ _ A hA _ => (memΓ A).2 hA)
    (fun S hS => by
      obtain ⟨C, u, hC, e⟩ := hb.1 S hS
      exact ⟨C, (memΓ C).2 hC, u, e⟩) hb.2
  change b ∈ Submodule.span ℚ (Set.range β) at hV
  rw [← Finsupp.range_linearCombination] at hV
  obtain ⟨l, hl⟩ := LinearMap.mem_range.mp hV
  let emb : P ↪ Finset Λ × W := ⟨Subtype.val, Subtype.val_injective⟩
  let x (p : Finset Λ × W) : ℚ := if h : family p.1 then l ⟨p, h⟩ else 0
  refine ⟨l.support.map emb, x, ?_, hl.symm.trans ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro p _
    simp [x, emb, β, p.property]

theorem block_basis (hirr : IsIrreducible M) (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs κ m ρ) {family : Finset Λ → Prop}
    (hfamily : Admissible (κ := κ) (m := m) ρ family) : BAS73 cs κ m ρ family := by
  have unique (C : Finset Λ) (u : W) (hC : family C) :=
    minimum_correction hfamily C u (correction_exists hirr hm hρ hfamily hC u)
  refine ⟨unique, ?_, ?_⟩
  · intro C u c _ he hc
    funext S
    by_contra hn
    obtain ⟨A, _, hA, hlt, _⟩ := hc.1.1 S hn
    exact he A hA hlt
  · intro c hc
    exact ⟨fun C u hC => cycle_sum (hc C u hC).1,
      fun C u w hC => beta_action u w c (hc C u hC) (unique C (w * u) hC) (hc C (w * u) hC),
      independent_blocks hirr hm hρ hfamily c hc,
      spanning_blocks hirr hm hρ hfamily c hc⟩

end Corrections

end

end HXP1HOMAux

theorem P1HOM.unitProof_P1HOM : P1HOM.UNIT_P1HOM := by
  refine ⟨?_, ?_⟩
  · intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
    open HXP1HOMAux in
    exact ⟨block_basis hirr hm hρ (full_admissible hirr hm hρ),
      block_basis hirr hm hρ' (positive_admissible hirr hm hρ')⟩
  · intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
    open HXP1HOMAux in
    exact ⟨relative_boundary hirr hm hρ (full_admissible hirr hm hρ),
      relative_boundary hirr hm hρ' (positive_admissible hirr hm hρ')⟩
