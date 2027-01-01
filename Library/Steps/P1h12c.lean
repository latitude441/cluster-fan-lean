/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1flm
public import Library.Steps.P1t51brs
public import Library.Steps.P1c53b
public import Library.Steps.P1blk
public import Library.Steps.P1c53np
public import Library.StepsTwo.P2wfr
public import Library.StepsTwo.P2l6bn
public import Library.Steps.P1l34
public import Library.Steps.P1p36h
public import Library.Steps.P1blc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1H12

open F1 F16 FUSS P1OF

/-- `Φ⁺_X`: the positive roots perpendicular to the subspace `X`. -/
def PhiX {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ x ∈ X, F16.CoxeterMatrix.geometricForm M r x = 0}

/-- `Π_X`: the simple roots of `Φ⁺_X`, the elements of `Φ⁺_X` that are not a nonnegative combination of other elements of `Φ⁺_X`. -/
def PiX {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {r | r ∈ PhiX cs X ∧ ¬ ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (↑s : Set (B →₀ ℝ)) ⊆ PhiX cs X \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}

open Classical in
/-- `Des(W_X; q) = Σ_{g ∈ W_X} q^{des(g)}`, `W_X` the pointwise stabiliser of `X`, `des(g)` the number of `r ∈ Π_X` with `g r < 0`. -/
noncomputable def DesX {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Polynomial ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ g ∈ Finset.univ.filter (fun g : W => ∀ x ∈ X, CoxeterSystem.geometricRepresentation cs g x = x),
    Polynomial.X ^ ((aPos cs).filter fun r => r ∈ PiX cs X ∧
      IsNegRoot cs (CoxeterSystem.geometricRepresentation cs g r)).card

/-- **Theorem 1.2, equation (1)**, both complexes. -/
def H12 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
      P1OD3.hX (cpfL cs χ m) (Fintype.card B) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X),
          Polynomial.C (P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) + 1)) * Polynomial.X ^ Module.finrank ℝ X * DesX cs X ∧
      P1OD3.hX (P1T51B.cpfPos cs χ m) (Fintype.card B) =
        ∑ᶠ (X : Submodule ℝ (B →₀ ℝ)) (_ : P2T1.IsFlat cs X),
          Polynomial.C (P2T1.chiX cs μ X ((m : ℤ) * (P2L2.hC χ : ℤ) - 1)) * Polynomial.X ^ Module.finrank ℝ X * DesX cs X

def UNIT_P1H12 : Prop := P1FLM.HKZ → H12

end P1H12

namespace P1H12C

def UNIT_P1H12C : Prop := P1H12.UNIT_P1H12

end P1H12C

namespace HXP1H12CAux

open F1 F16 FUSS P1OF F16.Glue
open scoped BigOperators

set_option maxHeartbeats 1500000

section

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

local notation "V" => B →₀ ℝ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "β" => F16.CoxeterMatrix.geometricForm M
local notation "X₀" => (Polynomial.X : Polynomial ℤ)

private theorem form_span_iff {ι : Type} (f : Finset ι) (v : ι → V) (r : V) :
    (∀ x ∈ Submodule.span ℝ (v '' (f : Set ι)), β r x = 0) ↔
      ∀ a ∈ f, β r (v a) = 0 := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h x hx
    have hle : Submodule.span ℝ (v '' (f : Set ι)) ≤ LinearMap.ker (β r) :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_ker.mpr (h a ha))
    exact LinearMap.mem_ker.mp (hle hx)

private theorem fixes_span_iff {ι : Type} (f : Finset ι) (v : ι → V) (g : W) :
    (∀ x ∈ Submodule.span ℝ (v '' (f : Set ι)), σ g x = x) ↔
      ∀ a ∈ f, σ g (v a) = v a := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h x hx
    have hle : Submodule.span ℝ (v '' (f : Set ι)) ≤ PRINTBR.fixSp cs g :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a, ha, rfl⟩
        exact HXPRINTBR.mem_fix.mpr (h a ha))
    exact HXPRINTBR.mem_fix.mp (hle hx)

theorem phiX_labelSpan (χ : Bicolouring cs) (f : Finset (V × ℕ)) :
    P1H12.PhiX cs (Submodule.span ℝ (lamL χ '' (f : Set (V × ℕ)))) = PhiP cs χ f := by
  ext r
  exact and_congr Iff.rfl (form_span_iff f (lamL χ) r)

theorem piX_labelSpan (χ : Bicolouring cs) (f : Finset (V × ℕ)) :
    P1H12.PiX cs (Submodule.span ℝ (lamL χ '' (f : Set (V × ℕ)))) = PiF cs χ f := by
  unfold P1H12.PiX PiF
  rw [phiX_labelSpan cs χ f]

theorem desX_labelSpan [Fintype B] [DecidableEq B] [Finite W]
    (χ : Bicolouring cs) (f : Finset (V × ℕ)) :
    P1H12.DesX cs (Submodule.span ℝ (lamL χ '' (f : Set (V × ℕ)))) =
      P1C53B.DesF cs χ f := by
  classical
  unfold P1H12.DesX P1C53B.DesF
  refine Finset.sum_congr ?_ ?_
  · ext g
    simp only [P1C53B.WF, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fixes_span_iff cs f (lamL χ) g
  · intro g _
    rw [piX_labelSpan cs χ f]

private noncomputable def geoEquiv (u : W) : V ≃ₗ[ℝ] V where
  toLinearMap := σ u
  invFun := σ u⁻¹
  left_inv := geometricRepresentation_inv_apply_apply cs u
  right_inv := geometricRepresentation_apply_inv_apply cs u

private theorem root_positive_or_negative {r : V} (hr : r ∈ roots cs) :
    r ∈ positiveRoots cs ∨ IsNegRoot cs r := by
  rcases (F8.root_nonneg_or_nonpos cs r hr).1 with hp | hn
  · exact Or.inl ⟨hr, hp⟩
  · exact Or.inr ⟨(F16.Glue.neg_mem_roots_iff cs r).mpr hr,
      fun i => by simpa using neg_nonneg.mpr (hn i)⟩

private theorem positive_not_negative {r : V} (hr : r ∈ positiveRoots cs) :
    ¬ IsNegRoot cs r := by
  intro hn
  exact (F8.root_nonneg_or_nonpos cs r hr.1).2
    ⟨hr.2, fun i => by simpa using neg_nonneg.mp (show 0 ≤ -r i by simpa using hn.2 i)⟩

private theorem perp_map (u : W) (X : Submodule ℝ V) (r : V) :
    (∀ x ∈ X, β r x = 0) ↔ ∀ y ∈ X.map (σ u), β (σ u r) y = 0 := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact (geometricForm_geometricRepresentation cs u r x).trans (h x hx)
  · intro h x hx
    simpa only [geometricForm_geometricRepresentation] using
      h (σ u x) (Submodule.mem_map_of_mem hx)

private theorem phiX_transport (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) (r : V) :
    r ∈ P1H12.PhiX cs X ↔ σ u r ∈ P1H12.PhiX cs (X.map (σ u)) := by
  constructor
  · intro hr
    exact ⟨hpos r hr, (perp_map cs u X r).mp hr.2⟩
  · intro hr
    have hroot : r ∈ roots cs := by
      simpa only [geometricRepresentation_inv_apply_apply] using
        geometricRepresentation_mem_roots cs u⁻¹ hr.1.1
    have hperp := (perp_map cs u X r).mpr hr.2
    refine ⟨(root_positive_or_negative cs hroot).resolve_right ?_, hperp⟩
    intro hn
    have hn' := hpos (-r) ⟨hn, fun x hx => by
      rw [map_neg, LinearMap.neg_apply, hperp x hx, neg_zero]⟩
    exact positive_not_negative cs hr.1 (by simpa only [IsNegRoot, map_neg] using hn')

private theorem map_decomposition (e : V ≃ₗ[ℝ] V) {P Q : Set V} {r : V}
    (he : ∀ x, x ∈ P ↔ e x ∈ Q)
    (h : ∃ (s : Finset V) (c : V → ℝ),
      (↑s : Set V) ⊆ P \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x) :
    ∃ (s : Finset V) (c : V → ℝ),
      (↑s : Set V) ⊆ Q \ {e r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ e r = ∑ x ∈ s, c x • x := by
  classical
  obtain ⟨s, c, hs, hc, hr⟩ := h
  refine ⟨s.image e, c ∘ e.symm, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨(he x).mp (hs hx).1, fun hh => (hs hx).2 (by
      simpa only [Set.mem_singleton_iff] using e.injective (Set.mem_singleton_iff.mp hh))⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa using hc x hx
  · rw [Finset.sum_image e.injective.injOn, hr, map_sum]
    simp

private theorem piX_transport (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) (r : V) :
    r ∈ P1H12.PiX cs X ↔ σ u r ∈ P1H12.PiX cs (X.map (σ u)) := by
  let e := geoEquiv cs u
  have he (x : V) : x ∈ P1H12.PhiX cs X ↔ e x ∈ P1H12.PhiX cs (X.map (σ u)) :=
    phiX_transport cs u X hpos x
  refine and_congr (he r) (not_congr ⟨map_decomposition e he, ?_⟩)
  intro h
  have hm := map_decomposition e.symm (P := P1H12.PhiX cs (X.map (σ u)))
    (Q := P1H12.PhiX cs X) (r := e r)
    (fun x => by simpa only [e.apply_symm_apply] using (he (e.symm x)).symm) h
  simpa only [e.symm_apply_apply] using hm

private theorem conjugate_apply (u g : W) (x : V) :
    σ (u * g * u⁻¹) (σ u x) = σ u (σ g x) := by
  simp only [geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply]

private theorem fix_map_iff (u g : W) (X : Submodule ℝ V) :
    (∀ x ∈ X, σ g x = x) ↔ ∀ y ∈ X.map (σ u), σ (u * g * u⁻¹) y = y := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [conjugate_apply, h x hx]
  · intro h x hx
    apply geometricRepresentation_apply_injective cs u
    rw [← conjugate_apply cs u g x]
    exact h _ (Submodule.mem_map_of_mem hx)

private theorem desX_of_positive_transport [Fintype B] [DecidableEq B] [Finite W]
    (u : W) (X : Submodule ℝ V)
    (hpos : ∀ r ∈ P1H12.PhiX cs X, σ u r ∈ positiveRoots cs) :
    P1H12.DesX cs X = P1H12.DesX cs (X.map (σ u)) := by
  classical
  let conj : W ≃ W := (Equiv.mulLeft u).trans (Equiv.mulRight u⁻¹)
  unfold P1H12.DesX
  refine Finset.sum_equiv conj (fun g => ?_) (fun g hg => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fix_map_iff cs u g X
  · have hf : ∀ x ∈ X, σ g x = x := (Finset.mem_filter.mp hg).2
    have hn (r : V) (hr : r ∈ P1H12.PiX cs X) :
        IsNegRoot cs (σ g r) ↔ IsNegRoot cs (σ (conj g) (σ u r)) := by
      rw [show conj g = u * g * u⁻¹ by rfl, conjugate_apply]
      change -(σ g r) ∈ positiveRoots cs ↔ -(σ u (σ g r)) ∈ positiveRoots cs
      rw [← (σ u).map_neg]
      have hp : ∀ x ∈ X, β (-(σ g r)) x = 0 := by
        intro x hx
        rw [map_neg, LinearMap.neg_apply, ← hf x hx,
          geometricForm_geometricRepresentation, hr.1.2 x hx, neg_zero]
      exact ⟨fun h => hpos _ ⟨h, hp⟩, fun h =>
        (phiX_transport cs u X hpos _).mpr ⟨h, (perp_map cs u X _).mp hp⟩ |>.1⟩
    congr 1
    apply Finset.card_equiv (geoEquiv cs u).toEquiv
    intro r
    simp only [Finset.mem_filter]
    change ((r ∈ aPos cs) ∧ r ∈ P1H12.PiX cs X ∧ IsNegRoot cs (σ g r)) ↔
      (σ u r ∈ aPos cs) ∧ σ u r ∈ P1H12.PiX cs (X.map (σ u)) ∧
        IsNegRoot cs (σ (conj g) (σ u r))
    have hpi := piX_transport cs u X hpos r
    constructor
    · rintro ⟨_, hr, h⟩
      have h' := hpi.mp hr
      exact ⟨(F16.mem_aPos cs _).mpr (Or.inl h'.1.1), h', (hn r hr).mp h⟩
    · rintro ⟨_, hr, h⟩
      have h' := hpi.mpr hr
      exact ⟨(F16.mem_aPos cs _).mpr (Or.inl h'.1.1), h', (hn r h').mpr h⟩

theorem desX_map [Fintype B] [DecidableEq B] [Finite W]
    (χ : Bicolouring cs) (hi : IsIrreducible M) (X : Submodule ℝ V) (z : W) :
    P1H12.DesX cs X = P1H12.DesX cs (X.map (σ z)) := by
  classical
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {w : W | X.map (σ w) = X.map (σ z)}
    cs.length (Set.toFinite _) ⟨z, rfl⟩
  change X.map (σ u) = X.map (σ z) at hu
  rw [← hu]
  apply desX_of_positive_transport
  intro r hr
  by_contra hn
  have hroot := geometricRepresentation_mem_roots cs u hr.1.1
  have hneg := (F8.root_nonneg_or_nonpos cs _ hroot).1.resolve_left (fun h => hn ⟨hroot, h⟩)
  obtain ⟨w, i, e⟩ := hr.1.1
  let Q := F18.CoxFactor.mk B M W cs χ hi
  have hshort := HXRF.LD4Aux.U04Aux.reflection_shortens Q u w i
    (show F8.IsNonneg (σ w (simpleRoot i)) from e.symm ▸ hr.1.2)
    (show F8.IsNonpos (σ u (σ w (simpleRoot i))) from e.symm ▸ hneg)
  have hfix (x : V) (hx : x ∈ X) : σ (w * cs.simple i * w⁻¹) x = x := by
    rw [geometricRepresentation_conj_apply, e, hr.2 x hx]
    simp
  apply (not_lt_of_ge (hmin _ ?_)) hshort
  change X.map (σ (u * (w * cs.simple i * w⁻¹))) = X.map (σ z)
  rw [← hu]
  ext y
  simp only [Submodule.mem_map]
  constructor <;> rintro ⟨x, hx, rfl⟩
  · exact ⟨x, hx, by rw [geometricRepresentation_mul_apply, hfix x hx]⟩
  · exact ⟨x, hx, by rw [geometricRepresentation_mul_apply, hfix x hx]⟩

theorem label_order_exists [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ) :
    ∃ ρ, IsLabOrd cs χ m ρ := by
  classical
  let L := labelsM cs m
  let e := Fintype.equivFin ↥L
  let i (a : V × ℕ) : ℕ := if ha : a ∈ L then (e ⟨a, ha⟩).val else 0
  let k := Fintype.card ↥L + 1
  let ρ (a : V × ℕ) := k * pos χ m a + i a
  have hi {a : V × ℕ} (ha : a ∈ L) : i a < k := by
    simp only [i, dite_eq_left ha, k]
    exact (e ⟨a, ha⟩).isLt.trans (Nat.lt_succ_self _)
  have hmon {a b : V × ℕ} (ha : a ∈ L) (hab : pos χ m a < pos χ m b) : ρ a < ρ b :=
    calc
      k * pos χ m a + i a < k * pos χ m a + k := Nat.add_lt_add_left (hi ha) _
      _ = k * (pos χ m a + 1) := (Nat.mul_succ _ _).symm
      _ ≤ k * pos χ m b := Nat.mul_le_mul_left k hab
      _ ≤ k * pos χ m b + i b := Nat.le_add_right _ _
  refine ⟨ρ, ?_, fun _ ha _ _ hab => hmon ha hab⟩
  intro a ha b hb h
  have hpos : pos χ m a = pos χ m b :=
    le_antisymm (le_of_not_gt (fun hlt => (hmon hb hlt).ne h.symm))
      (le_of_not_gt (fun hlt => (hmon ha hlt).ne h))
  have hidx : i a = i b := by
    change k * pos χ m a + i a = k * pos χ m b + i b at h
    rw [hpos] at h
    exact Nat.add_left_cancel h
  have ha' : a ∈ L := ha
  have hb' : b ∈ L := hb
  simp only [i, dite_eq_left ha', dite_eq_left hb'] at hidx
  exact congrArg Subtype.val (e.injective (Fin.ext hidx))

end

section Blocks

open P1BLC P1BLK P1C53B

attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => B →₀ ℝ
local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Face" => Finset (FussVtx B)
local notation "Block" => Finset (Finset (FussVtx B))
local notation "q" => (Polynomial.X : Polynomial ℤ)

open private HXP1BLC2Aux.commonFace HXP1BLC2Aux.commonFace_eq HXP1BLC2Aux.spanPF_flat from Library.Steps.P1blc

omit [DecidableEq W] in
theorem desX_base (hir : IsIrreducible M) (D : Finset Λ) (u : W) :
    P1H12.DesX cs (spanPts (pf χ D u)) = DesF cs χ D := by
  have e : spanPts (pf χ D u) =
      (Submodule.span ℝ (lamL χ '' (D : Set Λ))).map (CoxeterSystem.geometricRepresentation cs u) := by
    rw [spanPts, Submodule.map_span]
    simp only [pf, Finset.coe_image, Set.image_image]
  rw [e, ← desX_map cs χ hir _ u, desX_labelSpan]

open Classical in
omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem restrictionInterval (C R : Finset Λ) (z : W) (hR : R ⊆ C) :
    P1OD3.hX ((C.powerset.filter fun f => R ⊆ f).image fun f => pf χ f z) C.card =
      q ^ R.card := by
  classical
  have inj : Function.Injective (fun f : Finset Λ => pf χ f z) := by
    intro f g he
    exact Finset.Subset.antisymm ((P1FCP.pf_sub_iff χ f g z).1 he.subset)
      ((P1FCP.pf_sub_iff χ g f z).1 he.symm.subset)
  have e : (C.powerset.filter fun f => R ⊆ f) = Finset.Icc R C := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
    exact and_comm
  rw [← HXP1C53PAux.hX_Icc hR, e]
  unfold P1OD3.hX
  rw [Finset.sum_image inj.injOn]
  simp only [P1FCP.pf_card]

open Classical in
omit [Fintype B] [Fintype W] in
private theorem blockIntervals_hX (C : Finset Λ) (u : W) (G : Finset W)
    (T : W → Finset Λ) (S : Block) (hT : ∀ z, T z ⊆ C)
    (hS : S = (G.image fun v => u * v).biUnion
      (fun z => (C.powerset.filter fun f => T z ⊆ f).image fun f => pf χ f z))
    (uniq : ∀ v v' f f', v ∈ G → v' ∈ G → T (u*v) ⊆ f → f ⊆ C →
      T (u*v') ⊆ f' → f' ⊆ C → pf χ f (u*v) = pf χ f' (u*v') → v = v') :
    P1OD3.hX S C.card = ∑ z ∈ G.image (fun v => u*v), q ^ (T z).card := by
  classical
  let I (z : W) := (C.powerset.filter fun f => T z ⊆ f).image fun f => pf χ f z
  let Z := G.image fun v => u * v
  have disj : (Z : Set W).PairwiseDisjoint I := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro s hx' hy'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f, hf, he⟩ := Finset.mem_image.mp hx'
    obtain ⟨g, hg, he'⟩ := Finset.mem_image.mp hy'
    obtain ⟨hfC, hTf⟩ := Finset.mem_filter.mp hf
    obtain ⟨hgC, hTg⟩ := Finset.mem_filter.mp hg
    exact hne (congrArg (u * ·) (uniq v w f g hv hw hTf (Finset.mem_powerset.mp hfC)
      hTg (Finset.mem_powerset.mp hgC) (he.trans he'.symm)))
  change S = Z.biUnion I at hS
  rw [P1OD3.hX, hS, Finset.sum_biUnion disj]
  exact Finset.sum_congr rfl fun z _ => restrictionInterval cs χ C (T z) z (hT z)

private theorem hX_of_blocks (Δ : Finset Face) (Q : Finset Λ → Prop) (D : Finset Λ → Finset Λ)
    (a : Submodule ℝ V → ℤ)
    (included : ∀ C u, Q C → parkBlock cs χ (D C) C u ⊆ Δ)
    (cover : ∀ S ∈ Δ, ∃ C u, Q C ∧ S ∈ parkBlock cs χ (D C) C u)
    (unique : ∀ C C' u u' S, Q C → Q C' → S ∈ parkBlock cs χ (D C) C u →
      S ∈ parkBlock cs χ (D C') C' u' → C = C' ∧ parkBlock cs χ (D C) C u = parkBlock cs χ (D C') C' u')
    (least : ∀ C u, Q C → pf χ (D C) u ∈ parkBlock cs χ (D C) C u ∧
      ∀ S ∈ parkBlock cs χ (D C) C u, pf χ (D C) u ⊆ S)
    (flat : ∀ C u, Q C → P2T1.IsFlat cs (spanPts (pf χ (D C) u)))
    (contrib : ∀ C u, Q C → P1OD3.hX (parkBlock cs χ (D C) C u) (Fintype.card B) =
      q ^ Module.finrank ℝ (spanPts (pf χ (D C) u)) * P1H12.DesX cs (spanPts (pf χ (D C) u)))
    (count : ∀ X, P2T1.IsFlat cs X →
      (({S : Block | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X}.ncard : ℕ) : ℤ) = a X) :
    P1OD3.hX Δ (Fintype.card B) =
      ∑ᶠ (X : Submodule ℝ V) (_ : P2T1.IsFlat cs X),
        Polynomial.C (a X) * q ^ Module.finrank ℝ X * P1H12.DesX cs X := by
  classical
  let I := Δ.powerset.filter (fun S => ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u)
  let key (S : Block) := spanPts (HXP1BLC2Aux.commonFace S)
  let wt (X : Submodule ℝ V) := q ^ Module.finrank ℝ X * P1H12.DesX cs X
  have memI (S : Block) : S ∈ I ↔ ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u := by
    rw [Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨C, u, hC, rfl⟩
    exact ⟨Finset.mem_powerset.2 (included C u hC), C, u, hC, rfl⟩
  have hkey (C u) (hC : Q C) : key (parkBlock cs χ (D C) C u) = spanPts (pf χ (D C) u) := by
    unfold key
    rw [HXP1BLC2Aux.commonFace_eq (least C u hC).1 (least C u hC).2]
  have disj : (↑I : Set Block).PairwiseDisjoint id := by
    intro S hS S' hS' ne
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    obtain ⟨C', v, hC', rfl⟩ := (memI S').1 hS'
    exact Finset.disjoint_left.2 (fun {s} hs hs' => ne (unique C C' u v s hC hC' hs hs').2)
  have covered : Δ = I.biUnion id := by
    ext s
    rw [Finset.mem_biUnion]
    constructor
    · intro hs
      obtain ⟨C, u, hC, hin⟩ := cover s hs
      exact ⟨_, (memI _).2 ⟨C, u, hC, rfl⟩, hin⟩
    · rintro ⟨S, hS, hs⟩
      obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
      exact included C u hC hs
  let flats := HXP1FLMAux.flats_finite cs
  have maps (S : Block) (hS : S ∈ I) : key S ∈ flats.toFinset := by
    obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
    rw [hkey C u hC]
    exact flats.mem_toFinset.mpr (flat C u hC)
  have fiber (X : Submodule ℝ V) : (↑(I.filter (fun S => key S = X)) : Set Block) =
      {S | ∃ C u, Q C ∧ S = parkBlock cs χ (D C) C u ∧ spanPts (pf χ (D C) u) = X} := by
    ext S
    rw [Finset.mem_coe, Finset.mem_filter, memI, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨C, u, hC, rfl⟩, hx⟩
      exact ⟨C, u, hC, rfl, (hkey C u hC).symm.trans hx⟩
    · rintro ⟨C, u, hC, rfl, hx⟩
      exact ⟨⟨C, u, hC, rfl⟩, (hkey C u hC).trans hx⟩
  change _ = ∑ᶠ X ∈ {X : Submodule ℝ V | P2T1.IsFlat cs X}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ flats]
  calc
    _ = ∑ S ∈ I, P1OD3.hX S (Fintype.card B) := by
      let w (s : Face) : Polynomial ℤ := q ^ s.card * (1 - q) ^ (Fintype.card B - s.card)
      change (∑ s ∈ Δ, w s) = ∑ S ∈ I, ∑ s ∈ S, w s
      calc
        _ = ∑ s ∈ I.biUnion id, w s := congrArg (fun K : Block => ∑ s ∈ K, w s) covered
        _ = _ := by simpa only [id_eq] using Finset.sum_biUnion (f := w) disj
    _ = ∑ S ∈ I, wt (key S) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨C, u, hC, rfl⟩ := (memI S).1 hS
      rw [hkey C u hC]
      exact contrib C u hC
    _ = ∑ X ∈ flats.toFinset, ∑ _S ∈ I.filter (fun S => key S = X), wt X :=
      (Finset.sum_fiberwise_of_maps_to' maps wt).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun X hX => ?_
      have hc := count X (flats.mem_toFinset.mp hX)
      rw [← fiber X, Set.ncard_coe_finset] at hc
      rw [← hc, Finset.sum_const, nsmul_eq_mul, Polynomial.C_eq_natCast]
      exact (mul_assoc _ _ _).symm

theorem h12_of_block_formulas (blockCounts : THM53D) (blockContribution : CONTR) : P1H12.H12 := by
  classical
  intro B W _ _ M _ _ decW cs hir χ m hm μ hμ
  have hdec : decW = Classical.decEq W := Subsingleton.elim _ _
  subst decW
  obtain ⟨ρ, hρ⟩ := label_order_exists cs χ m
  obtain ⟨ρ', hρ'⟩ := label_order_exists cs (P1T51B.swapC χ) m
  have counts := blockCounts B W M cs hir χ m hm ρ hρ ρ' hρ' μ hμ
  obtain ⟨fullContrib, posContrib⟩ := blockContribution B W M cs hir χ m hm ρ hρ ρ' hρ'
  obtain ⟨fullIn, fullCover, fullUnique, _, _, fullLeast, _, _, fullIntervals, fullSep⟩ :=
    P1BLK.unitProof_P1BLK.2.1 B W M cs hir χ m hm ρ hρ
  obtain ⟨_, _, posIn, posCover, posUnique, _, _, posLeast, _, _, posIntervals, posSep⟩ :=
    P1BLK.unitProof_P1BLK.2.2 B W M cs hir χ m hm ρ' hρ'
  constructor
  · apply hX_of_blocks cs χ _ (IsCl χ m) (Dset χ m ρ) _ fullIn fullCover fullUnique fullLeast
    · intro C u hC
      exact HXP1BLC2Aux.spanPF_flat cs χ hir hm hC (P1F3R.Dset_sub' χ m ρ C) u
    · intro C u hC
      let T := Tset cs χ m ρ C
      have e := blockIntervals_hX cs χ C u (WF cs χ (Dset χ m ρ C)) T
        (parkBlock cs χ (Dset χ m ρ C) C u) (fun z => P1FCP.Tset_sub cs χ m ρ C z) (by
          ext s
          rw [fullIntervals C u hC])
        (fun v v' f f' => fullSep C u v v' f f' hC)
      rw [hC.2] at e
      exact e.trans ((fullContrib C u hC).trans (by rw [desX_base cs χ hir]))
    · exact fun X hX => (counts X hX).1
  · let Pos (C : Finset ((B →₀ ℝ) × ℕ)) := IsCl χ m C ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs
    apply hX_of_blocks cs χ _ Pos (Dpos χ m ρ') _ posIn posCover posUnique posLeast
    · intro C u hC
      exact HXP1BLC2Aux.spanPF_flat cs χ hir hm hC.1 (fun a ha => (P1FCP.mem_filter_any.1 ha).1) u
    · intro C u hC
      let T (z : W) := C.filter (fun a => P1T51B.H χ m a ∈
        Tset cs (P1T51B.swapC χ) m ρ' (C.image (P1T51B.H χ m)) (z * χ.prod false))
      have e := blockIntervals_hX cs χ C u (WF cs χ (Dpos χ m ρ' C)) T
        (parkBlock cs χ (Dpos χ m ρ' C) C u) (fun z => Finset.filter_subset _ _) (by
          ext s
          rw [posIntervals C u hC])
        (fun v v' f f' => posSep C u v v' f f' hC)
      rw [hC.1.2] at e
      exact e.trans ((posContrib C u hC).trans (by rw [desX_base cs χ hir]))
    · exact fun X hX => (counts X hX).2

end Blocks

end HXP1H12CAux

theorem P1H12C.unitProof_P1H12C : P1H12C.UNIT_P1H12C := by
  intro hkz
  exact HXP1H12CAux.h12_of_block_formulas (P1BLC.unitProof_P1BLC.1 hkz).1 P1BLC.unitProof_P1BLC.2
