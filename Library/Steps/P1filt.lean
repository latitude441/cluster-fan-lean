/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1hom
public import Library.Steps.P1i72

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1FILT

open F1 F16 FUSS P1OF

/-- The determinant `det(g) = (-1)^ℓ(g)` as a representation of a subgroup `G` of `W` on `ℤ`. -/
noncomputable def detRep {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (G : Subgroup W) :
    Representation ℤ G ℤ where
  toFun g := ((-1 : ℤ) ^ cs.length (g : W)) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by
    ext
    have hm : cs.length ((g : W) * (h : W)) % 2 = (cs.length (g : W) + cs.length (h : W)) % 2 := cs.length_mul_mod_two _ _
    have e : (-1 : ℤ) ^ cs.length ((g : W) * (h : W)) = (-1 : ℤ) ^ cs.length (g : W) * (-1 : ℤ) ^ cs.length (h : W) := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two (n := cs.length ((g : W) * (h : W))), hm, ← neg_one_pow_eq_pow_mod_two]
    first | rfl | simp [e, mul_assoc]

open Classical in
/-- The filtration of the top integral cycles of one frame `(κ, ρ, Fam)` by the clusters, with subquotients the induced modules. -/
def FILT {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (κ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ) (Fam : Finset ((B →₀ ℝ) × ℕ) → Prop) : Prop :=
  ∀ C : Finset ((B →₀ ℝ) × ℕ), Fam C →
    let G : Subgroup W := Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ C) : Finset W) : Set W)
    -- the integral top cycles supported up to and including `C`, and the stability of that group under `W`
    (∀ (w : W) (z : Finset (FussVtx B) → ℚ), P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
      (∀ S, z S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C ∨ ∃ y : W, S = pf κ C y) →
        P1HOM.IsTopCyc cs κ m ρ Fam (P1HOM.actCh cs w z) ∧ (∀ S, ∃ k : ℤ, P1HOM.actCh cs w z S = (k : ℚ)) ∧
        (∀ S, P1HOM.actCh cs w z S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C ∨ ∃ y : W, S = pf κ C y)) ∧
    ∃ ψ : Representation.IndV G.subtype (detRep cs G) →ₗ[ℤ] (Finset (FussVtx B) → ℚ),
      (∀ x, P1HOM.IsTopCyc cs κ m ρ Fam (ψ x) ∧ (∀ S, ∃ k : ℤ, ψ x S = (k : ℚ)) ∧
        ∀ S, ψ x S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C ∨ ∃ y : W, S = pf κ C y) ∧
      (∀ (w : W) (x : Representation.IndV G.subtype (detRep cs G)) (S : Finset (FussVtx B)), S ∉ P1HOM.facBefore κ ρ Fam C →
        ψ (Representation.ind G.subtype (detRep cs G) w x) S = P1HOM.actCh cs w (ψ x) S) ∧
      (∀ x, (∀ S, ψ x S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C) → x = 0) ∧
      (∀ z : Finset (FussVtx B) → ℚ, P1HOM.IsTopCyc cs κ m ρ Fam z → (∀ S, ∃ k : ℤ, z S = (k : ℚ)) →
        (∀ S, z S ≠ 0 → S ∈ P1HOM.facBefore κ ρ Fam C ∨ ∃ y : W, S = pf κ C y) →
          ∃ x, ∀ S, S ∉ P1HOM.facBefore κ ρ Fam C → z S = ψ x S)

/-- Theorem 1.4, the filtration with the induced subquotients, both complexes, irreducible `W`. -/
def UNIT_P1FILT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
    ∀ ρ' : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ' →
      FILT cs χ m ρ (IsCl χ m) ∧ FILT cs (P1T51B.swapC χ) m ρ' (P1HOM.Fam χ m)

end P1FILT

namespace HXP1FILTAux

open F1 F16 FUSS P1OF P1HOM P1REL P1I72 Representation
open scoped BigOperators MonoidAlgebra TensorProduct

open private Admissible full_admissible positive_admissible wf_one wf_mul wf_inv
  aB_support aB_on_facet boundary det_mul sign_sq from Library.Steps.P1hom
open private top_facet restr_rel restr_boundary facet_outside from Library.Steps.P1rel
open private sum_integral sum_support sum_cycle from Library.Steps.P1i72

noncomputable section

set_option linter.unusedSectionVars false

private theorem exists_ind_lift {W Y : Type*} [Group W] [AddCommGroup Y]
    (G : Subgroup W) (τ : Representation ℤ G ℤ) (v : W → Y)
    (hv : ∀ (g : G) (h : W) (a : ℤ), τ g a • v ((g : W) * h) = a • v h) :
    ∃ f : IndV G.subtype τ →ₗ[ℤ] Y, ∀ h a, f (IndV.mk G.subtype τ h a) = a • v h := by
  let F : MonoidAlgebra ℤ W →ₗ[ℤ] (ℤ →ₗ[ℤ] Y) :=
    Finsupp.linearCombination ℤ (fun h : W => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (v h)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  let T := TensorProduct.lift F
  have hT (h : W) (a : ℤ) : T (MonoidAlgebra.single h 1 ⊗ₜ[ℤ] a) = a • v h := by
    simp [T, F, LinearMap.smulRight_apply]
  have hcoin (g : G) : T ∘ₗ (Representation.tprod ((leftRegular ℤ W).comp G.subtype) τ) g = T := by
    apply TensorProduct.ext
    apply MonoidAlgebra.lhom_ext'
    intro h
    apply LinearMap.ext_ring
    apply LinearMap.ext
    intro a
    change T ((Representation.tprod ((leftRegular ℤ W).comp G.subtype) τ) g
      (MonoidAlgebra.single h 1 ⊗ₜ[ℤ] a)) = T (MonoidAlgebra.single h 1 ⊗ₜ[ℤ] a)
    simpa only [Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply,
      Subgroup.subtype_apply, ofMulAction_single, smul_eq_mul, hT] using hv g h a
  refine ⟨Coinvariants.lift _ T hcoin, ?_⟩
  intro h a
  exact hT h a

private theorem mk_subgroup_mul {W : Type*} [Group W] (G : Subgroup W)
    (τ : Representation ℤ G ℤ) (g : G) (h : W) (a : ℤ) :
    IndV.mk G.subtype τ ((g : W) * h) a = IndV.mk G.subtype τ h (τ g⁻¹ a) := by
  simp [IndV.mk, ofMulAction_single]

/-- The classes indexed by any choice of representatives of the left cosets span the induced module. -/
private theorem ind_coset_expansion {W : Type*} [Group W]
    (G : Subgroup W) (τ : Representation ℤ G ℤ) [Fintype (W ⧸ G)]
    (x : IndV G.subtype τ) :
    ∃ f : W ⧸ G → ℤ, x = ∑ q, f q • IndV.mk G.subtype τ q.out⁻¹ 1 := by
  classical
  let v (q : W ⧸ G) := IndV.mk G.subtype τ q.out⁻¹ 1
  let L := Fintype.linearCombination ℤ v
  have hgen (h : W) : IndV.mk G.subtype τ h 1 ∈ L.range := by
    let q : W ⧸ G := QuotientGroup.mk h⁻¹
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul G h⁻¹
    have he : q.out⁻¹ = ((g⁻¹ : G) : W) * h := by
      change (QuotientGroup.mk h⁻¹ : W ⧸ G).out⁻¹ = _
      rw [hg, mul_inv_rev, inv_inv]
      rfl
    refine ⟨Pi.single q (τ g⁻¹ 1), ?_⟩
    rw [show L = Fintype.linearCombination ℤ v from rfl, Fintype.linearCombination_apply_single]
    change τ g⁻¹ 1 • IndV.mk G.subtype τ q.out⁻¹ 1 = _
    rw [← map_smul, smul_eq_mul, mul_one, he, mk_subgroup_mul, inv_inv]
    have hτ : τ g (τ g⁻¹ 1) = 1 := by
      simp only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hτ]
  have hQ : L.range.mkQ = 0 := by
    apply IndV.hom_ext
    intro h
    apply LinearMap.ext_ring
    exact (Submodule.Quotient.mk_eq_zero _).2 (hgen h)
  have hx : x ∈ L.range := (Submodule.Quotient.mk_eq_zero _).1 (by
    change L.range.mkQ x = 0
    rw [hQ, LinearMap.zero_apply])
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, hf.symm⟩

section Filtration

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {κ : Bicolouring cs} {m : ℕ}

local notation "Λ" => (B →₀ ℝ) × ℕ
local notation "Cl" => Finset Λ
local notation "Face" => Finset (FussVtx B)
local notation "Chain" => Face → ℚ

private theorem one_frame {ρ : Λ → ℕ} {family : Cl → Prop}
    (hirr : IsIrreducible M) (hm : 1 ≤ m) (hρ : IsLabOrd cs κ m ρ)
    (hadm : Admissible (κ := κ) (m := m) ρ family)
    (h713 : REL713 cs κ m ρ family) (h714 : RED714 cs κ m ρ family)
    (h72 : PROP72F cs κ m ρ family) : P1FILT.FILT cs κ m ρ family := by
  classical
  obtain ⟨d0, d, coeff, β, hspec⟩ := h72.1
  intro C hC
  obtain ⟨_, hcoset, htri, hβ, hcov⟩ := (h72.2 d0 d coeff β hspec).1 C hC
  let G := Subgroup.closure ((P1C53B.WF cs κ (Dset κ m ρ C) : Finset W) : Set W)
  let τ := P1FILT.detRep cs G
  let : Fintype (W ⧸ G) := Fintype.ofFinite _
  change _ ∧ ∃ ψ : IndV G.subtype τ →ₗ[ℤ] Chain, _
  have memG (u : W) : u ∈ G ↔ u ∈ P1C53B.WF cs κ (Dset κ m ρ C) := by
    constructor
    · intro hu
      exact Subgroup.closure_induction
        (p := fun w _ => w ∈ P1C53B.WF cs κ (Dset κ m ρ C))
        (fun _ hw => hw) (wf_one _) (fun _ _ _ _ hx hy => wf_mul hx hy)
        (fun _ _ hx => wf_inv hx) hu
    · intro hu
      exact Subgroup.subset_closure
        (show u ∈ ((P1C53B.WF cs κ (Dset κ m ρ C) : Finset W) : Set W) from hu)
  let past := facBefore κ ρ family C
  have noPast (u : W) : pf κ C u ∉ past :=
    fun hu => facet_outside hadm hC u ⟨_, hu, Finset.Subset.rfl⟩
  have triangular (u : W) (S : Face) (hS : S ∉ past) :
      β C u S = aB cs κ m ρ C u S :=
    sub_eq_zero.mp (not_ne_iff.mp (fun hn => hS (htri u S hn)))
  have inside {z : Chain} (hz : IsTopCyc cs κ m ρ family z) (hzI : IsIntCh z)
      (hs : ∀ S, z S ≠ 0 → S ∈ past ∨ ∃ u : W, S = pf κ C u) :
      IsCycI cs κ m ρ family C z := by
    refine ⟨hzI, ?_, hz.2⟩
    intro S hS
    obtain ⟨D, u, hD, hDC, rfl⟩ :
        ∃ (D : Cl) (u : W), family D ∧ (D = C ∨ lexLt ρ D C) ∧ S = pf κ D u := by
      rcases hs S hS with h | ⟨u, rfl⟩
      · obtain ⟨D, u, hD, hDC, rfl⟩ := h
        exact ⟨D, u, hD, Or.inr hDC, rfl⟩
      · exact ⟨C, u, hC, Or.inl rfl, rfl⟩
    exact ⟨⟨D, u, hD, hDC, Finset.Subset.rfl⟩, by rw [P1FCP.pf_card, (hadm.1 D hD).2]⟩
  refine ⟨?_, ?_⟩
  · intro w z hz hzI hs
    have h := (h714.2 C hC).1 w z (inside hz hzI hs)
    have facets (S : Face) (hS : actCh cs w z S ≠ 0) :=
      top_facet hadm (h.2.1 S hS).1 (h.2.1 S hS).2
    refine ⟨⟨?_, h.2.2⟩, h.1, ?_⟩
    · intro S hS
      obtain ⟨D, u, hD, _, he⟩ := facets S hS
      exact ⟨D, u, hD, he⟩
    · intro S hS
      obtain ⟨D, u, hD, rfl | hDC, he⟩ := facets S hS
      · exact Or.inr ⟨u, he⟩
      · exact Or.inl ⟨D, u, hD, hDC, he⟩
  let eps (u : W) : ℤ := (-1) ^ cs.length u
  have eps_cast (u : W) : (eps u : ℚ) = (-1 : ℚ) ^ cs.length u := by simp [eps]
  have eps_mul (u v : W) : eps (u * v) = eps u * eps v := by
    exact_mod_cast (show (eps (u * v) : ℚ) = (eps u : ℚ) * (eps v : ℚ) by
      simpa only [eps_cast] using det_mul (cs := cs) u v)
  have eps_inv (u : W) : eps u⁻¹ = eps u := by simp [eps, cs.length_inv]
  have eps_sq (u : W) : eps u * eps u = 1 := by
    exact_mod_cast (show (eps u : ℚ) * (eps u : ℚ) = 1 by
      simpa only [eps_cast] using sign_sq (cs.length u))
  have τ_apply (g : G) (a : ℤ) : τ g a = eps (g : W) * a := by
    change (eps (g : W) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) a = eps (g : W) * a
    rw [LinearMap.smul_apply, LinearMap.id_apply, Int.zsmul_eq_mul]
  have cov (u w : W) : actCh cs w (β C u) = eps w • β C (w * u) := by
    rw [← Int.cast_smul_eq_zsmul ℚ, eps_cast]
    exact hcov u w
  -- The sign of the inverse representative makes the block lift equivariant.
  let v (h : W) : Chain := eps h⁻¹ • β C h⁻¹
  have hv (g : G) (h : W) (a : ℤ) : τ g a • v ((g : W) * h) = a • v h := by
    have he : β C (h⁻¹ * (g : W)⁻¹) = β C h⁻¹ := by
      symm
      apply hcoset
      exact (memG _).1 (by simp)
    simp only [v, τ_apply, mul_inv_rev, eps_mul, eps_inv (g : W), he, smul_smul]
    congr 1
    calc
      (eps (g : W) * a) * (eps h⁻¹ * eps (g : W)) =
          (eps (g : W) * eps (g : W)) * (a * eps h⁻¹) := by ring
      _ = _ := by rw [eps_sq, one_mul]
  obtain ⟨ψ, hψ⟩ := exists_ind_lift G τ v hv
  have hgen (u : W) (a : ℤ) : ψ (IndV.mk G.subtype τ u⁻¹ a) = (a * eps u) • β C u := by
    simp only [hψ, v, inv_inv, smul_smul]
  have βsupport (u : W) (S : Face) (hS : β C u S ≠ 0) :
      S ∈ past ∨ ∃ y : W, S = pf κ C y := by
    by_cases ht : S ∈ past
    · exact Or.inl ht
    · rw [triangular u S ht] at hS
      obtain ⟨y, _, he⟩ := aB_support hS
      exact Or.inr ⟨y, he⟩
  have coord (i j : W ⧸ G) :
      ψ (IndV.mk G.subtype τ i.out⁻¹ 1) (pf κ C j.out) = if i = j then 1 else 0 := by
    rw [hgen, one_mul, ← Int.cast_smul_eq_zsmul ℚ, eps_cast, Pi.smul_apply, smul_eq_mul,
      triangular _ _ (noPast j.out), aB_on_facet hirr hm hρ (hadm.1 C hC)]
    have he : i.out⁻¹ * j.out ∈ P1C53B.WF cs κ (Dset κ m ρ C) ↔ i = j := by
      rw [← memG, ← QuotientGroup.eq]
      simp only [QuotientGroup.out_eq']
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (he.mpr rfl), ite_eq_left rfl]
      exact sign_sq _
    · rw [ite_eq_right (mt he.mp hij), ite_eq_right hij, mul_zero]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := ind_coset_expansion G τ x
    let k (q : W ⧸ G) := f q * eps q.out
    have hsum : ψ (∑ q, f q • IndV.mk G.subtype τ q.out⁻¹ 1) =
        ∑ q, (k q : ℚ) • β C q.out := by
      simp only [map_sum, map_smul, hgen, one_mul, smul_smul, Int.cast_smul_eq_zsmul, k]
    rw [hsum]
    have hsupp (S : Face) (hS : (∑ q, (k q : ℚ) • β C q.out) S ≠ 0) :=
      sum_support Finset.univ k (fun q => β C q.out) hS
    refine ⟨⟨?_, ?_⟩, sum_integral _ _ _ (fun q _ => (hβ q.out).1), ?_⟩
    · intro S hS
      obtain ⟨q, _, hq⟩ := hsupp S hS
      exact (hβ q.out).2.1 S hq
    · exact sum_cycle (cs := cs) (κ := κ) (m := m) (ρ := ρ) _ _ _
        (fun q _ => (hβ q.out).2.2)
    · intro S hS
      obtain ⟨q, _, hq⟩ := hsupp S hS
      exact βsupport q.out S hq
  · intro w x S _
    let T : Chain →ₗ[ℤ] Chain :=
      ⟨⟨actCh cs w, by intros; rfl⟩, by intros; rfl⟩
    have h : ψ ∘ₗ Representation.ind G.subtype τ w = T ∘ₗ ψ := by
      apply IndV.hom_ext
      intro h
      apply LinearMap.ext_ring
      change ψ (Representation.ind G.subtype τ w (IndV.mk G.subtype τ h 1)) =
        T (ψ (IndV.mk G.subtype τ h 1))
      rw [ind_mk, hψ, hψ, one_smul, one_smul]
      change eps ((h * w⁻¹)⁻¹) • β C ((h * w⁻¹)⁻¹) = T (eps h⁻¹ • β C h⁻¹)
      rw [mul_inv_rev, inv_inv, eps_mul, map_smul]
      change _ = eps h⁻¹ • actCh cs w (β C h⁻¹)
      rw [cov, smul_smul, mul_comm (eps h⁻¹) (eps w)]
    exact congrFun (LinearMap.congr_fun h x) S
  · intro x hx
    obtain ⟨f, rfl⟩ := ind_coset_expansion G τ x
    have hf (j : W ⧸ G) : f j = 0 := by
      have hzero := not_ne_iff.mp (fun hn => noPast j.out (hx _ hn))
      have hval : ψ (∑ i, f i • IndV.mk G.subtype τ i.out⁻¹ 1) (pf κ C j.out) = (f j : ℚ) := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single j]
        · rw [coord, ite_eq_left rfl, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, mul_one]
        · intro i _ hij
          rw [coord, ite_eq_right hij, smul_zero]
        · simp
      exact_mod_cast hval.symm.trans hzero
    simp [hf]
  · intro z hz hzI hs
    have hzC := inside hz hzI hs
    have hr : IsRelCh κ ρ family C ((Fintype.card B : ℤ) - 1) (restrOut κ ρ family C z) := by
      apply restr_rel hzI
      intro S hS
      obtain ⟨hS', hn⟩ := hzC.2.1 S hS
      exact ⟨hS', by omega⟩
    have hb : relBdy cs κ m ρ family C (restrOut κ ρ family C z) = 0 := by
      rw [restr_boundary, hz.2]
      funext S
      simp [restrOut]
    obtain ⟨s, f, hf⟩ := (h713 C hC).2.2.2.2 _ hr hb
    refine ⟨∑ u ∈ s, IndV.mk G.subtype τ u⁻¹ (f u * eps u), ?_⟩
    intro S hS
    have he : z S = restrOut κ ρ family C z S := by
      by_cases hzero : z S = 0
      · simp [restrOut, hzero]
      · obtain ⟨u, rfl⟩ := (hs S hzero).resolve_left hS
        simp [restrOut, facet_outside hadm hC u]
    calc
      z S = restrOut κ ρ family C z S := he
      _ = _ := by
        rw [hf, map_sum]
        simp only [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro u _
        rw [hgen, mul_assoc, eps_sq, mul_one, ← Int.cast_smul_eq_zsmul ℚ,
          Pi.smul_apply, Pi.smul_apply, triangular u S hS]

end Filtration

private theorem both_frames : P1FILT.UNIT_P1FILT := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ ρ' hρ'
  have rel : P1REL.PROP71R := P1REL.unitProof_P1REL
  have basis : P1I72.PROP72 := P1I72.unitProof_P1I72
  obtain ⟨⟨_, hr, hs⟩, _, hr', hs'⟩ := rel B W M cs hirr χ m hm ρ hρ ρ' hρ'
  obtain ⟨hb, hb'⟩ := basis B W M cs hirr χ m hm ρ hρ ρ' hρ'
  exact ⟨one_frame hirr hm hρ (full_admissible hirr hm hρ) hr hs hb,
    one_frame hirr hm hρ' (positive_admissible hirr hm hρ') hr' hs' hb'⟩

end

end HXP1FILTAux

theorem P1FILT.unitProof_P1FILT : P1FILT.UNIT_P1FILT := by
  exact HXP1FILTAux.both_frames
