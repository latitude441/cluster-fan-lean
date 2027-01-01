/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6LF

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

/-- The generating relation of the cluster order: `C` and `C'` share a ridge with wall root `r`, and `(r, l_x) > 0` for the label `x` of `C` off the ridge. -/
def flipLT {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) : Prop :=
  ∃ r : B →₀ ℝ, P6V.IsWall χ C C' r ∧ ∀ x ∈ C \ C', 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ x)

/-- The printed order: `(C, z)` is later than `(C', z')` if `(z⁻¹ θ, η) < (z'⁻¹ θ, η)`, or `z = z'` and `C` is later than `C'` in the linear
extension given by the rank function `rk`. -/
def later {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) (C : Finset (B →₀ ℝ)) (z : W) (C' : Finset (B →₀ ℝ)) (z' : W) : Prop :=
  F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
      < F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z'⁻¹ θ) η ∨
    (z = z' ∧ rk C' < rk C)

/-- `c ≠ 0` at it, and it is later than every other facet `(C', z')` with
`c ≠ 0`. -/
def IsLastFacet {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) (c : Finset (CPFVtx B) → ℤ)
    (C0 : Finset (B →₀ ℝ)) (z0 : W) : Prop :=
  c (P6V.cfacet χ C0 z0) ≠ 0 ∧
    ∀ C' ∈ P6V.clusters χ, ∀ z' : W, ¬ (C' = C0 ∧ z' = z0) → c (P6V.cfacet χ C' z') ≠ 0 →
      later (cs := cs) θ η rk C0 z0 C' z'

/-- Proposition 5.2, first sentence: every last facet of a non-zero top cycle is the last facet of some `LK(D, z₂)` with coefficient `± 1`. -/
def UNIT_P6LF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ), P6V.IsTopCycle χ o →
      (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      ∀ θ η : B →₀ ℝ,
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1)) →
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M η (Finsupp.single i 1)) →
        Function.Injective (fun z : W =>
          F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η) →
        ∀ rk : Finset (B →₀ ℝ) → ℕ,
          (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, rk C = rk C' → C = C') →
          (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, flipLT χ C C' → rk C < rk C') →
          ∀ c : Finset (CPFVtx B) → ℤ,
            F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
            ∀ C0 ∈ P6V.clusters χ, ∀ z0 : W, IsLastFacet χ θ η rk c C0 z0 →
              ∃ D ∈ P6V.clusters χ, ∃ z₂ : W,
                (P6V.LKc χ o D z₂ (P6V.cfacet χ C0 z0) = 1 ∨ P6V.LKc χ o D z₂ (P6V.cfacet χ C0 z0) = -1) ∧
                ∀ C' ∈ P6V.clusters χ, ∀ z' : W, ¬ (C' = C0 ∧ z' = z0) →
                  P6V.LKc χ o D z₂ (P6V.cfacet χ C' z') ≠ 0 → later (cs := cs) θ η rk C0 z0 C' z'

/-- The existence the printed order needs ("a fixed linear extension of the cluster order"; "theta, eta regular, dominant and generic"): the flip
relation has a linear extension (a rank function, injective on the clusters, increasing along every flip), and strictly dominant `θ`, `η`
exist with `z ↦ (z⁻¹ θ, η)` injective on `W`. -/
def UNIT_P6LX : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs),
      (∃ rk : Finset (B →₀ ℝ) → ℕ,
        (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, rk C = rk C' → C = C') ∧
        (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, flipLT χ C C' → rk C < rk C')) ∧
      (∃ θ η : B →₀ ℝ,
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1)) ∧
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M η (Finsupp.single i 1)) ∧
        Function.Injective (fun z : W =>
          F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η))

def IsLead {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (θ η : B →₀ ℝ) (rk : Finset (B →₀ ℝ) → ℕ) (C0 : Finset (B →₀ ℝ)) (z0 : W) : Prop :=
  C0 ∈ P6V.clusters χ ∧ ∃ c : Finset (CPFVtx B) → ℤ,
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 ∧ IsLastFacet χ θ η rk c C0 z0

/-- Corollary 5.4 (a basis of link cycles), in chain form: the chosen chains are linearly independent over `ℤ` (a family `k` supported on the last facets with zero sum is zero) and every top cycle is a combination of
them (facet by facet, with coefficients supported on the last facets). -/
def UNIT_P6C54 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ), P6V.IsTopCycle χ o →
      (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      ∀ θ η : B →₀ ℝ,
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M θ (Finsupp.single i 1)) →
        (∀ i : B, 0 < F16.CoxeterMatrix.geometricForm M η (Finsupp.single i 1)) →
        Function.Injective (fun z : W =>
          F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η) →
        ∀ rk : Finset (B →₀ ℝ) → ℕ,
          (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, rk C = rk C' → C = C') →
          (∀ C ∈ P6V.clusters χ, ∀ C' ∈ P6V.clusters χ, flipLT χ C C' → rk C < rk C') →
          ∀ Dz : Finset (B →₀ ℝ) → W → Finset (B →₀ ℝ) × W,
            (∀ C0 z0, IsLead χ θ η rk C0 z0 →
              (Dz C0 z0).1 ∈ P6V.clusters χ ∧ P6V.LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 (P6V.cfacet χ C0 z0) ≠ 0 ∧
                ∀ C' ∈ P6V.clusters χ, ∀ z' : W, ¬ (C' = C0 ∧ z' = z0) →
                  P6V.LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 (P6V.cfacet χ C' z') ≠ 0 → later (cs := cs) θ η rk C0 z0 C' z') →
            letI : Fintype W := Fintype.ofFinite W
            (∀ k : Finset (B →₀ ℝ) → W → ℤ,
              (∀ C0 z0, ¬ IsLead χ θ η rk C0 z0 → k C0 z0 = 0) →
              (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
                ∑ C0 ∈ P6V.clusters χ, ∑ z0 : W, k C0 z0 * P6V.LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s = 0) →
              ∀ C0 z0, k C0 z0 = 0) ∧
            (∀ c : Finset (CPFVtx B) → ℤ,
              F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
              ∃ k : Finset (B →₀ ℝ) → W → ℤ, (∀ C0 z0, ¬ IsLead χ θ η rk C0 z0 → k C0 z0 = 0) ∧
                ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
                  c s = ∑ C0 ∈ P6V.clusters χ, ∑ z0 : W, k C0 z0 * P6V.LKc χ o (Dz C0 z0).1 (Dz C0 z0).2 s)

/-- The composition: -/
def UNIT_P6C54C : Prop :=
  UNIT_P6LF → UNIT_P6LX → P6V.UNIT_P6S4C → UNIT_P6C54

end P6LF

namespace HXP6C54CAux

open F1 F16 P6LF P6V

attribute [local instance] F16.CPFVtx.linearOrder

private theorem exists_last_support {I K : Type*} [LinearOrder K]
    (S : Finset I) (key : I → K)
    (hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b)
    (k : I → ℤ) (hnz : ∃ i ∈ S, k i ≠ 0) :
    ∃ a ∈ S, k a ≠ 0 ∧ ∀ b ∈ S, b ≠ a → k b ≠ 0 → key b < key a := by
  classical
  let support := S.filter fun i => k i ≠ 0
  have hne : support.Nonempty := by
    obtain ⟨i, hi, hki⟩ := hnz
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hki⟩⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image support key hne
  obtain ⟨haS, hka⟩ := Finset.mem_filter.mp ha
  refine ⟨a, haS, hka, fun b hb hba hkb => ?_⟩
  exact lt_of_le_of_ne (hmax b (Finset.mem_filter.mpr ⟨hb, hkb⟩))
    (fun h => hba (hkey b hb a haS h))

private theorem triangular_independent {I X K : Type*} [LinearOrder K]
    (S : Finset I) (key : I → K) (f : I → X) (v : I → X → ℤ) (lead : I → Prop)
    (hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b)
    (hlead : ∀ i, lead i → i ∈ S)
    (hdiag : ∀ a ∈ S, lead a → v a (f a) ≠ 0)
    (hupper : ∀ a ∈ S, lead a → ∀ b ∈ S, b ≠ a → v a (f b) ≠ 0 → key b < key a)
    (k : I → ℤ) (hk : ∀ i, ¬ lead i → k i = 0)
    (hsum : ∀ i ∈ S, ∑ j ∈ S, k j * v j (f i) = 0) : ∀ i, k i = 0 := by
  classical
  have lead_of_nonzero (i : I) (hi : k i ≠ 0) : lead i := by
    by_contra h
    exact hi (hk i h)
  intro i
  by_contra hi
  obtain ⟨a, ha, hka, hlast⟩ :=
    exists_last_support S key hkey k ⟨i, hlead i (lead_of_nonzero i hi), hi⟩
  have hsingle : (∑ j ∈ S, k j * v j (f a)) = k a * v a (f a) := by
    refine Finset.sum_eq_single_of_mem a ha ?_
    intro b hb hba
    by_cases hkb : k b = 0
    · simp [hkb]
    have hz : v b (f a) = 0 := by
      by_contra h
      exact lt_asymm (hlast b hb hba hkb)
        (hupper b hb (lead_of_nonzero b hkb) a ha (Ne.symm hba) h)
    simp [hz]
  exact mul_ne_zero hka (hdiag a ha (lead_of_nonzero a hka)) (hsingle.symm.trans (hsum a ha))

private theorem triangular_span {I X K : Type*} [LinearOrder K]
    (S : Finset I) (key : I → K) (f : I → X) (v : I → X → ℤ) (lead : I → Prop)
    (cycle : (X → ℤ) → Prop)
    (hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b)
    (hdiag : ∀ a ∈ S, lead a → v a (f a) * v a (f a) = 1)
    (hupper : ∀ a ∈ S, lead a → ∀ b ∈ S, b ≠ a → v a (f b) ≠ 0 → key b < key a)
    (hlead : ∀ a ∈ S, ∀ c, cycle c → c (f a) ≠ 0 →
      (∀ b ∈ S, b ≠ a → c (f b) ≠ 0 → key b < key a) → lead a)
    (hvcycle : ∀ a ∈ S, lead a → cycle (v a))
    (hsub : ∀ c d, cycle c → cycle d → ∀ m : ℤ, cycle (fun x => c x - m * d x))
    (c : X → ℤ) (hc : cycle c) :
    ∃ k : I → ℤ, (∀ i, ¬ lead i → k i = 0) ∧
      ∀ i ∈ S, c (f i) = ∑ j ∈ S, k j * v j (f i) := by
  classical
  -- A downward closed set of indices bounds the support throughout elimination.
  have span_below (T : Finset I) :
      (∀ a ∈ T, ∀ b ∈ S, key b < key a → b ∈ T) →
      ∀ c, cycle c → (∀ b ∈ S, c (f b) ≠ 0 → b ∈ T) →
      ∃ k : I → ℤ, (∀ i, ¬ lead i → k i = 0) ∧
        ∀ i ∈ S, c (f i) = ∑ j ∈ S, k j * v j (f i) := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hdown c hc hsupport
      by_cases hnz : ∃ i ∈ S, c (f i) ≠ 0
      · obtain ⟨a, ha, hca, hlast⟩ := exists_last_support S key hkey (fun i => c (f i)) hnz
        have haT := hsupport a ha hca
        have haLead := hlead a ha c hc hca hlast
        let U := S.filter fun b => key b < key a
        have hUT : U ⊂ T := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro b hb
            obtain ⟨hbS, hba⟩ := Finset.mem_filter.mp hb
            exact hdown a haT b hbS hba
          · intro e
            exact (lt_irrefl (key a)) (Finset.mem_filter.mp (e.symm ▸ haT : a ∈ U)).2
        have hdownU : ∀ i ∈ U, ∀ j ∈ S, key j < key i → j ∈ U := by
          intro i hi j hj hji
          exact Finset.mem_filter.mpr ⟨hj, hji.trans (Finset.mem_filter.mp hi).2⟩
        let m := c (f a) * v a (f a)
        let residual : X → ℤ := fun x => c x - m * v a x
        have hpivot : m * v a (f a) = c (f a) := by
          dsimp only [m]
          rw [mul_assoc, hdiag a ha haLead, mul_one]
        have hresSupport : ∀ b ∈ S, residual (f b) ≠ 0 → b ∈ U := by
          intro b hb hres
          have hba : b ≠ a := by
            rintro rfl
            exact hres (by simp [residual, hpivot])
          refine Finset.mem_filter.mpr ⟨hb, ?_⟩
          by_cases hcb : c (f b) = 0
          · have hvb : v a (f b) ≠ 0 := by
              intro h
              exact hres (by simp [residual, hcb, h])
            exact hupper a ha haLead b hb hba hvb
          · exact hlast b hb hba hcb
        obtain ⟨k, hk, hrep⟩ :=
          ih U hUT hdownU residual (hsub c (v a) hc (hvcycle a ha haLead) m) hresSupport
        refine ⟨fun b => k b + if b = a then m else 0, ?_, ?_⟩
        · intro b hb
          have hba : b ≠ a := by
            rintro rfl
            exact hb haLead
          simp [hk b hb, hba]
        · intro b hb
          have hsingle : (∑ j ∈ S, (if j = a then m else 0) * v j (f b)) = m * v a (f b) := by
            rw [Finset.sum_eq_single_of_mem a ha]
            · simp
            · intro j _ hja
              simp [hja]
          simp only [add_mul, Finset.sum_add_distrib, hsingle, ← hrep b hb]
          exact (sub_add_cancel _ _).symm
      · refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
        intro b hb
        have hzero : c (f b) = 0 := by
          by_contra h
          exact hnz ⟨b, hb, h⟩
        simp [hzero]
  exact span_below S (fun _ _ _ hb _ => hb) c hc (fun _ hb _ => hb)

section Facets

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

private theorem cfacet_as_FF (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (z : W) :
    cfacet χ C z = F60.Ridge.FF cs χ C (z * χ.prod false) := by
  have vertex_eq (a : B →₀ ℝ) : P6V.vtx χ z a =
      (⟨a, CoxeterSystem.geometricRepresentation cs (z * χ.prod false) (xv χ a)⟩ : CPFVtx B) := by
    unfold P6V.vtx P6V.lpt
    rw [F16.Glue.geometricRepresentation_mul_apply]
  apply Finset.ext
  intro u
  simp only [P6V.cfacet, F60.Ridge.FF, Finset.mem_image, vertex_eq]

private theorem top_faces_iff_cfacet (χ : Bicolouring cs) (s : Finset (CPFVtx B)) :
    s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) ↔
      ∃ C ∈ clusters χ, ∃ z : W, cfacet χ C z = s := by
  classical
  let : LinearOrder (B →₀ ℝ) := P6V.rootOrder B
  have cluster_iff (C : Finset (B →₀ ℝ)) :
      C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
    change C ∈ F1.facets (gammaC χ) ↔ _
    rw [F1.Glue.mem_facets_iff]
    constructor
    · rintro ⟨hC, hmax⟩
      obtain ⟨D, hD, hCD, hcard⟩ := (F60.gamma_pure cs χ C hC).2
      exact ⟨hC, (congrArg Finset.card (hmax D hD hCD)).trans hcard⟩
    · rintro ⟨hC, hcard⟩
      refine ⟨hC, fun D hD hCD => Finset.eq_of_subset_of_card_le hCD ?_⟩
      rw [hcard]
      exact (F60.gamma_pure cs χ D hD).1
  constructor
  · intro hs
    obtain ⟨hs, hcard⟩ := F1.Glue.mem_faces_iff.mp hs
    obtain ⟨C, hC, w, rfl⟩ := (F60.Ridge.mem_cpf' cs χ s).mp hs
    rw [F60.Ridge.card_FF] at hcard
    have hc : C.card = Fintype.card B := by omega
    refine ⟨C, (cluster_iff C).mpr ⟨hC, hc⟩, w * (χ.prod false)⁻¹, ?_⟩
    simp [cfacet_as_FF, mul_assoc]
  · rintro ⟨C, hC, z, rfl⟩
    obtain ⟨hface, hcard⟩ := (cluster_iff C).mp hC
    rw [cfacet_as_FF, F1.Glue.mem_faces_iff, F60.Ridge.card_FF]
    exact ⟨(F60.Ridge.mem_cpf' cs χ _).mpr ⟨C, hface, _, rfl⟩, by omega⟩

private theorem link_diagonal_square [DecidableEq B] (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ)
    (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1)
    {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) {s : Finset (CPFVtx B)}
    (hnz : LKc χ o D z s ≠ 0) : LKc χ o D z s * LKc χ o D z s = 1 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let partners (C : Finset (B →₀ ℝ)) := (Finset.univ : Finset W).filter (Partner χ C D)
  let term (C : Finset (B →₀ ℝ)) (ρ : W) :=
    if cfacet χ C (z * ρ⁻¹) = s then o C * osign χ C (z * ρ⁻¹) else 0
  change (∑ C ∈ clusters χ, ∑ ρ ∈ partners C, term C ρ) ≠ 0 at hnz
  obtain ⟨C, hC, ρ, hρ, hfacet⟩ :
      ∃ C ∈ clusters χ, ∃ ρ ∈ partners C, cfacet χ C (z * ρ⁻¹) = s := by
    by_contra! hnone
    apply hnz
    exact Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun ρ hρ =>
      ite_eq_right (hnone C hC ρ hρ)
  have houter : (∑ E ∈ clusters χ, ∑ σ ∈ partners E, term E σ) =
      ∑ σ ∈ partners C, term C σ := by
    refine Finset.sum_eq_single_of_mem C hC fun E _ hEC => Finset.sum_eq_zero fun σ _ => ?_
    apply ite_eq_right
    intro he
    apply hEC
    exact F60.Ridge.FF_inj_f cs χ (by simpa only [cfacet_as_FF] using he.trans hfacet.symm)
  have hinner : (∑ σ ∈ partners C, term C σ) = term C ρ := by
    refine Finset.sum_eq_single_of_mem ρ hρ fun σ hσ hne => ?_
    have hjoined := P6V.unitProof_P6JU B W M cs hirr χ C hC D hD (1 : W)
    have he := hjoined.1 (1 * σ) (1 * ρ) (hjoined.2.1 σ (Finset.mem_filter.mp hσ).2)
      (hjoined.2.1 ρ (Finset.mem_filter.mp hρ).2)
    exact (hne (by simpa only [one_mul] using he)).elim
  have hval : LKc χ o D z s = o C * osign χ C (z * ρ⁻¹) := by
    change (∑ E ∈ clusters χ, ∑ σ ∈ partners E, term E σ) = _
    rw [houter, hinner]
    exact ite_eq_left hfacet
  have ho2 : o C * o C = 1 := by
    rcases ho C hC with h | h <;> simp [h]
  have hs2 : osign χ C (z * ρ⁻¹) * osign χ C (z * ρ⁻¹) = 1 := by
    unfold osign
    rw [← mul_pow]
    norm_num
  calc
    LKc χ o D z s * LKc χ o D z s =
        (o C * o C) * (osign χ C (z * ρ⁻¹) * osign χ C (z * ρ⁻¹)) := by rw [hval]; ring
    _ = 1 := by rw [ho2, hs2, one_mul]

end Facets

private theorem basis_from_link_cycles (hCycle : P6V.UNIT_P6S4C) : P6LF.UNIT_P6C54 := by
  classical
  intro B W _ _ M _ _ cs hirr hcryst χ o ho hor θ η _ _ hgeneric rk hrk _ Dz hDz
  let : Fintype W := Fintype.ofFinite W
  let I := Finset (B →₀ ℝ) × W
  let X := Finset (CPFVtx B)
  let S : Finset I := clusters χ ×ˢ (Finset.univ : Finset W)
  let f (a : I) : X := cfacet χ a.1 a.2
  let v (a : I) : X → ℤ := LKc χ o (Dz a.1 a.2).1 (Dz a.1 a.2).2
  let lead (a : I) : Prop := IsLead χ θ η rk a.1 a.2
  let cycle (c : X → ℤ) : Prop :=
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0
  let score (z : W) :=
    F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
  let key (a : I) : ℝ ×ₗ ℕ := toLex (-score a.2, rk a.1)
  have compare (a b : I) : key b < key a ↔ later (cs := cs) θ η rk a.1 a.2 b.1 b.2 := by
    change toLex (-score b.2, rk b.1) < toLex (-score a.2, rk a.1) ↔
      score a.2 < score b.2 ∨ (a.2 = b.2 ∧ rk b.1 < rk a.1)
    rw [Prod.Lex.toLex_lt_toLex]
    constructor
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl (neg_lt_neg_iff.mp h)
      · have heq : score a.2 = score b.2 := by linarith
        exact Or.inr ⟨hgeneric heq, hr⟩
    · rintro (h | ⟨h, hr⟩)
      · exact Or.inl (neg_lt_neg h)
      · exact Or.inr ⟨congrArg (fun z => -score z) h.symm, hr⟩
  have hkey : ∀ a ∈ S, ∀ b ∈ S, key a = key b → a = b := by
    intro a ha b hb hab
    have hs : -score a.2 = -score b.2 := congrArg (fun t : ℝ ×ₗ ℕ => (ofLex t).1) hab
    have hs' : score a.2 = score b.2 := by linarith
    have hr : rk a.1 = rk b.1 := congrArg (fun t : ℝ ×ₗ ℕ => (ofLex t).2) hab
    exact Prod.ext (hrk _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp hb).1 hr) (hgeneric hs')
  have hlead : ∀ a, lead a → a ∈ S := by
    intro a ha
    exact Finset.mem_product.mpr ⟨ha.1, Finset.mem_univ _⟩
  have hnonzero (a : I) (ha : lead a) : v a (f a) ≠ 0 := (hDz _ _ ha).2.1
  have hdiag : ∀ a ∈ S, lead a → v a (f a) * v a (f a) = 1 := by
    intro a _ ha
    exact link_diagonal_square hirr χ o hor (hDz _ _ ha).1 _ (hnonzero a ha)
  have hupper : ∀ a ∈ S, lead a → ∀ b ∈ S, b ≠ a → v a (f b) ≠ 0 → key b < key a := by
    intro a _ hla b hb hba hv
    have hne : ¬ (b.1 = a.1 ∧ b.2 = a.2) := fun h => hba (Prod.ext h.1 h.2)
    exact (compare a b).mpr ((hDz _ _ hla).2.2 _ (Finset.mem_product.mp hb).1 _ hne hv)
  have hmakeLead : ∀ a ∈ S, ∀ c, cycle c → c (f a) ≠ 0 →
      (∀ b ∈ S, b ≠ a → c (f b) ≠ 0 → key b < key a) → lead a := by
    intro a ha c hc hca hlast
    refine ⟨(Finset.mem_product.mp ha).1, c, hc, hca, ?_⟩
    intro C hC z hne hnz
    have hb : (C, z) ∈ S := Finset.mem_product.mpr ⟨hC, Finset.mem_univ z⟩
    have hba : (C, z) ≠ a := fun e => hne ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    exact (compare a (C, z)).mp (hlast (C, z) hb hba hnz)
  have hvcycle : ∀ a ∈ S, lead a → cycle (v a) := by
    intro a _ ha
    exact hCycle B W M cs hirr hcryst χ o ho _ (hDz _ _ ha).1 _
  have hsub : ∀ c d, cycle c → cycle d → ∀ m : ℤ, cycle (fun s => c s - m * d s) := by
    intro c d hc hd m
    let boundary := F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
    change boundary (fun s => c s.1) = 0 at hc
    change boundary (fun s => d s.1) = 0 at hd
    change boundary (fun s => c s.1 - m * d s.1) = 0
    calc
      _ = boundary ((fun s => c s.1) - m • (fun s => d s.1)) := by
        apply congrArg boundary
        funext s
        simp [zsmul_eq_mul]
      _ = 0 := by rw [map_sub, map_smul, hc, hd, smul_zero, sub_zero]
  have sum_by_cluster (k : I → ℤ) (s : X) :
      (∑ a ∈ S, k a * v a s) = ∑ C ∈ clusters χ, ∑ z : W, k (C, z) * v (C, z) s := by
    exact Finset.sum_product (clusters χ) (Finset.univ : Finset W) (fun a => k a * v a s)
  constructor
  · intro k hk hzero
    let coeff (a : I) := k a.1 a.2
    have hsum : ∀ a ∈ S, ∑ b ∈ S, coeff b * v b (f a) = 0 := by
      intro a ha
      have hface := (top_faces_iff_cfacet χ (f a)).mpr
        ⟨a.1, (Finset.mem_product.mp ha).1, a.2, rfl⟩
      rw [sum_by_cluster]
      exact hzero _ hface
    intro C z
    exact triangular_independent S key f v lead hkey hlead (fun a _ => hnonzero a)
      hupper coeff (fun a => hk a.1 a.2) hsum (C, z)
  · intro c hc
    obtain ⟨coeff, hcoeff, hrep⟩ :=
      triangular_span S key f v lead cycle hkey hdiag hupper hmakeLead hvcycle hsub c hc
    refine ⟨fun C z => coeff (C, z), fun C z => hcoeff (C, z), ?_⟩
    intro s hs
    obtain ⟨C, hC, z, rfl⟩ := (top_faces_iff_cfacet χ s).mp hs
    have ha : (C, z) ∈ S := Finset.mem_product.mpr ⟨hC, Finset.mem_univ z⟩
    simpa only [sum_by_cluster] using hrep (C, z) ha

end HXP6C54CAux

theorem P6LF.unitProof_P6C54C : P6LF.UNIT_P6C54C := by
  intro _ _ hCycle
  exact HXP6C54CAux.basis_from_link_cycles hCycle
