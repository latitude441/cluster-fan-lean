/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.P6tha
public import Library.Steps.Cpfs
public import Library.Steps.Sphrz

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6THAW

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The link map on a top cochain `φ`: the sum over the facets `(D, z)` of the coordinate of `φ` on `o[D, z]` times `LK(D, z)`. -/
noncomputable def Phi [Finite W] (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (φ : Finset (CPFVtx B) → ℤ)
    (s : Finset (CPFVtx B)) : ℤ :=
  letI : Fintype W := Fintype.ofFinite W
  ∑ D ∈ P6V.clusters χ, ∑ z : W, (o D * P6V.osign χ D z * φ (P6V.cfacet χ D z)) * P6V.LKc χ o D z s

/-- The coboundary of a cochain `ψ` on the ridges, evaluated on a face `s`. -/
noncomputable def cob (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) : ℤ :=
  ∑ v ∈ s, F1.sign s v * ψ (s.erase v)

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `g`. -/
noncomputable def vsign (g : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

/-- Lemma 4.3 (2) and the composite identity of (3): `Φ` kills coboundaries, and `u S Φ = (-1)^n Φ u SR`. -/
def LINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      (∀ (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)), Phi χ o (cob ψ) s = 0) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s))

/-- Theorem A on the objects of the sixth paper. -/
def THMA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ),
      P6V.IsTopCycle χ o → (∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1) →
      -- the values of Φ are top cycles
      (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Phi χ o φ s.1) = 0) ∧
      -- the kernel of Φ is exactly the coboundaries
      (∀ φ : Finset (CPFVtx B) → ℤ,
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), Phi χ o φ s = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = cob ψ s) ∧
      -- Φ is onto the top cycles
      (∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), c s = Phi χ o φ s) ∧
      -- u S Φ = (-1)^n Φ u SR
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s))

/-- Theorem A relative to Lemma 4.3 and the second sentence of Proposition 5.2. -/
def UNIT_P6THAW : Prop := P6V.UNIT_P6S4C → P6V.UNIT_P6S5 → LINK → THMA

end P6THAW

namespace HXP6THAWAux

open F1 F16 P6V P6THAW

attribute [local instance] F16.CPFVtx.linearOrder

private theorem boundary_squared {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (i : ℤ) (c : Chains X (i + 1)) :
    bd X i (i - 1) (bd X (i + 1) i c) = 0 := by
  classical
  -- Restrict the ambient vertices to the finite support of the complex.
  let A := X.biUnion id
  let f := A.orderEmbOfFin rfl
  let Y := (Finset.univ : Finset (Finset (Fin A.card))).filter
    (fun s => s.map f.toEmbedding ∈ X)
  have hpush : Y.image (Finset.map f.toEmbedding) = X := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Finset.mem_filter.mp hs).2
    · intro ht
      have hsub : t ⊆ Finset.univ.map f.toEmbedding := by
        rw [show Finset.univ.map f.toEmbedding = A from A.map_orderEmbOfFin_univ rfl]
        exact fun x hx => Finset.mem_biUnion.mpr ⟨t, ht, hx⟩
      obtain ⟨s, _, he⟩ := Finset.subset_map_iff.mp hsub
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ ht⟩, he.symm⟩
  revert c
  rw [← hpush] at hX ⊢
  intro c
  have hY := (HXSHCMAux.push_isComplex_iff f Y).mp hX
  apply (HXSHCMAux.pchainEquiv f Y (i - 1)).injective
  rw [map_zero, HXSHCMAux.bd_pchainEquiv, HXSHCMAux.bd_pchainEquiv]
  apply F1.Bridge.extZ_injective Y (i - 1)
  rw [map_zero, F1.Bridge.extZ_bd Y hY i (i - 1) (by omega),
    F1.Bridge.extZ_bd Y hY (i + 1) i rfl, F1.Chain.gbd_gbd]

private theorem shellable_boundary_exact {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : SHL.Shellable X) (i : ℤ) (hi : i < dim X) :
    LinearMap.range (bd X (i + 1) i) = LinearMap.ker (bd X i (i - 1)) := by
  have hcm := SHCM.unitProof_SHCM.{0, 0}.2.1 V X hX
  have hvan := (HXSPHHAux.homology_of_isCM X hcm).1 i (ne_of_lt hi)
  refine le_antisymm ?_ ((F4.TopUct.subsingleton_homology_iff X i).mp hvan)
  rintro _ ⟨c, rfl⟩
  exact LinearMap.mem_ker.mpr (boundary_squared X hcm.1 i c)

private theorem dualExt_cob_on_face {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (m n : ℤ) (hmn : m = n + 1) (ψ : Cochains X n) (s : faces X m) :
    F1.Bridge.dualExt X m (cobd X n m ψ) s.1 =
      ∑ v ∈ s.1, F1.sign s.1 v * F1.Bridge.dualExt X n ψ (s.1.erase v) := by
  classical
  rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ s.2, F1.Bridge.dcoord_cobd]
  simp only [bdMatrix, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨hs, hcard⟩ := F1.Glue.mem_faces_iff.mp s.2
  have ht : s.1.erase v ∈ faces X n := F1.Glue.mem_faces_iff.mpr
    ⟨hX.2 _ hs _ (Finset.erase_subset _ _), by
      have hc := Finset.card_erase_add_one hv
      omega⟩
  rw [Finset.sum_eq_single (⟨s.1.erase v, ht⟩ : faces X n)]
  · rw [ite_eq_left rfl, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ ht]
  · intro t _ hne
    exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
  · simp

private theorem dual_link_kernel {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (d : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (e : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range d = LinearMap.ker e)
    (F : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] LinearMap.ker d) (hsurj : Function.Surjective F)
    (hkill : ∀ ψ, F (d.dualMap ψ) = 0) (φ : Module.Dual ℤ (ι → ℤ)) :
    F φ = 0 ↔ ∃ ψ, d.dualMap ψ = φ := by
  let boundaries := LinearMap.range d.dualMap
  have hle : boundaries ≤ LinearMap.ker F := by
    rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_ker.mpr (hkill ψ)
  let Q := boundaries.liftQ F hle
  obtain ⟨E⟩ := F4.TopUct.dual_coker_equiv d e hex
  let G := Q.comp E.symm.toLinearMap
  have heval (p : Module.Dual ℤ (ι → ℤ)) : G (E (Submodule.Quotient.mk p)) = F p := by
    change Q (E.symm (E (Submodule.Quotient.mk p))) = F p
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨p, rfl⟩ := hsurj c
    exact ⟨E (Submodule.Quotient.mk p), heval p⟩
  obtain ⟨hfin, hfree⟩ := F4.TopUct.ker_finite_free d
  let := hfin
  let := hfree
  have hinj := (P6THA.unitProof_P6THA _ G hG).1
  constructor
  · intro hφ
    have hzero : G (E (Submodule.Quotient.mk φ)) = G (E 0) := by
      rw [heval, hφ, map_zero, map_zero]
    change φ ∈ boundaries
    rw [← Submodule.Quotient.mk_eq_zero]
    exact E.injective (hinj hzero)
  · rintro ⟨ψ, rfl⟩
    exact hkill ψ

section Coxeter

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

private theorem cfacet_eq_FF (C : Finset (B →₀ ℝ)) (z : W) :
    cfacet χ C z = F60.Ridge.FF cs χ C (z * χ.prod false) := by
  classical
  unfold cfacet F60.Ridge.FF
  apply Finset.image_congr
  intro a _
  simp only [P6V.vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

private theorem cfacet_top {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) :
    cfacet χ D z ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  classical
  let : LinearOrder (B →₀ ℝ) := P6V.rootOrder B
  change D ∈ F1.facets (gammaC χ) at hD
  obtain ⟨hface, hmax⟩ := F1.Glue.mem_facets_iff.mp hD
  obtain ⟨C, hC, hDC, hcard⟩ := (F60.gamma_pure cs χ D hface).2
  have hDcard := (congrArg Finset.card (hmax C hC hDC)).trans hcard
  rw [cfacet_eq_FF, F1.Glue.mem_faces_iff, F60.Ridge.card_FF]
  exact ⟨(F60.Ridge.mem_cpf' cs χ _).mpr ⟨D, hface, _, rfl⟩, by omega⟩

private theorem cfacet_injective [DecidableEq B] (hirr : IsIrreducible M) :
    Function.Injective (fun p : (clusters χ) × W => cfacet χ p.1.1 p.2) := by
  rintro ⟨⟨C, hC⟩, z⟩ ⟨⟨D, hD⟩, w⟩ h
  change cfacet χ C z = cfacet χ D w at h
  simp only [cfacet_eq_FF] at h
  have hCD := F60.Ridge.FF_inj_f cs χ h
  subst D
  refine Prod.ext rfl (HXP6JUAux.eq_of_action_on_cluster hirr hC ?_)
  intro a ha
  have ha' := (F60.Ridge.FF_subset_iff cs χ C C _ _).mp h.subset a ha
  simpa only [lpt, F16.Glue.geometricRepresentation_mul_apply] using ha'.2

private theorem phi_congr {o : Finset (B →₀ ℝ) → ℤ} {φ ψ : Finset (CPFVtx B) → ℤ}
    (h : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = ψ s) :
    Phi χ o φ = Phi χ o ψ := by
  funext s
  unfold Phi
  exact Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => by
    rw [h _ (cfacet_top hD z)]

private theorem phi_cycle (o : Finset (B →₀ ℝ) → ℤ)
    (hcycle : ∀ D ∈ clusters χ, ∀ z : W,
      bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
        (fun s => LKc χ o D z s.1) = 0) (φ : Finset (CPFVtx B) → ℤ) :
    bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => Phi χ o φ s.1) = 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hsum : (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => Phi χ o φ s.1) =
      ∑ D ∈ clusters χ, ∑ z : W, (o D * osign χ D z * φ (cfacet χ D z)) •
        (fun s : faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) => LKc χ o D z s.1) := by
    funext s
    simp only [Phi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun D hD => ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun z _ => by rw [map_smul, hcycle D hD z, smul_zero]

private theorem phi_onto [DecidableEq B] (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    (ho : ∀ D ∈ clusters χ, o D = 1 ∨ o D = -1) {c : Finset (CPFVtx B) → ℤ}
    (k : Finset (B →₀ ℝ) → W → ℤ)
    (hk : letI : Fintype W := Fintype.ofFinite W
      ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s) :
    ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      c s = Phi χ o φ s := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let f (p : (clusters χ) × W) := cfacet χ p.1.1 p.2
  let g (p : (clusters χ) × W) := o p.1.1 * osign χ p.1.1 p.2 * k p.1.1 p.2
  let φ := Function.extend f g (fun _ => 0)
  have hφ (D) (hD : D ∈ clusters χ) (z : W) :
      φ (cfacet χ D z) = o D * osign χ D z * k D z :=
    (cfacet_injective (χ := χ) hirr).extend_apply g (fun _ => 0) (⟨D, hD⟩, z)
  refine ⟨φ, fun s hs => ?_⟩
  rw [hk s hs]
  unfold Phi
  refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
  rw [hφ D hD z]
  have hsg : osign χ D z * osign χ D z = 1 := by
    unfold osign
    rw [← mul_pow]
    norm_num
  have ho' : o D * o D = 1 := by
    rcases ho D hD with h | h <;> rw [h] <;> norm_num
  have hprod : (o D * osign χ D z) * (o D * osign χ D z) = 1 := by
    rw [mul_mul_mul_comm, ho', hsg, one_mul]
  rw [← mul_assoc, hprod, one_mul]

end Coxeter

end HXP6THAWAux

open HXP6THAWAux F1 F16 P6THAW in
attribute [local instance] F16.CPFVtx.linearOrder in
theorem P6THAW.unitProof_P6THAW : P6THAW.UNIT_P6THAW := by
  intro hcycle hspan hlink B W _ _ M _ _ cs hirr hcr hn χ o hor hosign
  classical
  obtain ⟨hkill, hequiv⟩ := hlink B W M cs hirr hcr hn χ o hor hosign
  have hcycles := phi_cycle o (hcycle B W M cs hirr hcr χ o hor)
  have honto (c : Finset (CPFVtx B) → ℤ)
      (hc : bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
        (fun s => c s.1) = 0) :
      ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        c s = Phi χ o φ s := by
    obtain ⟨k, hk⟩ := hspan B W M cs hirr hcr χ o hor hosign c hc
    exact phi_onto hirr o hosign k hk
  refine ⟨hcycles, ?_, honto, hequiv⟩
  let X := cpf cs χ
  let m : ℤ := (Fintype.card B : ℤ) - 1
  let n : ℤ := (Fintype.card B : ℤ) - 2
  let d := bd X m n
  have hmn : m = n + 1 := by dsimp [m, n]; omega
  obtain ⟨hsh, hdim⟩ := CPFS.unitProof_CPFS.1 B W M cs hirr χ
  have hX : IsComplex X := F16.cpf_isComplex cs χ
  have hbelow : n < dim X := by
    change dim X + 1 = (Fintype.card B : ℤ) at hdim
    dsimp [n]
    omega
  have hex : LinearMap.range d = LinearMap.ker (bd X n (n - 1)) :=
    (F4.TopUct.range_bd_congr X m (n + 1) n hmn).trans (shellable_boundary_exact X hsh n hbelow)
  let F₀ : Cochains X m →ₗ[ℤ] Chains X m :=
    { toFun := fun p s => Phi χ o (F1.Bridge.dualExt X m p) s.1
      map_add' := fun a b => by
        funext s
        rw [map_add]
        simp only [Phi, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext s
        rw [map_smul]
        simp only [Phi, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        apply Finset.sum_congr rfl
        intro z _
        ring }
  let F : Cochains X m →ₗ[ℤ] LinearMap.ker d := F₀.codRestrict _ (fun p =>
    LinearMap.mem_ker.mpr (hcycles (F1.Bridge.dualExt X m p)))
  have F_eval (p : Cochains X m) (s : faces X m) :
      (F p).1 s = Phi χ o (F1.Bridge.dualExt X m p) s.1 := rfl
  have hcoords (φ : Finset (CPFVtx B) → ℤ) :
      Phi χ o (F1.Bridge.dualExt X m (F1.Bridge.ofCoord X m (fun s => φ s.1))) = Phi χ o φ := by
    apply phi_congr
    intro s hs
    rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs, F1.Bridge.dcoord_ofCoord]
  have hsurj : Function.Surjective F := by
    intro c
    obtain ⟨φ, hφ⟩ := honto (F1.Bridge.extZ X m c.1) (by
      have hrestrict : (fun s : faces X m => F1.Bridge.extZ X m c.1 s.1) = c.1 := by
        funext s
        exact F1.Bridge.extZ_of_mem _ s.2
      rw [hrestrict]
      exact LinearMap.mem_ker.mp c.2)
    refine ⟨F1.Bridge.ofCoord X m (fun s => φ s.1), Subtype.ext (funext fun s => ?_)⟩
    rw [F_eval, hcoords, ← hφ s.1 s.2, F1.Bridge.extZ_of_mem _ s.2]
  have hdual (p : Cochains X n) (s : faces X m) :
      F1.Bridge.dualExt X m (d.dualMap p) s.1 = cob (F1.Bridge.dualExt X n p) s.1 :=
    dualExt_cob_on_face X hX m n hmn p s
  have hkillF (p : Cochains X n) : F (d.dualMap p) = 0 := by
    apply Subtype.ext
    funext s
    rw [F_eval, phi_congr (fun t ht => hdual p ⟨t, ht⟩)]
    exact hkill (F1.Bridge.dualExt X n p) s.1
  intro φ
  constructor
  · intro hφ
    let p := F1.Bridge.ofCoord X m (fun s => φ s.1)
    have hp : F p = 0 := by
      apply Subtype.ext
      funext s
      rw [F_eval, hcoords]
      exact hφ s.1 s.2
    obtain ⟨q, hq⟩ := (dual_link_kernel d (bd X n (n - 1)) hex F hsurj hkillF p).mp hp
    refine ⟨F1.Bridge.dualExt X n q, fun s hs => ?_⟩
    rw [← hdual q ⟨s, hs⟩, hq, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs]
    change φ s = F1.Bridge.dcoord X m (F1.Bridge.ofCoord X m (fun t => φ t.1)) ⟨s, hs⟩
    rw [F1.Bridge.dcoord_ofCoord]
  · rintro ⟨ψ, hψ⟩ s hs
    rw [phi_congr hψ]
    exact hkill ψ s
