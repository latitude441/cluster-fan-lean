/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ClusterFan.MainTheorems.Maps
public import Library.Steps.Fanjoin
public import Library.Steps.Rothty
public import Library.Steps.Fusslink

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem C of the fan paper

=== HAND PROOF
The proof uses `FANJOIN.unitProof_FANJOIN` (`ClusterFan.Theorem_C`) and `ROTHTY.half_proof` for the homotopy type of the links. The library theorem gives a complete simplicial fan in a subspace `E` of dimension
`d` with the two sets of rays, the isomorphisms with the two orbit complexes, the duality of homology and cohomology, purity, the Cohen-Macaulay property over the integers, and the sum of the dimensions.
`fan_sub`: a complete fan in the subspace `E` is a complete fan in `E` as a space of its own. `half_good`: if the vertices of a complete simplicial fan of dimension `d` are divided into two sets and the dimensions of the two
induced subcomplexes have the sum `d - 2`, then the link of each face of the first complex is homotopy equivalent to a wedge of spheres of its dimension (`ROTHTY.half_proof`). This property goes over to the isomorphic orbit
complex. `refl_good` applies it to both reflections.

=== FIDELITY
`sol_C` proves the whole of `Challenge.Theorem_C`. This is more than `ClusterFan.Theorem_C` alone, which has no homotopy property and no clause on the links; these clauses are also in `ClusterFan.Reflections_homotopy`.
-/

namespace ClusterFan.MainTheorems

open F1 F16 F74 F18 ClusterFan.Challenge

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the two halves of a complete simplicial fan, when their dimensions add up -/
theorem half_good {U ι V : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [LinearOrder V] {E : Submodule ℝ U} {r : ι → U}
    {Φ : Finset (Finset ι)} (h : IsCompleteFan E r Φ) {P₁ P₂ : Finset ι} (hd : Disjoint P₁ P₂) (hc : P₁ ∪ P₂ = verts Φ) {K : Finset (Finset V)} (hK : IsComplex K)
    (hi : SimpIso (induced Φ P₁) K) (hp : IsPure K) (hcm : IsCM K) {e : ℤ} (he : dim (induced Φ P₂) = e)
    (hs : dim K + e = (Module.finrank ℝ E : ℤ) - 2) : REFLH.HCMW K (dim K + 1) := by
  have h1 : dim (induced Φ P₁) = dim K := FUSSLINK.iso_dim (ROTHTY.induced_cx h.1 _) hK hi
  have hcard : ∀ (P : Finset ι), ∀ c ∈ Φ, c ⊆ P → c.card ≤ (induced Φ P).sup Finset.card := fun P c hc hcP =>
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨hc, hcP⟩)
  have h2 := ROTHTY.half_proof U ι E r Φ h P₁ P₂ ((induced Φ P₁).sup Finset.card) ((induced Φ P₂).sup Finset.card)
    (fun c hcΦ v hv => hc ▸ REFLX.face_v h.1 hcΦ hv) hd (hcard P₁) (hcard P₂) (by unfold dim at *; omega)
  exact REFLH.hcmw_of hp hcm (REFLH.hcm_iso (F11.simpIso_symm _ _ hi) h2.2 hK) (by ring)

/-- a fan in a subspace is a fan in the subspace as a space of its own -/
theorem fan_sub {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {E : Submodule ℝ U} {r : ι → U} {Φ : Finset (Finset ι)} (h : IsCompleteFan E r Φ) :
    ∃ r' : ι → E, IsCompleteFan (⊤ : Submodule ℝ E) r' Φ := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let r' : ι → E := fun a => if ha : r a ∈ E then ⟨r a, ha⟩ else 0
  have hr : ∀ c ∈ Φ, ∀ a ∈ c, ((r' a : E) : U) = r a := fun c hc a ha => by
    show ((if ha : r a ∈ E then (⟨r a, ha⟩ : E) else 0 : E) : U) = r a
    rw [dif_pos (h2 c hc a ha)]
  have hcone : ∀ c ∈ Φ, ∀ x : E, x ∈ coneOf r' c ↔ (x : U) ∈ coneOf r c := by
    intro c hc x
    have e : ∀ l : ι → ℝ, ((∑ a ∈ c, l a • r' a : E) : U) = ∑ a ∈ c, l a • r a := fun l => by
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun a ha => by rw [Submodule.coe_smul, hr c hc a ha]
    constructor
    · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, by rw [hx, e]⟩
    · rintro ⟨l, hl, hx⟩; exact ⟨l, hl, Subtype.ext (by rw [hx, e])⟩
  refine ⟨r', h1, fun _ _ _ _ => Submodule.mem_top, fun c hc => ?_, fun c hc c' hc' => ?_, fun x _ => ?_⟩
  · refine LinearIndependent.of_comp E.subtype ?_
    have : (E.subtype ∘ fun a : c => r' (a : ι)) = fun a : c => r (a : ι) := funext fun a => hr c hc a a.2
    rw [this]; exact h3 c hc
  · ext x
    rw [Set.mem_inter_iff, hcone c hc, hcone c' hc', hcone _ (h1.2 c hc _ Finset.inter_subset_left), ← h4 c hc c' hc', Set.mem_inter_iff]
  · obtain ⟨c, hc, hx⟩ := h5 x x.2; exact ⟨c, hc, (hcone c hc x).2 hx⟩

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem KF_S {σ : Equiv.Perm (Vt cs χ)} (hσ : ∀ v, (σ v).1 = Sx χ v.1) (w : W) : Challenge.KF cs χ σ w = Kfw cs χ Refl.S w :=
  KF_congr cs χ σ w fun v hv => by obtain ⟨h, e⟩ := after_eq cs χ σ w hv; rw [e, hσ]; rfl

theorem KF_SR {σ : Equiv.Perm (Vt cs χ)} (hσ : ∀ v, (σ v).1 = SRx χ v.1) (w : W) : Challenge.KF cs χ σ w = Kfw cs χ Refl.SR w :=
  KF_congr cs χ σ w fun v hv => by obtain ⟨h, e⟩ := after_eq cs χ σ w hv; rw [e, hσ]; rfl

/-- both reflections: the strong form -/
theorem refl_good (hM : IsIrreducible M) (F : Refl) (w : W) : REFLH.HCMW (Kfw cs χ F w) (dim (Kfw cs χ F w) + 1) := by
  obtain ⟨⟨ι, _, E, r, Φ, P₁, P₂, hE, hF, hd, hc, i1, i2⟩, -, ⟨p1, m1⟩, ⟨p2, m2⟩, hs⟩ := FANJOIN.unitProof_FANJOIN.2.1 B W M cs hM χ w _ rfl
  have hK : ∀ F, IsComplex (Kfw cs χ F w) := fun F => orbitC_isComplex _ _ (cpf_isComplex cs χ)
  have d1 := FUSSLINK.iso_dim (ROTHTY.induced_cx hF.1 P₁) (hK Refl.S) i1
  have d2 := FUSSLINK.iso_dim (ROTHTY.induced_cx hF.1 P₂) (hK Refl.SR) i2
  cases F
  · exact half_good hF hd hc (hK _) i1 p1 m1 d2 (by rw [hs, hE])
  · exact half_good hF hd.symm (by rw [Finset.union_comm]; exact hc) (hK _) i2 p2 m2 d1 (by rw [hE, ← hs]; ring)
end

theorem sol_C : Challenge.Theorem_C := by
  intro B W _ _ _ _ M cs χ hM
  obtain ⟨ρ, σ, hRS, -, hS2⟩ := exists_RS cs χ hM
  refine ⟨ρ, σ, hRS, fun w => ?_⟩
  rw [KF_S cs χ hRS.refl w, KF_SR cs χ hS2 w]
  obtain ⟨⟨ι, _, E, r, Φ, P₁, P₂, hE, hF, hd, hc, i1, i2⟩, hdual, -, -, hs⟩ := FANJOIN.unitProof_FANJOIN.2.1 B W M cs hM χ w _ (dimSq_eq cs w)
  obtain ⟨r', hr'⟩ := fan_sub hF
  exact ⟨⟨E, inferInstance, inferInstance, inferInstance, ι, _, r', Φ, P₁, P₂, hE, hr', hd, hc, i1, i2⟩, hdual,
    isGood_of (refl_good cs χ hM Refl.S w), isGood_of (refl_good cs χ hM Refl.SR w), hs⟩

end ClusterFan.MainTheorems
