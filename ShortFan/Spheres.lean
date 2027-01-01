/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Reflx
public import Library.Steps.Rem8
public import Library.Steps.Rothty
public import Library.Steps.Fanwedge
public import Library.Steps.Fusslink
public import Library.Steps.P7c55h

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The numbers of spheres for each reflection (Corollary 6.8 of the short paper on the doubled cluster fan)
-/

set_option linter.all false

namespace SHORTFAN
open F1 F16 F74 F18
open REFLX (Vt mp KF)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- complexes with the same faces have the same realization -/
noncomputable def glue {V : Type} {A A' : Finset (Finset V)} (h : ∀ t, t ∈ A ↔ t ∈ A') : S9Top.R A ≃ₜ S9Top.R A' := Homeomorph.setCongr (congrArg P5C511S.Realization (Finset.ext h))

/-- isomorphic complexes have homeomorphic realizations -/
theorem iso_homeo {V V' : Type} [LinearOrder V] [LinearOrder V'] {K : Finset (Finset V)} {K' : Finset (Finset V')} (h : F16.SimpIso K K') (hK : IsComplex K) (hK' : IsComplex K') :
    Nonempty (P7C55S.Realization K ≃ₜ P7C55S.Realization K') := by
  obtain ⟨e, he⟩ := (F16.Glue.simpIso_iff_F11 K K').mp h
  obtain ⟨hX, hY, h⟩ := (F11.Iso.isSimpIsoMap_iff_relabel K K' e).mp he
  have h1 := F11.Iso.push_res K hX
  have h2 := F11.Iso.push_res K' hY
  have c0 : IsComplex (F11.Iso.res K) := by
    refine ⟨(F11.Iso.mem_res K hX _).2 (by simpa using hK.1), fun s hs t ht => (F11.Iso.mem_res K hX _).2 (hK.2 _ ((F11.Iso.mem_res K hX _).1 hs) _ (Finset.map_subset_map.2 ht))⟩
  have c1 : IsComplex (F11.Iso.res K') := by
    refine ⟨(F11.Iso.mem_res K' hY _).2 (by simpa using hK'.1), fun s hs t ht => (F11.Iso.mem_res K' hY _).2 (hK'.2 _ ((F11.Iso.mem_res K' hY _).1 hs) _ (Finset.map_subset_map.2 ht))⟩
  have h4 : (F11.Iso.res K).image (Finset.map e.toEmbedding) = F11.Iso.res K' := by
    rw [← h]
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact (F4.RelPreds.mem_relabel_map e _ s).2 hs
    · intro ht
      have e1 : t = (t.map e.symm.toEmbedding).map e.toEmbedding := by ext x; simp
      rw [e1] at ht ⊢
      exact Finset.mem_image_of_mem _ ((F4.RelPreds.mem_relabel_map e _ _).1 ht)
  obtain ⟨a1⟩ := ROTHTY.real_homeo (OrderEmbedding.subtype (· ∈ F11.verts K)).toEmbedding c0
  obtain ⟨a2⟩ := ROTHTY.real_homeo e.toEmbedding c0
  obtain ⟨a3⟩ := ROTHTY.real_homeo (OrderEmbedding.subtype (· ∈ F11.verts K')).toEmbedding c1
  have b1 : ∀ t, t ∈ (F11.Iso.res K).image (Finset.map (OrderEmbedding.subtype (· ∈ F11.verts K)).toEmbedding) ↔ t ∈ K := fun t =>
    Iff.trans (by unfold F10.push; simp only [Finset.mem_image]) (Finset.ext_iff.1 h1 t)
  have b3 : ∀ t, t ∈ (F11.Iso.res K').image (Finset.map (OrderEmbedding.subtype (· ∈ F11.verts K')).toEmbedding) ↔ t ∈ K' := fun t =>
    Iff.trans (by unfold F10.push; simp only [Finset.mem_image]) (Finset.ext_iff.1 h2 t)
  have b2 : ∀ t, t ∈ (F11.Iso.res K).image (Finset.map e.toEmbedding) ↔ t ∈ F11.Iso.res K' := fun t => Finset.ext_iff.1 h4 t
  refine ⟨(S9Top.realHomeo hK).trans ((glue fun t => ?_).symm.trans (a1.symm.trans (a2.trans ((glue fun t => ?_).trans (a3.trans ((glue fun t => ?_).trans (S9Top.realHomeo hK').symm))))))⟩
  · exact Iff.trans (by simp only [Finset.mem_image]) (b1 t)
  · exact Iff.trans (by simp only [Finset.mem_image]) (b2 t)
  · exact Iff.trans (by simp only [Finset.mem_image]) (b3 t)

/-- **Corollary: the numbers of spheres of the two complexes of a reflection.**

SOURCE: the short paper on the doubled cluster fan, Corollary 6.8 (label `cor:spheres`), for each reflection `F` of the dihedral group. `ClusterFan.Corollary_6_4_a` and `ClusterFan.Corollary_6_4_b`
have only `F = S_1` and `F = S_2`.

HAND PROOF. Let `F` be a reflection. Then `F = R^k S_1` and `R^(-1) F = R^(k-1) S_1` for an integer `k`. For `F' = R^l S_1` there is a power of `R` that conjugates `F'` to `S_1` or to `S_2`. A power of
`R` is an automorphism of `CPF(W)` that commutes with `w`, so it gives an isomorphism of the complex `K(F', w)` with `K(S_1, w)` or with `K(S_2, w)`. For fixed `w` there is one number `k` such that `K(S_1, w)` and
`K(S_2, w)` are homotopy equivalent to wedges of `k` spheres of the dimension of the complex, and `k = 1` if the complex is `{∅}`. An isomorphism of complexes gives a homeomorphism of the realizations and keeps
the dimension. So the two complexes `K(F, w)` and `K(R^(-1) F, w)` are wedges of `k` spheres of their dimensions. The sum of the dimensions is `d - 2` by the theorem on the reflections
(part (2) of the theorem on the dihedral group).
This is not the printed route: the print gets the equal numbers from the duality of part (2).

FIDELITY. `R`, `S` are the maps `R` and `S_1` on the vertices of `CPF(W)`, as permutations of the set of the vertices (the maps `Rx`, `Sx` of the release); a reflection is an element of the group that they generate that is not a
power of `R`. `REFLX.KF Q F w` is `K(F, w)`, as in `ClusterFan.Corollary_6_10_a`; `Q` is a finite irreducible Coxeter system with a two-colouring. `SphereWedge n k` is the wedge of `k` spheres of the dimension `n`; if a complex has the
dimension `-1`, it is `{∅}`, and `k = 1`, the printed convention. The dimensions of the spheres and their sum `d - 2` are more than the printed statement, which says "of one dimension". `d = dim ker(w² - 1)`. -/
theorem spheres_all (Q : CoxFactor) : ∃ R S : Equiv.Perm (Vt Q), (∀ v, (R v).1 = Rx Q.chi v.1) ∧ (∀ v, (S v).1 = Sx Q.chi v.1) ∧
    ∀ F ∈ Subgroup.closure ({R, S} : Set (Equiv.Perm (Vt Q))), F ∉ Subgroup.zpowers R → ∀ w : Q.G, ∃ k : ℕ,
      Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (KF Q F w)) (P7C55S.SphereWedge (dim (KF Q F w)) k)) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (KF Q (R⁻¹ * F) w)) (P7C55S.SphereWedge (dim (KF Q (R⁻¹ * F) w)) k)) ∧
      dim (KF Q F w) + dim (KF Q (R⁻¹ * F) w) = (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w ^ 2 - 1)) : ℤ) - 2 ∧
      (dim (KF Q F w) = -1 ∨ dim (KF Q (R⁻¹ * F) w) = -1 → k = 1) := by
  obtain ⟨R, S, hR, hS, hM2⟩ := REFLX.unitProof_REFLX.1 Q
  obtain ⟨R', S', S₂', hR', hS', -, hD, hc⟩ := REM8.dih1 Q.B Q.G Q.M Q.cs Q.irr Q.chi
  have eR : R' = R := Equiv.ext fun v => Subtype.ext ((hR' v).trans (hR v).symm)
  have eS : S' = S := Equiv.ext fun v => Subtype.ext ((hS' v).trans (hS v).symm)
  rw [eR, eS] at hc hD
  refine ⟨R, S, hR, hS, fun F hF hn w => ?_⟩
  obtain ⟨k, hk⟩ := FANWEDGE.unitProof_FANWEDGE Q w
  have hcx := cpf_isComplex Q.cs Q.chi
  -- each reflection has a complex that is isomorphic to one of the two complexes
  have key : ∀ l : ℤ, ∃ F' : Refl, SimpIso (KF Q (R ^ l * S) w) (Kfw Q.cs Q.chi F' w) := by
    intro l
    obtain ⟨hw, -, h3⟩ := hc w
    have h4 := h3 l (mp Q (R ^ l * S) w) (fun v hv => by
      unfold REFLX.mp
      rw [dif_pos (hw v hv)])
    exact h4.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have wed : ∀ l : ℤ, Nonempty (ContinuousMap.HomotopyEquiv (P7C55S.Realization (KF Q (R ^ l * S) w)) (P7C55S.SphereWedge (dim (KF Q (R ^ l * S) w)) k)) ∧
      (dim (KF Q (R ^ l * S) w) = -1 → k = 1) := by
    intro l
    obtain ⟨F', hi⟩ := key l
    have c1 : IsComplex (KF Q (R ^ l * S) w) := orbitC_isComplex _ _ hcx
    have c2 : IsComplex (Kfw Q.cs Q.chi F' w) := orbitC_isComplex _ _ hcx
    have hd : dim (KF Q (R ^ l * S) w) = SG2.rJ Q F' w - 1 := (FUSSLINK.iso_dim c1 c2 hi).trans (HXP7C55HAux.top_degree Q F' w)
    obtain ⟨e⟩ := iso_homeo hi c1 c2
    obtain ⟨-, h0, ⟨e'⟩⟩ := hk F'
    refine ⟨?_, fun h => (h0 (by omega)).2⟩
    rw [hd]
    exact ⟨e.toHomotopyEquiv.trans e'⟩
  obtain ⟨l, hl⟩ := hD.2.2.2.2.2.2.1 F hF hn
  have hl' : R⁻¹ * F = R ^ (l - 1) * S := by rw [hl, ← mul_assoc, ← zpow_neg_one, ← zpow_add]; congr 2; ring
  obtain ⟨w1, k1⟩ := wed l
  obtain ⟨w2, k2⟩ := wed (l - 1)
  have hs := (hM2 F hF hn w _ rfl).2.2.2.2.1
  rw [← hl] at w1 k1
  rw [← hl'] at w2 k2
  exact ⟨k, w1, w2, hs, fun h => h.elim k1 k2⟩

end SHORTFAN
