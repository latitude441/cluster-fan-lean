/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Lfold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFOLD3

open F1 F16 F18 F74 HXT486 HXT487 HXT490 HXTW25

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Statements -/

/-- `ker (w + 1)`: the vectors `y` of the reflection representation with `w y = -y`. -/
noncomputable def negEig (Q : CoxFactor) (w : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id)

/-- the image of `X` in `V` is a translate `q (ker (w + 1))`, `q ∈ W`; the half-turn row of `w` is
isomorphic to the part `CPF(Q')_X` of the parking complex of `Q'` in `X`; and `X = Fix(v)` for some `v ∈ W'`, so that the row is
isomorphic to the orbit complex of `v` on `CPF(Q')`. -/
def HALFFLAT : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → HXRF.U01Aux.oppPerm Q ≠ 1 →
    (∃ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
      IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ) ∧
    ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
      IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ → ∀ w : Q.G,
        ∃ X : Submodule ℝ (Q'.B →₀ ℝ), CXA96.IsFlat Q'.cs X ∧
          (∃ q : Q.G, X.map Lm = (negEig Q w).map (F16.CoxeterSystem.geometricRepresentation Q.cs q)) ∧
          SimpIso (LFOLD.halfRot Q w) (P3FLAT.CPFX Q'.cs Q'.chi X) ∧
          ∃ v : Q'.G, X = P3FLAT.FixS Q'.cs v ∧ SimpIso (LFOLD.halfRot Q w) (orbitC (cpf Q'.cs Q'.chi) (act Q'.cs v))

/-- for even `h` and `-w₀ = 1`, `ker (w + 1)` is a flat of `W` and the half-turn row of `w` is isomorphic to the part
of `CPF(W)` in it. -/
def HALFNEG : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → HXRF.U01Aux.oppPerm Q = 1 → ∀ w : Q.G,
    CXA96.IsFlat Q.cs (negEig Q w) ∧ SimpIso (LFOLD.halfRot Q w) (P3FLAT.CPFX Q.cs Q.chi (negEig Q w))

def UNIT_LFOLD3 : Prop := HALFFLAT ∧ HALFNEG

variable (Q : CoxFactor)

theorem mem_negEig (w : Q.G) (y : Q.B →₀ ℝ) : y ∈ negEig Q w ↔ F16.CoxeterSystem.geometricRepresentation Q.cs w y = -y := by
  unfold negEig
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

open Classical in
/-- the parabolic flat `E_J`, as a flat -/
noncomputable def parFlat (J : Finset Q.B) : Submodule ℝ (Q.B →₀ ℝ) :=
  ⨅ t ∈ J.image Q.cs.simple, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs t - LinearMap.id)

theorem parFlat_isFlat (J : Finset Q.B) : CXA96.IsFlat Q.cs (parFlat Q J) := by
  classical
  exact ⟨J.image Q.cs.simple, fun t ht => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
  exact Q.cs.isReflection_simple i, rfl⟩

theorem mem_parFlat (J : Finset Q.B) (y : Q.B →₀ ℝ) :
    y ∈ parFlat Q J ↔ ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y = 0 := by
  simp only [parFlat, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Finset.mem_image]
  constructor
  · intro h i hi
    exact (HXT487Aux.form_simple_eq_zero_iff Q.cs i y).2 (h _ ⟨i, hi, rfl⟩)
  · rintro h _ ⟨i, hi, rfl⟩
    exact (HXT487Aux.form_simple_eq_zero_iff Q.cs i y).1 (h i hi)

theorem KE_eq (J : Finset Q.B) : KE Q J = P3FLAT.CPFX Q.cs Q.chi (parFlat Q J) := by
  ext s
  rw [HXP3FLAT.mem_CPFX]
  unfold KE
  rw [Finset.mem_filter]
  simp only [mem_parFlat]

theorem mem_fixTw (u : Q.G) (δ : Equiv.Perm Q.B) (y : Q.B →₀ ℝ) :
    y ∈ fixTw Q u δ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ y) = y := by
  unfold fixTw
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearMap.id_apply, sub_eq_zero]

/-- the fixed space of `q (w₀ δ(w)) δ(q)⁻¹ δ` is `q (ker (w + 1))` -/
theorem fix_conj (w w' q q' : Q.G)
    (hw : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs w y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs w' (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y))
    (hq : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y)) :
    fixTw Q (q * (longest Q.cs Set.univ * w') * q'⁻¹) (HXRF.U01Aux.oppPerm Q) =
      (negEig Q w).map (F16.CoxeterSystem.geometricRepresentation Q.cs q) := by
  have hi : ∀ (g : Q.G) x, F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs g x) = x :=
    fun g x => HXP3FLAT.grp_cancel_inv g x
  have hi' : ∀ (g : Q.G) x, F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ x) = x := by
    intro g x
    have := hi g⁻¹ x
    rwa [inv_inv] at this
  have key : ∀ z, F16.CoxeterSystem.geometricRepresentation Q.cs (q * (longest Q.cs Set.univ * w') * q'⁻¹)
      (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs q z)) =
      F16.CoxeterSystem.geometricRepresentation Q.cs q (-(F16.CoxeterSystem.geometricRepresentation Q.cs w z)) := by
    intro z
    rw [hq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hi, map_mul, Module.End.mul_apply, ← hw, LFOLD.opp_neg]
  ext y
  rw [Submodule.mem_map, mem_fixTw]
  constructor
  · intro h
    refine ⟨F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y, ?_, hi' q y⟩
    have h2 := key (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y)
    rw [hi', h] at h2
    have h3 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹) h2
    rw [hi] at h3
    rw [mem_negEig]
    exact neg_eq_iff_eq_neg.1 h3.symm
  · rintro ⟨z, hz, rfl⟩
    rw [mem_negEig] at hz
    rw [key, hz, neg_neg]

/-- the image of the parabolic flat of the fold is the fixed space of the normal form -/
theorem map_parFlat (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (Q' : CoxFactor) (orb : Q'.B → Finset Q.B)
    (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G) (hF : IsFold Q δ Q' orb Lm ψ) (u : Q.G) (J : Finset Q.B)
    (hJ : IsNF Q u δ J) : (parFlat Q' (foldJ orb J)).map Lm = fixTw Q u δ := by
  ext y
  rw [Submodule.mem_map, hJ.2.2]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(fold_dimAux.flat_iff hδ hF J hJ.1 z).2 ((mem_parFlat Q' _ z).1 hz), (hF.lm_range (Lm z)).1 ⟨z, rfl⟩⟩
  · rintro ⟨hyJ, hyδ⟩
    obtain ⟨z, rfl⟩ := (hF.lm_range y).2 hyδ
    exact ⟨z, (mem_parFlat Q' _ z).2 ((fold_dimAux.flat_iff hδ hF J hJ.1 z).1 hyJ), rfl⟩

theorem halfflat : HALFFLAT := by
  intro Q heven hδ1
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  refine ⟨fold_exists Q _ hδ hδ2 hδ1, fun Q' orb Lm ψ hF w => ?_⟩
  obtain ⟨w', hw'⟩ := exists_dconj Q _ hδ w
  obtain ⟨q, J, hq⟩ := HXT489.twNF Q (longest Q.cs Set.univ * w') _ hδ hδ2 hδ1
  obtain ⟨q', hq'⟩ := exists_dconj Q _ hδ q
  have hNF := hq q' hq'
  have h1 := piece_conj Q (longest Q.cs Set.univ * w') q q' _ hq'
  rw [piece_eq_KE HXT488.twSC Q _ _ J hδ hδ2 hδ1 hNF] at h1
  have h2 := F16.Glue.simpIso_trans _ _ _ h1 (fold_iso Q _ hδ hδ2 hδ1 Q' orb Lm ψ hF J hNF.1)
  have h3 := F16.Glue.simpIso_trans _ _ _ h2 (F16.Glue.simpIso_symm _ _ (LFOLD.keo_iso Q' (foldJ orb J)))
  rw [← LFOLD.half_piece Q heven w w' hw', KE_eq] at h3
  have hX := parFlat_isFlat Q' (foldJ orb J)
  refine ⟨parFlat Q' (foldJ orb J), hX, ⟨q, ?_⟩, h3, ?_⟩
  · rw [map_parFlat Q _ hδ Q' orb Lm ψ hF _ J hNF, fix_conj Q w w' q q' hw' hq']
  · obtain ⟨g, P, -, hP⟩ := (P3FLAT.unitProof_P3P87 Q').2 _ hX
    have hv := hP P.toList P.nodup_toList P.toList_toFinset
    refine ⟨_, hv.symm, F16.Glue.simpIso_trans _ _ _ h3 ?_⟩
    have h4 := ((P3FLAT.unitProof_P3P87 Q').1 (g * (P.toList.map Q'.cs.simple).prod * g⁻¹)).2.2.1
    rwa [hv] at h4

theorem halfneg : HALFNEG := by
  intro Q heven hδ1 w
  obtain ⟨hδ, -⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  obtain ⟨w', hw'⟩ := exists_dconj Q _ hδ w
  have hp := LFOLD.half_piece Q heven w w' hw'
  have hk : P3FLAT.FixS Q.cs (longest Q.cs Set.univ * w') = negEig Q w := by
    have h := fix_conj Q w w' 1 1 hw' (fun y => by simp only [map_one, Module.End.one_apply])
    rw [hδ1, inv_one, one_mul, mul_one, map_one] at h
    rw [show negEig Q w = (negEig Q w).map (1 : Module.End ℝ (Q.B →₀ ℝ)) from (Submodule.map_id _).symm, ← h]
    ext y
    rw [mem_fixTw, Equiv.Perm.coe_one, Finsupp.mapDomain_id]
    exact HXP3FLAT.mem_FixS Q _ y
  obtain ⟨-, -, h3, h4⟩ := (P3FLAT.unitProof_P3P87 Q).1 (longest Q.cs Set.univ * w')
  rw [hk] at h3 h4
  refine ⟨h4, ?_⟩
  rw [hp, hδ1]
  have hq : piece Q none (longest Q.cs Set.univ * w') 1 = orbitC (cpf Q.cs Q.chi) (act Q.cs (longest Q.cs Set.univ * w')) := by
    unfold piece pieceT
    rw [LFOLD.dact_id]
    rfl
  rw [hq]
  exact F16.Glue.simpIso_symm _ _ h3

theorem unitProof_LFOLD3 : UNIT_LFOLD3 := ⟨halfflat, halfneg⟩

end LFOLD3
