/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3flat
public import Library.Steps.Sign1fan
public import Library.Steps.L85rotcm
public import Library.StepsRd.Tw25main.Fold
public import Library.StepsRd.T488main.Main
public import Library.StepsRd.T489main.Main
public import Library.Base078.PointedGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LFOLD

open F1 F16 F18 F74 HXT486 HXT487 HXT490 HXTW25

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-! ## Statements -/

/-- The half-turn row `Rot((h+2)/2, w)`. -/
noncomputable def halfRot (Q : CoxFactor) (w : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  L85ROT.rotRow Q.cs Q.chi ((Q.chi.order + 2) / 2) w

/-- for even `h`, every half-turn row is pure and shellable, with facets of `dim ker (w + 1)` atoms. -/
def HALFROW : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → ∀ w : Q.G, SHL.Shellable (halfRot Q w) ∧
    dim (halfRot Q w) + 1 = (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id)) : ℤ)

/-- for even `h` and `-w₀ ≠ 1`, there is a folded factor, and for each one the row of `w₀` at the half turn is its `CPF`. -/
def FOLDROW : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → HXRF.U01Aux.oppPerm Q ≠ 1 →
    (∃ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
      IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ) ∧
    ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
      IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ → SimpIso (halfRot Q (longest Q.cs Set.univ)) (cpf Q'.cs Q'.chi)

def FOLDFAN : Prop :=
  ∀ Q : CoxFactor, Even Q.chi.order → HXRF.U01Aux.oppPerm Q ≠ 1 →
  ∀ (Q' : CoxFactor) (orb : Q'.B → Finset Q.B) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G),
    IsFold Q (HXRF.U01Aux.oppPerm Q) Q' orb Lm ψ →
  ∀ (ω : Q.B → Q.B →₀ ℝ), F74.IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k →
  ∀ (ω' : Q'.B → Q'.B →₀ ℝ), F74.IsFundamentalWeights Q'.M ω' → ∀ k', IsDecoration Q'.cs Q'.chi k' →
    Q'.chi.order = Q.chi.order ∧
    (∀ z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ), L85ROT.sigR Q.cs Q.chi ((Q.chi.order + 2) / 2) (longest Q.cs Set.univ) z =
      (-(F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) z.1),
        -(F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) z.2))) ∧
    fixIn ⊤ (L85ROT.sigR Q.cs Q.chi ((Q.chi.order + 2) / 2) (longest Q.cs Set.univ)) = LinearMap.range (Lm.prodMap Lm) ∧
    IsCompleteFan ⊤ (xiRay Q'.chi k') (Xi Q'.cs Q'.chi ω' k') ∧
    ∃ π : XiVtx Q.B ≃ XiVtx Q.B,
      (∀ c ∈ Xi Q.cs Q.chi ω k, ∀ v ∈ c,
        π v = ⟨v.half, (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs (longest Q.cs Set.univ) v.vtx)⟩) ∧
      IsCompleteFan (fixIn ⊤ (L85ROT.sigR Q.cs Q.chi ((Q.chi.order + 2) / 2) (longest Q.cs Set.univ)))
        (orbitSum (xiRay Q.chi k)) (orbitC (Xi Q.cs Q.chi ω k) π) ∧
      {K | ∃ s ∈ orbitC (Xi Q.cs Q.chi ω k) π, K = coneOf (orbitSum (xiRay Q.chi k)) s} =
        {K | ∃ c ∈ Xi Q'.cs Q'.chi ω' k', K = (Lm.prodMap Lm) '' coneOf (xiRay Q'.chi k') c} ∧
      SimpIso (Xi Q'.cs Q'.chi ω' k') (orbitC (Xi Q.cs Q.chi ω k) π)

/-- every finite irreducible coloured system has fundamental weights and a decoration. -/
def INPUTS : Prop :=
  ∀ Q : CoxFactor, (∃ ω : Q.B → Q.B →₀ ℝ, F74.IsFundamentalWeights Q.M ω) ∧ ∃ k, IsDecoration Q.cs Q.chi k

/-- the even half turn, the fold row, the fold fan, and the existence of the inputs. -/
def UNIT_LFOLD : Prop := HALFROW ∧ FOLDROW ∧ FOLDFAN ∧ INPUTS

/-! ## The orbit complex of the identity -/

section Ident

variable {V : Type} [LinearOrder V]

/-- a vertex as an atom -/
def one1 : V ↪ AtomOf V := ⟨fun v => ⟨{v}⟩, fun _ _ h => Finset.singleton_injective (congrArg AtomOf.val h)⟩

theorem atoms_id {X : Finset (Finset V)} (hX : IsComplex X) (t : Finset V) :
    t ∈ atoms X id ↔ ∃ v, t = {v} ∧ {v} ∈ X := by
  classical
  unfold atoms
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h1, ⟨v, hv⟩, -, h4⟩
    have h5 : ({v} : Finset V) ∈ X := hX.2 t h1 _ (Finset.singleton_subset_iff.2 hv)
    exact ⟨v, (h4 _ h5 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v) Finset.image_id).symm, h5⟩
  · rintro ⟨v, rfl, h5⟩
    exact ⟨h5, Finset.singleton_nonempty v, Finset.image_id, fun t _ hts htn _ =>
      (Finset.subset_singleton_iff.1 hts).resolve_left htn.ne_empty⟩

theorem orbit_id {X : Finset (Finset V)} (hX : IsComplex X) : orbitC X id = X.image (Finset.map one1) := by
  classical
  have hU : ∀ s : Finset V, (s.map one1).biUnion AtomOf.val = s := by
    intro s
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 ha
      rw [Finset.mem_singleton.1 hxa]; exact hv
    · exact fun hx => Finset.mem_biUnion.2 ⟨one1 x, Finset.mem_map_of_mem _ hx, Finset.mem_singleton_self x⟩
  ext A
  unfold orbitC
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : ∀ a ∈ A, ∃ v, a = one1 v := fun a ha => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 (h1 ha)
      obtain ⟨v, rfl, -⟩ := (atoms_id hX t).1 ht
      exact ⟨v, rfl⟩
    refine ⟨A.biUnion AtomOf.val, h2, ?_⟩
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨v', rfl⟩ := hA a ha
      rw [Finset.mem_singleton.1 hva]; exact ha
    · intro ha
      obtain ⟨v, rfl⟩ := hA a ha
      exact ⟨v, Finset.mem_biUnion.2 ⟨_, ha, Finset.mem_singleton_self v⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun a ha => ?_, by rw [hU]; exact hs⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 ha
    exact Finset.mem_map.2 ⟨{v}, (atoms_id hX _).2 ⟨v, rfl, hX.2 s hs _ (Finset.singleton_subset_iff.2 hv)⟩, rfl⟩

theorem orbit_id_iso {X : Finset (Finset V)} (hX : IsComplex X) : SimpIso X (orbitC X id) := by
  rw [orbit_id hX]
  exact F11.Iso.simpIso_image one1 _ hX

end Ident

/-! ## Flats and the twisted rows -/

section Twist

variable (Q : CoxFactor)

theorem dact_id : dact (1 : Equiv.Perm Q.B) = id := funext fun v => fold_isoAux.dact_one v

theorem keo_iso (J : Finset Q.B) : SimpIso (KE Q J) (KEo Q J) := by
  unfold KEo
  rw [dact_id]
  exact orbit_id_iso (fold_isoAux.ke_complex Q J)

/-- `K_{Q}(E_J)` is pure and shellable, of dimension `|B| - |J| - 1` (the flat theorem). -/
theorem ke_shell (J : Finset Q.B) : SHL.Shellable (KE Q J) ∧ dim (KE Q J) = dE Q J := by
  classical
  let X : Submodule ℝ (Q.B →₀ ℝ) := ⨅ t ∈ J.image Q.cs.simple, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs t - LinearMap.id)
  have hX : CXA96.IsFlat Q.cs X := ⟨J.image Q.cs.simple, fun t ht => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact Q.cs.isReflection_simple i, rfl⟩
  have hm : ∀ y, y ∈ X ↔ ∀ i ∈ J, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) y = 0 := by
    intro y
    simp only [X, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Finset.mem_image]
    constructor
    · intro h i hi
      exact (HXT487Aux.form_simple_eq_zero_iff Q.cs i y).2 (h _ ⟨i, hi, rfl⟩)
    · rintro h _ ⟨i, hi, rfl⟩
      exact (HXT487Aux.form_simple_eq_zero_iff Q.cs i y).1 (h i hi)
  have hE : KE Q J = P3FLAT.CPFX Q.cs Q.chi X := by
    ext s
    rw [HXP3FLAT.mem_CPFX]
    unfold KE
    rw [Finset.mem_filter]
    simp only [hm]
  obtain ⟨h1, h2, -⟩ := (P3FLAT.unitProof_P3T95 Q).1 X hX
  rw [hE]
  refine ⟨h1, ?_⟩
  have hr := HXFLAT.rank_flat Q J
  have hXk : X = LinearMap.ker (LinearMap.pi fun i : J => F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.1)) := by
    ext y
    rw [hm, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  rw [← hXk] at hr
  unfold dE
  omega

theorem keo_shell (J : Finset Q.B) : SHL.Shellable (KEo Q J) ∧ dim (KEo Q J) = dE Q J := by
  have hi := keo_iso Q J
  have hc : IsComplex (KEo Q J) := (F16.Glue.simpIso_isComplex _ _ hi).1 (fold_isoAux.ke_complex Q J)
  obtain ⟨h1, h2⟩ := ke_shell Q J
  exact ⟨HXP3FLAT.shell_iso hc hi h1, by rw [← h2]; exact ((F16.Glue.simpIso_homIso _ _ hi).1).symm⟩

/-- conjugation does not change the dimension of the fixed space -/
theorem dTw_conj (u q q' : Q.G) (δ : Equiv.Perm Q.B)
    (hq : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs q' (Finsupp.mapDomain δ y)) :
    dTw Q (q * u * q'⁻¹) δ = dTw Q u δ := by
  have hi : ∀ (g : Q.G) x, F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation Q.cs g x) = x :=
    fun g x => HXP3FLAT.grp_cancel_inv g x
  have hi' : ∀ (g : Q.G) x, F16.CoxeterSystem.geometricRepresentation Q.cs g (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ x) = x := by
    intro g x
    have := hi g⁻¹ x
    rwa [inv_inv] at this
  let e : (Q.B →₀ ℝ) ≃ₗ[ℝ] (Q.B →₀ ℝ) := LinearEquiv.ofLinearMap (F16.CoxeterSystem.geometricRepresentation Q.cs q)
    (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹) (LinearMap.ext (hi' q)) (LinearMap.ext (hi q))
  have hm : ∀ (g : Q.G) y, y ∈ fixTw Q g δ ↔ F16.CoxeterSystem.geometricRepresentation Q.cs g (Finsupp.mapDomain δ y) = y := by
    intro g y
    unfold fixTw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearMap.id_apply, sub_eq_zero]
  have hk : fixTw Q (q * u * q'⁻¹) δ = (fixTw Q u δ).map (e : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) := by
    have key : ∀ y, F16.CoxeterSystem.geometricRepresentation Q.cs (q * u * q'⁻¹) (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q y)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs q (F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ y)) := by
      intro y
      rw [hq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hi]
    ext y
    rw [Submodule.mem_map, hm]
    constructor
    · intro h
      refine ⟨F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y, ?_, hi' q y⟩
      rw [hm]
      have h2 := key (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹ y)
      rw [hi', h] at h2
      have h3 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs q⁻¹) h2
      rw [hi] at h3
      exact h3.symm
    · rintro ⟨z, hz, rfl⟩
      rw [hm] at hz
      change F16.CoxeterSystem.geometricRepresentation Q.cs _ (Finsupp.mapDomain δ (F16.CoxeterSystem.geometricRepresentation Q.cs q z)) = F16.CoxeterSystem.geometricRepresentation Q.cs q z
      rw [key, hz]
  unfold dTw
  rw [hk, LinearEquiv.finrank_map_eq]

/-- for each colour-preserving diagram involution `δ` (the identity included) and each `u`, the orbit complex of `u δ` is pure and shellable. -/
theorem twist (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (u : Q.G) :
    SHL.Shellable (piece Q none u δ) ∧ dim (piece Q none u δ) = dTw Q u δ := by
  by_cases hδ1 : δ = 1
  · subst hδ1
    have hp : piece Q none u 1 = orbitC (cpf Q.cs Q.chi) (act Q.cs u) := by
      unfold piece pieceT
      rw [dact_id]
      rfl
    obtain ⟨h1, -, h3⟩ := (P3FLAT.unitProof_P3T95 Q).2 u
    rw [hp]
    refine ⟨h1, ?_⟩
    have hk : fixTw Q u 1 = P3FLAT.FixS Q.cs u := by
      ext y
      unfold fixTw P3FLAT.FixS
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearMap.id_apply, Equiv.Perm.coe_one, Finsupp.mapDomain_id]
    unfold dTw
    rw [hk, ← h3]
    ring
  · obtain ⟨q, J, hq⟩ := HXT489.twNF Q u δ hδ hδ2 hδ1
    obtain ⟨q', hq'⟩ := exists_dconj Q δ hδ q
    have hNF := hq q' hq'
    obtain ⟨Q', orb, Lm, ψ, hF⟩ := fold_exists Q δ hδ hδ2 hδ1
    have h1 := piece_conj Q u q q' δ hq'
    rw [piece_eq_KE HXT488.twSC Q _ δ J hδ hδ2 hδ1 hNF] at h1
    have h2 := F16.Glue.simpIso_trans _ _ _ h1 (fold_iso Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF J hNF.1)
    obtain ⟨h3, h4⟩ := keo_shell Q' (foldJ orb J)
    have hc : IsComplex (piece Q none u δ) := F16.OrbitApi.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)
    refine ⟨HXP3FLAT.shell_iso hc (F16.Glue.simpIso_symm _ _ h2) h3, ?_⟩
    rw [← dTw_conj Q u q q' δ hq', fold_dim Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ J hNF, ← h4]
    exact (F16.Glue.simpIso_homIso _ _ h2).1

/-! ## The half turn -/

open HXRF (grp) in
theorem opp_neg (x : Q.B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) x) = -x :=
  HXRF.U01Aux.grp_longest_comp_dlin_opp Q x

/-- the half-turn row of `w` is the twisted row of `(w₀ δ(w), δ)`, `δ = -w₀` -/
theorem half_piece (heven : Even Q.chi.order) (w w' : Q.G)
    (hw : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs w y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs w' (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y)) :
    halfRot Q w = piece Q none (longest Q.cs Set.univ * w') (HXRF.U01Aux.oppPerm Q) := by
  classical
  have hC := F16.cpf_isComplex Q.cs Q.chi
  have hE : ∀ v ∈ verts (cpf Q.cs Q.chi), (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs w v) =
      pieceT Q none (longest Q.cs Set.univ * w') (HXRF.U01Aux.oppPerm Q) v := by
    intro v hv
    rw [HXRF.U01Aux.Rx_pow_half_succ Q heven (HXRF.U01Aux.act_mem_verts_cpf Q w hv)]
    change act Q.cs _ (dact _ (act Q.cs w v)) = act Q.cs _ (dact _ v)
    rw [← F18.OptApi.act_act]
    congr 1
    change CPFVtx.mk _ (Finsupp.mapDomain _ (F16.CoxeterSystem.geometricRepresentation Q.cs w v.pt)) = CPFVtx.mk _ _
    rw [hw]
    rfl
  have himg : ∀ s ∈ cpf Q.cs Q.chi, s.image (fun v => (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) =
      s.image (pieceT Q none (longest Q.cs Set.univ * w') (HXRF.U01Aux.oppPerm Q)) := fun s hs =>
    Finset.image_congr fun v hv => hE v (fold_isoAux.face_subset_verts hC hs hv)
  have hat : atoms (cpf Q.cs Q.chi) (fun v => (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs w v)) =
      atoms (cpf Q.cs Q.chi) (pieceT Q none (longest Q.cs Set.univ * w') (HXRF.U01Aux.oppPerm Q)) := by
    unfold atoms
    refine Finset.filter_congr fun s hs => ?_
    rw [himg s hs]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun t ht => ?_
    rw [himg t ht]
  unfold halfRot L85ROT.rotRow piece orbitC
  rw [hat]

theorem halfrow : HALFROW := by
  intro Q heven w
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  obtain ⟨w', hw'⟩ := exists_dconj Q _ hδ w
  rw [half_piece Q heven w w' hw']
  obtain ⟨h1, h2⟩ := twist Q _ hδ hδ2 (longest Q.cs Set.univ * w')
  refine ⟨h1, ?_⟩
  have hk : fixTw Q (longest Q.cs Set.univ * w') (HXRF.U01Aux.oppPerm Q) =
      LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs w + LinearMap.id) := by
    ext y
    unfold fixTw
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearMap.add_apply,
      map_mul, Module.End.mul_apply, ← hw', opp_neg, LinearMap.id_apply, show ∀ a b : Q.B →₀ ℝ, -a - b = -(a + b) from fun a b => by abel, neg_eq_zero]
  rw [h2]
  unfold dTw
  rw [hk]
  ring

theorem foldrow : FOLDROW := by
  intro Q heven hδ1
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  refine ⟨fold_exists Q _ hδ hδ2 hδ1, fun Q' orb Lm ψ hF => ?_⟩
  have hw : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y) := by
    intro y
    have h2 := fold_isoAux.diagram_invol (Q := Q) hδ2 y
    unfold dV at h2
    rw [opp_neg]
    conv_lhs => rw [← h2, opp_neg]
    rw [← neg_one_smul ℝ, Finsupp.mapDomain_smul, h2, neg_one_smul]
  rw [half_piece Q heven _ _ hw, HXRF.U01Aux.longest_mul_self16]
  have hp : piece Q none 1 (HXRF.U01Aux.oppPerm Q) = orbitC (KE Q ∅) (dact (HXRF.U01Aux.oppPerm Q)) := by
    have h1 : pieceT Q none 1 (HXRF.U01Aux.oppPerm Q) = dact (HXRF.U01Aux.oppPerm Q) := by
      funext v
      change act Q.cs 1 _ = _
      exact F74.Def.act_one Q.cs _
    have h2 : KE Q ∅ = cpf Q.cs Q.chi := by
      unfold KE
      exact Finset.filter_true_of_mem fun s _ v _ i hi => absurd hi (Finset.notMem_empty i)
    unfold piece
    rw [h1, h2]
  have h3 := fold_iso Q _ hδ hδ2 hδ1 Q' orb Lm ψ hF ∅ (Finset.image_empty _)
  have h4 : foldJ orb (∅ : Finset Q.B) = ∅ := by
    unfold foldJ
    refine Finset.filter_eq_empty_iff.2 fun b _ h => ?_
    obtain ⟨i, hi⟩ := hF.orb_ne b
    exact absurd (h hi) (Finset.notMem_empty i)
  have h5 : KE Q' ∅ = cpf Q'.cs Q'.chi := by
    unfold KE
    exact Finset.filter_true_of_mem fun s _ v _ i hi => absurd hi (Finset.notMem_empty i)
  rw [h4] at h3
  rw [hp, ← h5]
  exact F16.Glue.simpIso_trans _ _ _ h3 (F16.Glue.simpIso_symm _ _ (keo_iso Q' ∅))

end Twist

open private iter_ray rot_mem rot_dv lm_cox simple_ray ray_neg pos_simple neg_simple dv_simple dv_neg dv_as_theta face_iff compatible_fibre compatibleEq chi32
  from Library.StepsRd.Tw25main.Unitfoldclus

section Lift

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
  {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

/-- `a` and `δ a` lie on one face of the cluster complex. -/
theorem pair_gamma (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (ha' : a' ∈ aPos Q'.cs) (hr : OnRay δ Lm a' a) :
    ({a, dV δ a} : Finset (Q.B →₀ ℝ)) ∈ gammaC Q.chi := by
  have hinv := fold_isoAux.diagram_invol hδ2 a
  refine (fold_clus Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ ?_ ?_ {a'} ?_).2 ?_
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]; exact fold_isoAux.diagram_aPos hδ ha
  · ext x
    simp [hinv, or_comm]
  · intro b
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨ha', a, Finset.mem_insert_self _ _, hr⟩
    · rintro ⟨hb, x, hx, hrx⟩
      have h1 : OnRay δ Lm b a := by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hrx
        · rw [Finset.mem_singleton.1 hx] at hrx
          have := fold_isoAux.ray_diagram hδ2 hrx
          rwa [hinv] at this
      obtain ⟨_, _, hu⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a ha
      exact (hu b ⟨hb, h1⟩).trans (hu a' ⟨ha', hr⟩).symm
  · refine (face_iff Q' _ (Finset.singleton_subset_iff.2 ha')).2 fun x hx y hy => Or.inl ?_
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]

/-- an element of the folded group that fixes `x'_{a'}` fixes `x_a`, for each `a` over `a'` -/
theorem stab_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (ha' : a' ∈ aPos Q'.cs) (hr : OnRay δ Lm a' a)
    (g : Q'.G) (h : sig Q' g (xv Q'.chi a') = xv Q'.chi a') : sig Q (ψ g) (xv Q.chi a) = xv Q.chi a := by
  have hT := pair_gamma hδ hδ2 hδ1 hF ha ha' hr
  have hinv := fold_isoAux.diagram_invol hδ2 a
  obtain ⟨t, ht, he⟩ := hr
  refine (fold_stab Q δ hδ hδ2 hδ1 _ hT ?_ (ψ g)).1 ?_ a (Finset.mem_insert_self _ _)
  · ext x
    simp [hinv, or_comm]
  · intro x hx
    have hex : Lm a' = t • piD δ x := by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact he
      · rw [Finset.mem_singleton.1 hx, fold_isoAux.projection_diagram hδ2]; exact he
    have h1 := fold_xv Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF x a' t hex
    have h2 := congrArg Lm h
    rw [hF.equivar, h1, map_smul] at h2
    exact smul_right_injective _ ht.ne' h2

/-- the bipartite Coxeter element of the folded group goes to that of the group -/
theorem cox_up (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ) :
    ψ (Q'.chi.prod true * Q'.chi.prod false) = Q.chi.prod true * Q.chi.prod false := by
  have hc : Q.chi.prod true * Q.chi.prod false ∈ ψ.range := (hF.psi_range _).2 fun y => by
    rw [dv_as_theta, dv_as_theta]
    exact (F20.lemma0_comm Q.cs (F20.Glue.ofF16 Q.chi) δ hδ.1 hδ.2).2.1 y
  obtain ⟨d, hd⟩ := hc
  have h1 : d = Q'.chi.prod true * Q'.chi.prod false :=
    F16.Glue.geometricRepresentation_injective Q'.cs (LinearMap.ext fun y => hF.lm_inj (by
      change Lm (sig Q' d y) = _
      rw [hF.equivar, hd]
      exact (lm_cox hF hδ y).symm))
  rw [← h1, hd]

/-- the Coxeter numbers agree -/
theorem order_up (hδ : IsColDiag Q δ) (hF : IsFold Q δ Q' orb Lm ψ) : Q'.chi.order = Q.chi.order := by
  unfold Bicolouring.order
  rw [← cox_up hδ hF, orderOf_injective ψ hF.psi_inj]

theorem lev_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (hr : OnRay δ Lm a' a) (p : ℕ)
    (h : a' ∈ lev Q'.chi p) : a ∈ lev Q.chi p := by
  have hd : ∀ (j : Q'.B) (i : Q.B), i ∈ orb j → δ i ∈ orb j := fun j i hi => by
    rw [hF.orb_eq j i hi]; simp
  unfold lev at h ⊢
  by_cases hp : p % 2 = 0
  · rw [ite_eq_left hp] at h ⊢
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h
    obtain ⟨i, hi⟩ := hF.orb_ne j
    have h1 := iter_ray hF hδ hδ2 hδ1 (neg_simple Q i) (neg_simple Q' j) (ray_neg (simple_ray hF hi)) (p / 2)
    rcases fold_orb Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ a (rot_mem Q (neg_simple Q i) _) ha _ h1 hr with e | e
    · exact ⟨_, ⟨i, (hF.colour j i hi).symm.trans hj, rfl⟩, e.symm⟩
    · exact ⟨_, ⟨δ i, (hF.colour j _ (hd j i hi)).symm.trans hj, rfl⟩, by rw [e, ← rot_dv hδ, dv_neg, dv_simple]⟩
  · rw [ite_eq_right hp] at h ⊢
    obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := h
    obtain ⟨i, hi⟩ := hF.orb_ne j
    have h1 := iter_ray hF hδ hδ2 hδ1 (pos_simple Q i) (pos_simple Q' j) (simple_ray hF hi) (p / 2)
    rcases fold_orb Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ a (rot_mem Q (pos_simple Q i) _) ha _ h1 hr with e | e
    · exact ⟨_, ⟨i, (hF.colour j i hi).symm.trans hj, rfl⟩, e.symm⟩
    · exact ⟨_, ⟨δ i, (hF.colour j _ (hd j i hi)).symm.trans hj, rfl⟩, by rw [e, ← rot_dv hδ, dv_simple]⟩

/-- the levels agree -/
theorem level_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {a : Q.B →₀ ℝ} {a' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (ha' : a' ∈ aPos Q'.cs) (hr : OnRay δ Lm a' a) :
    HXT41.levIdx Q.chi a = HXT41.levIdx Q'.chi a' := by
  obtain ⟨hl, hm⟩ := HXT41.levIdx_spec Q'.cs Q'.irr Q'.chi ha'
  exact HXT41.levIdx_eq Q.cs Q.irr Q.chi (by rw [← order_up hδ hF]; exact hl) (lev_up hδ hδ2 hδ1 hF ha hr _ hm)

/-- **a mixed edge of the folded group lifts to each pair of vertices over it** -/
theorem mix_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {ω : Q.B → Q.B →₀ ℝ} (hω : F74.IsFundamentalWeights Q.M ω) {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))} (hk : IsDecoration Q.cs Q.chi k)
    {ω' : Q'.B → Q'.B →₀ ℝ} (hω' : F74.IsFundamentalWeights Q'.M ω') {k' : (Q'.B →₀ ℝ) → ZMod (2 * (Q'.chi.order + 2))} (hk' : IsDecoration Q'.cs Q'.chi k')
    {a b : Q.B →₀ ℝ} {a' b' : Q'.B →₀ ℝ} (ha : a ∈ aPos Q.cs) (ha' : a' ∈ aPos Q'.cs) (hr : OnRay δ Lm a' a)
    (hb : b ∈ aPos Q.cs) (hb' : b' ∈ aPos Q'.cs) (hs : OnRay δ Lm b' b) (r : Q'.G)
    (h : mixedAdj Q'.cs Q'.chi ω' k' ⟨a', xv Q'.chi a'⟩ ⟨b', sig Q' r (xv Q'.chi b')⟩) :
    mixedAdj Q.cs Q.chi ω k ⟨a, xv Q.chi a⟩ ⟨b, sig Q (ψ r) (xv Q.chi b)⟩ := by
  have o' : ∀ x, sig Q' 1 x = x := fun x => F16.Glue.geometricRepresentation_one_apply Q'.cs x
  have o : ∀ x, sig Q 1 x = x := fun x => F16.Glue.geometricRepresentation_one_apply Q.cs x
  have m' : ∀ g g' x, sig Q' (g * g') x = sig Q' g (sig Q' g' x) := fun g g' x => F16.Glue.geometricRepresentation_mul_apply Q'.cs g g' x
  have m : ∀ g g' x, sig Q (g * g') x = sig Q g (sig Q g' x) := fun g g' x => F16.Glue.geometricRepresentation_mul_apply Q.cs g g' x
  have h1 := (F79.Base.mixIff Q'.cs Q'.irr Q'.chi ω' hω' k' hk' ha' hb' 1 r).1 (by
    change mixedAdj Q'.cs Q'.chi ω' k' ⟨a', sig Q' 1 _⟩ ⟨b', sig Q' r _⟩
    rw [o']; exact h)
  obtain ⟨u, h2, h3⟩ := h1
  change sig Q' u _ = sig Q' 1 _ at h2
  change sig Q' u (sig Q' _ _) = sig Q' r _ at h3
  rw [o'] at h2
  have h4 := (F79.Base.mixIff Q.cs Q.irr Q.chi ω hω k hk ha hb 1 (ψ r)).2 ⟨ψ u, ?_, ?_⟩
  · change mixedAdj Q.cs Q.chi ω k ⟨a, sig Q 1 _⟩ ⟨b, sig Q (ψ r) _⟩ at h4
    rw [o] at h4; exact h4
  · change sig Q (ψ u) _ = sig Q 1 _
    rw [o]
    exact stab_up hδ hδ2 hδ1 hF ha ha' hr u h2
  · change sig Q (ψ u) (sig Q _ _) = sig Q (ψ r) _
    rw [level_up hδ hδ2 hδ1 hF ha ha' hr, level_up hδ hδ2 hδ1 hF hb hb' hs, ← cox_up hδ hF, ← map_pow, ← m, ← map_mul]
    rw [← m'] at h3
    have h5 := stab_up hδ hδ2 hδ1 hF hb hb' hs (r⁻¹ * (u * (Q'.chi.prod true * Q'.chi.prod false) ^ (if HXT41.levIdx Q'.chi b' + 2 ≤ HXT41.levIdx Q'.chi a' then 1 else 0)))
      (by rw [m', h3, ← m', inv_mul_cancel, o'])
    have h6 := congrArg (sig Q (ψ r)) h5
    rwa [← m, ← map_mul, mul_inv_cancel_left] at h6

end Lift

/-! ## Two complete fans, one inside the other -/

section Fan

variable {U U2 : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup U2] [Module ℝ U2] {ι ι2 : Type} [LinearOrder ι] [LinearOrder ι2]

omit [LinearOrder ι2] in
theorem cone_image (L : U2 →ₗ[ℝ] U) (ρ1 : ι → U) (ρ2 : ι2 → U2) (f : ι2 → ι) (c : Finset ι2)
    (hinj : Set.InjOn f (c : Set ι2)) (hray : ∀ v ∈ c, ∃ t : ℝ, 0 < t ∧ ρ1 (f v) = t • L (ρ2 v)) :
    coneOf ρ1 (c.image f) = L '' coneOf ρ2 c := by
  classical
  choose! t ht hr using hray
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨∑ v ∈ c, (l (f v) * t v) • ρ2 v, ⟨fun v => l (f v) * t v, fun v hv => ?_, rfl⟩, ?_⟩
    · exact mul_nonneg (hl _ (Finset.mem_image_of_mem f hv)) (ht v hv).le
    · rw [map_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, hr v hv, smul_smul]
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    let l1 : ι → ℝ := fun a => ∑ v ∈ c with f v = a, l v * (t v)⁻¹
    have h1 : ∀ v ∈ c, l1 (f v) = l v * (t v)⁻¹ := fun v hv => by
      have : c.filter (fun u => f u = f v) = {v} := by
        ext u
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => hinj h.1 hv h.2, by rintro rfl; exact ⟨hv, rfl⟩⟩
      change ∑ u ∈ c with f u = f v, l u * (t u)⁻¹ = _
      rw [this, Finset.sum_singleton]
    refine ⟨l1, fun a ha => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      rw [h1 v hv]
      exact mul_nonneg (hl v hv) (inv_nonneg.2 (ht v hv).le)
    · rw [map_sum, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, h1 v hv, hr v hv, smul_smul, mul_assoc, inv_mul_cancel₀ (ht v hv).ne', mul_one]

/-- each face of a complete fan is the image of a face of a second complete fan, when the faces of the second go to faces of the first -/
theorem face_onto (L : U2 →ₗ[ℝ] U) (E : Submodule ℝ U) (ρ1 : ι → U) (Φ1 : Finset (Finset ι)) (ρ2 : ι2 → U2)
    (Φ2 : Finset (Finset ι2)) (f : ι2 → ι) (h1 : IsCompleteFan E ρ1 Φ1) (hE : ∀ x ∈ E, ∃ y, L y = x)
    (h2 : IsCompleteFan ⊤ ρ2 Φ2) (hmap : ∀ c ∈ Φ2, c.image f ∈ Φ1) (hinj : ∀ c ∈ Φ2, Set.InjOn f (c : Set ι2))
    (hray : ∀ c ∈ Φ2, ∀ v ∈ c, ∃ t : ℝ, 0 < t ∧ ρ1 (f v) = t • L (ρ2 v)) :
    ∀ s ∈ Φ1, ∃ c ∈ Φ2, c.image f = s := by
  classical
  intro s hs
  obtain ⟨-, hmem, hli, hcap, -⟩ := h1
  have hx1 : ∑ a ∈ s, ρ1 a ∈ coneOf ρ1 s := ⟨fun _ => 1, fun _ _ => zero_le_one, by simp⟩
  obtain ⟨y, hy⟩ := hE (∑ a ∈ s, ρ1 a) (Submodule.sum_mem _ fun a ha => hmem s hs a ha)
  obtain ⟨c, hc, hyc⟩ := h2.2.2.2.2 y Submodule.mem_top
  have hx2 : ∑ a ∈ s, ρ1 a ∈ coneOf ρ1 (c.image f) := by
    rw [cone_image L ρ1 ρ2 f c (hinj c hc) (hray c hc)]
    exact ⟨y, hyc, hy⟩
  have hx3 : ∑ a ∈ s, ρ1 a ∈ coneOf ρ1 (s ∩ c.image f) := by
    rw [← hcap s hs _ (hmap c hc)]
    exact ⟨hx1, hx2⟩
  obtain ⟨l, -, hl⟩ := hx3
  have hsub : s ⊆ c.image f := by
    intro a ha
    by_contra hna
    have h0 : ∑ b ∈ s, (1 - if b ∈ c.image f then l b else 0) • ρ1 b = 0 := by
      simp only [sub_smul, one_smul, ite_smul, zero_smul]
      rw [Finset.sum_sub_distrib, hl, ← Finset.sum_filter, Finset.filter_mem_eq_inter, sub_self]
    have h3 := (Fintype.linearIndependent_iff.1 (hli s hs)) (fun b => 1 - if b.1 ∈ c.image f then l b.1 else 0)
      (by rw [← h0]; exact Finset.sum_coe_sort s (fun b => (1 - if b ∈ c.image f then l b else 0) • ρ1 b)) ⟨a, ha⟩
    simp [hna] at h3
  refine ⟨c.filter (fun v => f v ∈ s), h2.1.2 c hc _ (Finset.filter_subset _ _), ?_⟩
  ext a
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.1 hv).2
  · intro ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hsub ha)
    exact ⟨v, Finset.mem_filter.2 ⟨hv, ha⟩, rfl⟩

end Fan

/-! ## The lift of clusters and facets -/

section Lift

variable {Q Q' : CoxFactor} {δ : Equiv.Perm Q.B} {orb : Q'.B → Finset Q.B}
  {Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)} {ψ : Q'.G →* Q.G}

/-- all roots over a set of roots of the folded group -/
noncomputable def upS (Q : CoxFactor) (δ : Equiv.Perm Q.B) (Q' : CoxFactor) (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))
    (C : Finset (Q'.B →₀ ℝ)) : Finset (Q.B →₀ ℝ) :=
  @Finset.filter _ (fun a => ∃ b ∈ C, OnRay δ Lm b a) (Classical.decPred _) (aPos Q.cs)

theorem mem_upS {C : Finset (Q'.B →₀ ℝ)} {a : Q.B →₀ ℝ} :
    a ∈ upS Q δ Q' Lm C ↔ a ∈ aPos Q.cs ∧ ∃ b ∈ C, OnRay δ Lm b a :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- the roots over a cluster form a cluster -/
theorem clus_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {C : Finset (Q'.B →₀ ℝ)} (hC : IsCluster Q'.chi C) : IsCluster Q.chi (upS Q δ Q' Lm C) := by
  classical
  have hroot : upS Q δ Q' Lm C ⊆ aPos Q.cs := fun a ha => (mem_upS.1 ha).1
  have hm : ∀ a ∈ upS Q δ Q' Lm C, dV δ a ∈ upS Q δ Q' Lm C := by
    intro a ha
    obtain ⟨ha, b, hb, hr⟩ := mem_upS.1 ha
    exact mem_upS.2 ⟨fold_isoAux.diagram_aPos hδ ha, b, hb, fold_isoAux.ray_diagram hδ2 hr⟩
  have hTd : (upS Q δ Q' Lm C).image (dV δ) = upS Q δ Q' Lm C := by
    apply Finset.Subset.antisymm (Finset.image_subset_iff.2 hm)
    intro a ha
    exact Finset.mem_image.2 ⟨dV δ a, hm a ha, fold_isoAux.diagram_invol hδ2 a⟩
  have hCr := fold_isoAux.gamma_roots hC.1
  have hCorr (b : Q'.B →₀ ℝ) : b ∈ C ↔ b ∈ aPos Q'.cs ∧ ∃ a ∈ upS Q δ Q' Lm C, OnRay δ Lm b a := by
    constructor
    · intro hb
      obtain ⟨a, ha, hr⟩ := fold_onto Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF b (hCr hb)
      exact ⟨hCr hb, a, mem_upS.2 ⟨ha, b, hb, hr⟩, hr⟩
    · rintro ⟨hb, a, ha, hr⟩
      obtain ⟨ha, b', hb', hr'⟩ := mem_upS.1 ha
      obtain ⟨r, _, hu⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a ha
      exact ((hu b' ⟨hCr hb', hr'⟩).trans (hu b ⟨hb, hr⟩).symm) ▸ hb'
  have hT := (fold_clus Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF _ hroot hTd C hCorr).2 hC.1
  refine ⟨hT, fun D hD hsub => Finset.Subset.antisymm hsub fun d hd => ?_⟩
  have hDr := fold_isoAux.gamma_roots hD
  have hDc := (face_iff Q D hDr).1 hD
  obtain ⟨d', ⟨hd', hrd⟩, -⟩ := fold_root Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF d (hDr hd)
  have hsym : ∀ x ∈ aPos Q'.cs, ∀ y ∈ aPos Q'.cs, compatibleEq Q' x y → compatibleEq Q' y x := by
    intro x hx y hy h
    by_cases he : x = y
    · exact Or.inl he.symm
    · exact Or.inr (((F32.ifr22_fzDC Q'.cs Q'.irr (chi32 Q')).1 x hx y hy he).1.1 (h.resolve_left he))
  have hkey : ∀ x ∈ C, compatibleEq Q' x d' := by
    intro x hx
    obtain ⟨-, a, ha, hr⟩ := (hCorr x).1 hx
    exact (compatible_fibre hF hδ hδ2 hδ1 (hroot ha) (hDr hd) (hCr hx) hd' hr hrd).2
      ⟨hDc a (hsub ha) d hd, hDc _ (hsub (hm a ha)) d hd⟩
  have hins : insert d' C ∈ gammaC Q'.chi := by
    refine (face_iff Q' _ (Finset.insert_subset hd' hCr)).2 fun x hx y hy => ?_
    rcases Finset.mem_insert.1 hx with ex | hx1
    · rcases Finset.mem_insert.1 hy with ey | hy1
      · exact Or.inl (ex.trans ey.symm)
      · rw [ex]; exact hsym _ (hCr hy1) _ hd' (hkey y hy1)
    · rcases Finset.mem_insert.1 hy with ey | hy1
      · rw [ey]; exact hkey x hx1
      · exact (face_iff Q' C hCr).1 hC.1 x hx1 y hy1
  have hin : d' ∈ C := (hC.2 _ hins (Finset.subset_insert _ _)).symm ▸ Finset.mem_insert_self _ _
  exact mem_upS.2 ⟨hDr hd, d', hin, hrd⟩

/-- a vertex of the doubled fan of the folded group and the atom over it -/
def RelX (Q : CoxFactor) (δ : Equiv.Perm Q.B) (Q' : CoxFactor)
    (Lm : (Q'.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (ψ : Q'.G →* Q.G) (v : XiVtx Q'.B) (A : AtomOf (XiVtx Q.B)) : Prop :=
  ∃ (a : Q.B →₀ ℝ) (a' : Q'.B →₀ ℝ) (g : Q'.G), a ∈ aPos Q.cs ∧ a' ∈ aPos Q'.cs ∧ OnRay δ Lm a' a ∧
    v.vtx = vtx Q' g a' ∧ A.val = ({vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)} : Finset (CPFVtx Q.B)).image (XiVtx.mk v.half)

theorem mk_inj {B : Type} (h : Bool) : Function.Injective (XiVtx.mk h : CPFVtx B → XiVtx B) := fun _ _ e => congrArg XiVtx.vtx e

theorem relX_left (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {v : XiVtx Q'.B} {A B : AtomOf (XiVtx Q.B)} (hA : RelX Q δ Q' Lm ψ v A) (hB : RelX Q δ Q' Lm ψ v B) : A = B := by
  obtain ⟨a, a', g, ha, ha', hr, hv, hA⟩ := hA
  obtain ⟨b, b', g', hb, hb', hs, hw, hB⟩ := hB
  have hf : (⟨{vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)}⟩ : AtomOf (CPFVtx Q.B)).val ∈ KE Q ∅ := by
    have := fold_isoAux.ke_face (J := ∅) (pair_gamma hδ hδ2 hδ1 hF ha ha' hr) (ψ g)
      (fun x _ i hi => absurd hi (Finset.notMem_empty i))
    rwa [Finset.image_insert, Finset.image_singleton] at this
  have h1 := fold_isoAux.rel_left_unique hδ hδ2 hδ1 hF (A := ⟨{vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)}⟩)
    (B := ⟨{vtx Q (ψ g') b, vtx Q (ψ g') (dV δ b)}⟩) (C := ⟨{v.vtx}⟩) hf
    ⟨a, a', g, ha, ha', hr, rfl, by rw [hv]⟩ ⟨b, b', g', hb, hb', hs, rfl, by rw [hw]⟩
  apply fold_isoAux.atom_val_injective
  rw [hA, hB]
  exact congrArg (fun s => Finset.image (XiVtx.mk v.half) (AtomOf.val s)) h1

theorem relX_right (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    {v w : XiVtx Q'.B} {A : AtomOf (XiVtx Q.B)} (hA : RelX Q δ Q' Lm ψ v A) (hB : RelX Q δ Q' Lm ψ w A) : v = w := by
  obtain ⟨a, a', g, ha, ha', hr, hv, hA⟩ := hA
  obtain ⟨b, b', g', hb, hb', hs, hw, hB⟩ := hB
  have hh : v.half = w.half := by
    have h1 : (⟨v.half, vtx Q (ψ g) a⟩ : XiVtx Q.B) ∈ A.val := by
      rw [hA]; exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    rw [hB] at h1
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h1
    exact (congrArg XiVtx.half hx).symm
  have he : ({vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)} : Finset (CPFVtx Q.B)) = {vtx Q (ψ g') b, vtx Q (ψ g') (dV δ b)} := by
    rw [hA, hh] at hB
    exact Finset.image_injective (mk_inj _) hB
  have h1 := fold_isoAux.rel_right_unique hδ hδ2 hδ1 hF (A := ⟨{vtx Q (ψ g) a, vtx Q (ψ g) (dV δ a)}⟩)
    (B := ⟨{v.vtx}⟩) (C := ⟨{w.vtx}⟩) ⟨a, a', g, ha, ha', hr, rfl, by rw [hv]⟩ ⟨b, b', g', hb, hb', hs, he, by rw [hw]⟩
  have h2 : v.vtx = w.vtx := Finset.singleton_injective (congrArg AtomOf.val h1)
  obtain ⟨vh, vv⟩ := v
  obtain ⟨wh, wv⟩ := w
  simp only at hh h2
  rw [hh, h2]

variable {ω : Q.B → Q.B →₀ ℝ} {k : (Q.B →₀ ℝ) → ZMod (2 * (Q.chi.order + 2))}
  {ω' : Q'.B → Q'.B →₀ ℝ} {k' : (Q'.B →₀ ℝ) → ZMod (2 * (Q'.chi.order + 2))}

/-- **each face of the doubled fan of the folded group lies under a face of the doubled fan** -/
theorem face_lift (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    (hω : F74.IsFundamentalWeights Q.M ω) (hk : IsDecoration Q.cs Q.chi k)
    (hω' : F74.IsFundamentalWeights Q'.M ω') (hk' : IsDecoration Q'.cs Q'.chi k')
    {c : Finset (XiVtx Q'.B)} (hc : c ∈ Xi Q'.cs Q'.chi ω' k') :
    ∃ D ∈ Xi Q.cs Q.chi ω k, ∀ v ∈ c, ∃ A, RelX Q δ Q' Lm ψ v A ∧ A.val ⊆ D := by
  classical
  obtain ⟨d, hd, hcd⟩ : ∃ d ∈ facets (Xi Q'.cs Q'.chi ω' k'), c ⊆ d := by
    rw [F76.facets_xi]
    unfold Xi at hc
    obtain ⟨d, hd, hcd⟩ := Finset.mem_biUnion.1 hc
    exact ⟨d, hd, Finset.mem_powerset.1 hcd⟩
  obtain ⟨C1, C2, hC1, hC2, u, r, hS, rfl⟩ := (F79.Facets.mem_facets_xi_iff Q'.cs Q'.chi ω' k' d).1 hd
  have hr1 := fold_isoAux.gamma_roots hC1.1
  have hr2 := fold_isoAux.gamma_roots hC2.1
  have hS' : SheetAdj Q.cs Q.chi ω k (upS Q δ Q' Lm C1) (upS Q δ Q' Lm C2) (ψ r) := by
    intro a ha b hb
    obtain ⟨ha, a', ha', hra⟩ := mem_upS.1 ha
    obtain ⟨hb, b', hb', hrb⟩ := mem_upS.1 hb
    exact mix_up hδ hδ2 hδ1 hF hω hk hω' hk' ha (hr1 ha') hra hb (hr2 hb') hrb r (hS a' ha' b' hb')
  have hfac := (F79.Facets.mem_facets_xi_iff Q.cs Q.chi ω k _).2
    ⟨_, _, clus_up hδ hδ2 hδ1 hF hC1, clus_up hδ hδ2 hδ1 hF hC2, ψ u, ψ r, hS', rfl⟩
  refine ⟨_, (Finset.mem_filter.1 hfac).1, fun v hv => ?_⟩
  rcases Finset.mem_union.1 (hcd hv) with hv | hv
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a, ha, hr⟩ := fold_onto Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a' (hr1 ha')
    refine ⟨⟨_⟩, ⟨a, a', u, ha, hr1 ha', hr, rfl, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_union_left _ (Finset.mem_image.2 ?_)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨a, mem_upS.2 ⟨ha, a', ha', hr⟩, rfl⟩
    · rw [Finset.mem_singleton.1 hy]
      exact ⟨dV δ a, mem_upS.2 ⟨fold_isoAux.diagram_aPos hδ ha, a', ha', fold_isoAux.ray_diagram hδ2 hr⟩, rfl⟩
  · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨a, ha, hr⟩ := fold_onto Q δ hδ hδ2 hδ1 Q' orb Lm ψ hF a' (hr2 ha')
    refine ⟨⟨_⟩, ⟨a, a', u * r, ha, hr2 ha', hr, rfl, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
    rw [map_mul] at hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨a, mem_upS.2 ⟨ha, a', ha', hr⟩, rfl⟩
    · rw [Finset.mem_singleton.1 hy]
      exact ⟨dV δ a, mem_upS.2 ⟨fold_isoAux.diagram_aPos hδ ha, a', ha', fold_isoAux.ray_diagram hδ2 hr⟩, rfl⟩

/-- the ray over a vertex -/
theorem ray_up (hδ : IsColDiag Q δ) (hδ2 : δ * δ = 1) (hδ1 : δ ≠ 1) (hF : IsFold Q δ Q' orb Lm ψ)
    (hk : IsDecoration Q.cs Q.chi k) (hk' : IsDecoration Q'.cs Q'.chi k')
    {v : XiVtx Q'.B} {A : AtomOf (XiVtx Q.B)} (hA : RelX Q δ Q' Lm ψ v A) :
    ∃ t : ℝ, 0 < t ∧ orbitSum (xiRay Q.chi k) A = t • (Lm.prodMap Lm) (xiRay Q'.chi k' v) := by
  classical
  obtain ⟨a, a', g, ha, ha', hr, hv, hA⟩ := hA
  have hda := fold_isoAux.diagram_aPos hδ ha
  have hang : ∀ x ∈ aPos Q.cs, OnRay δ Lm a' x → xiAngle Q.chi k ⟨v.half, vtx Q (ψ g) x⟩ = xiAngle Q'.chi k' v := by
    intro x hx hrx
    have e1 := F79.Rays.xiAngle_of_isDecoration Q.cs Q.irr Q.chi k hk v.half (vtx Q (ψ g) x) hx
    have e2 := F79.Rays.xiAngle_of_isDecoration Q'.cs Q'.irr Q'.chi k' hk' v.half v.vtx (by rw [hv]; exact ha')
    have e3 : v.vtx.root = a' := by rw [hv]; rfl
    rw [e3, order_up hδ hF, ← level_up hδ hδ2 hδ1 hF hx ha' hrx] at e2
    exact e1.trans e2.symm
  have h1 := hang a ha hr
  have h2 := hang _ hda (fold_isoAux.ray_diagram hδ2 hr)
  obtain ⟨t, ht, he⟩ := hr
  have hp := fold_isoAux.projection_vtx hF g a a' t he hδ hδ2 hδ1
  rw [← hv] at hp
  have hd := congrArg CPFVtx.pt (fold_isoAux.diagram_vtx hδ hF g a)
  change dV δ (vtx Q (ψ g) a).pt = _ at hd
  set θ := xiAngle Q'.chi k' v with hθ
  have hR : (Lm.prodMap Lm) (xiRay Q'.chi k' v) = (Real.cos θ • Lm v.vtx.pt, Real.sin θ • Lm v.vtx.pt) := by
    unfold xiRay
    rw [LinearMap.prodMap_apply, map_smul, map_smul]
  have hx1 : xiRay Q.chi k ⟨v.half, vtx Q (ψ g) a⟩ = (Real.cos θ • (vtx Q (ψ g) a).pt, Real.sin θ • (vtx Q (ψ g) a).pt) := by
    unfold xiRay; rw [h1]
  have hx2 : xiRay Q.chi k ⟨v.half, vtx Q (ψ g) (dV δ a)⟩ = (Real.cos θ • dV δ (vtx Q (ψ g) a).pt, Real.sin θ • dV δ (vtx Q (ψ g) a).pt) := by
    unfold xiRay; rw [h2, hd]
  unfold orbitSum
  rw [hA, Finset.sum_image (mk_inj _).injOn, hR, hp]
  by_cases heq : vtx Q (ψ g) a = vtx Q (ψ g) (dV δ a)
  · refine ⟨t⁻¹, inv_pos.2 ht, ?_⟩
    rw [← heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, hx1]
    have hpi : piD δ (vtx Q (ψ g) a).pt = (vtx Q (ψ g) a).pt := by
      unfold piD
      rw [hd, ← heq, ← two_smul ℝ, smul_smul]; norm_num
    rw [hpi, Prod.smul_mk, smul_comm t⁻¹ (Real.cos θ), smul_comm t⁻¹ (Real.sin θ), smul_smul t⁻¹ t, inv_mul_cancel₀ ht.ne', one_smul]
  · refine ⟨2 * t⁻¹, by positivity, ?_⟩
    rw [Finset.sum_pair heq, hx1, hx2, Prod.mk_add_mk, ← smul_add, ← smul_add]
    have hpi : (vtx Q (ψ g) a).pt + dV δ (vtx Q (ψ g) a).pt = (2 * t⁻¹) • t • piD δ (vtx Q (ψ g) a).pt := by
      unfold piD
      rw [smul_smul, smul_smul, mul_assoc 2, inv_mul_cancel₀ ht.ne']; norm_num
    rw [hpi, Prod.smul_mk, smul_comm (2 * t⁻¹) (Real.cos θ), smul_comm (2 * t⁻¹) (Real.sin θ)]

end Lift

/-! ## The half turn after the longest element -/

section Half

variable (Q : CoxFactor)

theorem half_vertex (heven : Even Q.chi.order) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[(Q.chi.order + 2) / 2] (act Q.cs (longest Q.cs Set.univ) v) = dact (HXRF.U01Aux.oppPerm Q) v := by
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  have hw : ∀ y : Q.B →₀ ℝ, Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) (F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) y) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) (Finsupp.mapDomain (HXRF.U01Aux.oppPerm Q) y) := by
    intro y
    have h2 := fold_isoAux.diagram_invol (Q := Q) hδ2 y
    unfold dV at h2
    rw [opp_neg]
    conv_lhs => rw [← h2, opp_neg]
    rw [← neg_one_smul ℝ, Finsupp.mapDomain_smul, h2, neg_one_smul]
  rw [HXRF.U01Aux.Rx_pow_half_succ Q heven (HXRF.U01Aux.act_mem_verts_cpf Q _ hv)]
  change act Q.cs (longest Q.cs Set.univ) (dact _ (act Q.cs (longest Q.cs Set.univ) v)) = _
  have h1 : dact (HXRF.U01Aux.oppPerm Q) (act Q.cs (longest Q.cs Set.univ) v) = act Q.cs (longest Q.cs Set.univ) (dact (HXRF.U01Aux.oppPerm Q) v) := by
    change CPFVtx.mk _ (Finsupp.mapDomain _ (F16.CoxeterSystem.geometricRepresentation Q.cs _ v.pt)) = CPFVtx.mk _ _
    rw [hw]
    rfl
  rw [h1, F18.OptApi.act_act, HXRF.U01Aux.longest_mul_self16]
  exact F74.Def.act_one Q.cs _

theorem rotC_pow {B : Type} (φ : ℝ) (n : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    ((L85ROT.rotC (B := B) φ) ^ n) z = L85ROT.rotC (n * φ) z := by
  have h0 : ∀ (ψ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), L85ROT.rotC ψ z =
      (Real.cos ψ • z.1 - Real.sin ψ • z.2, Real.cos ψ • z.2 + Real.sin ψ • z.1) := by
    intro ψ z
    unfold L85ROT.rotC L85ROT.cJ
    ext1
    · simp [sub_eq_add_neg]
    · simp
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, h0, h0, h0]
    have e : ((n + 1 : ℕ) : ℝ) * φ = n * φ + φ := by push_cast; ring
    rw [e, Real.cos_add, Real.sin_add]
    ext1
    · simp only
      module
    · simp only
      module

theorem sig_half (heven : Even Q.chi.order) (u : Q.G) (z : (Q.B →₀ ℝ) × (Q.B →₀ ℝ)) :
    L85ROT.sigR Q.cs Q.chi ((Q.chi.order + 2) / 2) u z =
      (-(F16.CoxeterSystem.geometricRepresentation Q.cs u z.1), -(F16.CoxeterSystem.geometricRepresentation Q.cs u z.2)) := by
  unfold L85ROT.sigR
  rw [Module.End.mul_apply, rotC_pow]
  have h1 : (((Q.chi.order + 2) / 2 : ℕ) : ℝ) * L85ROT.phiR Q.chi = Real.pi := by
    obtain ⟨m, hm⟩ := heven
    have h2 : (Q.chi.order + 2) / 2 = m + 1 := by omega
    unfold L85ROT.phiR
    rw [h2, hm]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [h1]
  unfold L85ROT.rotC
  rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
  change (-1 : ℝ) • (L85ROT.cAct Q.cs u z) = _
  exact (neg_one_smul ℝ (L85ROT.cAct Q.cs u z)).trans rfl

end Half

theorem foldfan : FOLDFAN := by
  classical
  intro Q heven hδ1 Q' orb Lm ψ hF ω hω k hk ω' hω' k' hk'
  obtain ⟨hδ, hδ2⟩ := HXRF.U01Aux.isColDiag_oppPerm Q heven
  have hXI := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hXI' := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 Q'.B Q'.G Q'.M Q'.cs Q'.irr Q'.chi ω' hω' k' hk'
  have hU1 := ROTCM.u1e Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  have hR := L85ROT.xirot Q.B Q.G Q.M Q.cs Q.irr Q.chi ω hω k hk
  obtain ⟨π, hπ, hfan, -, -⟩ := L85ROT.trace_rot Q.cs Q.chi ω k hXI hU1 hR (L85ROT.rayRot Q.cs Q.irr Q.chi ω k hk)
    ((Q.chi.order + 2) / 2) (longest Q.cs Set.univ)
  have hsig := sig_half Q heven (longest Q.cs Set.univ)
  have hw0 : ∀ x : Q.B →₀ ℝ, -(F16.CoxeterSystem.geometricRepresentation Q.cs (longest Q.cs Set.univ) x) = dV (HXRF.U01Aux.oppPerm Q) x := by
    intro x
    have h2 := fold_isoAux.diagram_invol (Q := Q) hδ2 x
    have h3 := opp_neg Q (dV (HXRF.U01Aux.oppPerm Q) x)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ (dV _ (dV _ x)) = _ at h3
    rw [h2] at h3
    rw [h3, neg_neg]
  have hfix : fixIn ⊤ (L85ROT.sigR Q.cs Q.chi ((Q.chi.order + 2) / 2) (longest Q.cs Set.univ)) = LinearMap.range (Lm.prodMap Lm) := by
    ext z
    unfold fixIn
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, hsig, Module.End.one_apply, sub_eq_zero, hw0, hw0]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨x, hx⟩ := (hF.lm_range z.1).2 (congrArg Prod.fst h)
      obtain ⟨y, hy⟩ := (hF.lm_range z.2).2 (congrArg Prod.snd h)
      exact ⟨(x, y), Prod.ext hx hy⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨Submodule.mem_top, Prod.ext ((hF.lm_range _).1 ⟨x, rfl⟩) ((hF.lm_range _).1 ⟨y, rfl⟩)⟩
  have hπd : ∀ c ∈ Xi Q.cs Q.chi ω k, ∀ v ∈ c, π v = ⟨v.half, dact (HXRF.U01Aux.oppPerm Q) v.vtx⟩ := fun c hc v hv => by
    rw [hπ c hc v hv, half_vertex Q heven (F74.Def.mem_verts_of_mem_Xi Q.cs Q.chi ω k hc hv)]
  -- the atom over a vertex
  let f : XiVtx Q'.B → AtomOf (XiVtx Q.B) := fun v => if h : ∃ A, RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ v A then h.choose else ⟨∅⟩
  have hf : ∀ v A, RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ v A → f v = A := by
    intro v A hA
    have hex : ∃ A, RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ v A := ⟨A, hA⟩
    have : f v = hex.choose := dite_eq_left hex
    rw [this]
    exact relX_left hδ hδ2 hδ1 hF hex.choose_spec hA
  have hfr : ∀ c ∈ Xi Q'.cs Q'.chi ω' k', ∀ v ∈ c, RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ v (f v) := by
    intro c hc v hv
    obtain ⟨D, -, h⟩ := face_lift hδ hδ2 hδ1 hF hω hk hω' hk' hc
    obtain ⟨A, hA, -⟩ := h v hv
    rw [hf v A hA]; exact hA
  have hinj : ∀ c ∈ Xi Q'.cs Q'.chi ω' k', Set.InjOn f (c : Set (XiVtx Q'.B)) := by
    intro c hc v hv w hw he
    have h1 := hfr c hc v hv
    rw [he] at h1
    exact relX_right hδ hδ2 hδ1 hF h1 (hfr c hc w hw)
  have hat : ∀ v A, RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ v A → A.val ∈ Xi Q.cs Q.chi ω k → A.val ∈ atoms (Xi Q.cs Q.chi ω k) π := by
    intro v A hA hX
    obtain ⟨a, a', g, ha, ha', hr, hv, hA⟩ := hA
    have hp : ∀ x ∈ ({vtx Q (ψ g) a, vtx Q (ψ g) (dV (HXRF.U01Aux.oppPerm Q) a)} : Finset (CPFVtx Q.B)),
        π ⟨v.half, x⟩ = ⟨v.half, dact (HXRF.U01Aux.oppPerm Q) x⟩ := fun x hx =>
      hπd _ hX _ (by rw [hA]; exact Finset.mem_image_of_mem _ hx)
    have hp1 := hp _ (Finset.mem_insert_self _ _)
    have hp2 := hp _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [fold_isoAux.diagram_vtx hδ hF] at hp1 hp2
    rw [fold_isoAux.diagram_invol hδ2 a] at hp2
    have hA2 : A.val = {⟨v.half, vtx Q (ψ g) a⟩, ⟨v.half, vtx Q (ψ g) (dV (HXRF.U01Aux.oppPerm Q) a)⟩} := by
      rw [hA, Finset.image_insert, Finset.image_singleton]
    refine F16.OrbitApi.mem_atoms_iff.2 ⟨hX, ⟨_, by rw [hA2]; exact Finset.mem_insert_self _ _⟩, ?_, ?_⟩
    · rw [hA2, Finset.image_insert, Finset.image_singleton, hp1, hp2, Finset.pair_comm]
    · intro t _ hts htn hti
      refine Finset.Subset.antisymm hts ?_
      obtain ⟨x, hx⟩ := htn
      have hx' := hts hx
      have hπx : π x ∈ t := hti ▸ Finset.mem_image_of_mem _ hx
      rw [hA2] at hx' ⊢
      rcases Finset.mem_insert.1 hx' with rfl | hx'
      · rw [hp1] at hπx
        exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 hπx)
      · rw [Finset.mem_singleton.1 hx'] at hx hπx
        rw [hp2] at hπx
        exact Finset.insert_subset hπx (Finset.singleton_subset_iff.2 hx)
  have hmap : ∀ c ∈ Xi Q'.cs Q'.chi ω' k', c.image f ∈ orbitC (Xi Q.cs Q.chi ω k) π := by
    intro c hc
    obtain ⟨D, hD, h⟩ := face_lift hδ hδ2 hδ1 hF hω hk hω' hk' hc
    have hsub : ∀ v ∈ c, (f v).val ⊆ D := fun v hv => by
      obtain ⟨A, hA, hs⟩ := h v hv
      rw [hf v A hA]; exact hs
    refine F16.OrbitApi.mem_orbitC_iff.2 ⟨fun A hA => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
      exact Finset.mem_map.2 ⟨(f v).val, hat v _ (hfr c hc v hv) (hXI.1.2 D hD _ (hsub v hv)), rfl⟩
    · refine hXI.1.2 D hD _ (Finset.biUnion_subset.2 fun A hA => ?_)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
      exact hsub v hv
  have hray : ∀ c ∈ Xi Q'.cs Q'.chi ω' k', ∀ v ∈ c, ∃ t : ℝ, 0 < t ∧ orbitSum (xiRay Q.chi k) (f v) = t • (Lm.prodMap Lm) (xiRay Q'.chi k' v) :=
    fun c hc v hv => ray_up hδ hδ2 hδ1 hF hk hk' (hfr c hc v hv)
  have honto := face_onto (Lm.prodMap Lm) _ (orbitSum (xiRay Q.chi k)) (orbitC (Xi Q.cs Q.chi ω k) π) (xiRay Q'.chi k') (Xi Q'.cs Q'.chi ω' k') f
    hfan (fun x hx => by rw [hfix] at hx; exact hx) hXI' hmap hinj hray
  refine ⟨order_up hδ hF, hsig, hfix, hXI', π, hπ, hfan, ?_, ?_⟩
  · ext K
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨c, hc, rfl⟩ := honto s hs
      exact ⟨c, hc, cone_image _ _ _ f c (hinj c hc) (hray c hc)⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.image f, hmap c hc, (cone_image _ _ _ f c (hinj c hc) (hray c hc)).symm⟩
  · refine fold_isoAux.iso_of_face_match hXI'.1 hfan.1 (RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ)
      (fun x _ x' _ y h1 h2 => relX_right hδ hδ2 hδ1 hF h1 h2) (fun x y y' h1 h2 => relX_left hδ hδ2 hδ1 hF h1 h2) ?_ ?_
    · have hFM : ∀ c ∈ Xi Q'.cs Q'.chi ω' k', fold_isoAux.FaceMatch (RelX Q (HXRF.U01Aux.oppPerm Q) Q' Lm ψ) c (c.image f) := fun c hc =>
        ⟨fun v hv => ⟨f v, Finset.mem_image_of_mem _ hv, hfr c hc v hv⟩, fun A hA => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
          exact ⟨v, hv, hfr c hc v hv⟩⟩
      exact fun c hc => ⟨_, hmap c hc, hFM c hc⟩
    · intro s hs
      obtain ⟨c, hc, rfl⟩ := honto s hs
      exact ⟨c, hc, fun v hv => ⟨f v, Finset.mem_image_of_mem _ hv, hfr c hc v hv⟩, fun A hA => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
        exact ⟨v, hv, hfr c hc v hv⟩⟩

theorem inputs : INPUTS := fun Q =>
  ⟨F9.Glue.exists_isFundamentalWeights Q.cs, F78.PointedGlue.decorationExists_glue Q.B Q.G Q.M Q.cs Q.irr Q.chi⟩

theorem unitProof_LFOLD : UNIT_LFOLD := ⟨halfrow, foldrow, foldfan, inputs⟩

end LFOLD
