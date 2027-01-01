/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanind
public import Library.Steps.Fanfix
public import Library.Steps.Fanreal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace FANEXW

open F1 F16 F74 F76 F18 ROTCM FANIND FANREAL

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- no flat, so `D = ∅`.
(1) The fixed space of `z ↦ conj z` is `V`.
(2) The cones of the fixed fan are the cones of the Coxeter fan in `V`.
(3) For the copy `b` (`false`: the map `S_1` and the nodes `I_0`; `true`: `S_2` and `I_1`): the map that sends a face of the orbit complex of `S_1` (of `S_2`) on
`CPF(W)` to its cone in `V` is a bijection onto the faces of the Coxeter fan whose types are in `I_b`, and it keeps and reflects inclusion. -/
def UNIT_FANEXW : Prop :=
  ∀ (Q : CoxFactor) (ω : Q.B → Q.B →₀ ℝ), IsFundamentalWeights Q.M ω → ∀ k, IsDecoration Q.cs Q.chi k →
    (fixU Q.chi ∅ {(0, true, (1 : Q.G))} : Set ((Q.B →₀ ℝ) × (Q.B →₀ ℝ))) = realPart Q.B ∧
    {K | ∃ A ∈ TR Q.cs Q.chi ω k ∅ {(0, true, 1)}, K = coneOf (orbitSum (xiRay Q.chi k)) A} = {K | ∃ (w : Q.G) (J : Finset Q.B), K = chamberFace Q.cs ω w J} ∧
    ∀ b : Bool,
      Set.BijOn (fun A => coneOf (orbitSum (xiRay Q.chi k)) (A.map (F74.RowIso.atomEmb b))) (Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1 : Set (Finset (AtomOf (CPFVtx Q.B))))
        {K | ∃ (w : Q.G) (J : Finset Q.B), (∀ i ∈ J, Q.chi.colour i = b) ∧ K = chamberFace Q.cs ω w J} ∧
      ∀ A ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1, ∀ A' ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1,
        (A ⊆ A' ↔ coneOf (orbitSum (xiRay Q.chi k)) (A.map (F74.RowIso.atomEmb b)) ⊆ coneOf (orbitSum (xiRay Q.chi k)) (A'.map (F74.RowIso.atomEmb b)))

end FANEXW

namespace FANEXW

open F1 F16 F74 F76 F18 ROTCM FANIND FANREAL

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- the base vertices of `w` span the chamber face of `w`; -/
theorem real_face {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    (∀ g (J : Finset B), J.image (baseVtx cs χ g) ∈ Xi cs χ ω k ∧ coneOf (xiRay χ k) (J.image (baseVtx cs χ g)) = chamberFace cs ω g J) ∧
    (∀ g i, (xiRay χ k (baseVtx cs χ g i)).2 = 0) ∧
    ∀ f ∈ Xi cs χ ω k, (∑ a ∈ f, (1 : ℝ) • xiRay χ k a).2 = 0 → ∃ (w : W) (J : Finset B), f = J.image (baseVtx cs χ w) := by
  have hF : IsCompleteFan (⊤ : Submodule ℝ ((B →₀ ℝ) × (B →₀ ℝ))) (xiRay χ k) (Xi cs χ ω k) := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hM χ ω hω k hk
  have hS : XiStar cs χ ω k := F78.StarGlue.xiStar_glue cs hM χ ω hω k hk
  have hR : XiStarRays cs χ ω k := F80.Opt96.hx96 cs hM χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk) (HXT41.levIdx_spec cs hM χ) (HXT41.levIdx_eq cs hM χ)
  have hfx : facets (Xi cs χ ω k) = xiFacets cs χ ω k := F76.XiBase.facets_xi cs χ ω k
  have hsf : ∀ g e, starFacet cs χ g e ∈ facets (Xi cs χ ω k) := fun g e => by rw [hfx]; exact ((hS g _).2 ⟨e, rfl⟩).1
  have hXi : ∀ {f}, f ∈ facets (Xi cs χ ω k) → f ∈ Xi cs χ ω k := fun h => (Finset.mem_filter.1 h).1
  have hbase : ∀ g e, starBase cs χ g ⊆ starFacet cs χ g e := fun g e => ((hS g _).2 ⟨e, rfl⟩).2
  have hbF : ∀ g (J : Finset B), J.image (baseVtx cs χ g) ∈ Xi cs χ ω k := fun g J =>
    hF.1.2 _ (hXi (hsf g fun _ => true)) _ ((Finset.image_subset_image (Finset.subset_univ J)).trans (starBase_eq cs χ g ▸ hbase g _))
  -- the rays of the base vertices
  have hbr : ∀ g i, ∃ t : ℝ, 0 < t ∧ xiRay χ k (baseVtx cs χ g i) = t • ((F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := fun g i => (hR g).1 i
  choose t ht hbr using hbr
  have hbc : ∀ g (J : Finset B), coneOf (xiRay χ k) (J.image (baseVtx cs χ g)) = chamberFace cs ω g J := fun g J => by
    rw [cone_image _ (base_inj cs χ g) J _ (t g) (ht g) (hbr g)]
    ext z
    refine exists_congr fun a => and_congr_right fun _ => ?_
    have : ∑ i ∈ J, a i • ((F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) = (∑ i ∈ J, a i • F16.CoxeterSystem.geometricRepresentation cs g (ω i), 0) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; simp
    rw [this]
  refine ⟨fun g J => ⟨hbF g J, hbc g J⟩, fun g i => by rw [hbr]; simp, ?_⟩
  intro f hf hx2
  have hx : ∑ a ∈ f, (1 : ℝ) • xiRay χ k a ∈ coneOf (xiRay χ k) f := ⟨fun _ => 1, fun _ _ => zero_le_one, rfl⟩
  set x := ∑ a ∈ f, (1 : ℝ) • xiRay χ k a with hxd
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs x.1
  set c : B → ℝ := fun i => F16.CoxeterMatrix.geometricForm M (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation cs w x.1) with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => hw i
  have hx1 : x.1 = ∑ i, c i • F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i) := by
    have := congrArg (F16.CoxeterSystem.geometricRepresentation cs w⁻¹) (expand cs hω (F16.CoxeterSystem.geometricRepresentation cs w x.1))
    rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_sum] at this
    rw [this]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  let J := Finset.univ.filter fun i => 0 < c i
  have hx3 : x = ∑ i ∈ J, c i • ((F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (ω i), 0) : (B →₀ ℝ) × (B →₀ ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [hx1, Prod.fst_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 < c i
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h, le_antisymm (not_lt.1 h) (hc0 i), zero_smul]
    · refine Eq.trans (show x.2 = 0 from hx2) ?_
      rw [Prod.snd_sum]; simp
  have hx4 : x = ∑ v ∈ J.image (baseVtx cs χ w⁻¹), Function.extend (baseVtx cs χ w⁻¹) (fun i => c i / t w⁻¹ i) 0 v • xiRay χ k v := by
    rw [Finset.sum_image (base_inj cs χ _).injOn, hx3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(base_inj cs χ _).extend_apply, hbr, smul_smul, div_mul_cancel₀ _ (ht _ i).ne']
  have e1 : f ⊆ J.image (baseVtx cs χ w⁻¹) := by
    refine carrier hF hf (hbF _ J) (l := fun _ => 1) (fun _ _ => one_pos) ?_
    rw [hbc, ← hxd]
    refine ⟨c, fun i _ => hc0 i, ?_⟩
    rw [hx3]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; simp
  have e2 : J.image (baseVtx cs χ w⁻¹) ⊆ f := by
    refine carrier hF (hbF _ J) hf (l := Function.extend (baseVtx cs χ w⁻¹) (fun i => c i / t w⁻¹ i) 0) (fun v hv => ?_) (hx4 ▸ hx)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [(base_inj cs χ _).extend_apply]
    exact div_pos (Finset.mem_filter.1 hi).2 (ht _ i)
  exact ⟨w⁻¹, J, Finset.Subset.antisymm e1 e2⟩

theorem ray_cone {U ι : Type} [AddCommGroup U] [Module ℝ U] {ρ : ι → U} {u v : ι} (h : ρ u = ρ v) : coneOf ρ {u} = coneOf ρ {v} := by
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun _ => l u, fun _ _ => hl u (Finset.mem_singleton_self u), by rw [Finset.sum_singleton, Finset.sum_singleton, h]⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun _ => l v, fun _ _ => hl v (Finset.mem_singleton_self v), by rw [Finset.sum_singleton, Finset.sum_singleton, h]⟩

/-- the atom of one vertex -/
def sgl {B : Type} (v : XiVtx B) : AtomOf (XiVtx B) := ⟨{v}⟩

theorem sgl_inj {B : Type} : Function.Injective (sgl (B := B)) := fun _ _ h => Finset.singleton_injective (AtomOf.mk.inj h)

theorem Kfw_eq (Q : CoxFactor) (F : Refl) : KY Q.cs Q.chi ∅ F 1 = Kfw Q.cs Q.chi F 1 := by
  classical
  have : cpfOn Q.cs Q.chi (fixSet Q.cs (∅ : Set Q.G)) = cpf Q.cs Q.chi := by
    unfold cpfOn
    exact Finset.filter_true_of_mem fun s _ v _ => (mem_fixSet Q ∅ _).2 fun g hg => absurd hg (Set.notMem_empty g)
  unfold KY; rw [this]; rfl

theorem unitProof_FANEXW : UNIT_FANEXW := by
  intro Q ω hω k hk
  classical
  obtain ⟨hb, hb0, hface⟩ := real_face Q.cs Q.irr Q.chi hω hk
  have hF := xiComplete Q k hω hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := induced_proof Q ω hω k hk ∅ {(0, true, 1)}
  have hU : ∀ z, z ∈ fixU Q.chi ∅ {(0, true, (1 : Q.G))} ↔ z.2 = 0 := fun z => by
    rw [mem_conj]
    have h0 : ∀ x : Q.B →₀ ℝ, x ∈ fixSet Q.cs (∅ : Set Q.G) := fun x => (mem_fixSet Q ∅ x).2 fun g hg => absurd hg (Set.notMem_empty g)
    simp only [h0, true_and, F16.Glue.geometricRepresentation_one_apply]
    exact self_eq_neg
  have hs1 : ∀ c ∈ Xi Q.cs Q.chi ω k, ∀ a ∈ c, ({a} : Finset (XiVtx Q.B)) ∈ Xi Q.cs Q.chi ω k := fun c hc a ha => hF.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
  -- a base vertex is fixed
  have hfix : ∀ g i, xiT Q.chi 1 (baseVtx Q.cs Q.chi g i) = baseVtx Q.cs Q.chi g i := by
    intro g i
    have m1 : ({baseVtx Q.cs Q.chi g i} : Finset (XiVtx Q.B)) ∈ Xi Q.cs Q.chi ω k := by have := (hb g {i}).1; rwa [Finset.image_singleton] at this
    have m2 := xiT_mem Q hω k hk 1 m1
    rw [Finset.image_singleton] at m2
    have e : xiRay Q.chi k (xiT Q.chi 1 (baseVtx Q.cs Q.chi g i)) = xiRay Q.chi k (baseVtx Q.cs Q.chi g i) := by
      rw [F74.Equivar.xiRay_xiT Q.cs Q.chi ω k hk 1 _ m1 _ (Finset.mem_singleton_self _)]
      refine Prod.ext ?_ ?_
      · exact F16.Glue.geometricRepresentation_one_apply Q.cs _
      · change -F16.CoxeterSystem.geometricRepresentation Q.cs 1 (xiRay Q.chi k (baseVtx Q.cs Q.chi g i)).2 = (xiRay Q.chi k (baseVtx Q.cs Q.chi g i)).2
        rw [hb0, map_zero, neg_zero]
    have := cone_inj hF m2 m1 (ray_cone e)
    exact Finset.singleton_injective this
  have hvm : vmap Q.chi (0, true, (1 : Q.G)) = xiT Q.chi 1 := rfl
  have hInv : ∀ s, ROTCM.Inv (vmap Q.chi '' (els (∅ : Set Q.G) ∪ {(0, true, 1)})) s ↔ s.image (xiT Q.chi 1) = s := fun s => by
    have : vmap Q.chi '' (els (∅ : Set Q.G) ∪ {(0, true, 1)}) = {xiT Q.chi 1} := by unfold els; rw [Set.image_empty, Set.empty_union, Set.image_singleton, hvm]
    rw [this, inv_singleton]
  -- the faces of the fixed fan
  have hof : ∀ g (J : Finset Q.B), (J.image (baseVtx Q.cs Q.chi g)).image sgl ∈ TR Q.cs Q.chi ω k ∅ {(0, true, 1)} := by
    intro g J
    refine mem_orbitS.2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      refine Finset.mem_map.2 ⟨{baseVtx Q.cs Q.chi g i}, mem_atomsS.2 ⟨hs1 _ (hb g J).1 _ hv, Finset.singleton_nonempty _, (hInv _).2 (by rw [Finset.image_singleton, hfix]), ?_⟩, rfl⟩
      exact fun t _ hts htn _ => (Finset.subset_singleton_iff.1 hts).resolve_left htn.ne_empty
    · have : ((J.image (baseVtx Q.cs Q.chi g)).image sgl).biUnion AtomOf.val = J.image (baseVtx Q.cs Q.chi g) := by
        rw [Finset.image_biUnion]; exact Finset.biUnion_singleton_eq_self
      rw [this]; exact (hb g J).1
  have hfo : ∀ A ∈ TR Q.cs Q.chi ω k ∅ {(0, true, 1)}, ∃ (g : Q.G) (J : Finset Q.B), A = (J.image (baseVtx Q.cs Q.chi g)).image sgl := by
    intro A hA
    obtain ⟨m1, m2⟩ := mem_orbitS.1 hA
    have hd := disj hF.1 m1
    have hx : ∑ a ∈ A.biUnion AtomOf.val, (1 : ℝ) • xiRay Q.chi k a = ∑ O ∈ A, orbitSum (xiRay Q.chi k) O := by
      rw [Finset.sum_biUnion hd]; exact Finset.sum_congr rfl fun O _ => by unfold orbitSum; exact Finset.sum_congr rfl fun a _ => one_smul _ _
    obtain ⟨g, J, hJ⟩ := hface _ m2 (by rw [hx]; exact (hU _).1 (Submodule.sum_mem _ fun O hO => h1.2.1 A hA O hO))
    have hO : ∀ O ∈ A, ∀ v ∈ O.val, O = sgl v := by
      intro O hO v hv
      obtain ⟨-, -, -, hmin⟩ := mem_atomsS.1 (atom_val (m1 hO))
      have hvJ : v ∈ J.image (baseVtx Q.cs Q.chi g) := hJ ▸ Finset.mem_biUnion.2 ⟨O, hO, hv⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hvJ
      have := hmin _ (hs1 _ (hb g J).1 _ hvJ) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _) ((hInv _).2 (by rw [Finset.image_singleton, hfix]))
      cases O; exact congrArg AtomOf.mk this.symm
    refine ⟨g, J, ?_⟩
    rw [← hJ]
    ext O
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := (mem_atomsS.1 (atom_val (m1 h))).2.1
      exact ⟨v, Finset.mem_biUnion.2 ⟨O, h, hv⟩, (hO O h v hv).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨O, h, hvO⟩ := Finset.mem_biUnion.1 hv
      rw [← hO O h v hvO]; exact h
  have hcone : ∀ g (J : Finset Q.B), coneOf (orbitSum (xiRay Q.chi k)) ((J.image (baseVtx Q.cs Q.chi g)).image sgl) = chamberFace Q.cs ω g J := by
    intro g J
    rw [← (hb g J).2, cone_image sgl sgl_inj _ (xiRay Q.chi k) (fun _ => 1) (fun _ => one_pos) (fun v => by unfold orbitSum sgl; rw [Finset.sum_singleton, one_smul])]
    rfl
  have hhalf : ∀ b g (J : Finset Q.B), (J.image (baseVtx Q.cs Q.chi g)).image sgl ⊆ halfAtoms (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) b ↔ ∀ i ∈ J, Q.chi.colour i = b := by
    intro b g J
    constructor
    · intro h i hi
      have := h (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi))
      exact (Finset.mem_filter.1 this).2 (baseVtx Q.cs Q.chi g i) (Finset.mem_singleton_self _)
    · intro h x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      refine Finset.mem_filter.2 ⟨?_, fun v hv => by rw [Finset.mem_singleton.1 hv]; exact h i hi⟩
      exact F11.Iso.subset_verts_of_isComplex _ h1.1 _ (hof g J) hx
  have hK : ∀ b A, A ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1 ↔
      A.map (F74.RowIso.atomEmb b) ∈ TR Q.cs Q.chi ω k ∅ {(0, true, 1)} ∧ A.map (F74.RowIso.atomEmb b) ⊆ halfAtoms (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) b := by
    intro b A
    have e := h4 b
    rw [KY_eq, Kfw_eq] at e
    have : A.map (F74.RowIso.atomEmb b) ∈ induced (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) (halfAtoms (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) b) ↔ A ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1 := by
      rw [e, Finset.mem_image]
      constructor
      · rintro ⟨A', hA', h⟩; rwa [← Finset.map_injective _ h]
      · exact fun h => ⟨A, h, rfl⟩
    rw [← this]; unfold induced; rw [Finset.mem_filter]
  have hsub : ∀ b, ∀ A ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1, ∀ A' ∈ Kfw Q.cs Q.chi (if b then Refl.SR else Refl.S) 1,
      (A ⊆ A' ↔ coneOf (orbitSum (xiRay Q.chi k)) (A.map (F74.RowIso.atomEmb b)) ⊆ coneOf (orbitSum (xiRay Q.chi k)) (A'.map (F74.RowIso.atomEmb b))) := fun b A hA A' hA' =>
    ⟨fun h => cone_mono (Finset.map_subset_map.2 h), fun h => Finset.map_subset_map.1 (FANFIX.cone_sub h1 ((hK b A).1 hA).1 ((hK b A').1 hA').1 h)⟩
  refine ⟨Set.ext hU, Set.ext fun K => ⟨?_, ?_⟩, fun b => ⟨⟨?_, ?_, ?_⟩, hsub b⟩⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨g, J, rfl⟩ := hfo A hA
    exact ⟨g, J, hcone g J⟩
  · rintro ⟨g, J, rfl⟩
    exact ⟨_, hof g J, (hcone g J).symm⟩
  · intro A hA
    obtain ⟨m1, m2⟩ := (hK b A).1 (Finset.mem_coe.1 hA)
    obtain ⟨g, J, e⟩ := hfo _ m1
    refine ⟨g, J, (hhalf b g J).1 (e ▸ m2), ?_⟩
    change coneOf _ (A.map _) = _
    rw [e, hcone]
  · intro A hA A' hA' h
    exact Finset.Subset.antisymm ((hsub b A hA A' hA').2 (le_of_eq h)) ((hsub b A' hA' A hA).2 (le_of_eq h.symm))
  · rintro _ ⟨g, J, hJ, rfl⟩
    have m : (J.image (baseVtx Q.cs Q.chi g)).image sgl ∈ induced (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) (halfAtoms (TR Q.cs Q.chi ω k ∅ {(0, true, 1)}) b) :=
      Finset.mem_filter.2 ⟨hof g J, (hhalf b g J).2 hJ⟩
    rw [h4 b, KY_eq, Kfw_eq, Finset.mem_image] at m
    obtain ⟨A, hA, e⟩ := m
    refine ⟨A, Finset.mem_coe.2 hA, ?_⟩
    change coneOf _ (A.map _) = _
    rw [e, hcone]

end FANEXW
