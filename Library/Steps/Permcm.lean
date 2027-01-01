/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Rotcm
public import Library.Steps.L85cyc

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace PERMCM

open F1 F16 F18 L85Cyc

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite
attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

def UNIT_PERMCM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (D : Blocks cs χ) (p : ∀ a, Equiv.Perm (D.J a)) (F : ∀ a, D.J a → Refl) (w : ∀ a, D.J a → (D.Q a).G) (T : CPFVtx B → CPFVtx B),
    IsPermuted D p F w T → IsPure (orbitC (cpf cs χ) T) ∧ IsCM (orbitC (cpf cs χ) T)

end PERMCM

namespace PERMCM

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Transfer

theorem res_iso {V : Type} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    IsComplex (F11.Iso.res X) ∧ (F11.Iso.res X).image (Finset.map (Function.Embedding.subtype fun x => x ∈ F11.verts X)) = X := by
  have hs := F11.Iso.subset_verts_of_isComplex X hX
  have hi : (F11.Iso.res X).image (Finset.map (Function.Embedding.subtype fun x => x ∈ F11.verts X)) = X := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (F11.Iso.mem_res X hs w).1 hw
    · intro ht
      refine ⟨t.subtype (· ∈ F11.verts X), (F11.Iso.mem_res X hs _).2 ?_, F11.Iso.map_subtype_of_subset (hs t ht)⟩
      rw [F11.Iso.map_subtype_of_subset (hs t ht)]; exact ht
  refine ⟨⟨?_, fun s h t hts => ?_⟩, hi⟩
  · rw [F11.Iso.mem_res X hs]; simpa using hX.1
  · rw [F11.Iso.mem_res X hs] at h ⊢
    exact hX.2 _ h _ (Finset.map_subset_map.2 hts)

/-- the Cohen-Macaulay property goes over to the image under a map that is one-to-one on the vertices -/
theorem cm_image {X X' : Type} [LinearOrder X] [LinearOrder X'] (φ : X → X') (K : Finset (Finset X)) (hφ : Set.InjOn φ ↑(K.biUnion id)) (hK : IsCM K) :
    IsCM (K.image (Finset.image φ)) := by
  obtain ⟨hc, hi⟩ := res_iso K hK.1
  have h1 := (F16.Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (Function.Embedding.subtype fun x => x ∈ F11.verts K) (F11.Iso.res K) hc)
  rw [hi] at h1
  have hv : ∀ x ∈ F11.verts K, x ∈ K.biUnion id := fun x hx => (Finset.mem_filter.1 hx).1
  let ψ : {x // x ∈ F11.verts K} ↪ X' := ⟨fun x => φ x.1, fun x y h => Subtype.ext (hφ (Finset.mem_coe.2 (hv _ x.2)) (Finset.mem_coe.2 (hv _ y.2)) h)⟩
  have h2 := (F16.Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image ψ (F11.Iso.res K) hc)
  have e : (F11.Iso.res K).image (Finset.map ψ) = K.image (Finset.image φ) := by
    conv_rhs => rw [← hi]
    rw [Finset.image_image]
    refine Finset.image_congr fun s _ => ?_
    ext y
    rw [Function.comp_apply, Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, Finset.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨x, hx, rfl⟩
  rw [e] at h2
  exact (F16.Glue.simpIso_isCM _ _ h2).1 ((F16.Glue.simpIso_isCM _ _ h1).2 hK)

/-- the join of two Cohen-Macaulay complexes (vertex types that need not be finite) -/
theorem cm_join {X X' : Type} [LinearOrder X] [LinearOrder X'] (K : Finset (Finset X)) (L : Finset (Finset X')) (hK : IsCM K) (hL : IsCM L) :
    IsCM (F2.join K L) := by
  obtain ⟨hc, hi⟩ := res_iso K hK.1
  obtain ⟨hc', hi'⟩ := res_iso L hL.1
  have h1 := (F16.Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (Function.Embedding.subtype fun x => x ∈ F11.verts K) (F11.Iso.res K) hc)
  have h1' := (F16.Glue.simpIso_iff_F11 _ _).2 (F11.Iso.simpIso_image (Function.Embedding.subtype fun x => x ∈ F11.verts L) (F11.Iso.res L) hc')
  rw [hi] at h1
  rw [hi'] at h1'
  have hj := F2.join_isCM _ _ ((F16.Glue.simpIso_isCM _ _ h1).2 hK) ((F16.Glue.simpIso_isCM _ _ h1').2 hL)
  let φ : {x // x ∈ F11.verts K} ⊕ₗ {x // x ∈ F11.verts L} → X ⊕ₗ X' := fun z => toLex (Sum.map Subtype.val Subtype.val (ofLex z))
  have hφ : Function.Injective φ := fun a b h => ofLex.injective ((Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩) (toLex.injective h))
  have hK1 : ∀ s, s ∈ K ↔ ∃ s0 ∈ F11.Iso.res K, s0.map (Function.Embedding.subtype fun x => x ∈ F11.verts K) = s := fun s => by
    rw [← Finset.mem_image, hi]
  have hL1 : ∀ s, s ∈ L ↔ ∃ s0 ∈ F11.Iso.res L, s0.map (Function.Embedding.subtype fun x => x ∈ F11.verts L) = s := fun s => by
    rw [← Finset.mem_image, hi']
  refine Eq.mp (congrArg IsCM ?_) (cm_image φ _ hφ.injOn hj)
  · have hf : ∀ (s : Finset {x // x ∈ F11.verts K}) (t : Finset {x // x ∈ F11.verts L}), (F2.joinFace s t).image φ =
        F2.joinFace (s.map (Function.Embedding.subtype fun x => x ∈ F11.verts K)) (t.map (Function.Embedding.subtype fun x => x ∈ F11.verts L)) := by
      intro s t
      ext z
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases HXREDJAux.lex_cases' w with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · exact (HXREDJAux.mem_inl' _ _ _).2 (Finset.mem_map.2 ⟨x, (HXREDJAux.mem_inl' _ _ _).1 hw, rfl⟩)
        · exact (HXREDJAux.mem_inr' _ _ _).2 (Finset.mem_map.2 ⟨y, (HXREDJAux.mem_inr' _ _ _).1 hw, rfl⟩)
      · intro hz
        rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 ((HXREDJAux.mem_inl' _ _ _).1 hz)
          exact ⟨toLex (Sum.inl x'), (HXREDJAux.mem_inl' _ _ _).2 hx', rfl⟩
        · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 ((HXREDJAux.mem_inr' _ _ _).1 hz)
          exact ⟨toLex (Sum.inr x'), (HXREDJAux.mem_inr' _ _ _).2 hx', rfl⟩
    ext z
    rw [Finset.mem_image, HXREDJAux.mem_jn]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hw
      exact ⟨_, (hK1 _).2 ⟨s, hs, rfl⟩, _, (hL1 _).2 ⟨t, ht, rfl⟩, hf s t⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      obtain ⟨s0, hs0, rfl⟩ := (hK1 _).1 hs
      obtain ⟨t0, ht0, rfl⟩ := (hL1 _).1 ht
      exact ⟨_, (HXREDJAux.mem_jn _ _ _).2 ⟨s0, hs0, t0, ht0, rfl⟩, hf s0 t0⟩

theorem cm_orbj {V V' : Type} [LinearOrder V] [LinearOrder V'] (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V') (hY : ∅ ∈ Y) (hZ : ∅ ∈ Z)
    (h1 : IsCM (orbitC Y T)) (h2 : IsCM (orbitC Z T')) : IsCM (orbitC (F2.join Y Z) (REDJ.sumMap T T')) := by
  rw [HXREDJAux.orbj_A Y Z T T' hY hZ]
  exact cm_image _ _ (HXREDJAux.atomIn_injOn Y Z T T') (cm_join _ _ h1 h2)

theorem cm_orbit_image {V V' : Type} [LinearOrder V] [LinearOrder V'] (Y : Finset (Finset V)) (T : V → V) (T' : V' → V') (φ : V → V') (R : Set V)
    (hR : ∀ s ∈ Y, ∀ v ∈ s, v ∈ R) (hTR : ∀ s ∈ Y, ∀ v ∈ s, T v ∈ R) (hinj : Set.InjOn φ R) (hcomm : ∀ s ∈ Y, ∀ v ∈ s, T' (φ v) = φ (T v))
    (hK : IsCM (orbitC Y T)) : IsCM (orbitC (Y.image (Finset.image φ)) T') := by
  rw [HXBRGAux.orbitC_image Y T T' φ R hR hTR hinj hcomm]
  refine cm_image (HXBRGAux.atomMap φ) _ ?_ hK
  intro a ha b hb he
  obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨B', hB, hbB⟩ := Finset.mem_biUnion.1 hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ((OrbitApi.mem_orbitC_iff.1 hB).1 hbB)
  have e : s.image φ = t.image φ := congrArg AtomOf.val he
  rw [(HXBRGAux.image_eq_iff_of_injOn hinj (hR s (OrbitApi.mem_atoms_iff.1 hs).1) (hR t (OrbitApi.mem_atoms_iff.1 ht).1)).1 e]

theorem cm_point {V : Type} [LinearOrder V] : IsCM ({∅} : Finset (Finset V)) := by
  refine HXSHCMAux.shellable_cm _ _ ⟨1, fun _ => ∅, one_pos, ?_, ?_, ?_⟩
  · intro S; simp
  · intro i _; rw [F16.Glue.dim_singleton_empty]; simp
  · intro i j hij hj; omega

end Transfer

open HXL85CYC

section Cyc

variable {U : Type} [LinearOrder U] {I : Type} [DecidableEq I] {Y : Finset (Finset U)} {κ : U → I} {π : Equiv.Perm I} {T : U → U}

section OneCycle

variable (h : Setup Y κ π T) (i : I) (r : ℕ) (hr : 0 < r) (hi : (π ^ r) i = i) (hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l)

include h hr hi hd in
theorem cm_cyc (hS : IsCM (orbitC (ovr Y κ {i}) (T^[r]))) : IsCM (orbitC (ovr Y κ (cyc π i r)) T) := by
  rw [orbitC_cyc h i r hr hi hd]
  refine (cm_image (spreadA T r) _ ?_ hS)
  have key : ∀ a : AtomOf U, a ∈ (orbitC (ovr Y κ {i}) (T^[r])).biUnion id → part κ i (spreadA T r a).val = a.val := by
    intro a ha
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.1 ha
    exact part_zero h i r hr hd (OrbitApi.mem_atoms_iff.1 (mem_atomsA.1 ((OrbitApi.mem_orbitC_iff.1 hA).1 haA))).1
  intro a ha b hb e
  have e1 := key a ha
  rw [e, key b hb] at e1
  cases a; cases b; exact congrArg AtomOf.mk e1.symm

end OneCycle

section Split

variable (h : Setup Y κ π T)

include h in
/-- over two disjoint sets of components that the permutation keeps, the orbit complex is the join. -/
theorem cm_split (C D : Finset I) (hCD : Disjoint C D) (hC : ∀ i ∈ C, π i ∈ C) (hD : ∀ i ∈ D, π i ∈ D)
    (h1 : IsCM (orbitC (ovr Y κ C) T)) (h2 : IsCM (orbitC (ovr Y κ D) T)) :
    IsCM (orbitC (ovr Y κ (C ∪ D)) T) := by
  have hE : ∀ D : Finset I, ∅ ∈ ovr Y κ D := fun D => mem_ovr.2 ⟨h.cx.1, by simp⟩
  have hj := cm_orbj _ _ _ _ (hE C) (hE D) h1 h2
  let φ : U ⊕ₗ U → U := fun z => Sum.elim id id (ofLex z)
  have hφ : ∀ s t : Finset U, (F2.joinFace s t).image φ = s ∪ t := by
    intro s t
    ext v
    rw [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases HXREDJAux.lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl ((HXREDJAux.mem_inl' _ _ _).1 hz)
      · exact Or.inr ((HXREDJAux.mem_inr' _ _ _).1 hz)
    · rintro (hv | hv)
      · exact ⟨toLex (Sum.inl v), (HXREDJAux.mem_inl' _ _ _).2 hv, rfl⟩
      · exact ⟨toLex (Sum.inr v), (HXREDJAux.mem_inr' _ _ _).2 hv, rfl⟩
  have him : (F2.join (ovr Y κ C) (ovr Y κ D)).image (Finset.image φ) = ovr Y κ (C ∪ D) := by
    ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
      obtain ⟨hs, hsC⟩ := mem_ovr.1 hs
      obtain ⟨ht, htD⟩ := mem_ovr.1 ht
      rw [hφ]
      refine mem_ovr.2 ⟨h.join _ fun i => ?_, fun v hv => ?_⟩
      · by_cases hi : i ∈ C
        · refine h.sub hs fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact hv'
          · exact absurd (e ▸ htD v hv') (Finset.disjoint_left.1 hCD hi)
        · refine h.sub ht fun v hv => ?_
          obtain ⟨hv', e⟩ := mem_part.1 hv
          rcases Finset.mem_union.1 hv' with hv' | hv'
          · exact absurd (e ▸ hsC v hv') hi
          · exact hv'
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (hsC v hv)
        · exact Finset.mem_union_right _ (htD v hv)
    · intro hs
      obtain ⟨hs, hsD⟩ := mem_ovr.1 hs
      refine ⟨F2.joinFace (s.filter fun v => κ v ∈ C) (s.filter fun v => κ v ∈ D), (HXREDJAux.mem_jn _ _ _).2
        ⟨_, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩,
          _, mem_ovr.2 ⟨h.sub hs (Finset.filter_subset _ _), fun v hv => (Finset.mem_filter.1 hv).2⟩, rfl⟩, ?_⟩
      rw [hφ, ← Finset.filter_or]
      exact Finset.filter_true_of_mem fun v hv => Finset.mem_union.1 (hsD v hv)
  rw [← him]
  refine cm_orbit_image _ (REDJ.sumMap T T) T φ
    {z | (∃ x, z = toLex (Sum.inl x) ∧ κ x ∈ C) ∨ (∃ x, z = toLex (Sum.inr x) ∧ κ x ∈ D)} ?_ ?_ ?_ ?_ hj
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl, (mem_ovr.1 hs).2 x ((HXREDJAux.mem_inl' _ _ _).1 hv)⟩
    · exact Or.inr ⟨y, rfl, (mem_ovr.1 ht).2 y ((HXREDJAux.mem_inr' _ _ _).1 hv)⟩
  · intro z hz v hv
    obtain ⟨s, hs, t, ht, rfl⟩ := (HXREDJAux.mem_jn _ _ _).1 hz
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx := (HXREDJAux.mem_inl' _ _ _).1 hv
      refine Or.inl ⟨T x, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 hs).1 _ hx]
      exact hC _ ((mem_ovr.1 hs).2 x hx)
    · have hx := (HXREDJAux.mem_inr' _ _ _).1 hv
      refine Or.inr ⟨T y, rfl, ?_⟩
      rw [h.ovr _ (mem_ovr.1 ht).1 _ hx]
      exact hD _ ((mem_ovr.1 ht).2 y hx)
  · rintro z (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩) z' (⟨x', rfl, hx'⟩ | ⟨x', rfl, hx'⟩) e
    · rw [show x = x' from e]
    · rw [show x = x' from e] at hx
      exact absurd hx' (Finset.disjoint_left.1 hCD hx)
    · rw [show x = x' from e] at hx
      exact absurd hx (Finset.disjoint_left.1 hCD hx')
    · rw [show x = x' from e]
  · intro z _ v _
    rcases HXREDJAux.lex_cases' v with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rfl

theorem cm_empty (T : U → U) : IsCM (orbitC ({∅} : Finset (Finset U)) T) := by
  have hat : atoms ({∅} : Finset (Finset U)) T = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
    obtain ⟨h1, h2, _⟩ := OrbitApi.mem_atoms_iff.1 hs
    exact h2.ne_empty (Finset.mem_singleton.1 h1)
  have : orbitC ({∅} : Finset (Finset U)) T = {∅} := by
    ext A
    rw [OrbitApi.mem_orbitC_iff, hat, Finset.map_empty, Finset.subset_empty]
    constructor
    · exact fun h => Finset.mem_singleton.2 h.1
    · intro hA
      obtain rfl := Finset.mem_singleton.1 hA
      exact ⟨rfl, by simp⟩
  rw [this]
  exact cm_point

include h in
/-- if the orbit complex of the return map on each component is shellable, then so is the whole orbit complex. -/
theorem cm_all [Fintype I]
    (hS : ∀ i, ∀ r, 0 < r → (π ^ r) i = i → (∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l) →
      IsCM (orbitC (ovr Y κ {i}) (T^[r]))) : IsCM (orbitC Y T) := by
  have main : ∀ n : ℕ, ∀ D : Finset I, D.card = n → (∀ i ∈ D, π i ∈ D) → IsCM (orbitC (ovr Y κ D) T) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn hD
      rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · have : ovr Y κ ∅ = {∅} := by
          ext s
          rw [mem_ovr, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hs⟩
            exact Finset.eq_empty_of_forall_notMem fun v hv => by simpa using hs v hv
          · rintro rfl; exact ⟨h.cx.1, by simp⟩
        rw [this]; exact cm_empty T
      · let r := Function.minimalPeriod π i
        have hper : i ∈ Function.periodicPts π :=
          Function.Injective.mem_periodicPts π.injective i
        have hr : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts hper
        have hpow : ∀ k, (π ^ k) i = π^[k] i := fun k => by rw [Equiv.Perm.iterate_eq_pow]
        have hri : (π ^ r) i = i := by rw [hpow]; exact Function.iterate_minimalPeriod
        have hd : ∀ k < r, ∀ l < r, (π ^ k) i = (π ^ l) i → k = l := by
          intro k hk l hl e
          rw [hpow, hpow] at e
          exact Function.iterate_injOn_Iio_minimalPeriod hk hl e
        have hC : ∀ j ∈ cyc π i r, π j ∈ cyc π i r := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          rw [Finset.mem_range] at hk
          by_cases hk' : k + 1 < r
          · exact Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 hk', by rw [pow_succ']; rfl⟩
          · have : k + 1 = r := by omega
            refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, ?_⟩
            have e : π ((π ^ k) i) = (π ^ (k + 1)) i := by rw [pow_succ']; rfl
            rw [e, this, hri]; rfl
        have hCD : cyc π i r ⊆ D := by
          intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          clear hj hk
          induction k with
          | zero => exact hi
          | succ k ihk => rw [pow_succ']; exact hD _ ihk
        have hiC : i ∈ cyc π i r := Finset.mem_image.2 ⟨0, Finset.mem_range.2 hr, rfl⟩
        have hD' : ∀ j ∈ D \ cyc π i r, π j ∈ D \ cyc π i r := by
          intro j hj
          obtain ⟨hjD, hjC⟩ := Finset.mem_sdiff.1 hj
          refine Finset.mem_sdiff.2 ⟨hD j hjD, fun hc => hjC ?_⟩
          have hb : (cyc π i r).image π = cyc π i r :=
            Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hC)
              (le_of_eq (Finset.card_image_of_injective _ π.injective).symm)
          rw [← hb] at hc
          obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hc
          rwa [π.injective e] at hj'
        have h1 := cm_cyc h i r hr hri hd (hS i r hr hri hd)
        have h2 := ih (D \ cyc π i r).card (by
          rw [← hn]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hCD ⟨i, hiC⟩)) _ rfl hD'
        have h3 := cm_split h _ _ Finset.disjoint_sdiff hC hD' h1 h2
        rwa [Finset.union_sdiff_of_subset hCD] at h3
  have hu : ovr Y κ Finset.univ = Y := by
    ext s; simp [mem_ovr]
  rw [← hu]
  exact main _ Finset.univ rfl fun _ _ => Finset.mem_univ _

end Split

end Cyc

section Rows

variable {Q : CoxFactor}

/-- shellability of the orbit complex of a permutation of the vertices -/
def CRow (g : Equiv.Perm (VQ Q)) : Prop := IsCM (orbitC (cpf Q.cs Q.chi) (ext g))

theorem crow_conj {g m : Equiv.Perm (VQ Q)} (hm : Simp m) (h : CRow g) : CRow (m * g * m⁻¹) := by
  unfold CRow at h ⊢
  have := cm_orbit_image _ (ext g) (ext (m * g * m⁻¹)) (ext m) {v | v ∈ verts (cpf Q.cs Q.chi)}
    (fun s hs v hv => vert_of hs hv) (fun s hs v hv => ext_mem (vert_of hs hv)) (ext_injOn m) (fun s hs v hv => by
      have hv := vert_of hs hv
      rw [← ext_mul hv, ← ext_mul hv, inv_mul_cancel_right]) h
  rwa [simp_image hm] at this

theorem crow_iff {T : CPFVtx Q.B → CPFVtx Q.B} {g : Equiv.Perm (VQ Q)} (h : ∀ v (hv : v ∈ verts (cpf Q.cs Q.chi)), (g ⟨v, hv⟩).1 = T v) :
    CRow g ↔ IsCM (orbitC (cpf Q.cs Q.chi) T) := by
  unfold CRow
  rw [orbitC_congr _ (ext g) T fun s hs v hv => by rw [ext_of (vert_of hs hv), h]]

/-- the reflection rows (the end theorem) -/
theorem crow_S (u : Q.G) : CRow (SP Q * AP u) :=
  (crow_iff (T := Tmap Q.chi Refl.S u) fun _ _ => rfl).2 (HXSHCMAux.shellable_cm _ _ (SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi Refl.S u))
theorem crow_T (u : Q.G) : CRow (TP Q * AP u) :=
  (crow_iff (T := Tmap Q.chi Refl.SR u) fun _ _ => rfl).2 (HXSHCMAux.shellable_cm _ _ (SHFIN.unitProof_SHFIN.1 Q.B Q.G Q.M Q.cs Q.irr Q.chi Refl.SR u))

/-- the odd rows: `S R^j u` is conjugate to `S u` or `S R u` -/
theorem crow_odd (j : ℤ) (u : Q.G) : CRow (SP Q * RP Q ^ j * AP u) := by
  have key : ∀ (m k : ℤ), RP Q ^ (-m) * (SP Q * RP Q ^ k * AP u) * (RP Q ^ (-m))⁻¹ = SP Q * RP Q ^ (k + 2 * m) * AP u := by
    intro m k
    rw [← zpow_neg, neg_neg, mul_assoc, mul_assoc (SP Q * RP Q ^ k), ← RPz_AP, ← mul_assoc, ← mul_assoc, ← mul_assoc, RS_comm, neg_neg]
    congr 1
    rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add]
    congr 2; ring
  rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have := crow_conj (simp_zpow simp_R (-m)) (crow_S u)
    have e := key m 0
    rw [zpow_zero, mul_one, zero_add] at e
    rwa [e] at this
  · have := crow_conj (simp_zpow simp_R (-m)) (crow_T u)
    have e := key m 1
    rw [zpow_one, ← TP_eq, add_comm] at e
    rwa [e] at this

/-- the row of `u` alone, and every rotation row -/
theorem crow_id (u : Q.G) : CRow (AP u) := by
  refine (crow_iff (T := fun v => (Rx Q.chi)^[0] (act Q.cs u v)) fun _ _ => rfl).2 (ROTCM.row_cm Q 0 u).2.1

/-- what is left: the positive exponents -/
theorem crow_even (j : ℤ) (u : Q.G) (hR : ∀ k : ℕ, 0 < k → (k : ℤ) = |j| → IsCM (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[k] (act Q.cs u v))) :
    CRow (RP Q ^ j * AP u) := by
  have hpos : ∀ k : ℕ, IsCM (orbitC (cpf Q.cs Q.chi) fun v => (Rx Q.chi)^[k] (act Q.cs u v)) → CRow (RP Q ^ (k : ℤ) * AP u) := by
    intro k hk
    refine (crow_iff fun v hv => ?_).2 hk
    rw [zpow_natCast]
    change ((RP Q ^ k) (AP u ⟨v, hv⟩)).1 = _
    have : ∀ (k : ℕ) (x : VQ Q), ((RP Q ^ k) x).1 = (Rx Q.chi)^[k] x.1 := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [pow_succ', Function.iterate_succ_apply', ← ih]; exact RP_val _
    rw [this]; rfl
  rcases lt_trichotomy j 0 with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -j := ⟨(-j).toNat, Int.toNat_of_nonneg (by omega)⟩
    have h1 := hpos k (hR k (by omega) (by rw [abs_of_neg h]; exact hk))
    have h2 := crow_conj simp_S h1
    rw [SP_inv, mul_assoc, mul_assoc, ← SP_AP, ← mul_assoc, ← mul_assoc, S_R_S, hk, neg_neg] at h2
    exact h2
  · rw [h, zpow_zero, one_mul]; exact crow_id u
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j := ⟨j.toNat, Int.toNat_of_nonneg h.le⟩
    rw [← hk]
    exact hpos k (hR k (by omega) (by rw [abs_of_pos h]; exact hk))

theorem crow_ret (F : ℕ → Refl) (u : ℕ → Q.G) (r : ℕ)
    (hR : ∀ k : ℕ, 0 < k → 2 * k ≤ r → ∀ v : Q.G, IsCM (orbitC (cpf Q.cs Q.chi) fun x => (Rx Q.chi)^[k] (act Q.cs v x))) :
    CRow (ret F u r) := by
  by_cases h : Even r
  · obtain ⟨j, v, h1, h2⟩ := (ret_form F u r).1 h
    rw [h2]
    exact crow_even j v fun k hk hkj => hR k hk (by omega) v
  · obtain ⟨j, v, _, _, h2⟩ := (ret_form F u r).2 h
    rw [h2]
    exact crow_odd j v

end Rows

section Perm

open L85Cyc

attribute [local instance] Blocks.finA Blocks.decA Blocks.finJ Blocks.decJ

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
variable (D : Blocks cs χ) {p : ∀ a, Equiv.Perm (D.J a)} {F : ∀ a, D.J a → Refl} {w : ∀ a, D.J a → (D.Q a).G} {T : CPFVtx B → CPFVtx B}

theorem cm_perm (hT : IsPermuted D p F w T)
    (hR : ∀ a, ∀ j : ℕ, 1 ≤ j → 2 * j ≤ Fintype.card (D.J a) → ∀ u : (D.Q a).G, IsCM (Rot (D.Q a) j u)) :
    IsCM (orbitC (cpf cs χ) T) := by
  refine cm_all (setup D hT) fun i r hr hi hd => ?_
  cases i with
  | none =>
    have : ovr (cpf cs χ) (comp D) {none} = {∅} := by
      ext s
      rw [mem_ovr, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, h⟩
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨j, x, hx, rfl⟩ := (data D).2.1 v (vert_of' _ _ hs hv)
        have := h _ hv
        rw [comp_em D j hx] at this
        simp at this
      · rintro rfl; exact ⟨(F16.CpfApi.cpf_isComplex _ _).1, by simp⟩
    rw [this]; exact cm_empty _
  | some i =>
    obtain ⟨a, k⟩ := i
    have hk : (p a ^ r) k = k := by
      rw [pm_pow] at hi
      simpa using hi
    have hcard : r ≤ Fintype.card (D.J a) := by
      have := Fintype.card_le_of_injective (fun n : Fin r => (p a ^ n.1) k) fun n m e => Fin.ext (hd _ n.2 _ m.2 (by
        rw [pm_pow, pm_pow]
        change (p a ^ n.1) k = (p a ^ m.1) k at e
        rw [e]))
      simpa using this
    let F' : ℕ → Refl := fun n => F a ((p a ^ n) k)
    let w' : ℕ → (D.Q a).G := fun n => w a ((p a ^ n) k)
    have hit : ∀ n : ℕ, ∀ x (hx : x ∈ verts (cpf (D.Q a).cs (D.Q a).chi)),
        T^[n] (em D ⟨a, k⟩ x) = em D ⟨a, (p a ^ n) k⟩ (ret F' w' n ⟨x, hx⟩).1 := by
      intro n x hx
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        have := hT a ((p a ^ n) k) (ret F' w' n ⟨x, hx⟩).1 (ret F' w' n ⟨x, hx⟩).2
        refine this.trans ?_
        rw [pow_succ', Equiv.Perm.mul_apply, ret, Equiv.Perm.mul_apply, FP_val]
        rfl
    rw [ovr_one]
    have hrow := crow_ret F' w' r fun j hj hj' v => hR a j hj (hj'.trans hcard) v
    refine cm_orbit_image _ (ext (ret F' w' r)) _ (em D ⟨a, k⟩) {x | x ∈ verts (cpf (D.Q a).cs (D.Q a).chi)}
      (fun s hs v hv => vert_of hs hv) (fun s hs v hv => ext_mem (vert_of hs hv)) ?_ ?_ hrow
    · intro x hx y hy e
      have := (data D).2.2.1 ⟨a, k⟩ x hx ⟨a, k⟩ y hy e
      simpa using this
    · intro s hs v hv
      have hv := vert_of hs hv
      rw [hit r v hv, hk, ext_of hv]

end Perm

end PERMCM

namespace PERMCM

open F1 F16 F18 L85Cyc

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- so nothing is assumed -/
theorem unitProof_PERMCM : UNIT_PERMCM := by
  intro B W _ _ M _ _ cs χ D p F w T hT
  have h := cm_perm D hT fun a j _ _ u => (ROTCM.row_cm (D.Q a) j u).2.1
  exact ⟨F10.isPure_of_isCM _ h, h⟩

end PERMCM
