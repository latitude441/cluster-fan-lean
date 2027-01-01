/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P5p63

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P5P63T

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- Proposition 6.3 (night), the isomorphism keeping the type. -/
def P63T : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (F : Refl) (w : W), P5P63.NoMinusOne cs w →
      ∀ [LinearOrder (F2.CoxVertex cs)],
        ∃ e : verts (Kfw cs χ F w) ≃ verts (P5P63.fixedSlice cs χ F w),
          IsSimpIsoMap (Kfw cs χ F w) (P5P63.fixedSlice cs χ F w) e ∧
            ∀ (x : verts (Kfw cs χ F w)) (j : B) (y : B →₀ ℝ),
              x.1.val = {(⟨-simpleRoot j, y⟩ : CPFVtx B)} → (e x).1.1 = j

def UNIT_P5P63T : Prop := P63T

end P5P63T

namespace HXP5P63TAux

open F16 P5P63 Classical

attribute [local instance] CPFVtx.linearOrder AtomOf.linearOrder

theorem mem_verts' {V : Type} [LinearOrder V] (X : Finset (Finset V)) (v : V) :
    v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩⟩

/-- An explicit isomorphism onto a complex from its image under an embedding of the vertices, with its vertex map. -/
theorem iso_of_image {V U : Type} [LinearOrder V] [LinearOrder U] (f : V ↪ U) (X : Finset (Finset V))
    (hX : F1.IsComplex X) (Y : Finset (Finset U)) (hY : X.image (Finset.map f) = Y) :
    ∃ e : verts Y ≃ verts X, IsSimpIsoMap Y X e ∧ ∀ x : verts Y, f (e x).1 = x.1 := by
  subst hY
  have hvX : ∀ v : V, v ∈ verts X ↔ ({v} : Finset V) ∈ X := fun v => mem_verts' X v
  have hvY : ∀ u : U, u ∈ verts (X.image (Finset.map f)) ↔ ∃ v, ({v} : Finset V) ∈ X ∧ f v = u := by
    intro u
    rw [mem_verts', Finset.mem_image]
    constructor
    · rintro ⟨t, ht, htu⟩
      have hc : t.card = 1 := by rw [← Finset.card_map f, htu, Finset.card_singleton]
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      refine ⟨v, ht, ?_⟩
      simpa using htu
    · rintro ⟨v, hv, rfl⟩
      exact ⟨{v}, hv, by simp⟩
  let g : verts X → verts (X.image (Finset.map f)) :=
    fun v => ⟨f v.1, (hvY _).2 ⟨v.1, (hvX _).1 v.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact f.injective (congrArg Subtype.val hab)
    · intro u
      obtain ⟨v, hv, hvu⟩ := (hvY u.1).1 u.2
      exact ⟨⟨v, (hvX v).2 hv⟩, Subtype.ext hvu⟩
  let e := (Equiv.ofBijective g hg).symm
  have he : ∀ x, f (e x).1 = x.1 := by
    intro x
    have h := (Equiv.ofBijective g hg).apply_symm_apply x
    exact congrArg Subtype.val h
  refine ⟨e, ⟨?_, ?_, ?_⟩, he⟩
  · intro s hs u hu
    rw [hvY]
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
    exact ⟨v, hX.2 t ht _ (Finset.singleton_subset_iff.2 hv), rfl⟩
  · intro t ht v hv
    rw [hvX]
    exact hX.2 t ht _ (Finset.singleton_subset_iff.2 hv)
  · intro s
    have hs : s.map (Function.Embedding.subtype (· ∈ verts (X.image (Finset.map f)))) =
        ((s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts X))).map f := by
      ext u
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(e x).1, ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, he x⟩
      · rintro ⟨v, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, (he x).symm⟩
    rw [hs, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, htm⟩
      rwa [← Finset.map_inj.1 htm]
    · intro h
      exact ⟨_, h, rfl⟩

open private coset_embedding parking_faces slice_faces fixed_complex fixed_at_rep parkingAtom from Library.Steps.P5p63

theorem unit : P5P63T.UNIT_P5P63T := by
  intro B W _ _ M _ _ cs hirr χ F w hw _
  obtain ⟨emb, hemb⟩ := coset_embedding cs χ (1 : W)
  have hfix (r : W) (j : B) :
      F16.CoxeterSystem.geometricRepresentation cs w
          (F16.CoxeterSystem.geometricRepresentation cs (1 * (r * χ.prod false)) (xv χ (-simpleRoot j))) =
          F16.CoxeterSystem.geometricRepresentation cs (1 * (r * χ.prod false)) (xv χ (-simpleRoot j)) ↔
        w • (QuotientGroup.mk r : W ⧸ F2.maxParabolic cs j) = QuotientGroup.mk r := by
    rw [one_mul]
    exact (fixed_at_rep cs χ w r j).symm
  have hfaces : (fixedSlice cs χ F w).image (Finset.map emb) = Kfw cs χ F w := by
    ext A
    rw [Finset.mem_image, parking_faces cs hirr χ F w hw]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨r, D, hD, rfl⟩ := (slice_faces cs χ F w s).mp hs
      refine ⟨_, D, fun j hj => ⟨(hD j hj).1, (hfix r j).mpr (hD j hj).2⟩, ?_⟩
      simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, hemb]
    · rintro ⟨u, D, hD, rfl⟩
      let r := (1 : W)⁻¹ * u * χ.prod false
      have hr : 1 * (r * χ.prod false) = u := by
        simp [r, mul_assoc, F44.Bridge.prod_mul_self]
      refine ⟨_, (slice_faces cs χ F w _).mpr ⟨r, D, ?_, rfl⟩, ?_⟩
      · intro j hj
        exact ⟨(hD j hj).1, (hfix r j).mp (by rw [hr]; exact (hD j hj).2)⟩
      · simp only [Finset.map_eq_image, Finset.image_image, Function.comp_def, hemb, hr]
  obtain ⟨e, he, hev⟩ := iso_of_image emb (fixedSlice cs χ F w) (fixed_complex cs χ F w) _ hfaces
  refine ⟨e, he, ?_⟩
  intro x j y hx
  have key : ∀ c : F2.CoxVertex cs, ∃ r : W, emb c = parkingAtom cs χ (1 * (r * χ.prod false)) c.1 := by
    rintro ⟨j', q⟩
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨r, hemb r j'⟩
  obtain ⟨r, hr⟩ := key (e x).1
  have h3 : ∃ p : B →₀ ℝ, x.1.val = {(⟨-simpleRoot (e x).1.1, p⟩ : CPFVtx B)} :=
    ⟨_, by rw [← hev x, hr]; rfl⟩
  obtain ⟨p, hp⟩ := h3
  rw [hx] at hp
  have h4 := Finset.singleton_inj.1 hp
  have h5 : -simpleRoot j = -simpleRoot (e x).1.1 := congrArg CPFVtx.root h4
  have h6 := neg_inj.1 h5
  unfold F16.simpleRoot at h6
  exact (Finsupp.single_left_injective one_ne_zero h6).symm

end HXP5P63TAux

theorem P5P63T.unitProof_P5P63T : P5P63T.UNIT_P5P63T := HXP5P63TAux.unit
