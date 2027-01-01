/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

namespace JoinApi

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Internal

section Generic

variable {V : Type*} [LinearOrder V]

theorem mem_verts_iff (X : Finset (Finset V)) (v : V) : v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

theorem face_subset_verts_aux (X : Finset (Finset V)) (hX : IsComplex X) : ∀ s ∈ X, s ⊆ verts X := by
  intro s hs v hv
  exact (mem_verts_iff X v).2 (hX.2 s hs {v} (Finset.singleton_subset_iff.2 hv))

theorem simpIso_of_bijOn {W : Type*} [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (hX : ∀ s ∈ X, s ⊆ verts X) (hY : ∀ t ∈ Y, t ⊆ verts Y) (f : V → W)
    (hmaps : ∀ v ∈ verts X, f v ∈ verts Y)
    (hinj : ∀ v ∈ verts X, ∀ v' ∈ verts X, f v = f v' → v = v')
    (hsurj : ∀ w ∈ verts Y, ∃ v ∈ verts X, f v = w)
    (hface : ∀ s ⊆ verts X, (s ∈ X ↔ s.image f ∈ Y)) : SimpIso X Y := by
  let g : verts X → verts Y := fun v => ⟨f v.1, hmaps v.1 v.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj a.1 a.2 b.1 b.2 (congrArg Subtype.val hab))
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := hsurj w hw
      exact ⟨⟨v, hv⟩, rfl⟩
  refine ⟨Equiv.ofBijective g hg, hX, hY, fun s => ?_⟩
  have key : (s.map (Equiv.ofBijective g hg).toEmbedding).map (Function.Embedding.subtype (· ∈ verts Y)) =
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image f := by
    ext w
    simp only [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  rw [key]
  apply hface
  intro v hv
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
  exact x.2

theorem simpIso_symm_aux {W : Type*} [LinearOrder W] {X : Finset (Finset V)} {Y : Finset (Finset W)}
    (h : SimpIso X Y) : SimpIso Y X := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨e.symm, h2, h1, fun t => ?_⟩
  have key : (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      simpa using hz
    · intro hx
      exact ⟨e.symm x, Finset.mem_map_of_mem _ hx, by simp⟩
  have h3' := h3 (t.map e.symm.toEmbedding)
  rw [key] at h3'
  exact h3'.symm

end Generic

section JoinInt

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

omit [∀ j, LinearOrder (V j)] in

theorem toLex_mk_inj_same {j : Fin r} {v w : V j} :
    toLex (⟨j, v⟩ : Σ j, V j) = toLex (⟨j, w⟩ : Σ j, V j) ↔ v = w := by
  rw [toLex_inj, Sigma.mk.inj_iff]
  simp only [true_and, heq_iff_eq]

omit [∀ j, LinearOrder (V j)] in

theorem toLex_mk_ne {j k : Fin r} (hjk : j ≠ k) (v : V j) (w : V k) :
    toLex (⟨j, v⟩ : Σ j, V j) ≠ toLex (⟨k, w⟩ : Σ j, V j) := by
  intro h
  exact hjk (Sigma.mk.inj_iff.1 (toLex_inj.1 h)).1

omit [∀ j, LinearOrder (V j)] in

theorem toLex_mem_map_iff {s : Finset (Σ j, V j)} {x : Σ j, V j} :
    toLex x ∈ s.map (toLex : (Σ j, V j) ≃ Lex (Σ j, V j)).toEmbedding ↔ x ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' : toLex y = toLex x := hyx
    rw [← toLex_inj.1 hyx']
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- the fibre over every `j` is a face of `X j` (no hypothesis). -/
theorem mem_joinF_iff_aux (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  unfold joinF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩ j
    refine ⟨t j, Fintype.mem_piFinset.1 ht j, fun v => ?_⟩
    rw [toLex_mem_map_iff, Finset.mem_sigma]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩
  · intro h
    choose t ht hts using h
    refine ⟨t, Fintype.mem_piFinset.2 ht, ?_⟩
    ext x
    rw [← toLex_ofLex x]
    generalize ofLex x = y
    obtain ⟨j, v⟩ := y
    rw [toLex_mem_map_iff, Finset.mem_sigma, hts j v]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ j, h⟩⟩

theorem joinF_isComplex_aux (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  refine ⟨?_, ?_⟩
  · rw [mem_joinF_iff_aux]
    intro j
    refine ⟨∅, (hX j).1, fun v => ?_⟩
    simp only [Finset.notMem_empty, iff_self]
  · intro s hs s' hs'
    rw [mem_joinF_iff_aux] at hs ⊢
    intro j
    obtain ⟨t, ht, hts⟩ := hs j
    refine ⟨t.filter (fun v => toLex (⟨j, v⟩ : Σ j, V j) ∈ s'),
      (hX j).2 t ht _ (Finset.filter_subset _ _), fun v => ?_⟩
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨(hts v).1 (hs' h), h⟩, fun h => h.2⟩

theorem mem_verts_joinF_aux (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r)
    (v : V j) : toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  rw [mem_verts_iff, mem_verts_iff, mem_joinF_iff_aux]
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := h j
    have htv : t = {v} := by
      ext w
      rw [← hts w, Finset.mem_singleton, Finset.mem_singleton, toLex_mk_inj_same]
    rw [htv] at ht
    exact ht
  · intro h k
    by_cases hk : k = j
    · subst hk
      refine ⟨{v}, h, fun w => ?_⟩
      rw [Finset.mem_singleton, Finset.mem_singleton, toLex_mk_inj_same]
    · refine ⟨∅, (hX k).1, fun w => ?_⟩
      rw [Finset.mem_singleton]
      simp only [Finset.notMem_empty, iff_false]
      exact toLex_mk_ne hk w v

end JoinInt

section OrbitInt

variable {V : Type*} [LinearOrder V]

theorem mem_verts_orbitC_iff (Y : Finset (Finset V)) (T : V → V) (x : AtomOf V) :
    x ∈ verts (orbitC Y T) ↔ x.val ∈ atoms Y T := by
  rw [verts_orbitC, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨x.val, h, rfl⟩

theorem orbitC_face_subset (Y : Finset (Finset V)) (T : V → V) :
    ∀ A ∈ orbitC Y T, A ⊆ verts (orbitC Y T) := by
  intro A hA
  rw [verts_orbitC]
  exact (F16.OrbitApi.mem_orbitC_iff.1 hA).1

end OrbitInt

section TransportInt

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

omit [LinearOrder V] [LinearOrder V'] in

theorem map_preimage_of_subset (e : V ↪ V') {t' : Finset V'} {s : Finset V} (h : t' ⊆ s.map e) :
    (t'.preimage e e.injective.injOn).map e = t' := by
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Finset.mem_preimage.1 hv
  · intro hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (h hx)
    exact ⟨v, Finset.mem_preimage.2 hx, rfl⟩

theorem image_map_comm (e : V ↪ V') (T : V → V) (T' : V' → V') {S : Finset V}
    (hT : ∀ v ∈ S, T' (e v) = e (T v)) {s : Finset V} (hs : s ⊆ S) :
    (s.map e).image T' = (s.image T).map e := by
  ext x
  rw [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨T v, Finset.mem_image_of_mem T hv, (hT v (hs hv)).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨e v, Finset.mem_map_of_mem e hv, hT v (hs hv)⟩

theorem map_invariant_iff (e : V ↪ V') (T : V → V) (T' : V' → V') {S : Finset V}
    (hT : ∀ v ∈ S, T' (e v) = e (T v)) {s : Finset V} (hs : s ⊆ S) :
    (s.map e).image T' = s.map e ↔ s.image T = s := by
  rw [image_map_comm e T T' hT hs, Finset.map_inj]

/-- for a set `a` of vertices of `Y`, `e(a)` is an atom of `Y'` under `T'` iff
`a` is an atom of `Y` under `T`. -/
theorem map_mem_atoms_iff (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (e : V ↪ V') (hface : ∀ s : Finset V, s ∈ Y ↔ s.map e ∈ Y')
    (hT : ∀ v ∈ verts Y, T' (e v) = e (T v)) {a : Finset V} (ha : a ⊆ verts Y) :
    a.map e ∈ atoms Y' T' ↔ a ∈ atoms Y T := by
  rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff, ← hface, Finset.map_nonempty,
    map_invariant_iff e T T' hT ha]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t ht hta htne htT => ?_⟩
    have hts : t ⊆ verts Y := hta.trans ha
    exact Finset.map_injective e (h4 (t.map e) ((hface t).1 ht) (Finset.map_subset_map.2 hta)
      (Finset.map_nonempty.2 htne) ((map_invariant_iff e T T' hT hts).2 htT))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun t' ht' hta' htne' htT' => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t : Finset V, t.map e = t' := ⟨_, map_preimage_of_subset e hta'⟩
    have hta : t ⊆ a := Finset.map_subset_map.1 hta'
    have hts : t ⊆ verts Y := hta.trans ha
    rw [h4 t ((hface t).2 ht') hta (Finset.map_nonempty.1 htne')
      ((map_invariant_iff e T T' hT hts).1 htT')]

theorem biUnion_image_map (e : V ↪ V') (A : Finset (Finset V)) :
    (A.image (Finset.map e)).biUnion id = (A.biUnion id).map e := by
  ext x
  rw [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨b, hb, hx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨v, Finset.mem_biUnion.2 ⟨a, ha, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
    exact ⟨a.map e, Finset.mem_image_of_mem _ ha, Finset.mem_map_of_mem e hva⟩

end TransportInt

end Internal

section Exports

/-- every face of a complex is a set of its vertices (each element `v` of a face gives
the face `{v}`). Generic: any vertex type, any universe. -/
theorem face_subset_verts {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    ∀ s ∈ X, s ⊆ verts X := by
  exact face_subset_verts_aux X hX

section APIa

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

theorem joinF_isComplex (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  exact joinF_isComplex_aux X hX

theorem mem_joinF_iff (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  exact mem_joinF_iff_aux X s

theorem mem_verts_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r) (v : V j) :
    toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  exact mem_verts_joinF_aux X hX j v

end APIa

theorem simpIso_joinF_one {V : Fin 1 → Type*} [∀ j, LinearOrder (V j)] (X : ∀ j, Finset (Finset (V j)))
    (hX : IsComplex (X 0)) : SimpIso (joinF X) (X 0) := by
  have hX' : ∀ j, IsComplex (X j) := by
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    exact hX
  apply simpIso_symm_aux
  refine simpIso_of_bijOn (X 0) (joinF X) (face_subset_verts _ hX)
    (face_subset_verts _ (joinF_isComplex X hX')) (fun v => toLex (⟨0, v⟩ : Σ j, V j)) ?_ ?_ ?_ ?_
  · intro v hv
    exact (mem_verts_joinF X hX' 0 v).2 hv
  · intro v _ v' _ h
    exact toLex_mk_inj_same.1 h
  · intro w hw
    rw [← toLex_ofLex w] at hw ⊢
    generalize ofLex w = y at hw ⊢
    obtain ⟨j, v⟩ := y
    obtain rfl : j = 0 := Fin.eq_zero j
    exact ⟨v, (mem_verts_joinF X hX' 0 v).1 hw, rfl⟩
  · intro s _
    rw [mem_joinF_iff, Fin.forall_fin_one]
    constructor
    · intro h
      refine ⟨s, h, fun v => ?_⟩
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hwv⟩
        rw [← toLex_mk_inj_same.1 hwv]
        exact hw
      · intro hv
        exact ⟨v, hv, rfl⟩
    · rintro ⟨t, ht, hts⟩
      have hst : s = t := by
        ext v
        rw [← hts v, Finset.mem_image]
        constructor
        · intro hv
          exact ⟨v, hv, rfl⟩
        · rintro ⟨w, hw, hwv⟩
          rw [← toLex_mk_inj_same.1 hwv]
          exact hw
      rw [hst]
      exact ht

theorem isSimpAut_faces {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) (hX : IsComplex X)
    (hT : IsSimpAut X T) : (∀ s ∈ X, s.image T ∈ X) ∧ ∀ t ∈ X, ∃ s ∈ X, s.image T = t := by
  refine ⟨fun s hs => (hT.2 s (face_subset_verts X hX s hs)).1 hs, fun t ht => ?_⟩
  have htv : t ⊆ verts X := face_subset_verts X hX t ht
  have himg : ((verts X).filter fun v => T v ∈ t).image T = t := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    · intro hx
      obtain ⟨v, hv, hvx⟩ := hT.1.surjOn (Finset.mem_coe.2 (htv hx))
      refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, ?_⟩, hvx⟩
      rw [hvx]
      exact hx
  refine ⟨(verts X).filter fun v => T v ∈ t, ?_, himg⟩
  rw [hT.2 _ (Finset.filter_subset _ _), himg]
  exact ht

/-- for a complex `X`, `resV X` is a complex
and `resV X ≅ X` both ways. -/
theorem resV_spec {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    IsComplex (resV X) ∧ SimpIso (resV X) X ∧ SimpIso X (resV X) := by
  have hall : ∀ u : {v // v ∈ verts X}, u ∈ verts (resV X) := by
    intro u
    rw [mem_verts_iff]
    unfold resV
    rw [Finset.mem_image]
    refine ⟨{u.val}, (mem_verts_iff X u.val).1 u.prop, ?_⟩
    ext w
    rw [Finset.mem_subtype, Finset.mem_singleton, Finset.mem_singleton, Subtype.ext_iff]
  have hmem : ∀ s : Finset {v // v ∈ verts X}, s ∈ resV X ↔ s.image Subtype.val ∈ X := by
    intro s
    unfold resV
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hts : (t.subtype (· ∈ verts X)).image Subtype.val = t := by
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact Finset.mem_subtype.1 hu
        · intro hx
          exact ⟨⟨x, face_subset_verts X hX t ht hx⟩, Finset.mem_subtype.2 hx, rfl⟩
      rw [hts]
      exact ht
    · intro h
      refine ⟨_, h, ?_⟩
      ext u
      rw [Finset.mem_subtype, Finset.mem_image]
      constructor
      · rintro ⟨w, hw, hwu⟩
        rw [← Subtype.ext hwu]
        exact hw
      · intro hu
        exact ⟨u, hu, rfl⟩
  have hcx : IsComplex (resV X) := by
    refine ⟨(hmem ∅).2 (by rw [Finset.image_empty]; exact hX.1), fun s hs t hts => ?_⟩
    rw [hmem] at hs ⊢
    exact hX.2 _ hs _ (Finset.image_subset_image hts)
  have hiso : SimpIso (resV X) X :=
    simpIso_of_bijOn (resV X) X (fun _ _ x _ => hall x) (face_subset_verts X hX) Subtype.val
      (fun u _ => u.prop) (fun u _ u' _ h => Subtype.ext h) (fun w hw => ⟨⟨w, hw⟩, hall _, rfl⟩)
      (fun s _ => hmem s)
  exact ⟨hcx, hiso, simpIso_symm_aux hiso⟩

/-- Let `φ` send the atoms of `Y` under `T` injectively
onto the atoms `a'` of `Y'` under `T'` with `P a'`, so that a set `A` of atoms of `Y` has its union in `Y` iff the
union of `φ(A)` is in `Y'`. Then `O_T(Y)` is simplicially isomorphic to the part of `O_{T'}(Y')` all of whose atoms
satisfy `P` (vertices: atom `a` to atom `φ a`). Generic in the vertex types. -/
theorem simpIso_orbitC_of_atoms {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (hY : IsComplex Y) (hY' : IsComplex Y') (P : Finset V' → Prop) [DecidablePred P]
    (φ : Finset V → Finset V') (hinj : Set.InjOn φ ↑(atoms Y T))
    (hmaps : ∀ a ∈ atoms Y T, φ a ∈ atoms Y' T' ∧ P (φ a))
    (hsurj : ∀ a' ∈ atoms Y' T', P a' → ∃ a ∈ atoms Y T, φ a = a')
    (hface : ∀ A ⊆ atoms Y T, (A.biUnion id ∈ Y ↔ (A.image φ).biUnion id ∈ Y')) :
    SimpIso (orbitC Y T) ((orbitC Y' T').filter fun A => ∀ a ∈ A, P a.val) := by
  have hmemZ : ∀ A : Finset (AtomOf V'), A ∈ (orbitC Y' T').filter (fun A => ∀ a ∈ A, P a.val) ↔
      (A ⊆ (atoms Y' T').map (AtomOf.emb V') ∧ A.biUnion AtomOf.val ∈ Y') ∧ ∀ a ∈ A, P a.val := by
    intro A
    rw [Finset.mem_filter, F16.OrbitApi.mem_orbitC_iff]
  have hvZ : ∀ x : AtomOf V', x ∈ verts ((orbitC Y' T').filter (fun A => ∀ a ∈ A, P a.val)) ↔
      x.val ∈ atoms Y' T' ∧ P x.val := by
    intro x
    rw [mem_verts_iff, hmemZ]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      refine ⟨?_, h3 x (Finset.mem_singleton_self x)⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (h1 (Finset.mem_singleton_self x))
      exact ha
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨x.val, h1, rfl⟩), ?_⟩, ?_⟩
      · rw [Finset.singleton_biUnion]
        exact (atoms_spec Y' T' x.val h1).1
      · intro a ha
        rw [Finset.mem_singleton.1 ha]
        exact h2
  refine simpIso_of_bijOn (orbitC Y T) _ (orbitC_face_subset Y T) ?_ (fun A => AtomOf.mk (φ A.val))
    ?_ ?_ ?_ ?_
  · intro A hA x hx
    rw [hvZ]
    obtain ⟨⟨h1, -⟩, h3⟩ := (hmemZ A).1 hA
    refine ⟨?_, h3 x hx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (h1 hx)
    exact ha
  · intro A hA
    rw [mem_verts_orbitC_iff] at hA
    rw [hvZ]
    exact hmaps A.val hA
  · intro A hA A' hA' h
    rw [mem_verts_orbitC_iff] at hA hA'
    have h' : A.val = A'.val := hinj hA hA' (AtomOf.mk.inj h)
    exact congrArg AtomOf.mk h'
  · intro x hx
    rw [hvZ] at hx
    obtain ⟨a, ha, hax⟩ := hsurj x.val hx.1 hx.2
    refine ⟨AtomOf.mk a, (mem_verts_orbitC_iff Y T _).2 ha, ?_⟩
    show AtomOf.mk (φ a) = x
    rw [hax]
  · intro S hS
    rw [F16.OrbitApi.mem_orbitC_iff, hmemZ]
    have hSv : S ⊆ (atoms Y T).map (AtomOf.emb V) := by
      rw [← verts_orbitC]
      exact hS
    have hA : S.image AtomOf.val ⊆ atoms Y T := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (mem_verts_orbitC_iff Y T x).1 (hS hx)
    have hmA : ∀ x ∈ S, φ x.val ∈ atoms Y' T' ∧ P (φ x.val) := fun x hx =>
      hmaps x.val (hA (Finset.mem_image_of_mem _ hx))
    have e1 : S.biUnion AtomOf.val = (S.image AtomOf.val).biUnion id := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨x, hx, hv⟩
        exact ⟨x.val, Finset.mem_image_of_mem _ hx, hv⟩
      · rintro ⟨a, ha, hv⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨x, hx, hv⟩
    have e2 : (S.image fun A => AtomOf.mk (φ A.val)).biUnion AtomOf.val =
        ((S.image AtomOf.val).image φ).biUnion id := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨y, hy, hv⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨φ x.val, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx), hv⟩
      · rintro ⟨b, hb, hv⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨AtomOf.mk (φ x.val), Finset.mem_image_of_mem _ hx, hv⟩
    rw [e1, e2]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨⟨?_, (hface _ hA).1 h⟩, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_map.2 ⟨φ x.val, (hmA x hx).1, rfl⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (hmA x hx).2
    · rintro ⟨⟨-, h⟩, -⟩
      exact ⟨hSv, (hface _ hA).2 h⟩

theorem orbitC_transport {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (hY : IsComplex Y) (hY' : IsComplex Y') (e : V ↪ V')
    (hface : ∀ s : Finset V, s ∈ Y ↔ s.map e ∈ Y')
    (hT : ∀ v ∈ verts Y, T' (e v) = e (T v)) :
    SimpIso (orbitC Y T) ((orbitC Y' T').filter fun A => ∀ a ∈ A, a.val ⊆ (verts Y).map e) := by
  have hYv : ∀ a ∈ atoms Y T, a ⊆ verts Y := fun a ha =>
    face_subset_verts Y hY a (atoms_spec Y T a ha).1
  exact simpIso_orbitC_of_atoms Y T Y' T' hY hY' (fun a' => a' ⊆ (verts Y).map e) (Finset.map e)
    (Finset.map_injective e).injOn
    (fun a ha => ⟨(map_mem_atoms_iff Y T Y' T' e hface hT (hYv a ha)).2 ha,
      Finset.map_subset_map.2 (hYv a ha)⟩)
    (fun a' ha' hP => by
      obtain ⟨a, rfl⟩ : ∃ a : Finset V, a.map e = a' := ⟨_, map_preimage_of_subset e hP⟩
      exact ⟨a, (map_mem_atoms_iff Y T Y' T' e hface hT (Finset.map_subset_map.1 hP)).1 ha', rfl⟩)
    (fun A _ => by rw [biUnion_image_map e A, ← hface])

/-- as `orbitC_transport`, and every vertex of
`Y'` is the image of a vertex of `Y`; then `O_T(Y) ≅ O_{T'}(Y')`. -/
theorem orbitC_transport_full {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (Y : Finset (Finset V)) (T : V → V) (Y' : Finset (Finset V')) (T' : V' → V')
    (hY : IsComplex Y) (hY' : IsComplex Y') (e : V ↪ V')
    (hface : ∀ s : Finset V, s ∈ Y ↔ s.map e ∈ Y')
    (hsurj : ∀ v' ∈ verts Y', ∃ v ∈ verts Y, e v = v')
    (hT : ∀ v ∈ verts Y, T' (e v) = e (T v)) :
    SimpIso (orbitC Y T) (orbitC Y' T') := by
  have h := orbitC_transport Y T Y' T' hY hY' e hface hT
  have hfil : ((orbitC Y' T').filter fun A => ∀ a ∈ A, a.val ⊆ (verts Y).map e) = orbitC Y' T' := by
    apply Finset.filter_true_of_mem
    intro A hA a ha x hx
    have ha' : a.val ∈ atoms Y' T' :=
      (mem_verts_orbitC_iff Y' T' a).1 (orbitC_face_subset Y' T' A hA ha)
    obtain ⟨v, hv, rfl⟩ := hsurj x (face_subset_verts Y' hY' a.val (atoms_spec Y' T' a.val ha').1 hx)
    exact Finset.mem_map_of_mem e hv
  rw [hfil] at h
  exact h

end Exports

end JoinApi

end F18
