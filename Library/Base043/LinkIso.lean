/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base043.Shared
public import Library.Base001.Sphere
public import Library.Base016.Main
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace LinkIso

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- A map injective on a set `A` keeps disjointness of subsets of `A` both ways (`Finset.disjoint_image` needs
global injectivity). -/
theorem glue_disjoint_image_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] {f : V → V'}
    {A : Finset V} (hf : Set.InjOn f ↑A) {t s : Finset V} (ht : t ⊆ A) (hs : s ⊆ A) :
    Disjoint (t.image f) (s.image f) ↔ Disjoint t s := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hxt hxs
    exact h (Finset.mem_image_of_mem f hxt) (Finset.mem_image_of_mem f hxs)
  · intro h y hyt hys
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyt
    obtain ⟨x', hx', hxx'⟩ := Finset.mem_image.1 hys
    have hxe : x' = x := hf (hs hx') (ht hx) hxx'
    rw [hxe] at hx'
    exact h hx hx'

/-- The vertices of a link are vertices of the complex. -/
theorem glue_verts_link_subset {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (s : Finset V) :
    verts (link X s) ⊆ verts X := by
  intro v hv
  rw [F18.JoinApi.mem_verts_iff, F1.Sphere.mem_link] at hv
  exact (F18.JoinApi.mem_verts_iff X v).2 hv.1

/-- Faces of links correspond under a vertex map that is injective on `verts X` and keeps faces both ways: for a
face `s` of `X` and a set `t` of vertices of `X`, `t ∈ lk_X(s) ↔ f(t) ∈ lk_Y(f(s))`. -/
theorem glue_mem_link_image_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (hX : IsComplex X) (f : V → V') (hinj : Set.InjOn f ↑(verts X))
    (hface : ∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) (s : Finset V) (hs : s ∈ X) (t : Finset V)
    (ht : t ⊆ verts X) : t ∈ link X s ↔ t.image f ∈ link Y (s.image f) := by
  have hsV : s ⊆ verts X := F18.JoinApi.face_subset_verts X hX s hs
  have hu : (t ∪ s).image f = t.image f ∪ s.image f := Finset.image_union t s
  rw [F1.Sphere.mem_link, F1.Sphere.mem_link, ← hu, glue_disjoint_image_iff hinj ht hsV,
    ← hface t ht, ← hface (t ∪ s) (Finset.union_subset ht hsV)]

theorem glue_resV_all {V : Type*} [LinearOrder V] (X : Finset (Finset V)) :
    ∀ u : {v // v ∈ verts X}, u ∈ verts (resV X) := by
  intro u
  rw [F18.JoinApi.mem_verts_iff]
  unfold F18.resV
  rw [Finset.mem_image]
  refine ⟨{u.val}, (F18.JoinApi.mem_verts_iff X u.val).1 u.prop, ?_⟩
  ext w
  rw [Finset.mem_subtype, Finset.mem_singleton, Finset.mem_singleton, Subtype.ext_iff]

theorem glue_resV_mem_iff {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    ∀ s : Finset {v // v ∈ verts X}, s ∈ resV X ↔ s.image Subtype.val ∈ X := by
  intro s
  unfold F18.resV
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
        exact ⟨⟨x, F18.JoinApi.face_subset_verts X hX t ht hx⟩, Finset.mem_subtype.2 hx, rfl⟩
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

end Internal

section Exports

variable {V : Type*} [LinearOrder V]

/-- `lk_X(s) ≅ lk_Y(f(s))`. -/
theorem simpIso_link_of_vmap {V' : Type*} [LinearOrder V'] (X : Finset (Finset V)) (Y : Finset (Finset V'))
    (hX : IsComplex X) (hY : IsComplex Y) (f : V → V') (hbij : Set.BijOn f ↑(verts X) ↑(verts Y))
    (hface : ∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) (s : Finset V) (hs : s ∈ X) :
    SimpIso (link X s) (link Y (s.image f)) := by
  have hsV : s ⊆ verts X := F18.JoinApi.face_subset_verts X hX s hs
  have hs' : s.image f ∈ Y := (hface s hsV).1 hs
  have hvsub : verts (link X s) ⊆ verts X := glue_verts_link_subset X s
  have hkey : ∀ t ⊆ verts X, t ∈ link X s ↔ t.image f ∈ link Y (s.image f) :=
    fun t ht => glue_mem_link_image_iff X Y hX f hbij.injOn hface s hs t ht
  refine F43.Shared.simpIso_of_vmap (link X s) (link Y (s.image f)) (F1.Sphere.isComplex_link X s hX hs)
    (F1.Sphere.isComplex_link Y (s.image f) hY hs') f
    ⟨fun v hv => ?_, hbij.injOn.mono (Finset.coe_subset.2 hvsub), fun w hw => ?_⟩
    (fun t ht => hkey t (Finset.Subset.trans ht hvsub))
  · -- MapsTo: `{v}` is a face of the link, so is its image `{f v}`
    have hv' : v ∈ verts (link X s) := hv
    have h1 : ({v} : Finset V) ∈ link X s := (F18.JoinApi.mem_verts_iff _ v).1 hv'
    have h2 : ({v} : Finset V).image f ∈ link Y (s.image f) :=
      (hkey {v} (Finset.singleton_subset_iff.2 (hvsub hv'))).1 h1
    rw [Finset.image_singleton] at h2
    exact (F18.JoinApi.mem_verts_iff _ (f v)).2 h2
  · -- SurjOn: a vertex `w` of the link of `f(s)` is a vertex of `Y`, so `w = f v` with `v ∈ verts X`
    have hw' : w ∈ verts (link Y (s.image f)) := hw
    have h1 : ({w} : Finset V') ∈ link Y (s.image f) := (F18.JoinApi.mem_verts_iff _ w).1 hw'
    have hwY : w ∈ verts Y := (F18.JoinApi.mem_verts_iff Y w).2 ((F1.Sphere.mem_link _ _ _).1 h1).1
    obtain ⟨v, hv, rfl⟩ := hbij.surjOn hwY
    have hvX : v ∈ verts X := hv
    have h2 : ({v} : Finset V).image f ∈ link Y (s.image f) := by
      rw [Finset.image_singleton]
      exact h1
    exact ⟨v, (F18.JoinApi.mem_verts_iff _ v).2 ((hkey {v} (Finset.singleton_subset_iff.2 hvX)).2 h2), rfl⟩

theorem mapsTo_verts_link (X : Finset (Finset V)) (T : V → V) (hX : IsComplex X) (hT : IsSimpAut X T)
    (a : Finset V) (ha : a ∈ X) (haT : a.image T = a) :
    Set.MapsTo T ↑(verts (link X a)) ↑(verts (link X a)) := by
  intro v hv
  have hv' : v ∈ verts (link X a) := hv
  rw [F18.JoinApi.mem_verts_iff, F1.Sphere.mem_link] at hv'
  obtain ⟨hv1, hvd, hvu⟩ := hv'
  have hvX : v ∈ verts X := (F18.JoinApi.mem_verts_iff X v).2 hv1
  have haV : a ⊆ verts X := F18.JoinApi.face_subset_verts X hX a ha
  have hTvX : T v ∈ verts X := hT.1.mapsTo hvX
  have hva : v ∉ a := Finset.disjoint_singleton_left.1 hvd
  -- `T v ∉ a`: `a = T(a)` and `T` is injective on `verts X ⊇ a`
  have hTva : T v ∉ a := by
    intro h
    rw [← haT] at h
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h
    have hwe : w = v := hT.1.injOn (haV hw) hvX hwv
    rw [hwe] at hw
    exact hva hw
  -- `{T v} ∪ a = T({v} ∪ a)` is a face (IsSimpAut, faces iff)
  have hsub : ({v} ∪ a : Finset V) ⊆ verts X := F18.JoinApi.face_subset_verts X hX _ hvu
  have himg : ({v} ∪ a : Finset V).image T = {T v} ∪ a := by
    rw [Finset.image_union, Finset.image_singleton, haT]
  have h3 : ({T v} ∪ a : Finset V) ∈ X := by
    rw [← himg]
    exact (hT.2 _ hsub).1 hvu
  have h4 : ({T v} : Finset V) ∈ link X a :=
    (F1.Sphere.mem_link X a {T v}).2 ⟨(F18.JoinApi.mem_verts_iff X (T v)).1 hTvX,
      Finset.disjoint_singleton_left.2 hTva, h3⟩
  exact (F18.JoinApi.mem_verts_iff _ (T v)).2 h4

/-- every element of
the vertex subtype is a vertex of `resV X`, `Subtype.val` maps `verts (resV X)` bijectively onto `verts X`, and a
set `t` of vertices of `resV X` is a face iff `t.image Subtype.val` is a face of `X`. -/
theorem vmap_resV (X : Finset (Finset V)) (hX : IsComplex X) :
    (∀ u : {v // v ∈ verts X}, u ∈ verts (resV X)) ∧
      Set.BijOn (Subtype.val : {v // v ∈ verts X} → V) ↑(verts (resV X)) ↑(verts X) ∧
        ∀ t ⊆ verts (resV X), t ∈ resV X ↔ t.image Subtype.val ∈ X := by
  have hall : ∀ u : {v // v ∈ verts X}, u ∈ verts (resV X) := glue_resV_all X
  have hmem : ∀ t : Finset {v // v ∈ verts X}, t ∈ resV X ↔ t.image Subtype.val ∈ X :=
    glue_resV_mem_iff X hX
  have hbij : Set.BijOn (Subtype.val : {v // v ∈ verts X} → V) ↑(verts (resV X)) ↑(verts X) :=
    ⟨fun u _ => u.prop, fun u _ u' _ h => Subtype.ext h, fun w hw => ⟨⟨w, hw⟩, hall ⟨w, hw⟩, rfl⟩⟩
  exact ⟨hall, hbij, fun t _ => hmem t⟩

end Exports

end LinkIso

end F43
