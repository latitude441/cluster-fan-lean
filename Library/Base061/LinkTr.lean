/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base001.Sphere
public import Library.Base043.Main
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace LinkTr

theorem link_empty {V : Type*} [LinearOrder V] (X : Finset (Finset V)) : link X ∅ = X :=
  F1.Sphere.link_empty X

theorem isComplex_link {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) (s : Finset V)
    (hs : s ∈ X) : IsComplex (link X s) :=
  F1.Sphere.isComplex_link X s hX hs

/-- links are carried by a vertex bijection with faces iff. -/
theorem link_transport {V V' : Type*} [LinearOrder V] [LinearOrder V'] (X : Finset (Finset V))
    (Y : Finset (Finset V')) (hX : IsComplex X) (hY : IsComplex Y) (Ψ : V → V')
    (hbij : Set.BijOn Ψ ↑(verts X) ↑(verts Y)) (hface : ∀ t ⊆ verts X, t ∈ X ↔ t.image Ψ ∈ Y)
    (s : Finset V) (hs : s ∈ X) :
    Set.BijOn Ψ ↑(verts (link X s)) ↑(verts (link Y (s.image Ψ))) ∧
      ∀ t ⊆ verts (link X s), t ∈ link X s ↔ t.image Ψ ∈ link Y (s.image Ψ) := by
  have hsub : ∀ u ∈ X, u ⊆ verts X := F18.JoinApi.face_subset_verts X hX
  have hsv : s ⊆ verts X := hsub s hs
  have hinj : Set.InjOn Ψ ↑(verts X) := hbij.injOn
  -- the key equivalence, for every set of vertices of `X`
  have key : ∀ t ⊆ verts X, t ∈ link X s ↔ t.image Ψ ∈ link Y (s.image Ψ) := by
    intro t ht
    have htsv : t ∪ s ⊆ verts X := Finset.union_subset ht hsv
    have hdisj : Disjoint t s ↔ Disjoint (t.image Ψ) (s.image Ψ) := by
      constructor
      · intro hd
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
        have : b = a := hinj (hsv hb) (ht ha) hab
        subst this
        exact Finset.disjoint_left.mp hd ha hb
      · intro hd
        rw [Finset.disjoint_left]
        intro a ha hb
        exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem Ψ ha) (Finset.mem_image_of_mem Ψ hb)
    rw [F1.Sphere.mem_link, F1.Sphere.mem_link, hface t ht, hdisj, hface (t ∪ s) htsv, Finset.image_union]
  have hlv : verts (link X s) ⊆ verts X := by
    intro v hv
    rw [F18.JoinApi.mem_verts_iff] at hv ⊢
    exact ((F1.Sphere.mem_link X s {v}).mp hv).1
  refine ⟨⟨?_, hinj.mono (fun x hx => hlv hx), ?_⟩, fun t ht => key t (ht.trans hlv)⟩
  · intro v hv
    have hv' : v ∈ verts (link X s) := hv
    have h1 : ({v} : Finset V) ∈ link X s := (F18.JoinApi.mem_verts_iff _ v).mp hv'
    have h2 := (key {v} (Finset.singleton_subset_iff.mpr (hlv hv'))).mp h1
    rw [Finset.image_singleton] at h2
    exact (F18.JoinApi.mem_verts_iff _ (Ψ v)).mpr h2
  · intro w hw
    have hw' : w ∈ verts (link Y (s.image Ψ)) := hw
    have h1 : ({w} : Finset V') ∈ link Y (s.image Ψ) := (F18.JoinApi.mem_verts_iff _ w).mp hw'
    have hwY : w ∈ verts Y := (F18.JoinApi.mem_verts_iff Y w).mpr ((F1.Sphere.mem_link Y _ {w}).mp h1).1
    obtain ⟨v, hvX, rfl⟩ := hbij.surjOn hwY
    have hvX' : v ∈ verts X := hvX
    have h2 : ({v} : Finset V).image Ψ ∈ link Y (s.image Ψ) := by rw [Finset.image_singleton]; exact h1
    have h3 := (key {v} (Finset.singleton_subset_iff.mpr hvX')).mpr h2
    exact ⟨v, (F18.JoinApi.mem_verts_iff _ v).mpr h3, rfl⟩

end LinkTr

end F61
