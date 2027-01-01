/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Basic
public import Library.Base018.Main
public import Library.Base050.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.TSimp

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem conv_basic {B W : Type} [Group W] (pres pres' : ParaPres B W) (a : Finset (PVtx pres))
    (Φ : PVtx pres' → PVtx pres) (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hface : ∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) a)
    [Nonempty (PVtx pres')] :
    Set.MapsTo (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      Set.MapsTo Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)) ∧
      Set.InvOn Φ (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ s ⊆ verts (link (cpfP pres) a), s ∈ link (cpfP pres) a ↔
        s.image (Function.invFunOn Φ ↑(verts (cpfP pres'))) ∈ cpfP pres') := by
  -- `Ψ` and `Φ` are mutually inverse on the vertex sets (Mathlib `Set.BijOn.invOn_invFunOn`, read backwards)
  have hinv : Set.InvOn Φ (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a))
      ↑(verts (cpfP pres')) := hbij.invOn_invFunOn.symm
  -- `Ψ` maps a vertex of `lk(a)` to its (unique) preimage, a vertex of `CPF(P')`
  have hΨ : Set.MapsTo (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a))
      ↑(verts (cpfP pres')) := fun x hx => Function.invFunOn_mem (hbij.surjOn hx)
  refine ⟨hΨ, hbij.mapsTo, hinv, fun s hs => ?_⟩
  -- the faces: apply `hface` to `t := Ψ(s)`, whose `Φ`-image is `s` again
  have hts : s.image (Function.invFunOn Φ ↑(verts (cpfP pres'))) ⊆ verts (cpfP pres') := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact hΨ (hs hz)
  have himg : (s.image (Function.invFunOn Φ ↑(verts (cpfP pres')))).image Φ = s := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := s)]
    exact Finset.image_congr (fun x hx => hinv.1 (hs hx))
  rw [hface _ hts, himg]

theorem isSimpAut_link {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hTa : a.image T = a) :
    IsSimpAut (link (cpfP pres) a) T := by

  refine F50.Opening.aux_link_isSimpAut (cpfP pres) T hT a (F18.cpfP_face_subset_verts pres a ha) ?_
  intro x
  have h := Finset.ext_iff.mp hTa x
  rwa [Finset.mem_image] at h

theorem tsimp_transport {B W : Type} [Group W] (pres pres' : ParaPres B W) (T : PVtx pres → PVtx pres)
    (hT : IsSimpAut (cpfP pres) T) (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hTa : a.image T = a)
    (Φ : PVtx pres' → PVtx pres) (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hface : ∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) a)
    [Nonempty (PVtx pres')] :
    IsSimpAut (cpfP pres') (fun x => Function.invFunOn Φ ↑(verts (cpfP pres')) (T (Φ x))) ∧
      ∀ u ∈ verts (cpfP pres'), Φ (Function.invFunOn Φ ↑(verts (cpfP pres')) (T (Φ u))) = T (Φ u) := by
  obtain ⟨hΨ, hΦ, hinv, hface'⟩ := conv_basic pres pres' a Φ hbij hface

  have hTL : IsSimpAut (link (cpfP pres) a) T := isSimpAut_link pres T hT a ha hTa
  refine ⟨F50.Transport.isSimpAut_conj (link (cpfP pres) a) (cpfP pres') T hTL
    (Function.invFunOn Φ ↑(verts (cpfP pres'))) Φ hΨ hΦ hinv hface' _ (fun x _ => rfl), ?_⟩
  -- `T(Φ u)` is a vertex of `lk(a)`, where `Φ ∘ Ψ = id`
  intro u hu
  exact hinv.1 (hTL.1.mapsTo (hΦ hu))

end F67.TSimp
