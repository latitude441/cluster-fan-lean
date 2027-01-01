/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base046.Basic
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.JoinApi
public import Library.Base039.Main
public import Library.Base043.LinkIso

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

namespace Fam

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- `K_i[X]` is a complex. -/
theorem KS_isComplex {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : IsComplex (KS k) := by
  exact F39.kindSel_isComplex _ (memberK_isComplex _ _) _ _ _

/-- the family member on its vertex type
is a complex and `KX k ≅ K_i[X]` both ways. -/
theorem KX_spec {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) :
    IsComplex (KX k) ∧ SimpIso (KX k) (KS k) ∧ SimpIso (KS k) (KX k) := by
  exact resV_spec _ (KS_isComplex k)

/-- the faces of `K_i[X]` are the faces of
`K_i` all of whose atoms have a kind in `X`. -/
theorem mem_KS {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) (s : Finset (AtomOf (PVtx k.i.idx.pres))) :
    s ∈ KS k ↔ s ∈ memberK k.i.idx.pres k.i.idx.T ∧
      ∀ a ∈ s, ∃ x ∈ k.X, F39.HasKind k.i.idx.T (KE k) a.val x := by
  exact F39.mem_kindSel _ (memberK_isComplex _ _) _ _ _ s

/-- the rank is `rank P_i`. -/
theorem Kr_eq {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) : Kr k = rankP k.i.idx.pres := by
  rfl

/-- the link of a face `s` of `KX k` is
isomorphic to the link of the face `t = s.image Subtype.val` of `K_i[X]`, which has as many atoms. -/
theorem link_KX {𝒳 : Set (Set F39.Kind)} (k : KIdx 𝒳) (s : Finset (KV k)) (hs : s ∈ KX k) :
    ∃ t ∈ KS k, t.card = s.card ∧ SimpIso (link (KX k) s) (link (KS k) t) := by
  have hK : IsComplex (KS k) := KS_isComplex k
  have hX : IsComplex (KX k) := (KX_spec k).1
  obtain ⟨-, hbij, hface⟩ := F43.LinkIso.vmap_resV (KS k) hK
  have hsV : s ⊆ verts (KX k) := F18.JoinApi.face_subset_verts (KX k) hX s hs
  refine ⟨s.image Subtype.val, (hface s hsV).1 hs,
    Finset.card_image_of_injective _ Subtype.val_injective, ?_⟩
  exact F43.LinkIso.simpIso_link_of_vmap (KX k) (KS k) hX hK Subtype.val hbij hface s hs

theorem eigS_one {B W : Type} [Group W] (pres : ParaPres B W) (u : ∀ j, (pres.Q j).G)
    (δ : ∀ j, Equiv.Perm (pres.Q j).B) : eigS pres u δ (fun _ => 1) = F39.eigP pres u δ := by
  funext x ε
  show F39.eigP pres u δ x (1 * ε) = F39.eigP pres u δ x ε
  rw [one_mul]

end Exports

end Fam

end F46
