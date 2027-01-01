/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base043.Basic
public import Library.Base043.OneStep
public import Library.Base043.LinkIso
public import Library.Base001.Sphere
public import Library.Base016.Glue
public import Library.Base016.Main
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F43

namespace StepZero

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- named hypothesis `hOne`: -/
theorem pj_memberK (hOne : OneAtom) (Wc : CoxFactor) :
    ∀ (n : ℕ) (i : AIdxW Wc.cs Wc.chi) (S : Finset (AtomOf (PVtx i.pres))), S.card = n →
      S ∈ memberK i.pres i.T →
        ∃ j : AIdxW Wc.cs Wc.chi, rankP j.pres + (S.biUnion AtomOf.val).card = rankP i.pres ∧
          SimpIso (link (memberK i.pres i.T) S) (memberK j.pres j.T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i S hn hS
    rcases S.eq_empty_or_nonempty with h0 | ⟨Ao, hAo⟩
    · subst h0
      refine ⟨i, by simp, ?_⟩
      rw [F1.Sphere.link_empty]
      exact F16.Glue.simpIso_refl _ (F18.memberK_isComplex i.pres i.T)
    · obtain ⟨j1, S1, hS1, hlt, hrk, hiso⟩ := OneStep.pj_step hOne Wc i S hS Ao hAo
      obtain ⟨j, hrkj, hisoj⟩ := ih S1.card (lt_of_lt_of_eq hlt hn) j1 S1 rfl hS1
      exact ⟨j, by omega, F16.Glue.simpIso_trans _ _ _ hiso hisoj⟩

theorem pj_of (hOne : OneAtom) : PJ := by
  intro Wc i s hs hne
  have hX : IsComplex (memberK i.pres i.T) := F18.memberK_isComplex i.pres i.T
  obtain ⟨hall, hbij, hface⟩ := LinkIso.vmap_resV (memberK i.pres i.T) hX
  have hsv : s ⊆ verts (resV (memberK i.pres i.T)) := fun u _ => hall u
  have hS : s.image Subtype.val ∈ memberK i.pres i.T := (hface s hsv).1 hs
  obtain ⟨j, hrk, hiso⟩ := pj_memberK hOne Wc _ i (s.image Subtype.val) rfl hS
  refine ⟨j, ?_, ?_⟩
  · rw [Finset.image_biUnion] at hrk
    exact hrk
  · have h1 : SimpIso (link (memberKf i.pres i.T) s) (link (memberK i.pres i.T) (s.image Subtype.val)) :=
      LinkIso.simpIso_link_of_vmap (resV (memberK i.pres i.T)) (memberK i.pres i.T)
        (F18.memberKf_spec i.pres i.T).1 hX Subtype.val hbij hface s hs
    exact F16.Glue.simpIso_trans _ _ _ h1
      (F16.Glue.simpIso_trans _ _ _ hiso (F18.memberKf_spec j.pres j.T).2.2)

end Exports

end StepZero

end F43
