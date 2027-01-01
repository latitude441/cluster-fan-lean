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
public import Library.Base039.Shared
public import Library.Base043.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

namespace JoinSel

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- `joinFace s t ⊆ joinFace S S'` iff `s ⊆ S` and `t ⊆ S'` (no hypothesis). -/
theorem joinFace_subset_iff {V V' : Type*} (s S : Finset V) (t S' : Finset V') :
    joinFace s t ⊆ joinFace S S' ↔ s ⊆ S ∧ t ⊆ S' := by
  unfold F16.joinFace
  rw [Finset.map_subset_map]
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Finset.inl_mem_disjSum.1 (h (Finset.inl_mem_disjSum.2 ha))
    · exact Finset.inr_mem_disjSum.1 (h (Finset.inr_mem_disjSum.2 hb))
  · rintro ⟨h1, h2⟩
    exact Finset.disjSum_mono h1 h2

section Exports

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- no
hypothesis. -/
theorem induced_join (K : Finset (Finset V)) (L : Finset (Finset V')) (S : Finset V) (S' : Finset V') :
    induced (join K L) (joinFace S S') = join (induced K S) (induced L S') := by
  ext u
  rw [F39.Shared.mem_induced]
  unfold F16.join
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, F39.Shared.mem_induced]
  constructor
  · rintro ⟨⟨s, t, ⟨hs, ht⟩, rfl⟩, hsub⟩
    have hst := (joinFace_subset_iff s S t S').1 hsub
    exact ⟨s, t, ⟨⟨hs, hst.1⟩, ⟨ht, hst.2⟩⟩, rfl⟩
  · rintro ⟨s, t, ⟨⟨hs, hsS⟩, ⟨ht, htS⟩⟩, rfl⟩
    exact ⟨⟨s, t, ⟨hs, ht⟩, rfl⟩, (joinFace_subset_iff s S t S').2 ⟨hsS, htS⟩⟩

theorem kindSel_orbit_join {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v)
    (E : PVtx pres → ℝ → Prop) (X : Set F39.Kind) (A : Finset (AtomOf (PVtx pres)))
    (hA : A ⊆ verts (memberK pres T)) :
    A ∈ F39.kindSel (memberK pres T) T E X ↔
      ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ F39.kindSel (orbPart pres T π j) T E X := by
  obtain ⟨h1, h2⟩ := F18.memberK_orbit_join pres T π g2 hT hA0 hA2
  have h2A := h2 A hA
  rw [F39.Shared.mem_kindSel_iff]
  constructor
  · rintro ⟨hAK, hk⟩
    have hparts := h2A.1 hAK
    intro j
    rw [F39.Shared.mem_kindSel_iff]
    refine ⟨?_, ?_⟩
    · convert hparts j using 2
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨?_, (hk a ha.1).2⟩
      rw [F39.Shared.mem_verts_iff]
      unfold F18.orbPart
      rw [Finset.mem_filter]
      refine ⟨F39.Shared.mem_verts_iff.1 (hA ha.1), ?_⟩
      intro b hb
      rw [Finset.mem_singleton] at hb
      subst hb
      exact ha.2
  · intro hj
    have hAK : A ∈ memberK pres T := by
      refine h2A.2 (fun j => ?_)
      have hj1 := ((F39.Shared.mem_kindSel_iff _ _ _ _ _).1 (hj j)).1
      convert hj1 using 2
    refine ⟨hAK, fun a ha => ⟨hA ha, ?_⟩⟩
    obtain ⟨j, hjj⟩ := h1 a.val (F43.atom_of_mem_verts_memberK pres T a (hA ha))
    have haj : a ∈ A.filter (fun a => fibIdx a.val ⊆ {j, π j}) := Finset.mem_filter.2 ⟨ha, hjj⟩
    exact (((F39.Shared.mem_kindSel_iff _ _ _ _ _).1 (hj j)).2 a haj).2

end Exports

end JoinSel

end F46
