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
public import Library.Base043.Shared
public import Library.Base043.Transport

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F46

namespace Trans

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

/-- (b) The vertices of `K[X]` are the vertices of `K` having some kind in `X` (no hypothesis). -/
theorem mem_verts_kindSel {V : Type*} [LinearOrder V] (K : Finset (Finset (AtomOf V))) (T : V → V)
    (E : V → ℝ → Prop) (X : Set F39.Kind) (a : AtomOf V) :
    a ∈ verts (F39.kindSel K T E X) ↔ a ∈ verts K ∧ ∃ k ∈ X, F39.HasKind T E a.val k := by
  rw [F39.Shared.mem_verts_iff, F39.Shared.mem_kindSel_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h a (Finset.mem_singleton_self a)
  · rintro ⟨h1, h2⟩
    refine ⟨F39.Shared.mem_verts_iff.1 h1, fun b hb => ?_⟩
    rw [Finset.mem_singleton] at hb
    rw [hb]
    exact ⟨h1, h2⟩

theorem kind_iff {V V' : Type*} [LinearOrder V] [LinearOrder V'] (Y : Finset (Finset V))
    (Y' : Finset (Finset V')) (T : V → V) (T' : V' → V') (Ψ : V → V') (E : V → ℝ → Prop)
    (E' : V' → ℝ → Prop) (hY : IsComplex Y) (hY' : IsComplex Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v))
    (hE : ∀ v ∈ verts Y, T v = v → ∀ ε : ℝ, E' (Ψ v) ε ↔ E v ε)
    (hB : Set.BijOn (F43.Shared.amap Ψ) ↑(verts (orbitC Y T)) ↑(verts (orbitC Y' T')))
    (hC : ∀ p ∈ verts (orbitC Y T), (F43.Shared.amap Ψ p).val.card = p.val.card)
    (a : AtomOf V) (ha : a ∈ verts (orbitC Y T)) (x : F39.Kind) :
    F39.HasKind T E a.val x ↔ F39.HasKind T' E' (F43.Shared.amap Ψ a).val x := by
  have hα : a.val ∈ atoms Y T := (F18.JoinApi.mem_verts_orbitC_iff Y T a).1 ha
  have hα' : (F43.Shared.amap Ψ a).val ∈ atoms Y' T' :=
    (F18.JoinApi.mem_verts_orbitC_iff Y' T' (F43.Shared.amap Ψ a)).1 (hB.mapsTo ha)
  have hk := F39.hasKind_atom Y hY T E a.val hα
  have hk' := F39.hasKind_atom Y' hY' T' E' (F43.Shared.amap Ψ a).val hα'
  have haY : a.val ∈ Y := (F16.atoms_spec Y T a.val hα).1
  have hinv : a.val.image T = a.val := (F16.atoms_spec Y T a.val hα).2.2
  have hval : (F43.Shared.amap Ψ a).val = a.val.image Ψ := F43.Shared.amap_val Ψ a
  -- the one-vertex atoms on both sides, with the eigen datum read at the sign `ε`
  have hsing : ∀ ε : ℝ, (∃ v, a.val = {v} ∧ T v = v ∧ E v ε) ↔
      ∃ v', (F43.Shared.amap Ψ a).val = {v'} ∧ T' v' = v' ∧ E' v' ε := by
    intro ε
    constructor
    · rintro ⟨v, hv, hTv, hEv⟩
      have hvY : v ∈ verts Y :=
        F39.Shared.mem_verts_of_mem hY haY (by rw [hv]; exact Finset.mem_singleton_self v)
      refine ⟨Ψ v, ?_, ?_, (hE v hvY hTv ε).2 hEv⟩
      · rw [hval, hv, Finset.image_singleton]
      · rw [← hT v hvY, hTv]
    · rintro ⟨v', hv', -, hEv'⟩
      have hcard : a.val.card = 1 := by
        rw [← hC a ha, hv', Finset.card_singleton]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
      have hvY : v ∈ verts Y :=
        F39.Shared.mem_verts_of_mem hY haY (by rw [hv]; exact Finset.mem_singleton_self v)
      have hTv : T v = v := by
        rw [hv, Finset.image_singleton] at hinv
        exact Finset.singleton_inj.1 hinv
      have hΨv : Ψ v = v' := by
        rw [hval, hv, Finset.image_singleton] at hv'
        exact Finset.singleton_inj.1 hv'
      refine ⟨v, hv, hTv, ?_⟩
      rw [← hΨv] at hEv'
      exact (hE v hvY hTv ε).1 hEv'
  cases x with
  | A => exact hk.2.1.trans ((hsing 1).trans hk'.2.1.symm)
  | B => exact hk.2.2.trans ((hsing (-1)).trans hk'.2.2.symm)
  | C => rw [hk.1, hk'.1, hC a ha]

end Internal

section Exports

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem kindSel_transport (Y : Finset (Finset V)) (Y' : Finset (Finset V')) (T : V → V) (T' : V' → V')
    (Ψ : V → V') (E : V → ℝ → Prop) (E' : V' → ℝ → Prop) (hY : IsComplex Y) (hY' : IsComplex Y')
    (hTm : Set.MapsTo T ↑(verts Y) ↑(verts Y))
    (hbij : Set.BijOn Ψ ↑(verts Y) ↑(verts Y'))
    (hface : ∀ t ⊆ verts Y, t ∈ Y ↔ t.image Ψ ∈ Y')
    (hT : ∀ v ∈ verts Y, Ψ (T v) = T' (Ψ v))
    (hE : ∀ v ∈ verts Y, T v = v → ∀ ε : ℝ, E' (Ψ v) ε ↔ E v ε) (X : Set F39.Kind) :
    SimpIso (F39.kindSel (orbitC Y T) T E X) (F39.kindSel (orbitC Y' T') T' E' X) := by
  have hK : IsComplex (orbitC Y T) := F16.orbitC_isComplex Y T hY
  have hK' : IsComplex (orbitC Y' T') := F16.orbitC_isComplex Y' T' hY'

  obtain ⟨hB, hF, hC⟩ := F43.Transport.vmap_orbitC Y Y' T T' Ψ hY hY' hTm hbij hface hT
  -- (a) the kinds are carried along it
  have hkind := kind_iff Y Y' T T' Ψ E E' hY hY' hT hE hB hC
  have hsub : ∀ a ∈ verts (F39.kindSel (orbitC Y T) T E X), a ∈ verts (orbitC Y T) :=
    fun a ha => ((mem_verts_kindSel (orbitC Y T) T E X a).1 ha).1
  -- (c) the atom map restricts to a bijection of the vertices of the selections
  have hBij : Set.BijOn (F43.Shared.amap Ψ) ↑(verts (F39.kindSel (orbitC Y T) T E X))
      ↑(verts (F39.kindSel (orbitC Y' T') T' E' X)) := by
    refine ⟨fun a ha => ?_, hB.injOn.mono (fun a ha => hsub a ha), fun b hb => ?_⟩
    · obtain ⟨haK, x, hx, hax⟩ := (mem_verts_kindSel (orbitC Y T) T E X a).1 ha
      exact (mem_verts_kindSel (orbitC Y' T') T' E' X (F43.Shared.amap Ψ a)).2
        ⟨hB.mapsTo haK, x, hx, (hkind a haK x).1 hax⟩
    · obtain ⟨hbK, x, hx, hbx⟩ := (mem_verts_kindSel (orbitC Y' T') T' E' X b).1 hb
      obtain ⟨a, haK, rfl⟩ := hB.surjOn hbK
      exact ⟨a, (mem_verts_kindSel (orbitC Y T) T E X a).2 ⟨haK, x, hx, (hkind a haK x).2 hbx⟩, rfl⟩
  -- (d) faces both ways
  have hFace : ∀ t ⊆ verts (F39.kindSel (orbitC Y T) T E X),
      t ∈ F39.kindSel (orbitC Y T) T E X ↔
        t.image (F43.Shared.amap Ψ) ∈ F39.kindSel (orbitC Y' T') T' E' X := by
    intro t ht
    have htK : t ⊆ verts (orbitC Y T) := fun a ha => hsub a (ht ha)
    rw [F39.Shared.mem_kindSel_iff, F39.Shared.mem_kindSel_iff]
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨(hF t htK).1 h1, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact (mem_verts_kindSel (orbitC Y' T') T' E' X (F43.Shared.amap Ψ a)).1 (hBij.mapsTo (ht ha))
    · rintro ⟨h1, -⟩
      exact ⟨(hF t htK).2 h1, fun a ha => (mem_verts_kindSel (orbitC Y T) T E X a).1 (ht ha)⟩
  -- (e) the simplicial isomorphism of the vertex map
  exact F43.Shared.simpIso_of_vmap (F39.kindSel (orbitC Y T) T E X) (F39.kindSel (orbitC Y' T') T' E' X)
    (F39.kindSel_isComplex (orbitC Y T) hK T E X) (F39.kindSel_isComplex (orbitC Y' T') hK' T' E' X)
    (F43.Shared.amap Ψ) hBij hFace

end Exports

end Trans

end F46
