/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.Rem
public import Library.Base016.Main
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base053.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Kind

/-- one vertex per root in a face of `CPF(P)`, within one factor. -/
theorem root_inj {B W : Type} [Group W] (pres : ParaPres B W) (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres)
    (j : Fin pres.r) (p q : CPFVtx (pres.Q j).B) (hp : toLex (⟨j, p⟩ : Σ j, CPFVtx (pres.Q j).B) ∈ a)
    (hq : toLex (⟨j, q⟩ : Σ j, CPFVtx (pres.Q j).B) ∈ a) (hr : p.root = q.root) : p = q := by
  have h := (F45.Fibre.mem_joinF_iff_fib (fun j => cpf (pres.Q j).cs (pres.Q j).chi) a).1 ha j
  exact F16.cpf_root_injOn (pres.Q j).cs (pres.Q j).chi _ h p (F45.Fibre.mem_fib.2 hp) q
    (F45.Fibre.mem_fib.2 hq) hr

theorem atom_kind {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ : Finset (CPFVtx B)) (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (hT : IsV0Adm cs χ σ pres T)
    (a : Finset (PVtx pres)) (ha : a ∈ atoms (cpfP pres) T) :
    ∃ v ∈ a,
      (a = {v} ∧ T v = v ∧
          ∀ x ∈ verts (cpfP pres), (ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex v).1) ∨
        (a = {v, T v} ∧ T v ≠ v ∧ T (T v) = v ∧
          (∃ w : CPFVtx (pres.Q (ofLex v).1).B, T v = toLex ⟨(ofLex v).1, w⟩ ∧ w.root ≠ (ofLex v).2.root) ∧
          ∀ x ∈ verts (cpfP pres), (ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex v).1) ∨
        (a = {v, T v} ∧ T v ≠ v ∧ T (T v) = v ∧ (ofLex (T v)).1 ≠ (ofLex v).1 ∧
          ∀ x ∈ verts (cpfP pres), ((ofLex x).1 = (ofLex v).1 → (ofLex (T x)).1 = (ofLex (T v)).1) ∧
            ((ofLex x).1 = (ofLex (T v)).1 → (ofLex (T x)).1 = (ofLex v).1)) := by
  obtain ⟨hP, hAut, π, n, g2, hA0, -, hA2, -, -⟩ := hT
  have hX : IsComplex (cpfP pres) := F18.cpfP_isComplex pres
  obtain ⟨haY, hne, himg⟩ := F16.atoms_spec _ _ a ha
  have hmin : ∀ t ∈ cpfP pres, t ⊆ a → t.Nonempty → t.image T = t → t = a :=
    (F16.OrbitApi.mem_atoms_iff.1 ha).2.2.2
  have haV : a ⊆ verts (cpfP pres) := F18.JoinApi.face_subset_verts _ hX a haY
  have hTa : ∀ x ∈ a, T x ∈ a := by
    intro x hx
    rw [← himg]
    exact Finset.mem_image_of_mem T hx
  obtain ⟨v, hv⟩ := hne
  have hTT : ∀ x ∈ a, T (T x) = x := by
    intro x hx
    obtain ⟨j, p, rfl⟩ := F45.Fibre.exists_eq_toLex x
    have hxv := haV hx
    have hmem : toLex (⟨j, act (pres.Q j).cs (g2 j) p⟩ : Σ j, CPFVtx (pres.Q j).B) ∈ a := by
      rw [← F53.Shared.pact_toLex, ← hA2 _ hxv]
      exact hTa _ (hTa _ hx)
    have h := root_inj pres a haY j p _ hx hmem rfl
    rw [hA2 _ hxv, F53.Shared.pact_toLex]
    exact congrArg (fun q => toLex (⟨j, q⟩ : Σ j, CPFVtx (pres.Q j).B)) h.symm
  have hpair : ({v, T v} : Finset (PVtx pres)) = a := by
    refine hmin _ (hX.2 a haY _ ?_) ?_ ⟨v, Finset.mem_insert_self _ _⟩ ?_
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · rw [Finset.mem_singleton.1 hx]
        exact hTa v hv
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · rw [Finset.mem_singleton.1 hx]
        exact hTa v hv
    · rw [Finset.image_insert, Finset.image_singleton, hTT v hv, Finset.pair_comm]
  have hTv : T v ∈ a := hTa v hv
  refine ⟨v, hv, ?_⟩
  by_cases h1 : T v = v
  · left
    refine ⟨?_, h1, ?_⟩
    · rw [← hpair, h1]
      simp
    · intro x hx hxf
      have h0 := hA0 v (haV hv)
      rw [h1] at h0
      rw [hA0 x hx, hxf]
      exact h0.symm
  · right
    by_cases h2 : (ofLex (T v)).1 = (ofLex v).1
    · left
      refine ⟨hpair.symm, h1, hTT v hv, ?_, ?_⟩
      · obtain ⟨j, p, hvp⟩ := F45.Fibre.exists_eq_toLex v
        subst hvp
        obtain ⟨j', q, hvq⟩ := F45.Fibre.exists_eq_toLex (T (toLex (⟨j, p⟩ : Σ j, CPFVtx (pres.Q j).B)))
        have h2' := h2
        rw [hvq] at h2'
        simp only [ofLex_toLex] at h2'
        subst h2'
        refine ⟨q, hvq, ?_⟩
        intro hr
        apply h1
        have hq : toLex (⟨j', q⟩ : Σ j, CPFVtx (pres.Q j).B) ∈ a := hvq ▸ hTv
        have hr' : q.root = p.root := hr
        have := root_inj pres a haY j' q p hq hv hr'
        rw [hvq, this]
      · intro x hx hxf
        have h0 := hA0 v (haV hv)
        rw [hA0 x hx, hxf, ← h0]
        exact h2
    · right
      refine ⟨hpair.symm, h1, hTT v hv, h2, ?_⟩
      intro x hx
      refine ⟨fun hxf => ?_, fun hxf => ?_⟩
      · rw [hA0 x hx, hxf, ← hA0 v (haV hv)]
      · rw [hA0 x hx, hxf, ← hA0 _ (haV hTv), hTT v hv]

end Kind

end F61
