/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base067.Fix
public import Library.Base067.TSimp
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base050.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F67.Conv

open F1 F16 F18 F65

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem conv_transport {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP' : IsParaPres cs χ σ' pres')
    (a : Finset (PVtx pres)) (Φ : PVtx pres' → PVtx pres) (y : ∀ k, (pres.Q k).G)
    (hbij : Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)))
    (hface : ∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) a)
    (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
      ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a)
    (hequiv : ∀ g g', a.image (pact pres g) = a → pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y →
      ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact pres g (Φ v))
    [Nonempty (PVtx pres')] :
    Set.MapsTo (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      Set.MapsTo Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) a)) ∧
      Set.InvOn Φ (Function.invFunOn Φ ↑(verts (cpfP pres'))) ↑(verts (link (cpfP pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ s ⊆ verts (link (cpfP pres) a), s ∈ link (cpfP pres) a ↔
        s.image (Function.invFunOn Φ ↑(verts (cpfP pres'))) ∈ cpfP pres') ∧
      (∀ u : W, u ∈ stabF cs σ' ↔
        ∃ g : ∀ j, (pres.Q j).G, pelt pres g = pelt pres y * u * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a) ∧
      ∀ (g : ∀ j, (pres.Q j).G) (g' : ∀ k, (pres'.Q k).G), pelt pres g = pelt pres y * pelt pres' g' * (pelt pres y)⁻¹ →
        a.image (pact pres g) = a →
          ∀ v ∈ verts (link (cpfP pres) a),
            Function.invFunOn Φ ↑(verts (cpfP pres')) (pact pres g v) =
              pact pres' g' (Function.invFunOn Φ ↑(verts (cpfP pres')) v) := by

  obtain ⟨hΨ, hΦ, hinv, hface'⟩ := F67.TSimp.conv_basic pres pres' a Φ hbij hface
  refine ⟨hΨ, hΦ, hinv, hface', fun u => ?_, ?_⟩
  ·
    have hr := (F18.pelt_injective_range cs χ σ' pres' hP').2
    refine Iff.trans ?_ (hstab u)
    constructor
    · intro hu
      rw [hr]
      exact hu
    · intro hu
      rw [hr] at hu
      exact hu
  · -- clause 6: `hequiv` read backwards through `Ψ` (the `Ψ`-side by the InvOn and `pact` keeping vertices)
    intro g g' hg hga v hv
    have hg' : pelt pres' g' = (pelt pres y)⁻¹ * pelt pres g * pelt pres y := by
      rw [hg]
      group
    have hw : Function.invFunOn Φ ↑(verts (cpfP pres')) v ∈ verts (cpfP pres') := hΨ hv
    have h1 := hequiv g g' hga hg' _ hw
    rw [hinv.1 hv] at h1
    rw [← h1]
    exact hinv.2 (F50.Common.pact_mem_verts pres' g' _ hw)

theorem nonempty_sigma' {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (σ σ' : Finset (CPFVtx B)) (pres pres' : ParaPres B W) (hP : IsParaPres cs χ σ pres)
    (hP' : IsParaPres cs χ σ' pres') (a : Finset (PVtx pres)) (ha : a ∈ cpfP pres) (hane : a.Nonempty)
    (y : ∀ k, (pres.Q k).G)
    (hstab : ∀ w : W, w ∈ Set.range (pelt pres') ↔
      ∃ g, pelt pres g = pelt pres y * w * (pelt pres y)⁻¹ ∧ a.image (pact pres g) = a) :
    σ'.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne

  have hrange : Set.range (pelt pres') = Set.univ := by
    rw [(F18.pelt_injective_range cs χ ∅ pres' hP').2, F18.stabF_empty, Subgroup.coe_top]
  -- a vertex `(j, v)` of the nonempty face `a`
  obtain ⟨x, hx⟩ := hane
  obtain ⟨j, v⟩ := x
  -- the Coxeter element `c` of the factor `j`, conjugated back by `y`, lies in the range of `pelt pres'`
  have hmem : (pelt pres y)⁻¹ * pres.iota j ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false) *
      pelt pres y ∈ Set.range (pelt pres') := by
    rw [hrange]
    exact Set.mem_univ _
  -- so some tuple `g` with `pelt pres g = ι_j(c)` keeps `a`; `pelt pres` is injective: `g = mulSingle j c`
  obtain ⟨g, hg, hga⟩ := (hstab _).mp hmem
  have hgeq : g = Pi.mulSingle j ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false) := by
    apply (F18.pelt_injective_range cs χ σ pres hP).1
    rw [hg, F50.Common.pelt_mulSingle cs χ σ pres hP j]
    group
  subst hgeq
  -- `c.(j, v) = (j, c v)` lies in `a`
  have hx' : pact pres (Pi.mulSingle j ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false))
      (toLex ⟨j, v⟩) ∈ a := by
    rw [← hga]
    exact Finset.mem_image_of_mem _ hx
  rw [F50.Common.pact_mk, Pi.mulSingle_eq_same] at hx'

  obtain ⟨t, ht, hat⟩ :=
    (F18.mem_joinF_iff (fun i => cpf (pres.Q i).cs (pres.Q i).chi) a).mp ha j
  have hvt : v ∈ t := (hat v).mp hx
  have hcvt : act (pres.Q j).cs ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false) v ∈ t :=
    (hat _).mp hx'

  have heq : act (pres.Q j).cs ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false) v = v :=
    F16.cpf_root_injOn (pres.Q j).cs (pres.Q j).chi t ht _ hcvt v hvt rfl
  -- against FIX (a): `c` moves every vertex of `CPF(P_j)`
  have hvv : v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi) :=
    (F50.Common.mem_verts_cpfP pres j v).mp (F18.cpfP_face_subset_verts pres a ha hx)
  exact F67.Fix.act_cox_ne (pres.Q j) v hvv heq

end F67.Conv
