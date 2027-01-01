/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base065.PVtxApi
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Old

/-- `j.adm`'s `IsSimpAut` keeps `j.T` on
the vertices. -/
theorem old_of_rev_data {Wc : CoxFactor} (i j : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres))
    (Φ : PVtx j.pres → PVtx i.pres) (hrk : rankP j.pres + a.card = rankP i.pres)
    (hbij : Set.BijOn Φ ↑(verts (cpfP j.pres)) ↑(verts (link (cpfP i.pres) a)))
    (hface : ∀ t ⊆ verts (cpfP j.pres), t ∈ cpfP j.pres ↔ t.image Φ ∈ link (cpfP i.pres) a)
    (heq : ∀ u ∈ verts (cpfP j.pres), Φ (j.T u) = i.T (Φ u)) (hpos : 1 ≤ rankP j.pres) :
    ∃ Ψ : PVtx i.pres → PVtx j.pres,
      rankP j.pres + a.card = rankP i.pres ∧
        Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP j.pres)) ∧
        (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP j.pres) ∧
        ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (i.T v) = j.T (Ψ v) := by
  haveI := PVtxApi.nonempty_pvtx_of_rankP_pos j.pres hpos
  have hinv := hbij.invOn_invFunOn
  have hbij' := hbij.symm hinv.symm
  refine ⟨Function.invFunOn Φ ↑(verts (cpfP j.pres)), hrk, hbij', ?_, ?_⟩
  · intro t ht
    have hts : t.image (Function.invFunOn Φ ↑(verts (cpfP j.pres))) ⊆ verts (cpfP j.pres) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_coe.1 (hbij'.mapsTo (Finset.mem_coe.2 (ht hv)))
    have hback : (t.image (Function.invFunOn Φ ↑(verts (cpfP j.pres)))).image Φ = t := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := t)]
      exact Finset.image_congr fun v hv => hinv.2 (Finset.mem_coe.2 (ht (Finset.mem_coe.1 hv)))
    rw [hface _ hts, hback]
  · intro v hv
    have hu : Function.invFunOn Φ ↑(verts (cpfP j.pres)) v ∈ verts (cpfP j.pres) :=
      Finset.mem_coe.1 (hbij'.mapsTo (Finset.mem_coe.2 hv))
    have hΦu : Φ (Function.invFunOn Φ ↑(verts (cpfP j.pres)) v) = v := hinv.2 (Finset.mem_coe.2 hv)
    have hTu : j.T (Function.invFunOn Φ ↑(verts (cpfP j.pres)) v) ∈ verts (cpfP j.pres) :=
      Finset.mem_coe.1 (j.adm.2.1.1.mapsTo (Finset.mem_coe.2 hu))
    calc Function.invFunOn Φ ↑(verts (cpfP j.pres)) (i.T v)
        = Function.invFunOn Φ ↑(verts (cpfP j.pres)) (i.T (Φ (Function.invFunOn Φ ↑(verts (cpfP j.pres)) v))) := by
          rw [hΦu]
      _ = Function.invFunOn Φ ↑(verts (cpfP j.pres)) (Φ (j.T (Function.invFunOn Φ ↑(verts (cpfP j.pres)) v))) := by
          rw [heq _ hu]
      _ = j.T (Function.invFunOn Φ ↑(verts (cpfP j.pres)) v) := hinv.1 (Finset.mem_coe.2 hTu)

/--  Proof to port: then `hOne` and `test_ii`. -/
theorem oneAtom_of_oneAtomR_of_card_lt (hOne : OneAtomR) :
    ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)), a ∈ atoms (cpfP i.pres) i.T →
      a.card < rankP i.pres →
      ∃ (j : AIdxW Wc.cs Wc.chi) (Ψ : PVtx i.pres → PVtx j.pres),
        rankP j.pres + a.card = rankP i.pres ∧
          Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP j.pres)) ∧
          (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP j.pres) ∧
          ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (i.T v) = j.T (Ψ v) := by
  intro Wc i a ha hlt
  obtain ⟨j, Φ, hrk, hb, hf, he⟩ := hOne Wc i a ha
  obtain ⟨Ψ, h⟩ := old_of_rev_data i j a Φ hrk hb hf he (by omega)
  exact ⟨j, Ψ, h⟩

end Old

end F65
