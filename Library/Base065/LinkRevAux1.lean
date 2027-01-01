/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base061.FLink
public import Library.Base061.Main
public import Library.Base061.MLink
public import Library.Base061.VStd
public import Library.Base061.VLink
public import Library.Base061.LinkTr
public import Library.Base061.Flat
public import Library.Base061.FrameApi
public import Library.Base061.MLinkAux1
public import Library.Base061.MLinkAux2
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base043.Main
public import Library.Base045.Main
public import Library.Base053.Shared
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace LinkRevAux1

open F61

namespace MLinkRev

section Vertex

variable {B W : Type} [Group W]

variable (pres : ParaPres B W) (τ : Finset (PVtx pres)) (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G)
  (Ψj : ∀ j, PVtx (pj j) → CPFVtx (pres.Q j).B)

/-- The vertex map `Φ := Φ' ∘ U` of the reversed form from `CPF` of the merged presentation onto the link of `τ`. -/
theorem vertex_side_rev (hτ : τ ∈ cpfP pres)
    (hbij : ∀ j, Set.BijOn (Ψj j) ↑(verts (cpfP (pj j))) ↑(verts (MLinkAux2.fibLink pres τ j)))
    (hface : ∀ j, ∀ s ⊆ verts (cpfP (pj j)), s ∈ cpfP (pj j) ↔ s.image (Ψj j) ∈ MLinkAux2.fibLink pres τ j)
    (heq : ∀ j (g : ∀ k, ((pj j).Q k).G), ∀ x ∈ verts (cpfP (pj j)),
      Ψj j (pact (pj j) g x) = act (pres.Q j).cs (pelt (pj j) g) (Ψj j x))
    {r' : ℕ} (ε : Fin r' ≃ Σ j, Fin (pj j).r)
    (U : PVtx (MLinkAux1.mergePres pres pj ε) → Σₗ j, PVtx (pj j))
    (hU1 : ∀ (m : Fin r') (x : CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B),
      U (toLex (⟨m, x⟩ : Σ m, CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B)) =
        toLex (⟨(ε m).1, toLex (⟨(ε m).2, x⟩ : Σ k, CPFVtx ((pj (ε m).1).Q k).B)⟩ : Σ j, PVtx (pj j)))
    (hU2 : Set.BijOn U ↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) ↑(verts (joinF fun j => cpfP (pj j))))
    (hU3 : ∀ t ⊆ verts (cpfP (MLinkAux1.mergePres pres pj ε)),
      t ∈ cpfP (MLinkAux1.mergePres pres pj ε) ↔ t.image U ∈ joinF fun j => cpfP (pj j)) :
    ∃ Φ : PVtx (MLinkAux1.mergePres pres pj ε) → PVtx pres,
      Set.BijOn Φ ↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) ↑(verts (link (cpfP pres) τ)) ∧
      (∀ t ⊆ verts (cpfP (MLinkAux1.mergePres pres pj ε)),
        t ∈ cpfP (MLinkAux1.mergePres pres pj ε) ↔ t.image Φ ∈ link (cpfP pres) τ) ∧
      ∀ (h : ∀ j k, ((pj j).Q k).G) (g : ∀ j, (pres.Q j).G), g = (fun j => pelt (pj j) (h j)) →
        ∀ x ∈ verts (cpfP (MLinkAux1.mergePres pres pj ε)),
          Φ (pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) x) = pact pres g (Φ x) := by
  classical
  have hXc : ∀ j, IsComplex (cpfP (pj j)) := fun j => F18.OptApi.cpfP_isComplex (pj j)
  have hYc := MLinkAux2.fibLink_isComplex pres τ hτ
  obtain ⟨hΦbij, hΦface, -⟩ := F45.joinF_map (fun j => cpfP (pj j)) (fun j => MLinkAux2.fibLink pres τ j)
    hXc hYc Ψj hbij hface
  have hmv := F45.Fibre.mem_verts_joinF_iff (fun j => cpfP (pj j)) hXc
  rw [MLinkAux2.link_eq_joinF pres τ]
  let Φ : (Σₗ j, PVtx (pj j)) → PVtx pres := fun x =>
    toLex (⟨(ofLex x).1, Ψj (ofLex x).1 (ofLex x).2⟩ : Σ j, CPFVtx (pres.Q j).B)
  refine ⟨fun y => Φ (U y), hΦbij.comp hU2, ?_, ?_⟩
  · intro t ht
    have h1 : t ∈ cpfP (MLinkAux1.mergePres pres pj ε) ↔ t.image U ∈ joinF fun j => cpfP (pj j) := hU3 t ht
    have h2 : t.image U ⊆ verts (joinF fun j => cpfP (pj j)) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact hU2.mapsTo (ht hy)
    have h3 := hΦface (t.image U) h2
    have h4 : (t.image U).image Φ = t.image (fun y => Φ (U y)) := Finset.image_image
    rw [h1, h3, h4]
  · intro h g hg x hx
    subst hg
    let D : (Σₗ j, PVtx (pj j)) → Σₗ j, PVtx (pj j) := fun z =>
      toLex (⟨(ofLex z).1, pact (pj (ofLex z).1) (h (ofLex z).1) (ofLex z).2⟩ : Σ j, PVtx (pj j))
    have hDU : ∀ y, U (pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) y) = D (U y) := by
      intro y
      obtain ⟨m, x, rfl⟩ := F45.Fibre.exists_eq_toLex y
      rw [F53.Shared.pact_toLex, hU1, hU1]
      rfl
    have hUx := hU2.mapsTo hx
    obtain ⟨j, w, hw⟩ := F45.Fibre.exists_eq_toLex (U x)
    have hwv : w ∈ verts (cpfP (pj j)) := by
      have := (hmv (U x)).1 hUx
      rw [hw] at this
      exact this
    show Φ (U (pact (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) x)) =
      pact pres (fun j => pelt (pj j) (h j)) (Φ (U x))
    rw [hDU, hw]
    show toLex (⟨j, Ψj j (pact (pj j) (h j) w)⟩ : Σ j, CPFVtx (pres.Q j).B) =
      toLex (⟨j, act (pres.Q j).cs (pelt (pj j) (h j)) (Ψj j w)⟩ : Σ j, CPFVtx (pres.Q j).B)
    rw [heq j (h j) w hwv]

end Vertex

/-- The core of the reversed `mlink`. -/
theorem mlink_rev_core {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres)
    (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) (Ψj : ∀ j, PVtx (pj j) → CPFVtx (pres.Q j).B)
    (hPj : ∀ j, IsParaPres (pres.Q j).cs (pres.Q j).chi (F45.Fibre.fib j τ) (pj j))
    (hrj : ∀ j, rankP (pj j) + (F45.Fibre.fib j τ).card = Fintype.card (pres.Q j).B)
    (hbij : ∀ j, Set.BijOn (Ψj j) ↑(verts (cpfP (pj j))) ↑(verts (MLinkAux2.fibLink pres τ j)))
    (hface : ∀ j, ∀ s ⊆ verts (cpfP (pj j)), s ∈ cpfP (pj j) ↔ s.image (Ψj j) ∈ MLinkAux2.fibLink pres τ j)
    (heq : ∀ j (g : ∀ k, ((pj j).Q k).G), ∀ x ∈ verts (cpfP (pj j)),
      Ψj j (pact (pj j) g x) = act (pres.Q j).cs (pelt (pj j) g) (Ψj j x))
    {r' : ℕ} (ε : Fin r' ≃ Σ j, Fin (pj j).r)
    (hPF : ∀ h : ∀ j k, ((pj j).Q k).G,
      pelt (MLinkAux1.mergePres pres pj ε) (fun m => h (ε m).1 (ε m).2) = pelt pres (fun j => pelt (pj j) (h j)))
    (U : PVtx (MLinkAux1.mergePres pres pj ε) → Σₗ j, PVtx (pj j))
    (hU1 : ∀ (m : Fin r') (x : CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B),
      U (toLex (⟨m, x⟩ : Σ m, CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B)) =
        toLex (⟨(ε m).1, toLex (⟨(ε m).2, x⟩ : Σ k, CPFVtx ((pj (ε m).1).Q k).B)⟩ : Σ j, PVtx (pj j)))
    (hU2 : Set.BijOn U ↑(verts (cpfP (MLinkAux1.mergePres pres pj ε))) ↑(verts (joinF fun j => cpfP (pj j))))
    (hU3 : ∀ t ⊆ verts (cpfP (MLinkAux1.mergePres pres pj ε)),
      t ∈ cpfP (MLinkAux1.mergePres pres pj ε) ↔ t.image U ∈ joinF fun j => cpfP (pj j)) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Φ : PVtx pres' → PVtx pres),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) τ) ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (cpfP pres'), Φ (pact pres' g' x) = pact pres g (Φ x) := by
  classical
  obtain ⟨Φ, hΦbij, hΦface, hΦeq⟩ :=
    vertex_side_rev pres τ pj Ψj hτ hbij hface heq ε U hU1 hU2 hU3
  let K : Finset B := Finset.univ.biUnion fun m : Fin r' =>
    Finset.univ.image ((MLinkAux1.mergePres pres pj ε).e m)
  have hK : (K : Set B) = ⋃ m, Set.range ((MLinkAux1.mergePres pres pj ε).e m) := by
    ext b
    simp [K, Set.mem_iUnion, Set.mem_range]
  obtain ⟨σ', hσ', hstab', -⟩ := F53.WtApi.face_of_parabolic cs χ (MLinkAux1.mergePres pres pj ε).y K
  have hP' : IsParaPres cs χ σ' (MLinkAux1.mergePres pres pj ε) := by
    unfold IsParaPres
    refine ⟨MLinkAux1.merge_gen cs χ σ pres hP _ pj hPj ε, MLinkAux1.merge_mat cs χ σ pres hP _ pj hPj ε,
      MLinkAux1.merge_col cs χ σ pres hP _ pj hPj ε, MLinkAux1.merge_inj cs χ σ pres hP _ pj hPj ε,
      MLinkAux1.merge_cross cs χ σ pres hP _ pj hPj ε, MLinkAux1.merge_iota cs χ σ pres hP _ pj hPj ε, ?_⟩
    rw [← hK]
    exact hstab'
  refine ⟨σ', MLinkAux1.mergePres pres pj ε, Φ, hσ', hP', ?_, hΦbij, hΦface, ?_, ?_⟩
  · have hrk : rankP pres = ∑ j, Fintype.card (pres.Q j).B := rfl
    rw [MLinkAux1.rankP_merge, FrameApi.card_eq_sum_fib pres τ, hrk, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hrj j
  · intro w
    constructor
    · rintro ⟨g', rfl⟩
      obtain ⟨h, rfl⟩ := MLinkAux1.exists_curry pres pj ε g'
      refine ⟨fun j => pelt (pj j) (h j), (hPF h).symm, ?_⟩
      rw [FrameApi.image_pact_eq_iff]
      intro j
      have hr := F53.Shared.range_pelt (pres.Q j).cs (pres.Q j).chi (F45.Fibre.fib j τ) (pj j) (hPj j)
      have hmem : pelt (pj j) (h j) ∈ Set.range (pelt (pj j)) := ⟨h j, rfl⟩
      rw [hr] at hmem
      exact hmem
    · rintro ⟨g, rfl, hg⟩
      have hg' := (FrameApi.image_pact_eq_iff pres τ g).1 hg
      have hex : ∀ j, ∃ hj : ∀ k, ((pj j).Q k).G, pelt (pj j) hj = g j := by
        intro j
        have hr := F53.Shared.range_pelt (pres.Q j).cs (pres.Q j).chi (F45.Fibre.fib j τ) (pj j) (hPj j)
        have hmem : g j ∈ Set.range (pelt (pj j)) := by
          rw [hr]
          exact hg' j
        exact hmem
      choose h hh using hex
      refine ⟨fun m => h (ε m).1 (ε m).2, ?_⟩
      rw [hPF h]
      congr 1
      funext j
      exact hh j
  · intro g g' hgτ hg' x hx
    obtain ⟨h, rfl⟩ := MLinkAux1.exists_curry pres pj ε g'
    have hgeq : g = fun j => pelt (pj j) (h j) := by
      apply F53.Shared.pelt_injective cs χ σ pres hP
      rw [← hg']
      exact hPF h
    exact hΦeq h g hgeq x hx

/-- The reversed `mlink`: `pres_link`'s conclusion with the vertex map reversed (`Φ : PVtx pres' → PVtx pres`), from the
factors' face links in the reversed form. -/
theorem mlink_rev {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres)
    (hIH : ∀ (j : Fin pres.r) (t : Finset (CPFVtx (pres.Q j).B)), t ∈ cpf (pres.Q j).cs (pres.Q j).chi →
      t.card ≤ τ.card →
      ∃ (pj : ParaPres (pres.Q j).B (pres.Q j).G) (Ψj : PVtx pj → CPFVtx (pres.Q j).B),
        IsParaPres (pres.Q j).cs (pres.Q j).chi t pj ∧ rankP pj + t.card = Fintype.card (pres.Q j).B ∧
        Set.BijOn Ψj ↑(verts (cpfP pj)) ↑(verts (link (cpf (pres.Q j).cs (pres.Q j).chi) t)) ∧
        (∀ s ⊆ verts (cpfP pj), s ∈ cpfP pj ↔ s.image Ψj ∈ link (cpf (pres.Q j).cs (pres.Q j).chi) t) ∧
        ∀ (g : ∀ k, (pj.Q k).G), ∀ x ∈ verts (cpfP pj),
          Ψj (pact pj g x) = act (pres.Q j).cs (pelt pj g) (Ψj x)) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Φ : PVtx pres' → PVtx pres),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) τ) ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (cpfP pres'), Φ (pact pres' g' x) = pact pres g (Φ x) := by
  have hτj := MLinkAux2.fib_mem pres τ hτ
  have hcard : ∀ j, (F45.Fibre.fib j τ).card ≤ τ.card := by
    intro j
    rw [FrameApi.card_eq_sum_fib pres τ]
    exact Finset.single_le_sum (f := fun j => (F45.Fibre.fib j τ).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  choose pj Ψj hPj hrj hbij hface heq using fun j => hIH j (F45.Fibre.fib j τ) (hτj j) (hcard j)
  obtain ⟨U, hU1, hU2, hU3⟩ := Flat.joinF_unflatten (V := fun j k => CPFVtx ((pj j).Q k).B)
    (fun j k => cpf ((pj j).Q k).cs ((pj j).Q k).chi)
    (fun j k => F16.cpf_isComplex ((pj j).Q k).cs ((pj j).Q k).chi) (MLinkAux1.flatE pres pj)
  exact mlink_rev_core cs χ σ pres hP τ hτ pj Ψj hPj hrj hbij hface heq (MLinkAux1.flatE pres pj)
    (fun h => MLinkAux1.pelt_merge pres pj h) U hU1 hU2 hU3

end MLinkRev

namespace PLinkRev

/-- The vertices of a link are vertices of the complex. -/
theorem verts_link_subset {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (s : Finset V) :
    verts (link X s) ⊆ verts X := by
  intro v hv
  rw [F18.JoinApi.mem_verts_iff] at hv ⊢
  exact ((F1.Sphere.mem_link X s {v}).mp hv).1

/-- A complex with no vertex is `{∅}`. -/
theorem eq_singleton_empty_of_verts_eq_empty {V : Type*} [LinearOrder V] (X : Finset (Finset V))
    (hX : IsComplex X) (h : verts X = ∅) : X = {∅} := by
  ext t
  rw [Finset.mem_singleton]
  constructor
  · intro ht
    have hsub := F18.JoinApi.face_subset_verts _ hX t ht
    rw [h] at hsub
    exact Finset.subset_empty.1 hsub
  · rintro rfl
    exact hX.1

/-- `{∅}` has no vertex. -/
theorem verts_singleton_empty {V : Type*} [LinearOrder V] : verts ({∅} : Finset (Finset V)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [F18.OptApi.mem_verts_iff_singleton, Finset.mem_singleton] at hx
  exact Finset.singleton_ne_empty _ hx

/-- A presentation with no factor has no vertex. -/
theorem isEmpty_pvtx_of_r_eq_zero {B W : Type} [Group W] (pres : ParaPres B W) (h : pres.r = 0) :
    IsEmpty (PVtx pres) :=
  ⟨fun x => by
    have := (ofLex x).1.2
    omega⟩

/-- A presentation of positive rank has a vertex type that is inhabited. -/
theorem nonempty_pvtx_of_rankP_pos {B W : Type} [Group W] (pres : ParaPres B W) (h : 0 < rankP pres) :
    Nonempty (PVtx pres) := by
  have hr : 0 < pres.r := by
    by_contra h0
    have hz : rankP pres = 0 := by
      unfold rankP
      exact Finset.sum_eq_zero fun j _ => absurd j.2 (by omega)
    omega
  exact ⟨toLex (⟨⟨0, hr⟩, ⟨0, 0⟩⟩ : Σ j, CPFVtx (pres.Q j).B)⟩

/-- The rank-one half of `VLink.vlink_conj`: the true rank-one content of the vertex link (`VStd.vlink_rank_one`: a
presentation with no factor and the link `{∅}`) is carried along a twisted-equivariant simplicial automorphism `φ` from
`v0 = φ v` back to `v` (the presentation as in `VLink.vlink_conj`: `y := u * y0`, `iota := conj u ∘ iota0`). -/
theorem vlink_conj_zero (Q : CoxFactor) (v v0 : CPFVtx Q.B) (u : Q.G) (φ : CPFVtx Q.B → CPFVtx Q.B)
    (hφ : IsSimpAut (cpf Q.cs Q.chi) φ) (hφv : φ v = v0)
    (hφeq : ∀ (w : Q.G), ∀ x ∈ verts (cpf Q.cs Q.chi), φ (act Q.cs w x) = act Q.cs (u⁻¹ * w * u) (φ x))
    (hv : v ∈ verts (cpf Q.cs Q.chi))
    (h0 : ∃ pres : ParaPres Q.B Q.G, IsParaPres Q.cs Q.chi {v0} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v0} = {∅}) :
    ∃ pres : ParaPres Q.B Q.G, IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v} = {∅} := by
  obtain ⟨pres0, hP, hrank, hr0, hl0⟩ := h0
  obtain ⟨hgen, hmat, hcol, hinj, hcross, hiota, hst⟩ := hP
  have hcx := F16.cpf_isComplex Q.cs Q.chi
  have hvX : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (F18.JoinApi.mem_verts_iff _ v).mp hv
  obtain ⟨hbijL, -⟩ :=
    LinkTr.link_transport (cpf Q.cs Q.chi) (cpf Q.cs Q.chi) hcx hcx φ hφ.1 hφ.2 {v} hvX
  have himg : ({v} : Finset (CPFVtx Q.B)).image φ = {v0} := by rw [Finset.image_singleton, hφv]
  rw [himg, hl0, verts_singleton_empty] at hbijL
  have hvl : verts (link (cpf Q.cs Q.chi) {v}) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have h : φ x ∈ (∅ : Finset (CPFVtx Q.B)) := hbijL.mapsTo hx
    exact Finset.notMem_empty _ h
  -- the stabiliser of `{v}` is the `u`-conjugate of the stabiliser of `{v0}` (as in `VLink.vlink_conj`)
  have hstab : ∀ w : Q.G, w ∈ stabF Q.cs {v} ↔ u⁻¹ * w * u ∈ stabF Q.cs {v0} := by
    intro w
    show ({v} : Finset (CPFVtx Q.B)).image (act Q.cs w) = {v} ↔
      ({v0} : Finset (CPFVtx Q.B)).image (act Q.cs (u⁻¹ * w * u)) = {v0}
    rw [Finset.image_singleton, Finset.image_singleton, Finset.singleton_inj, Finset.singleton_inj, ← hφv,
      ← hφeq w v hv]
    exact ⟨fun h => by rw [h], fun h => hφ.1.injOn (F18.OptApi.act_mem_verts _ _ w v hv) hv h⟩
  let pres : ParaPres Q.B Q.G :=
    { pres0 with
      y := u * pres0.y
      iota := fun k => (MulAut.conj u).toMonoidHom.comp (pres0.iota k) }
  refine ⟨pres, ⟨?_, hmat, hcol, hinj, hcross, ?_, ?_⟩, hrank, hr0,
    eq_singleton_empty_of_verts_eq_empty _ (LinkTr.isComplex_link _ hcx _ hvX) hvl⟩
  · intro j i
    show (MulAut.conj u) (pres0.iota j ((pres0.Q j).cs.simple i)) =
      (u * pres0.y) * Q.cs.simple (pres0.e j i) * (u * pres0.y)⁻¹
    rw [hgen, MulAut.conj_apply]
    group
  · intro j a b hab
    exact hiota j ((MulAut.conj u).injective hab)
  · ext w
    rw [hstab, hst]
    show (∃ x ∈ F16.parabolic Q.cs (⋃ j, Set.range (pres0.e j)), (MulAut.conj pres0.y) x = u⁻¹ * w * u) ↔
      ∃ x ∈ F16.parabolic Q.cs (⋃ j, Set.range (pres0.e j)), (MulAut.conj (u * pres0.y)) x = w
    simp only [MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      calc u * pres0.y * x * (u * pres0.y)⁻¹ = u * (pres0.y * x * pres0.y⁻¹) * u⁻¹ := by group
        _ = u * (u⁻¹ * w * u) * u⁻¹ := by rw [h]
        _ = w := by group
    · rintro ⟨x, hx, h⟩
      refine ⟨x, hx, ?_⟩
      rw [← h]
      group

theorem vlink_or (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ pres : ParaPres Q.B Q.G, IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      ((pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v} = {∅}) ∨
        ∃ Ψ : CPFVtx Q.B → PVtx pres,
          Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
          (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
          ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
            Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x)) := by
  obtain ⟨l, u, φ, hφ, hφv, hφeq⟩ := VLink.vlink_rot Q v hv
  by_cases h2 : 2 ≤ Fintype.card Q.B
  · obtain ⟨pres, Ψ, hP, hrk, hb, hf, he⟩ :=
      VLink.vlink_conj Q v _ u φ hφ hφv hφeq hv (VStd.vlink_std_of_two_le Q l _ rfl h2)
    exact ⟨pres, hP, hrk, Or.inr ⟨Ψ, hb, hf, he⟩⟩
  · have hpos : 0 < Fintype.card Q.B := by
      have := Q.irr.1
      exact Fintype.card_pos
    obtain ⟨pres, hP, hrk, hr, hl⟩ :=
      vlink_conj_zero Q v _ u φ hφ hφv hφeq hv (VStd.vlink_rank_one Q l _ rfl (by omega))
    exact ⟨pres, hP, hrk, Or.inl ⟨hr, hl⟩⟩

/-- the empty map when
`pres` has no factor, `Function.invFunOn Ψ` otherwise. -/
theorem rev_of_or (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) (pres : ParaPres Q.B Q.G)
    (hP : IsParaPres Q.cs Q.chi {v} pres)
    (h : (pres.r = 0 ∧ link (cpf Q.cs Q.chi) {v} = {∅}) ∨
        ∃ Ψ : CPFVtx Q.B → PVtx pres,
          Set.BijOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) ↑(verts (cpfP pres)) ∧
          (∀ t ⊆ verts (link (cpf Q.cs Q.chi) {v}), t ∈ link (cpf Q.cs Q.chi) {v} ↔ t.image Ψ ∈ cpfP pres) ∧
          ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (link (cpf Q.cs Q.chi) {v}),
            Ψ (act Q.cs (pelt pres g) x) = pact pres g (Ψ x)) :
    ∃ Φ : PVtx pres → CPFVtx Q.B,
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) {v})) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) {v}) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  rcases h with ⟨hr, hl⟩ | ⟨Ψ, hb, hf, he⟩
  · have hE : IsEmpty (PVtx pres) := isEmpty_pvtx_of_r_eq_zero pres hr
    refine ⟨fun _ => v, ?_, ?_, ?_⟩
    · have h1 : (↑(verts (cpfP pres)) : Set (PVtx pres)) = ∅ := Set.eq_empty_of_isEmpty _
      rw [h1, hl, verts_singleton_empty, Finset.coe_empty]
      exact Set.bijOn_empty _
    · intro s _
      have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
      subst hs
      rw [Finset.image_empty, hl]
      exact ⟨fun _ => Finset.mem_singleton_self _, fun _ => (F18.cpfP_isComplex pres).1⟩
    · intro g x _
      exact isEmptyElim x
  · have : Nonempty (CPFVtx Q.B) := ⟨v⟩
    have hinv := hb.invOn_invFunOn
    have hbΦ := hb.symm hinv.symm
    refine ⟨Function.invFunOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})), hbΦ, ?_, ?_⟩
    · intro s hs
      have hts : s.image (Function.invFunOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v}))) ⊆
          verts (link (cpf Q.cs Q.chi) {v}) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hbΦ.mapsTo (hs hx)
      have hback : (s.image (Function.invFunOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})))).image Ψ = s := by
        rw [Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := s)]
        apply Finset.image_congr
        intro x hx
        exact hinv.2 (hs hx)
      rw [hf _ hts, hback]
    · intro g x hx
      have hy : Function.invFunOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) x ∈
          verts (link (cpf Q.cs Q.chi) {v}) := hbΦ.mapsTo hx
      have hΨy : Ψ (Function.invFunOn Ψ ↑(verts (link (cpf Q.cs Q.chi) {v})) x) = x := hinv.2 hx
      have hvs : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (F18.OptApi.mem_verts_iff_singleton _ v).1 hv
      have hwv : act Q.cs (pelt pres g) v = v := by
        have hmem : pelt pres g ∈ (stabF Q.cs {v} : Set Q.G) := by
          rw [← F53.Shared.range_pelt Q.cs Q.chi {v} pres hP]
          exact ⟨g, rfl⟩
        exact (F18.mem_stabF_iff Q.cs Q.chi {v} hvs _).1 hmem v (Finset.mem_singleton_self v)
      have hz := FLink.act_verts_link Q v (pelt pres g) hwv _ hy
      have h1 := he g _ hy
      rw [hΨy] at h1
      rw [← h1]
      exact hinv.1 hz

/-- a presentation of `Stab_Q({v})` with the rank count and a vertex map
`Φ` from `CPF(pres)` onto `lk_{CPF(Q)}(v)` (vertex sets bijectively, faces iff, equivariant). -/
theorem vlink_rev (Q : CoxFactor) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi {v} pres ∧ rankP pres + 1 = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) {v})) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) {v}) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  obtain ⟨pres, hP, hrk, hor⟩ := vlink_or Q v hv
  obtain ⟨Φ, hb, hf, he⟩ := rev_of_or Q v hv pres hP hor
  exact ⟨pres, Φ, hP, hrk, hb, hf, he⟩

/-- **The face link in the reversed form, by strong induction on `|t|`** (the route of `FLink.face_link_aux` with every
vertex map reversed): for every face `t` of `CPF(Q)` a presentation of `Stab_Q(t)` with `rank + |t| = rank Q` and a vertex
map `Φ` from `CPF(pres)` onto `lk_{CPF(Q)}(t)`: vertex sets bijectively, faces iff, equivariant.  Facets included. -/
theorem face_link_rev_aux : ∀ (n : ℕ) (Q : CoxFactor) (t : Finset (CPFVtx Q.B)), t ∈ cpf Q.cs Q.chi → t.card = n →
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) t)) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) t) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q t ht hn
  rcases t.eq_empty_or_nonempty with rfl | ⟨v, hvt⟩
  · -- the empty face: the target presentation, `Φ = tgtEquiv⁻¹`
    refine ⟨targetPres Q.cs Q.chi Q.irr, (OptApi.tgtEquiv Q.cs Q.chi Q.irr).symm,
      F18.isParaPres_target Q.cs Q.chi Q.irr, ?_, ?_, ?_, ?_⟩
    · show (∑ _j : Fin 1, Fintype.card Q.B) + (∅ : Finset (CPFVtx Q.B)).card = _
      simp
    · rw [LinkTr.link_empty]
      refine ⟨fun x hx => ?_, fun x _ y _ h => (OptApi.tgtEquiv Q.cs Q.chi Q.irr).symm.injective h,
        fun y hy => ?_⟩
      · have h : OptApi.tgtEquiv Q.cs Q.chi Q.irr ((OptApi.tgtEquiv Q.cs Q.chi Q.irr).symm x) ∈
            verts (cpfP (targetPres Q.cs Q.chi Q.irr)) := by
          rw [Equiv.apply_symm_apply]
          exact hx
        exact (OptApi.tgt_mem_verts_iff Q.cs Q.chi Q.irr _).1 h
      · exact ⟨OptApi.tgtEquiv Q.cs Q.chi Q.irr y, (OptApi.tgt_mem_verts_iff Q.cs Q.chi Q.irr y).2 hy,
          Equiv.symm_apply_apply _ _⟩
    · intro s _
      rw [LinkTr.link_empty]
      have h := OptApi.map_tgt_mem_cpfP_iff Q.cs Q.chi Q.irr (s.image (OptApi.tgtEquiv Q.cs Q.chi Q.irr).symm)
      have hs : (s.image (OptApi.tgtEquiv Q.cs Q.chi Q.irr).symm).map
          (OptApi.tgtEquiv Q.cs Q.chi Q.irr).toEmbedding = s := by
        ext x
        simp
      rw [hs] at h
      exact h
    · intro g x _
      rw [OptApi.pelt_target]
      apply (OptApi.tgtEquiv Q.cs Q.chi Q.irr).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨y, rfl⟩ := (OptApi.tgtEquiv Q.cs Q.chi Q.irr).surjective x
      rw [Equiv.symm_apply_apply]
      rfl
  · -- a nonempty face: peel off the vertex `v`
    have hX := F16.cpf_isComplex Q.cs Q.chi
    have hvv : v ∈ verts (cpf Q.cs Q.chi) := F16.cpf_face_subset_verts Q.cs Q.chi t ht hvt
    have hvs : ({v} : Finset (CPFVtx Q.B)) ∈ cpf Q.cs Q.chi := (OptApi.mem_verts_iff_singleton _ v).1 hvv
    obtain ⟨pv, Φv, hPv, hrkv, hbv, hfv, heqv⟩ := vlink_rev Q v hvv
    have hLk : IsComplex (link (cpf Q.cs Q.chi) {v}) := LinkTr.isComplex_link _ hX _ hvs
    have hYv : IsComplex (cpfP pv) := F18.cpfP_isComplex pv
    have hunion : ({v} : Finset (CPFVtx Q.B)) ∪ t.erase v = t := by
      rw [← Finset.insert_eq, Finset.insert_erase hvt]
    have hdisj : Disjoint ({v} : Finset (CPFVtx Q.B)) (t.erase v) := by simp
    have ht'link : t.erase v ∈ link (cpf Q.cs Q.chi) {v} := by
      rw [F1.Sphere.mem_link]
      refine ⟨hX.2 t ht _ (Finset.erase_subset v t), hdisj.symm, ?_⟩
      rw [Finset.union_comm, hunion]
      exact ht
    have ht'sub : t.erase v ⊆ verts (link (cpf Q.cs Q.chi) {v}) :=
      F18.JoinApi.face_subset_verts _ hLk _ ht'link
    -- the preimage `τ'` of `t - v` in `CPF(P_v)`
    obtain ⟨τ', hτ'def⟩ : ∃ τ' : Finset (PVtx pv),
        τ' = (verts (cpfP pv)).filter (fun y => Φv y ∈ t.erase v) := ⟨_, rfl⟩
    have hmemτ' : ∀ y, y ∈ τ' ↔ y ∈ verts (cpfP pv) ∧ Φv y ∈ t.erase v := by
      intro y
      rw [hτ'def, Finset.mem_filter]
    have hτ'sub : τ' ⊆ verts (cpfP pv) := fun y hy => ((hmemτ' y).1 hy).1
    have hτ'img : τ'.image Φv = t.erase v := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        exact ((hmemτ' y).1 hy).2
      · intro hx
        obtain ⟨y, hy, hyx⟩ := hbv.surjOn (ht'sub hx)
        refine Finset.mem_image.2 ⟨y, (hmemτ' y).2 ⟨hy, ?_⟩, hyx⟩
        rw [hyx]
        exact hx
    have hτ' : τ' ∈ cpfP pv := by
      rw [hfv τ' hτ'sub, hτ'img]
      exact ht'link
    have hcard : τ'.card = (t.erase v).card := by
      rw [← hτ'img]
      exact (Finset.card_image_of_injOn (hbv.injOn.mono (Finset.coe_subset.2 hτ'sub))).symm
    have hcard' : (t.erase v).card = t.card - 1 := Finset.card_erase_of_mem hvt
    have hpos : 0 < t.card := Finset.card_pos.2 ⟨v, hvt⟩
    have hIH' : ∀ (j : Fin pv.r) (tj : Finset (CPFVtx (pv.Q j).B)), tj ∈ cpf (pv.Q j).cs (pv.Q j).chi →
        tj.card ≤ τ'.card →
        ∃ (pj : ParaPres (pv.Q j).B (pv.Q j).G) (Ψj : PVtx pj → CPFVtx (pv.Q j).B),
          IsParaPres (pv.Q j).cs (pv.Q j).chi tj pj ∧ rankP pj + tj.card = Fintype.card (pv.Q j).B ∧
          Set.BijOn Ψj ↑(verts (cpfP pj)) ↑(verts (link (cpf (pv.Q j).cs (pv.Q j).chi) tj)) ∧
          (∀ s ⊆ verts (cpfP pj), s ∈ cpfP pj ↔ s.image Ψj ∈ link (cpf (pv.Q j).cs (pv.Q j).chi) tj) ∧
          ∀ (g : ∀ k, (pj.Q k).G), ∀ x ∈ verts (cpfP pj),
            Ψj (pact pj g x) = act (pv.Q j).cs (pelt pj g) (Ψj x) :=
      fun j tj htj hle => ih tj.card (by omega) (pv.Q j) tj htj rfl
    obtain ⟨σ', pres'', Φ'', hσ', hP'', hrk'', hb'', hf'', hr'', he''⟩ :=
      MLinkRev.mlink_rev Q.cs Q.chi {v} pv hPv τ' hτ' hIH'
    -- the link of `t` is the link of `t - v` in `lk(v)`
    have hLL : link (cpf Q.cs Q.chi) t = link (link (cpf Q.cs Q.chi) {v}) (t.erase v) := by
      rw [F43.link_link _ hX {v} (t.erase v) hdisj, hunion]
    obtain ⟨hb1, hf1⟩ := LinkTr.link_transport (cpfP pv) (link (cpf Q.cs Q.chi) {v}) hYv hLk Φv hbv hfv τ' hτ'
    rw [hτ'img] at hb1 hf1
    -- the stabilisers agree
    have hstab : stabF Q.cs t = stabF Q.cs σ' := by
      have hrg := F53.Shared.range_pelt Q.cs Q.chi σ' pres'' hP''
      have hrv := F53.Shared.range_pelt Q.cs Q.chi {v} pv hPv
      have hmem : ∀ w, w ∈ stabF Q.cs σ' ↔ w ∈ Set.range (pelt pres'') := fun w =>
        (Set.ext_iff.1 hrg w).symm
      have hmemv : ∀ w, w ∈ stabF Q.cs {v} ↔ w ∈ Set.range (pelt pv) := fun w =>
        (Set.ext_iff.1 hrv w).symm
      have hfixv : ∀ w, w ∈ stabF Q.cs {v} → act Q.cs w v = v := fun w hw =>
        (F18.mem_stabF_iff Q.cs Q.chi {v} hvs w).1 hw v (Finset.mem_singleton_self v)
      ext w
      rw [hmem w, hr'' w]
      constructor
      · intro hw
        have hfix := (F18.mem_stabF_iff Q.cs Q.chi t ht w).1 hw
        have hwv : w ∈ stabF Q.cs {v} := by
          refine (F18.mem_stabF_iff Q.cs Q.chi {v} hvs w).2 fun x hx => ?_
          rw [Finset.mem_singleton] at hx
          subst hx
          exact hfix _ hvt
        obtain ⟨g, hg⟩ := (hmemv w).1 hwv
        refine ⟨g, hg, ?_⟩
        conv_rhs => rw [← Finset.image_id (s := τ')]
        refine Finset.image_congr fun y hy => ?_
        have hyT : y ∈ verts (cpfP pv) := hτ'sub hy
        have hpy : pact pv g y ∈ verts (cpfP pv) := F53.Shared.pact_mem_verts pv g hyT
        show pact pv g y = y
        apply hbv.injOn hpy hyT
        rw [heqv g y hyT, hg]
        exact hfix _ (Finset.mem_of_mem_erase ((hmemτ' y).1 hy).2)
      · rintro ⟨g, hg, hgτ⟩
        have hwv : w ∈ stabF Q.cs {v} := (hmemv w).2 ⟨g, hg⟩
        have hwv' := hfixv w hwv
        have hinj : Function.Injective (act Q.cs w) := fun a b h => by
          have h3 := congrArg (act Q.cs w⁻¹) h
          rwa [OptApi.act_inv_act, OptApi.act_inv_act] at h3
        show t.image (act Q.cs w) = t
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hinj])
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        by_cases hxv : x = v
        · subst hxv
          rw [hwv']
          exact hvt
        · have hx' : x ∈ t.erase v := Finset.mem_erase.2 ⟨hxv, hx⟩
          rw [← hτ'img] at hx'
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx'
          have hyT : y ∈ verts (cpfP pv) := hτ'sub hy
          have hpy : pact pv g y ∈ τ' := by
            rw [← hgτ]
            exact Finset.mem_image_of_mem _ hy
          have h1 : act Q.cs w x = Φv (pact pv g y) := by
            rw [heqv g y hyT, hg, hyx]
          rw [h1]
          exact Finset.mem_of_mem_erase ((hmemτ' _).1 hpy).2
    refine ⟨pres'', Φv ∘ Φ'', ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsParaPres at hP'' ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hP''
      exact ⟨h1, h2, h3, h4, h5, h6, hstab.trans h7⟩
    · omega
    · rw [hLL]
      exact hb1.comp hb''
    · intro s hs
      rw [hLL]
      have hsub : s.image Φ'' ⊆ verts (link (cpfP pv) τ') := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hb''.mapsTo (hs hx)
      rw [hf'' s hs, hf1 _ hsub, Finset.image_image]
    · intro g'' x hx
      obtain ⟨g, hg, hgτ⟩ := (hr'' (pelt pres'' g'')).1 ⟨g'', rfl⟩
      have hxl : Φ'' x ∈ verts (link (cpfP pv) τ') := hb''.mapsTo hx
      have hxT : Φ'' x ∈ verts (cpfP pv) := verts_link_subset _ _ hxl
      show Φv (Φ'' (pact pres'' g'' x)) = act Q.cs (pelt pres'' g'') (Φv (Φ'' x))
      rw [he'' g g'' hgτ hg.symm x hx, heqv g _ hxT, hg]

/-- The face link in the reversed form, for every face `t` of `CPF(Q)` (facets included). -/
theorem face_link_rev (Q : CoxFactor) (t : Finset (CPFVtx Q.B)) (ht : t ∈ cpf Q.cs Q.chi) :
    ∃ (pres : ParaPres Q.B Q.G) (Φ : PVtx pres → CPFVtx Q.B),
      IsParaPres Q.cs Q.chi t pres ∧ rankP pres + t.card = Fintype.card Q.B ∧
      Set.BijOn Φ ↑(verts (cpfP pres)) ↑(verts (link (cpf Q.cs Q.chi) t)) ∧
      (∀ s ⊆ verts (cpfP pres), s ∈ cpfP pres ↔ s.image Φ ∈ link (cpf Q.cs Q.chi) t) ∧
      ∀ (g : ∀ k, (pres.Q k).G), ∀ x ∈ verts (cpfP pres),
        Φ (pact pres g x) = act Q.cs (pelt pres g) (Φ x) :=
  face_link_rev_aux t.card Q t ht rfl

/-- the library's binders exactly;
the library's clauses with the vertex map reversed, `Φ : PVtx pres' → PVtx pres` (a bijection of `verts (cpfP pres')` onto
`verts (link (cpfP pres) τ)`, faces iff, equivariant);  (`hirr`, `hσ` are the library's binders; the proof does not need them.) -/
theorem pres_link_rev {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Φ : PVtx pres' → PVtx pres),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP pres) τ)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP pres) τ) ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (cpfP pres'), Φ (pact pres' g' x) = pact pres g (Φ x) :=
  MLinkRev.mlink_rev cs χ σ pres hP τ hτ (fun j t ht _ => face_link_rev (pres.Q j) t ht)

/-- `pres_link_record_false`. -/
theorem pres_link_of_card_lt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) (hlt : τ.card < rankP pres) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Ψ : PVtx pres → PVtx pres'),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP pres) τ), t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (link (cpfP pres) τ), Ψ (pact pres g x) = pact pres' g' (Ψ x) := by
  obtain ⟨σ', pres', Φ, hσ', hP', hrk, hb, hf, hr, he⟩ := pres_link_rev cs χ hirr σ hσ pres hP τ hτ
  have : Nonempty (PVtx pres') := nonempty_pvtx_of_rankP_pos pres' (by omega)
  have hinv := hb.invOn_invFunOn
  have hbΨ := hb.symm hinv.symm
  refine ⟨σ', pres', Function.invFunOn Φ ↑(verts (cpfP pres')), hσ', hP', hrk, hbΨ, ?_, hr, ?_⟩
  · intro t ht
    have hs : t.image (Function.invFunOn Φ ↑(verts (cpfP pres'))) ⊆ verts (cpfP pres') := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hbΨ.mapsTo (ht hx)
    have hback : (t.image (Function.invFunOn Φ ↑(verts (cpfP pres')))).image Φ = t := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := t)]
      apply Finset.image_congr
      intro y hy
      exact hinv.2 (ht hy)
    rw [hf _ hs, hback]
  · intro g g' hgτ hg' x hx
    have hy : Function.invFunOn Φ ↑(verts (cpfP pres')) x ∈ verts (cpfP pres') := hbΨ.mapsTo hx
    have h1 := he g g' hgτ hg' _ hy
    rw [hinv.2 hx] at h1
    rw [← h1]
    exact hinv.1 (F53.Shared.pact_mem_verts pres' g' hy)

/-- **At a facet the link is `{∅}`**: if `τ.card = rankP pres`, `lk_{CPF(P)}(τ) = {∅}` (the presentation of `pres_link_rev`
has rank `0`, so no factor and no vertex, and `Φ` is onto the link's vertices). -/
theorem link_eq_of_card_eq {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) (heq : τ.card = rankP pres) : link (cpfP pres) τ = {∅} := by
  obtain ⟨σ', pres', Φ, -, -, hrk, hb, -⟩ := pres_link_rev cs χ hirr σ hσ pres hP τ hτ
  have h0 : rankP pres' = 0 := by omega
  have hE := VStd.isEmpty_pvtx_of_rankP_eq_zero pres' h0
  refine eq_singleton_empty_of_verts_eq_empty _ (LinkTr.isComplex_link _ (F18.cpfP_isComplex pres) _ hτ) ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, -, -⟩ := hb.surjOn hx
  exact hE.false y

theorem pres_link_or {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ((pres'.r = 0 ∧ link (cpfP pres) τ = {∅}) ∨
        ∃ Ψ : PVtx pres → PVtx pres',
          Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')) ∧
          (∀ t ⊆ verts (link (cpfP pres) τ), t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP pres') ∧
          ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
            ∀ x ∈ verts (link (cpfP pres) τ), Ψ (pact pres g x) = pact pres' g' (Ψ x)) := by
  rcases Nat.lt_or_ge τ.card (rankP pres) with hlt | hge
  · obtain ⟨σ', pres', Ψ, hσ', hP', hrk, hb, hf, hr, he⟩ :=
      pres_link_of_card_lt cs χ hirr σ hσ pres hP τ hτ hlt
    exact ⟨σ', pres', hσ', hP', hrk, hr, Or.inr ⟨Ψ, hb, hf, he⟩⟩
  · obtain ⟨σ', pres', Φ, hσ', hP', hrk, -, -, hr, -⟩ := pres_link_rev cs χ hirr σ hσ pres hP τ hτ
    have h0 : rankP pres' = 0 := by omega
    have hr0 : pres'.r = 0 := by
      by_contra hne
      have hE := VStd.isEmpty_pvtx_of_rankP_eq_zero pres' h0
      exact hE.false (toLex (⟨⟨0, by omega⟩, ⟨0, 0⟩⟩ : Σ j, CPFVtx (pres'.Q j).B))
    have hle : τ.card ≤ rankP pres := by omega
    exact ⟨σ', pres', hσ', hP', hrk, hr, Or.inl ⟨hr0,
      link_eq_of_card_eq cs χ hirr σ hσ pres hP τ hτ (le_antisymm hle hge)⟩⟩

theorem pres_link_simpIso {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      SimpIso (cpfP pres') (link (cpfP pres) τ) := by
  obtain ⟨σ', pres', Φ, hσ', hP', hrk, hb, hf, hr, -⟩ := pres_link_rev cs χ hirr σ hσ pres hP τ hτ
  exact ⟨σ', pres', hσ', hP', hrk, hr, F43.Shared.simpIso_of_vmap _ _ (F18.cpfP_isComplex pres')
    (LinkTr.isComplex_link _ (F18.cpfP_isComplex pres) _ hτ) Φ hb hf⟩

/-- `link_closure_false`. -/
theorem link_closure_of_card_lt : ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T → a.card < rankP i.pres →
    ∃ (σ' : Finset (CPFVtx Wc.B)) (pres' : ParaPres Wc.B Wc.G) (Ψ : PVtx i.pres → PVtx pres')
      (y : ∀ k, (i.pres.Q k).G),
      σ' ∈ cpf Wc.cs Wc.chi ∧ IsParaPres Wc.cs Wc.chi σ' pres' ∧
      rankP pres' + a.card = rankP i.pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP i.pres) a)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP i.pres) a), t ∈ link (cpfP i.pres) a ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : Wc.G, w ∈ Set.range (pelt pres') ↔
        ∃ g, pelt i.pres g = pelt i.pres y * w * (pelt i.pres y)⁻¹ ∧ a.image (pact i.pres g) = a) ∧
      ∀ g g', a.image (pact i.pres g) = a → pelt pres' g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
        ∀ v ∈ verts (link (cpfP i.pres) a), Ψ (pact i.pres g v) = pact pres' g' (Ψ v) := by
  intro Wc i a ha hlt
  have hτ : a ∈ cpfP i.pres := (F16.atoms_spec _ _ a ha).1
  obtain ⟨σ', pres', Ψ, hσ', hP', hrk, hbij, hface, hstab, heq⟩ :=
    pres_link_of_card_lt Wc.cs Wc.chi Wc.irr i.σ i.hσ i.pres i.adm.1 a hτ hlt
  refine ⟨σ', pres', Ψ, fun _ => 1, hσ', hP', hrk, hbij, hface, ?_, ?_⟩
  · intro w
    rw [FLink.pelt_one, one_mul, inv_one, mul_one]
    exact hstab w
  · intro g g' hg hg' v hv
    rw [FLink.pelt_one, inv_one, one_mul, mul_one] at hg'
    exact heq g g' hg hg' v hv

/-- `Φ : PVtx pres' → PVtx i.pres` a
bijection of `verts (cpfP pres')` onto `verts (link (cpfP i.pres) a)`, faces iff, equivariant; the term over `pres_link_rev` at `y = 1`. -/
theorem link_closure_rev : ∀ (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres)),
    a ∈ atoms (cpfP i.pres) i.T →
    ∃ (σ' : Finset (CPFVtx Wc.B)) (pres' : ParaPres Wc.B Wc.G) (Φ : PVtx pres' → PVtx i.pres)
      (y : ∀ k, (i.pres.Q k).G),
      σ' ∈ cpf Wc.cs Wc.chi ∧ IsParaPres Wc.cs Wc.chi σ' pres' ∧
      rankP pres' + a.card = rankP i.pres ∧
      Set.BijOn Φ ↑(verts (cpfP pres')) ↑(verts (link (cpfP i.pres) a)) ∧
      (∀ t ⊆ verts (cpfP pres'), t ∈ cpfP pres' ↔ t.image Φ ∈ link (cpfP i.pres) a) ∧
      (∀ w : Wc.G, w ∈ Set.range (pelt pres') ↔
        ∃ g, pelt i.pres g = pelt i.pres y * w * (pelt i.pres y)⁻¹ ∧ a.image (pact i.pres g) = a) ∧
      ∀ g g', a.image (pact i.pres g) = a → pelt pres' g' = (pelt i.pres y)⁻¹ * pelt i.pres g * pelt i.pres y →
        ∀ v ∈ verts (cpfP pres'), Φ (pact pres' g' v) = pact i.pres g (Φ v) := by
  intro Wc i a ha
  have hτ : a ∈ cpfP i.pres := (F16.atoms_spec _ _ a ha).1
  obtain ⟨σ', pres', Φ, hσ', hP', hrk, hbij, hface, hstab, heq⟩ :=
    pres_link_rev Wc.cs Wc.chi Wc.irr i.σ i.hσ i.pres i.adm.1 a hτ
  refine ⟨σ', pres', Φ, fun _ => 1, hσ', hP', hrk, hbij, hface, ?_, ?_⟩
  · intro w
    rw [FLink.pelt_one, one_mul, inv_one, mul_one]
    exact hstab w
  · intro g g' hg hg' v hv
    rw [FLink.pelt_one, inv_one, one_mul, mul_one] at hg'
    exact heq g g' hg hg' v hv

end PLinkRev

end LinkRevAux1

end F65
