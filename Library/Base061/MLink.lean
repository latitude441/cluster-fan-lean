/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base061.Basic
public import Library.Base061.Flat
public import Library.Base061.LinkTr
public import Library.Base061.FrameApi
public import Library.Base061.MLinkAux1
public import Library.Base061.MLinkAux2
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base018.MainOpt
public import Library.Base045.Main
public import Library.Base053.Shared
public import Library.Base053.WtApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F61

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace MLink

/-- The core of `mlink`, for any index equivalence `ε` with the product formula `hPF` and any un-flattening `U`
(the data of `Flat.joinF_unflatten`): -/
theorem mlink_core {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W)
    (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres)) (hτ : τ ∈ cpfP pres)
    (pj : ∀ j, ParaPres (pres.Q j).B (pres.Q j).G) (Ψj : ∀ j, CPFVtx (pres.Q j).B → PVtx (pj j))
    (hPj : ∀ j, IsParaPres (pres.Q j).cs (pres.Q j).chi (F45.Fibre.fib j τ) (pj j))
    (hrj : ∀ j, rankP (pj j) + (F45.Fibre.fib j τ).card = Fintype.card (pres.Q j).B)
    (hbij : ∀ j, Set.BijOn (Ψj j) ↑(verts (MLinkAux2.fibLink pres τ j)) ↑(verts (cpfP (pj j))))
    (hface : ∀ j, ∀ s ⊆ verts (MLinkAux2.fibLink pres τ j),
      s ∈ MLinkAux2.fibLink pres τ j ↔ s.image (Ψj j) ∈ cpfP (pj j))
    (heq : ∀ j (g : ∀ k, ((pj j).Q k).G), ∀ x ∈ verts (MLinkAux2.fibLink pres τ j),
      Ψj j (act (pres.Q j).cs (pelt (pj j) g) x) = pact (pj j) g (Ψj j x))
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
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Ψ : PVtx pres → PVtx pres'),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP pres) τ), t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (link (cpfP pres) τ), Ψ (pact pres g x) = pact pres' g' (Ψ x) := by
  classical
  have hne : Nonempty (PVtx (MLinkAux1.mergePres pres pj ε)) ∨ IsEmpty (PVtx pres) := by
    by_cases hE : IsEmpty (PVtx pres)
    · exact Or.inr hE
    · refine Or.inl ?_
      obtain ⟨x0⟩ := not_isEmpty_iff.1 hE
      obtain ⟨j0, v0, -⟩ := F45.Fibre.exists_eq_toLex x0
      obtain ⟨k0, -, -⟩ := F45.Fibre.exists_eq_toLex (Ψj j0 v0)
      exact ⟨toLex (⟨ε.symm ⟨j0, k0⟩, ⟨0, 0⟩⟩ : Σ m, CPFVtx ((MLinkAux1.mergePres pres pj ε).Q m).B)⟩
  obtain ⟨Ψ, hΨbij, hΨface, hΨeq⟩ :=
    MLinkAux2.vertex_side pres τ pj Ψj hτ hbij hface heq ε U hU1 hU2 hU3 hne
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
  refine ⟨σ', MLinkAux1.mergePres pres pj ε, Ψ, hσ', hP', ?_, hΨbij, hΨface, ?_, ?_⟩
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
    exact hΨeq h g hgeq hgτ x hx

/-- `pres_link` from the factors' face links `hIH`. -/
theorem mlink {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) (σ : Finset (CPFVtx B))
    (hσ : σ ∈ cpf cs χ) (pres : ParaPres B W) (hP : IsParaPres cs χ σ pres) (τ : Finset (PVtx pres))
    (hτ : τ ∈ cpfP pres)
    (hIH : ∀ (j : Fin pres.r) (t : Finset (CPFVtx (pres.Q j).B)), t ∈ cpf (pres.Q j).cs (pres.Q j).chi →
      t.card ≤ τ.card →
      ∃ (pj : ParaPres (pres.Q j).B (pres.Q j).G) (Ψj : CPFVtx (pres.Q j).B → PVtx pj),
        IsParaPres (pres.Q j).cs (pres.Q j).chi t pj ∧ rankP pj + t.card = Fintype.card (pres.Q j).B ∧
        Set.BijOn Ψj ↑(verts (link (cpf (pres.Q j).cs (pres.Q j).chi) t)) ↑(verts (cpfP pj)) ∧
        (∀ s ⊆ verts (link (cpf (pres.Q j).cs (pres.Q j).chi) t),
          s ∈ link (cpf (pres.Q j).cs (pres.Q j).chi) t ↔ s.image Ψj ∈ cpfP pj) ∧
        ∀ (g : ∀ k, (pj.Q k).G), ∀ x ∈ verts (link (cpf (pres.Q j).cs (pres.Q j).chi) t),
          Ψj (act (pres.Q j).cs (pelt pj g) x) = pact pj g (Ψj x)) :
    ∃ (σ' : Finset (CPFVtx B)) (pres' : ParaPres B W) (Ψ : PVtx pres → PVtx pres'),
      σ' ∈ cpf cs χ ∧ IsParaPres cs χ σ' pres' ∧ rankP pres' + τ.card = rankP pres ∧
      Set.BijOn Ψ ↑(verts (link (cpfP pres) τ)) ↑(verts (cpfP pres')) ∧
      (∀ t ⊆ verts (link (cpfP pres) τ), t ∈ link (cpfP pres) τ ↔ t.image Ψ ∈ cpfP pres') ∧
      (∀ w : W, w ∈ Set.range (pelt pres') ↔ ∃ g, pelt pres g = w ∧ τ.image (pact pres g) = τ) ∧
      ∀ g g', τ.image (pact pres g) = τ → pelt pres' g' = pelt pres g →
        ∀ x ∈ verts (link (cpfP pres) τ), Ψ (pact pres g x) = pact pres' g' (Ψ x) := by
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
  exact mlink_core cs χ σ pres hP τ hτ pj Ψj hPj hrj hbij hface heq (MLinkAux1.flatE pres pj)
    (fun h => MLinkAux1.pelt_merge pres pj h) U hU1 hU2 hU3

end MLink

end F61
