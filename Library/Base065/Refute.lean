/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base065.Basic
public import Library.Base061.MainOpt
public import Library.Base061.VStd
public import Library.Base018.MainOpt
public import Library.Base044.MainOpt
public import Library.Base053.Basic
public import Library.Base053.Shared

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F65

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Refute

/-! ## The rank-one factor (counterexample data) -/

/-- its only entry is `1`. -/
def mOne : CoxeterMatrix (Fin 1) where
  M := Matrix.of fun _ _ => 1
  isSymm := Matrix.IsSymm.ext fun _ _ => rfl
  diagonal _ := rfl
  off_diagonal i i' h := absurd (Subsingleton.elim i i') h

/-- Every element of the rank-one Coxeter group is `1` or `s_0`. -/
theorem one_elem (g : mOne.Group) : g = 1 ∨ g = mOne.toCoxeterSystem.simple 0 := by
  refine mOne.toCoxeterSystem.simple_induction (p := fun g => g = 1 ∨ g = mOne.toCoxeterSystem.simple 0) g ?_ ?_ ?_
  · intro i
    right
    rw [Subsingleton.elim i 0]
  · left
    rfl
  · intro w w' hw hw'
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · left
      exact one_mul 1
    · right
      exact one_mul _
    · right
      exact mul_one _
    · left
      exact mOne.toCoxeterSystem.simple_mul_simple_self 0

instance : Finite mOne.Group :=
  Finite.of_surjective (fun b : Bool => if b then mOne.toCoxeterSystem.simple 0 else 1) (fun g => by
    rcases one_elem g with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)

/-- The colouring with the node black (counterexample data). -/
def chiOne : Bicolouring mOne.toCoxeterSystem :=
  ⟨fun _ => true, fun i j _ => by
    rw [Subsingleton.elim i j]⟩

theorem irrOne : IsIrreducible mOne := by
  refine ⟨⟨0⟩, ?_⟩
  have hpre : (F16.coxeterGraph mOne).Preconnected := fun u v => by
    obtain rfl := Subsingleton.elim u v
    exact SimpleGraph.Reachable.refl u
  exact { preconnected := hpre }

/-- The bundled rank-one factor (counterexample data). -/
noncomputable abbrev QOne : CoxFactor :=
  { B := Fin 1, M := mOne, G := mOne.Group, cs := mOne.toCoxeterSystem, chi := chiOne, irr := irrOne }

theorem card_QOne : Fintype.card QOne.B = 1 := Fintype.card_fin 1

/-- The standard vertex `(-α_0, x_{-α_0})` is a vertex of `CPF of the rank-one system`. -/
theorem std_mem_verts :
    (⟨-simpleRoot (0 : Fin 1), xv chiOne (-simpleRoot (0 : Fin 1))⟩ : CPFVtx (Fin 1)) ∈
      verts (cpf mOne.toCoxeterSystem chiOne) := by
  rw [F18.OptApi.mem_verts_iff_singleton, F16.singleton_mem_cpf]
  refine ⟨(F16.mem_aPos _ _).2 (Or.inr ⟨0, rfl⟩), 1, ?_⟩
  simp

theorem rankP_target : rankP (targetPres mOne.toCoxeterSystem chiOne irrOne) = 1 := by
  show ∑ _j : Fin 1, Fintype.card (Fin 1) = 1
  simp

/-- Uniformly: -/
theorem oneAtom_card_lt (hOne : F43.OneAtom) (Wc : CoxFactor) (i : AIdxW Wc.cs Wc.chi) (a : Finset (PVtx i.pres))
    (ha : a ∈ atoms (cpfP i.pres) i.T) : a.card < rankP i.pres := by
  obtain ⟨j, Ψ, hrk, -⟩ := hOne Wc i a ha
  obtain ⟨x, -⟩ := (F16.atoms_spec _ _ a ha).2.1
  by_contra hle
  have h0 : rankP j.pres = 0 := by omega
  exact (F61.VStd.isEmpty_pvtx_of_rankP_eq_zero j.pres h0).false (Ψ x)

noncomputable def idxOne : AIdxW QOne.cs QOne.chi :=
  { σ := ∅, hσ := (F16.cpf_isComplex QOne.cs QOne.chi).1, pres := targetPres QOne.cs QOne.chi QOne.irr,
    T := targetT QOne.chi QOne.irr F16.Refl.SR 1,
    adm := F18.OptApi.isV0Adm_target F44.jvtgt QOne.cs QOne.chi QOne.irr F16.Refl.SR 1 }

/-- `O_{SR}` has two vertices for a black node. -/
theorem idxOne_atom : ∃ a, a ∈ atoms (cpfP idxOne.pres) idxOne.T := by
  have hfun : pieceT QOne (some F16.Refl.SR) 1 1 = Tmap QOne.chi F16.Refl.SR 1 := by
    funext v
    show Fx QOne.chi F16.Refl.SR (act QOne.cs 1 (dact 1 v)) = Fx QOne.chi F16.Refl.SR (act QOne.cs 1 v)
    have hd : dact (1 : Equiv.Perm QOne.B) v = v := by
      cases v
      simp [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id]
    rw [hd]
  have hpiece : piece QOne (some F16.Refl.SR) 1 1 = Kfw QOne.cs QOne.chi F16.Refl.SR 1 := by
    unfold piece Kfw
    rw [hfun]
  have hcard := ((F18.rankOne_piece QOne card_QOne 0).2.2.2.2.1 rfl 1).2.1
  rw [hpiece] at hcard
  obtain ⟨e, -⟩ := F18.simpIso_Kfw_target QOne.cs QOne.chi QOne.irr F16.Refl.SR 1
  have hne : (verts (Kfw QOne.cs QOne.chi F16.Refl.SR 1)).Nonempty := by
    rw [← Finset.card_pos, hcard]
    omega
  obtain ⟨A, hA⟩ := hne
  obtain ⟨B0, hB0⟩ := e ⟨A, hA⟩
  rw [F18.verts_memberK, Finset.mem_map] at hB0
  obtain ⟨a, ha, -⟩ := hB0
  exact ⟨a, ha⟩

/-- `rank P = 1` at the rank-one target index. -/
theorem rankP_idxOne : rankP idxOne.pres = 1 := by
  show ∑ _j : Fin 1, Fintype.card (Fin 1) = 1
  simp

/--  Proof to port: -/
theorem oneAtom_false : ¬ F43.OneAtom := by
  intro hOne
  obtain ⟨a, ha⟩ := idxOne_atom
  have hlt := oneAtom_card_lt hOne QOne idxOne a ha
  rw [rankP_idxOne] at hlt
  have hpos : 0 < a.card := Finset.card_pos.2 (F16.atoms_spec _ _ a ha).2.1
  omega

/--  Proof to port: -/
theorem oneAtomEq_false : ¬ F53.OneAtomEq := by
  intro h
  obtain ⟨a, ha⟩ := idxOne_atom
  obtain ⟨j, Ψ, y, hrk, -⟩ := h QOne idxOne a ha
  obtain ⟨x, -⟩ := (F16.atoms_spec _ _ a ha).2.1
  rw [rankP_idxOne] at hrk
  have hpos : 0 < a.card := Finset.card_pos.2 (F16.atoms_spec _ _ a ha).2.1
  have h0 : rankP j.pres = 0 := by omega
  exact (F61.VStd.isEmpty_pvtx_of_rankP_eq_zero j.pres h0).false (Ψ x)

/--  Proof to port: -/
theorem vertex_link_false : ¬ F61.vertex_link := by
  intro h
  exact F61.VStd.not_vlink_concl_of_card_eq_one QOne _ card_QOne (h QOne _ std_mem_verts)

/--  Proof to port: -/
theorem pres_link_false : ¬ F61.pres_link := by
  intro h
  have hσ : (∅ : Finset (CPFVtx (Fin 1))) ∈ cpf mOne.toCoxeterSystem chiOne :=
    (F16.cpf_isComplex mOne.toCoxeterSystem chiOne).1
  have hP := F18.isParaPres_target mOne.toCoxeterSystem chiOne irrOne
  let j0 : Fin (targetPres mOne.toCoxeterSystem chiOne irrOne).r := ⟨0, Nat.one_pos⟩
  let x : PVtx (targetPres mOne.toCoxeterSystem chiOne irrOne) :=
    toLex (⟨j0, ⟨-simpleRoot (0 : Fin 1), xv chiOne (-simpleRoot (0 : Fin 1))⟩⟩ :
      Σ j, CPFVtx ((targetPres mOne.toCoxeterSystem chiOne irrOne).Q j).B)
  have hx : x ∈ verts (cpfP (targetPres mOne.toCoxeterSystem chiOne irrOne)) :=
    (F53.Shared.mem_verts_cpfP (targetPres mOne.toCoxeterSystem chiOne irrOne) j0 _).2 std_mem_verts
  have hτ := (F18.OptApi.mem_verts_iff_singleton _ _).1 hx
  obtain ⟨σ', pres', Ψ, -, -, hrk, -⟩ := h mOne.toCoxeterSystem chiOne irrOne ∅ hσ _ hP _ hτ
  rw [Finset.card_singleton, rankP_target] at hrk
  have h0 : rankP pres' = 0 := by omega
  exact (F61.VStd.isEmpty_pvtx_of_rankP_eq_zero pres' h0).false (Ψ x)

/--  Proof to port: -/
theorem link_closure_false : ¬ F61.link_closure := by
  intro h
  obtain ⟨a, ha⟩ := idxOne_atom
  obtain ⟨σ', pres', Ψ, y, -, -, hrk, -⟩ := h QOne idxOne a ha
  obtain ⟨x, -⟩ := (F16.atoms_spec _ _ a ha).2.1
  rw [rankP_idxOne] at hrk
  have hpos : 0 < a.card := Finset.card_pos.2 (F16.atoms_spec _ _ a ha).2.1
  have h0 : rankP pres' = 0 := by omega
  exact (F61.VStd.isEmpty_pvtx_of_rankP_eq_zero pres' h0).false (Ψ x)

end Refute

end F65
