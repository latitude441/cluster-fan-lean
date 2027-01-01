/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base016.Main
public import Library.Base016.RkModel
public import Library.Base016.RkTable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

namespace RkPiece

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- `|B| = 1`: every permutation of `B` is the identity. -/
theorem perm_eq_one (Q : CoxFactor) (hB : Fintype.card Q.B = 1) (δ : Equiv.Perm Q.B) : δ = 1 := by
  have : Subsingleton Q.B := Fintype.card_le_one_iff_subsingleton.mp hB.le
  exact Equiv.ext fun x => Subsingleton.elim _ _

/-- The diagram action of `δ = 1` is the identity (`Finsupp.mapDomain_id`). -/
theorem dact_one {B : Type} : dact (1 : Equiv.Perm B) = id := by
  funext v
  simp only [dact, Equiv.Perm.coe_one, Finsupp.mapDomain_id, id]

/-- `T = F ∘ u ∘ 1 = Tmap χ F u` for `F = some _`. -/
theorem pieceT_some_one (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    pieceT Q (some F) u 1 = Tmap Q.chi F u := by
  funext v
  simp only [pieceT, FxO, dact_one, Function.comp_apply, id, Tmap]

/-- `piece Q (some F) u 1 = K(F, u)` of the factor's own system. -/
theorem piece_some_one (Q : CoxFactor) (F : F16.Refl) (u : Q.G) :
    piece Q (some F) u 1 = Kfw Q.cs Q.chi F u := by
  simp only [piece, Kfw, pieceT_some_one]

/-- `T = id ∘ u ∘ 1 = act u` for `F = none`. -/
theorem pieceT_none_one (Q : CoxFactor) (u : Q.G) : pieceT Q none u 1 = act Q.cs u := by
  funext v
  simp only [pieceT, FxO, dact_one, Function.comp_apply, id]

/-- `piece Q none u 1 = O_{act u}(CPF(Q))`. -/
theorem piece_none_one (Q : CoxFactor) (u : Q.G) :
    piece Q none u 1 = orbitC (cpf Q.cs Q.chi) (act Q.cs u) := by
  simp only [piece, pieceT_none_one]

/-- `act 1` is the identity on vertices. -/
theorem act_one_apply (Q : CoxFactor) (v : CPFVtx Q.B) : act Q.cs 1 v = v := by
  obtain ⟨a, y⟩ := v
  simp only [act, F16.Glue.geometricRepresentation_one_apply]

/-- The embedding `v ↦ ⟨{v}⟩` of vertices into atoms. -/
def singletonAtom (V : Type*) : V ↪ AtomOf V :=
  ⟨fun v => AtomOf.mk ({v} : Finset V), fun _ _ h => Finset.singleton_inj.mp (AtomOf.mk.inj h)⟩

/-- A complex of points (faces `∅` and singletons) and a vertex map fixing every vertex: the vertices of the
orbit complex are the atoms `⟨{v}⟩` of the vertices `v`. -/
theorem verts_orbitC_of_fix {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (h0 : (∅ : Finset V) ∈ Y) (hY : ∀ s ∈ Y, s = ∅ ∨ ∃ v, s = {v}) (hT : ∀ v, T v = v) :
    verts (orbitC Y T) = (verts Y).map (singletonAtom V) := by
  ext a
  rw [F16.RkTable.tbl_mem_verts_orbitC Y T h0 hY, Finset.mem_map]
  constructor
  · rintro ⟨v, hv, -, rfl⟩
    exact ⟨v, (F16.RkTable.tbl_mem_verts Y v).mpr hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, (F16.RkTable.tbl_mem_verts Y v).mp hv, hT v, rfl⟩

section Exports

/-- for a rank-one factor (so `δ = 1`): `O_1` is 4 points; `O_s = {∅}`; node black: `O_{S u} = {∅}`
and `O_{SR u}` is 2 points for every `u`; node white: the same with `S` and `SR` exchanged. -/
theorem rankOne_piece (Q : CoxFactor) (hB : Fintype.card Q.B = 1) (i : Q.B) :
    (∀ δ : Equiv.Perm Q.B, δ = 1) ∧
      (verts (piece Q none 1 1)).card = 4 ∧ dim (piece Q none 1 1) = 0 ∧
      piece Q none (Q.cs.simple i) 1 = {∅} ∧
      (Q.chi.colour i = true → ∀ u : Q.G,
        piece Q (some F16.Refl.S) u 1 = {∅} ∧
          (verts (piece Q (some F16.Refl.SR) u 1)).card = 2 ∧ dim (piece Q (some F16.Refl.SR) u 1) = 0) ∧
      (Q.chi.colour i = false → ∀ u : Q.G,
        piece Q (some F16.Refl.SR) u 1 = {∅} ∧
          (verts (piece Q (some F16.Refl.S) u 1)).card = 2 ∧ dim (piece Q (some F16.Refl.S) u 1) = 0) := by
  have hb := F16.RkModel.rkBase Q.cs Q.chi hB i
  have hc := F16.RkModel.rkCpf Q.cs Q.chi hB i
  have h0 := F16.RkTable.tbl_cpf_empty hc
  have hfaces := F16.RkTable.tbl_cpf_faces hc
  refine ⟨perm_eq_one Q hB, ?_, ?_, ?_, ?_, ?_⟩
  · -- `O_1`: `act 1` fixes the four vertices of `CPF(Q)`
    rw [piece_none_one, verts_orbitC_of_fix _ _ h0 hfaces (act_one_apply Q), Finset.card_map]
    exact (F16.rankOne_cpf Q.cs Q.chi hB i).2.1
  · -- `O_1` has dimension `0`: one fixed vertex `(α, h₀)` suffices
    rw [piece_none_one]
    have hv : ({CPFVtx.mk (simpleRoot i) ((1 / 2 : ℝ) • simpleRoot i)} : Finset (CPFVtx Q.B)) ∈
        cpf Q.cs Q.chi :=
      (F16.RkTable.tbl_cpf_singleton hc _ _).mpr ⟨Or.inl rfl, Or.inl rfl⟩
    exact F16.RkTable.tbl_dim_orbitC _ _ h0 hfaces _ hv (act_one_apply Q _)
  · -- `O_s = {∅}`: `σ(s) = -id` fixes no point `±h₀`
    rw [piece_none_one]
    refine F16.RkTable.tbl_orbitC_eq _ _ h0 hfaces ?_
    intro v hv hT
    obtain ⟨a, y⟩ := v
    have hy := ((F16.RkTable.tbl_cpf_singleton hc a y).mp hv).2
    have hpt := congrArg CPFVtx.pt hT
    simp only [act] at hpt
    rw [hb.rep_simple] at hpt
    rcases hy with rfl | rfl
    · exact hb.half_ne hpt.symm
    · rw [neg_neg] at hpt
      exact hb.half_ne hpt
  ·
    intro hcol u
    simp only [piece_some_one]
    exact F16.rankOne_Kfw_black Q.cs Q.chi hB i hcol u
  ·
    intro hcol u
    simp only [piece_some_one]
    exact F16.rankOne_Kfw_white Q.cs Q.chi hB i hcol u

end Exports

end RkPiece

end F18
