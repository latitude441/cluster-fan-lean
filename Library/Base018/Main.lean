/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base018.Basic
public import Library.Base018.JoinApi
public import Library.Base018.StabApi
public import Library.Base018.PieceFix
public import Library.Base018.PieceA
public import Library.Base018.PieceSwap
public import Library.Base018.RkPiece
public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section APIa

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

theorem joinF_isComplex (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) :
    IsComplex (joinF X) := by
  exact JoinApi.joinF_isComplex X hX

theorem mem_joinF_iff (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, ∃ t ∈ X j, ∀ v : V j, toLex (⟨j, v⟩ : Σ j, V j) ∈ s ↔ v ∈ t := by
  exact JoinApi.mem_joinF_iff X s

theorem mem_verts_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r) (v : V j) :
    toLex (⟨j, v⟩ : Σ j, V j) ∈ verts (joinF X) ↔ v ∈ verts (X j) := by
  exact JoinApi.mem_verts_joinF X hX j v

end APIa

theorem simpIso_joinF_one {V : Fin 1 → Type*} [∀ j, LinearOrder (V j)] (X : ∀ j, Finset (Finset (V j)))
    (hX : IsComplex (X 0)) : SimpIso (joinF X) (X 0) := by
  exact JoinApi.simpIso_joinF_one X hX

section APIb

variable {B W : Type} [Group W]

theorem cpfP_isComplex (pres : ParaPres B W) : IsComplex (cpfP pres) := by
  exact joinF_isComplex _ fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi

theorem cpfP_face_subset_verts (pres : ParaPres B W) : ∀ s ∈ cpfP pres, s ⊆ verts (cpfP pres) := by
  exact JoinApi.face_subset_verts _ (cpfP_isComplex pres)

end APIb

theorem isSimpAut_faces {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) (hX : IsComplex X)
    (hT : IsSimpAut X T) : (∀ s ∈ X, s.image T ∈ X) ∧ ∀ t ∈ X, ∃ s ∈ X, s.image T = t := by
  exact JoinApi.isSimpAut_faces X T hX hT

section APIc

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- one vertex
per root): for a face `s` of `CPF(W)`, `u ∈ Stab_W(s)` iff `u` fixes every vertex of `s`. -/
theorem mem_stabF_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) (u : W) :
    u ∈ stabF cs s ↔ ∀ v ∈ s, act cs u v = v := by
  exact StabApi.mem_stabF_iff cs χ s hs u

/-- P = W": `Stab_W(∅) = W`. -/
theorem stabF_empty (cs : CoxeterSystem M W) : stabF cs ∅ = ⊤ := by
  exact StabApi.stabF_empty cs

end APIc

section APId

variable {B W : Type} [Group W]

/-- every member is a complex (no hypothesis on
`T`). -/
theorem memberK_isComplex (pres : ParaPres B W) (T : PVtx pres → PVtx pres) : IsComplex (memberK pres T) := by
  exact orbitC_isComplex _ T (cpfP_isComplex pres)

/-- the vertices of `K(P, T)` are its atoms. -/
theorem verts_memberK (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    verts (memberK pres T) = (atoms (cpfP pres) T).map (AtomOf.emb (PVtx pres)) := by
  exact verts_orbitC _ T

end APId

/-- for a complex `X`, `resV X` is a complex
and `resV X ≅ X` both ways. -/
theorem resV_spec {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (hX : IsComplex X) :
    IsComplex (resV X) ∧ SimpIso (resV X) X ∧ SimpIso X (resV X) := by
  exact JoinApi.resV_spec X hX

/-- `memberKf` is a complex on a `Fintype` vertex type and
`memberKf ≅ memberK` both ways. -/
theorem memberKf_spec {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    IsComplex (memberKf pres T) ∧ SimpIso (memberKf pres T) (memberK pres T) ∧
      SimpIso (memberK pres T) (memberKf pres T) := by
  exact resV_spec _ (memberK_isComplex pres T)

section APIe

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- no JV input: for finite irreducible `M`, the
one-factor presentation presents `Stab_W(∅) = W`. -/
theorem isParaPres_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M) :
    IsParaPres cs χ ∅ (targetPres cs χ hirr) := by
  exact StabApi.isParaPres_target cs χ hirr

/-- no JV input:
`K(F, w) ≅ K(targetPres, targetT)` for every `F` and `w`. -/
theorem simpIso_Kfw_target (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hirr : IsIrreducible M)
    (F : F16.Refl) (w : W) :
    SimpIso (Kfw cs χ F w) (memberK (targetPres cs χ hirr) (targetT χ hirr F w)) := by
  exact StabApi.simpIso_Kfw_target cs χ hirr F w

end APIe

/-- no other premise: every atom lies over ONE `π`-orbit
`{j, π j}` of factors, and a set `A` of atoms is a face of `K(P, T)` iff for every `j` its subset over
`{j, π j}` is a face of the orbit part `K_{j, π j}`. -/
theorem memberK_orbit_join {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    (∀ a ∈ atoms (cpfP pres) T, ∃ j, fibIdx a ⊆ {j, π j}) ∧
      ∀ A ⊆ verts (memberK pres T),
        (A ∈ memberK pres T ↔ ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ orbPart pres T π j) := by
  exact PieceA.memberK_orbit_join pres T π g2 hT hA0 hA2

/-- if `π j = j`
and `T (j, v) = (j, (F ∘ u ∘ δ) v)` on the vertices of `CPF(P_j)`, then `K_{j} ≅ O_{F u δ}(CPF(P_j))`, and for a
colour-preserving diagram involution `δ` the part lies in `P*`. -/
theorem orbPart_fixed {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (j : Fin pres.r) (hj : π j = j) (F : Option F16.Refl) (u : (pres.Q j).G)
    (δ : Equiv.Perm (pres.Q j).B)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    SimpIso (orbPart pres T π j) (piece (pres.Q j) F u δ) ∧
      (IsColDiag (pres.Q j) δ → δ * δ = 1 → InPStar (orbPart pres T π j)) := by
  exact PieceFix.orbPart_fixed pres T π j hj F u δ hTj

theorem orbPart_swapped {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (j : Fin pres.r) (hj : π j ≠ j) :
    SimpIso (orbPart pres T π j) (piece (pres.Q j) none (g2 j) 1) ∧ InPStar (orbPart pres T π j) := by
  exact PieceSwap.orbPart_swapped pres T π g2 hT hA0 hA2 j hj

/-- the kind table, row by row. -/
theorem pieceKind_table (Q : CoxFactor) (F : Option F16.Refl) (δ : Equiv.Perm Q.B) :
    (pieceKind Q F δ = PieceKind.MRK01 ↔ Fintype.card Q.B ≤ 1) ∧
      (pieceKind Q F δ = PieceKind.MPURE ↔ 2 ≤ Fintype.card Q.B ∧ F = none ∧ δ = 1) ∧
      (pieceKind Q F δ = PieceKind.MPTW ↔ 2 ≤ Fintype.card Q.B ∧ F = none ∧ δ ≠ 1) ∧
      (pieceKind Q F δ = PieceKind.MREF ↔ 2 ≤ Fintype.card Q.B ∧ F.isSome) := by
  exact PieceFix.pieceKind_table Q F δ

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
  exact RkPiece.rankOne_piece Q hB i

theorem AX_isComplex (i : AIdx) : IsComplex (AX i) := by
  exact (memberKf_spec i.idx.pres i.idx.T).1

/-- `|τ| ≥ 1` for a nonempty face. -/
theorem jLess_of_PJ (hJ : PJ) : JLess AV AX Ar := by
  intro i s hs hne
  obtain ⟨j, hrank, hiso⟩ := hJ i.amb i.idx s hs hne
  have hpos : 0 < (s.biUnion fun A => A.1.val).card := by
    obtain ⟨A, hA⟩ := hne
    have hA1 : A.1 ∈ (atoms (cpfP i.idx.pres) i.idx.T).map (AtomOf.emb (PVtx i.idx.pres)) :=
      (Finset.ext_iff.mp (verts_memberK i.idx.pres i.idx.T) A.1).mp A.2
    obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hA1
    obtain ⟨-, ⟨x, hx⟩, -⟩ := atoms_spec _ _ a ha
    have hval : A.1.val = a := (congrArg AtomOf.val hae).symm
    refine Finset.card_pos.mpr ⟨x, Finset.mem_biUnion.mpr ⟨A, hA, ?_⟩⟩
    show x ∈ A.1.val
    rw [hval]
    exact hx
  have hlt : Ar (⟨i.amb, j⟩ : AIdx) < Ar i := by
    show rankP j.pres < rankP i.idx.pres
    rw [← hrank]
    exact lt_add_of_pos_right _ hpos
  exact ⟨_, _, _, _, FamJoin.mem (S := fun j => Ar j < Ar i) ⟨i.amb, j⟩ hlt, hiso⟩

end F18
