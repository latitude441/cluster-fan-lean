/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base062.Basic
public import Library.Base062.Shared
public import Library.Base062.Iso
public import Library.Base062.Piece
public import Library.Base016.Main
public import Library.Base018.JoinApi
public import Library.Base039.Main
public import Library.Base043.Main
public import Library.Base043.Shared
public import Library.Base043.Transport
public import Library.Base046.Main
public import Library.Base046.Trans

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F62

namespace Kind

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

/-- G-7a:
`σ(u) δ (-y) = ε (-y)` iff `σ(u) δ y = ε y`. -/
theorem eigH_negPt (Q : CoxFactor) (u : Q.G) (δ : Equiv.Perm Q.B) (v : CPFVtx Q.B) (ε : ℝ) :
    F39.eigH (qSwap Q) u δ (negPt v) ε ↔ F39.eigH Q u δ v ε := by
  show F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ (-v.pt)) = ε • (-v.pt) ↔
    F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain δ v.pt) = ε • v.pt
  rw [Shared.mapDomain_neg', map_neg, smul_neg, neg_inj]

theorem atoms_negPt (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    atoms (cpf (qSwap Q).cs (qSwap Q).chi) (pieceT (qSwap Q) (some F') u δ) =
        (atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)).image (fun α => α.image negPt) := by
  have hc := Piece.piece_conj Q F F' hF u δ hδ
  have hTm := Piece.pieceT_mapsTo Q F u δ hδ
  have hbij := Iso.bijOn_negPt Q.cs Q.chi
  have hface := Iso.face_iff Q.cs Q.chi
  have hY := F16.cpf_isComplex Q.cs Q.chi
  have hY' := F16.cpf_isComplex (qSwap Q).cs (qSwap Q).chi
  ext a'
  constructor
  · intro ha'
    obtain ⟨a, ha, hai⟩ := F43.Transport.vm_exists_atom_preimage (cpf Q.cs Q.chi)
      (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt hY' hTm hbij hface hc ha'
    exact Finset.mem_image.2 ⟨a, ha, hai⟩
  · intro ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    have hav : a ⊆ verts (cpf Q.cs Q.chi) :=
      F18.JoinApi.face_subset_verts _ hY a (F16.atoms_spec _ _ a ha).1
    exact (F43.Transport.vm_image_mem_atoms_iff (cpf Q.cs Q.chi) (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt
      hbij.injOn hTm hface hc hav).2 ha

theorem hasKind_negPt (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    ∀ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ), ∀ k : F39.Kind,
      F39.HasKind (pieceT (qSwap Q) (some F') u δ) (F39.eigH (qSwap Q) u δ) (α.image negPt) k ↔
        F39.HasKind (pieceT Q (some F) u δ) (F39.eigH Q u δ) α k := by
  intro α hα k
  have hc := Piece.piece_conj Q F F' hF u δ hδ
  have hTm := Piece.pieceT_mapsTo Q F u δ hδ
  have hbij := Iso.bijOn_negPt Q.cs Q.chi
  have hface := Iso.face_iff Q.cs Q.chi
  have hY := F16.cpf_isComplex Q.cs Q.chi
  have hY' := F16.cpf_isComplex (qSwap Q).cs (qSwap Q).chi
  obtain ⟨hB, -, hC⟩ := F43.Transport.vmap_orbitC (cpf Q.cs Q.chi) (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt
    hY hY' hTm hbij hface hc
  have ha : (⟨α⟩ : AtomOf (CPFVtx Q.B)) ∈ verts (orbitC (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)) :=
    (F18.JoinApi.mem_verts_orbitC_iff _ _ ⟨α⟩).2 hα
  exact (F46.Trans.kind_iff (cpf Q.cs Q.chi) (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt (F39.eigH Q u δ)
    (F39.eigH (qSwap Q) u δ) hY hY' hc (fun v _ _ ε => eigH_negPt Q u δ v ε) hB hC ⟨α⟩ ha k).symm

theorem cswap_kind (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) (δ : Equiv.Perm Q.B)
    (hδ : IsColDiag Q δ) :
    atoms (cpf (qSwap Q).cs (qSwap Q).chi) (pieceT (qSwap Q) (some F') u δ) =
        (atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ)).image (fun α => α.image negPt) ∧
      (∀ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u δ), ∀ k : F39.Kind,
        F39.HasKind (pieceT (qSwap Q) (some F') u δ) (F39.eigH (qSwap Q) u δ) (α.image negPt) k ↔
          F39.HasKind (pieceT Q (some F) u δ) (F39.eigH Q u δ) α k) ∧
      ∀ X : Set F39.Kind,
        SimpIso (F39.kindSel (piece Q (some F) u δ) (pieceT Q (some F) u δ) (F39.eigH Q u δ) X)
          (F39.kindSel (piece (qSwap Q) (some F') u δ) (pieceT (qSwap Q) (some F') u δ) (F39.eigH (qSwap Q) u δ) X) :=
  ⟨atoms_negPt Q F F' hF u δ hδ, hasKind_negPt Q F F' hF u δ hδ, fun X =>
    F46.kindSel_transport (cpf Q.cs Q.chi) (cpf (qSwap Q).cs (qSwap Q).chi) _ _ negPt _ _
      (F16.cpf_isComplex Q.cs Q.chi) (F16.cpf_isComplex (qSwap Q).cs (qSwap Q).chi)
      (Piece.pieceT_mapsTo Q F u δ hδ) (Iso.bijOn_negPt Q.cs Q.chi) (Iso.face_iff Q.cs Q.chi)
      (Piece.piece_conj Q F F' hF u δ hδ) (fun v _ _ ε => eigH_negPt Q u δ v ε) X⟩

end Exports

end Kind

end F62
