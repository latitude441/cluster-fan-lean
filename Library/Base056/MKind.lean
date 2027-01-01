/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace MKind

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/--
Route (AM step 7): clause 1 from `σ(u w₀) (δ y) = -σ(u) (θ δ y)` (`act_mul`-style `geometricRepresentation_mul_apply`,
`Base.sig_w0_eq`, `Base.mapDomain_mul`); clauses 2-3 from `hTA` by `Base.atoms_congr` / `Base.orbitC_congr`;
clause 4 by cases on `k` (C: the maps agree on vertices; A <-> B: clause 1 at `ε = ±1`). -/
theorem mirror_kind (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsOpp Q θ) (hTA : TwistAbsorb Q θ)
    (F : Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (hδ : IsColDiag Q δ) :
    (∀ (v : CPFVtx Q.B) (ε : ℝ), eigH Q u (θ * δ) v ε ↔ eigH Q (u * longest Q.cs Set.univ) δ v (-ε)) ∧
      atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u (θ * δ)) =
        atoms (cpf Q.cs Q.chi) (TD Q F (u * longest Q.cs Set.univ) δ) ∧
      piece Q (some F) u (θ * δ) = orbitC (cpf Q.cs Q.chi) (TD Q F (u * longest Q.cs Set.univ) δ) ∧
      ∀ α ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u (θ * δ)), ∀ k : Kind,
        HasKind (pieceT Q (some F) u (θ * δ)) (eigH Q u (θ * δ)) α k ↔
          HasKind (TD Q F (u * longest Q.cs Set.univ) δ) (eigH Q (u * longest Q.cs Set.univ) δ) α (swapAB k) := by

  have h1 : ∀ (v : CPFVtx Q.B) (ε : ℝ),
      eigH Q u (θ * δ) v ε ↔ eigH Q (u * longest Q.cs Set.univ) δ v (-ε) := by
    intro v ε
    show F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain (θ * δ) v.pt) = ε • v.pt ↔
      F16.CoxeterSystem.geometricRepresentation Q.cs (u * longest Q.cs Set.univ) (Finsupp.mapDomain δ v.pt) =
        (-ε) • v.pt
    rw [F16.Glue.geometricRepresentation_mul_apply, Base.sig_w0_eq Q θ hθ, map_neg, ← Base.mapDomain_mul,
      neg_smul, neg_inj]
  -- AM step 6 / 7: the two vertex maps agree on the vertices of CPF (`TwistAbsorb`, used on verts only)
  have hT : ∀ v ∈ verts (cpf Q.cs Q.chi),
      pieceT Q (some F) u (θ * δ) v = TD Q F (u * longest Q.cs Set.univ) δ v :=
    fun v hv => hTA F u δ hδ v hv
  refine ⟨h1, Base.atoms_congr (cpf Q.cs Q.chi) (Base.cpf_isComplex' Q) _ _ hT, ?_, ?_⟩
  · -- clause (3): `piece` is the orbit complex of `pieceT`
    show orbitC (cpf Q.cs Q.chi) (pieceT Q (some F) u (θ * δ)) = _
    exact Base.orbitC_congr (cpf Q.cs Q.chi) (Base.cpf_isComplex' Q) _ _ hT
  · -- clause (4), AM step 7: A <-> B by clause (1) at `ε = ±1`; C reads only the map on vertices
    intro α hα k
    have hαv : α ⊆ verts (cpf Q.cs Q.chi) :=
      Base.cpf_face_verts Q α (F16.atoms_spec _ _ α hα).1
    cases k with
    | A =>
      show (∃ v, α = {v} ∧ eigH Q u (θ * δ) v 1) ↔
        (∃ v, α = {v} ∧ eigH Q (u * longest Q.cs Set.univ) δ v (-1))
      constructor
      · rintro ⟨v, hv, he⟩
        exact ⟨v, hv, (h1 v 1).1 he⟩
      · rintro ⟨v, hv, he⟩
        exact ⟨v, hv, (h1 v 1).2 he⟩
    | B =>
      show (∃ v, α = {v} ∧ eigH Q u (θ * δ) v (-1)) ↔
        (∃ v, α = {v} ∧ eigH Q (u * longest Q.cs Set.univ) δ v 1)
      have h1' : ∀ v : CPFVtx Q.B,
          eigH Q u (θ * δ) v (-1) ↔ eigH Q (u * longest Q.cs Set.univ) δ v 1 := by
        intro v
        have h := h1 v (-1)
        rwa [neg_neg] at h
      constructor
      · rintro ⟨v, hv, he⟩
        exact ⟨v, hv, (h1' v).1 he⟩
      · rintro ⟨v, hv, he⟩
        exact ⟨v, hv, (h1' v).2 he⟩
    | C =>
      exact Base.hasKind_congr (cpf Q.cs Q.chi) _ _ (eigH Q u (θ * δ)) (eigH Q u (θ * δ)) hT
        (fun _ _ _ => Iff.rfl) α hαv Kind.C

end MKind

end F56
