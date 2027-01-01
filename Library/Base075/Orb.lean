/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.OrbDefs
public import Library.Base001.Sphere
public import Library.Base002.Main
public import Library.Base016.Main
public import Library.Tools027.Main
public import Library.Tools030.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Orb

open F1 F2 F16 F18 OrbDefs

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- if `d` is an involution and `σ(u) ∘ d` has no eigenvalue `-1`, the piece is
the orbit complex of the subcomplex `CPF[A_F]` (every atom is an `A_F`-singleton). -/
theorem piece_eq_orbitC_af (Q : CoxFactor) (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hdd : d * d = 1)
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    piece Q (some F) u d = orbitC (induced (cpf Q.cs Q.chi) (afVerts Q F)) (pieceT Q (some F) u d) := by
  unfold piece
  rw [HXT27.orbitC_induced_eq]
  intro s hs
  obtain ⟨v, rfl, hv, -⟩ := HXT30.atoms_of_noNeg Q F u d hd hdd hneg s hs
  intro x hx
  rw [Finset.mem_singleton.1 hx]
  simp only [afVerts, Finset.mem_filter]
  exact ⟨F16.cpf_face_subset_verts Q.cs Q.chi _ (F16.OrbitApi.mem_atoms_iff.1 hs).1
    (Finset.mem_singleton_self v), hv⟩

/-- an atom lies in `jVerts` iff all its vertices have type in
`J(F)`. -/
theorem orbitC_induced_jVerts (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (d : Equiv.Perm Q.B) (hd : ∀ i j, Q.M (d i) (d j) = Q.M i j) :
    orbitC (induced (coxeterComplex Q.cs) (jVerts Q F)) (coxAct Q.cs u d hd) =
      induced (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd)) (jAtoms Q F u d hd) := by
  rw [HXT27.orbitC_induced]
  unfold jAtoms
  congr 1
  congr 1
  ext s
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hsub⟩
    refine ⟨hs, fun v hv => ?_⟩
    have hvJ := hsub hv
    unfold jVerts at hvJ
    rw [Finset.mem_filter] at hvJ
    exact hvJ.2
  · rintro ⟨hs, hcol⟩
    refine ⟨hs, fun v hv => ?_⟩
    have hsX : s ∈ coxeterComplex Q.cs := (F16.OrbitApi.mem_atoms_iff.1 hs).1
    have hvX : ({v} : Finset (CoxVertex Q.cs)) ∈ coxeterComplex Q.cs :=
      (coxeterComplex_isComplex Q.cs).2 s hsX {v} (Finset.singleton_subset_iff.2 hv)
    unfold jVerts verts
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨⟨s, hsX, hv⟩, hvX⟩, hcol v hv⟩

end Orb

end F75
