/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Orb
public import Library.Base075.Tr
public import Library.Base016.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace OrbIso

open F1 F2 F16 F18 OrbDefs

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- hand: a piece
without eigenvalue `-1` is simplicially isomorphic to the `J(F)`-part of the fixed sphere.  Proof: -/
theorem piece_simpIso_fixedSphere (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (d : Equiv.Perm Q.B) (hd : IsColDiag Q d) (hdd : d * d = 1)
    (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i))
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0) :
    SimpIso (piece Q (some F) u d)
      (induced (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1)) (jAtoms Q F u d hd.1)) := by
  rw [Orb.piece_eq_orbitC_af Q F u d hd hdd hneg, ← Orb.orbitC_induced_jVerts Q F u d hd.1]
  exact F16.Glue.simpIso_symm _ _ (Tr.orbitC_transport_J Q F u d hd hiota)

end OrbIso

end F75
