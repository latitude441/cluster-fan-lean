/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Tdim

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L80ODDH

open F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `phi = R^((h+1)/2)` on an atom: -/
noncomputable def phiAtom [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (A : AtomOf (CPFVtx B)) :
    AtomOf (CPFVtx B) :=
  ⟨A.val.image ((Rx χ)^[(χ.order + 1) / 2])⟩

/-- `R^(h+2)` fixes every vertex of `CPF(W)`. -/
def JV12_ODD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order →
      ∀ v ∈ verts (cpf cs χ), (Rx χ)^[χ.order + 2] v = v

/-- `K(S, w) ≅ K(SR, w)` for every `w`. -/
def ODDH_ISO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order → ∀ w : W,
      SimpIso (Kfw cs χ Refl.S w) (Kfw cs χ Refl.SR w)

/-- `K(SR, w)` is the image of `K(S, w)` under `phi = R^((h+1)/2)`, atom by atom. -/
def ODDH_MAP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs), Odd χ.order → ∀ w : W,
      Kfw cs χ Refl.SR w = (Kfw cs χ Refl.S w).image (fun A => A.image (phiAtom χ))

/-- the claim relative to its one cited input. -/
def UNIT_L80ODDH : Prop := JV12_ODD → ODDH_ISO ∧ ODDH_MAP

end L80ODDH

namespace HXL80ODDHAux

open F16 F18 HXRF.U01Aux
open HXRF.U04Aux.Extreme.HalfTurn (rotation rot_on rotation_faces)
open HXRF.U02Aux (atomEquiv mem_orbitC_image simpIso_of_ambient image_symm_image)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup
  CoxFactor.instFinite

/-- The ambient rotation permutation agrees with the library's rotation power on CPF vertices. -/
theorem rotation_pow_on_vertices (Q : CoxFactor) (n : ℕ) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ((rotation Q) ^ n) v = (Rx Q.chi)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rot_on Q (Rx_pow_mem_verts_cpf Q n v hv),
      Function.iterate_succ_apply']

/-- In odd Coxeter number the specified power intertwines the two twisted vertex maps. -/
theorem odd_twist (period : L80ODDH.JV12_ODD) (Q : CoxFactor) (ho : Odd Q.chi.order)
    (w : Q.G) (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[(Q.chi.order + 1) / 2] (Tmap Q.chi .S w v) =
      Tmap Q.chi .SR w ((Rx Q.chi)^[(Q.chi.order + 1) / 2] v) := by
  let k := (Q.chi.order + 1) / 2
  have hk : k + (k + 1) = Q.chi.order + 2 := by
    have hh := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  let u := act Q.cs w v
  have hu : u ∈ verts (cpf Q.cs Q.chi) := act_mem_verts_cpf Q w hv
  have hcancel := SRx_Sx_cancel_Rx Q k (Rx_pow_mem_verts_cpf Q (k + 1) u hu)
  rw [← Function.iterate_add_apply, hk, period Q.B Q.G Q.M Q.cs Q.irr Q.chi ho u hu] at hcancel
  change (Rx Q.chi)^[k] (Sx Q.chi u) = Sx Q.chi (Rx Q.chi (act Q.cs w ((Rx Q.chi)^[k] v)))
  rw [(Rx_iterate_intertwine Q k u hu).1, hcancel, Function.iterate_succ_apply']
  exact congrArg (fun x => Sx Q.chi (Rx Q.chi x)) (Rx_pow_comm_act Q k w v hv)

/-- Transport of faces in both directions, with the induced map identified on every source atom. -/
theorem odd_orbit_transport (period : L80ODDH.JV12_ODD) (Q : CoxFactor) (ho : Odd Q.chi.order)
    (w : Q.G) :
    SimpIso (Kfw Q.cs Q.chi .S w) (Kfw Q.cs Q.chi .SR w) ∧
      Kfw Q.cs Q.chi .SR w = (Kfw Q.cs Q.chi .S w).image (fun A => A.image (L80ODDH.phiAtom Q.chi)) := by
  classical
  let X := cpf Q.cs Q.chi
  let T := Tmap Q.chi .S w
  let U := Tmap Q.chi .SR w
  let k := (Q.chi.order + 1) / 2
  let e : Equiv.Perm (CPFVtx Q.B) := (rotation Q) ^ k
  have he {v : CPFVtx Q.B} (hv : v ∈ verts X) : e v = (Rx Q.chi)^[k] v :=
    rotation_pow_on_vertices Q k hv
  have faces (s : Finset (CPFVtx Q.B)) : s ∈ X ↔ s.image e ∈ X := by
    simpa only [X, e, zpow_natCast] using (rotation_faces Q (k : ℤ) s).symm
  have comm (s : Finset (CPFVtx Q.B)) (hs : s ∈ X) (v : CPFVtx Q.B) (hv : v ∈ s) :
      U (e v) = e (T v) := by
    have hx := cpf_face_subset_verts Q.cs Q.chi s hs hv
    have ht : T v ∈ verts X := (F44.jvtgt Q .S).1.1.mapsTo (act_mem_verts_cpf Q w hx)
    rw [he hx, he ht]
    exact (odd_twist period Q ho w v hx).symm
  have orbit_faces (A : Finset (AtomOf (CPFVtx Q.B))) :
      A ∈ orbitC X T ↔ A.image (atomEquiv e) ∈ orbitC X U :=
    mem_orbitC_image X X T U e faces comm A
  have atom_images (A : Finset (AtomOf (CPFVtx Q.B))) (hA : A ∈ orbitC X T) :
      A.image (atomEquiv e) = A.image (L80ODDH.phiAtom Q.chi) := by
    apply Finset.image_congr
    intro a ha
    have hatom := ((HXRF.U02Aux.mem_orbitC_iff X T A).mp hA).1 a ha
    have has : a.val ∈ X := (Finset.mem_filter.mp hatom).1
    change AtomOf.mk (a.val.image e) = AtomOf.mk (a.val.image (Rx Q.chi)^[k])
    exact congrArg AtomOf.mk (Finset.image_congr fun v hv => he (cpf_face_subset_verts Q.cs Q.chi a.val has hv))
  constructor
  · exact simpIso_of_ambient (orbitC X T) (orbitC X U)
      (OrbitApi.orbitC_isComplex X T (cpf_isComplex Q.cs Q.chi))
      (OrbitApi.orbitC_isComplex X U (cpf_isComplex Q.cs Q.chi)) (atomEquiv e) orbit_faces
  · change orbitC X U = (orbitC X T).image (fun A => A.image (L80ODDH.phiAtom Q.chi))
    ext A
    constructor
    · intro hA
      let C := A.image (atomEquiv e).symm
      have hCA : C.image (atomEquiv e) = A := image_symm_image (atomEquiv e) A
      have hC : C ∈ orbitC X T := (orbit_faces C).mpr (by rwa [hCA])
      exact Finset.mem_image.mpr ⟨C, hC, (atom_images C hC).symm.trans hCA⟩
    · intro hA
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      rw [← atom_images C hC]
      exact (orbit_faces C).mp hC

end HXL80ODDHAux

theorem L80ODDH.unitProof_L80ODDH : L80ODDH.UNIT_L80ODDH := by
  intro period
  constructor <;> intro B W _ _ M _ _ cs hi χ ho w
  all_goals
    have h := HXL80ODDHAux.odd_orbit_transport period
      { B := B, G := W, M := M, cs := cs, chi := χ, irr := hi } ho w
  · exact h.1
  · exact h.2
