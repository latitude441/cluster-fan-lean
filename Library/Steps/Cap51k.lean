/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Rot

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CAP51K

open F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

open Classical in
/-- the faces of `CPF` whose vertex vectors are all fixed by `w^2`. -/
noncomputable def cpfY (Q : F18.CoxFactor) (w : Q.G) : Finset (Finset (CPFVtx Q.B)) :=
  (cpf Q.cs Q.chi).filter fun s => ∀ v ∈ s, CoxeterSystem.geometricRepresentation Q.cs (w * w) v.pt = v.pt

/-- Proposition 5.1 of the capstone paper, the second clause. -/
def UNIT_CAP51K : Prop :=
  ∀ Q : F18.CoxFactor, ∀ (F : Refl) (w : Q.G),
    (∀ s ∈ cpfY Q w, s.image (Tmap Q.chi F w) ∈ cpfY Q w) ∧
    (∀ v ∈ verts (cpfY Q w), Tmap Q.chi F w (Tmap Q.chi F w v) = v) ∧
    Kfw Q.cs Q.chi F w = orbitC (cpfY Q w) (Tmap Q.chi F w)

end CAP51K

namespace HXCAP51KAux

open F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private theorem tmap_square (Q : CoxFactor) (F : Refl) (w : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F w (Tmap Q.chi F w v) = act Q.cs (w * w) v := by
  change Fx Q.chi F (act Q.cs w (Fx Q.chi F (act Q.cs w v))) = act Q.cs (w * w) v
  have hwv := F56.Base.act_mem_verts Q w hv
  rw [← F56.Base.fx_act Q F w hwv,
    F56.Base.fx_fx Q F (F56.Base.act_mem_verts Q w hwv), F56.Base.act_mul Q w w v]

private theorem tmap_image_mem_cpf (Q : CoxFactor) (F : Refl) (w : Q.G)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (Tmap Q.chi F w) ∈ cpf Q.cs Q.chi := by
  have hact := F16.act_mem_cpf Q.cs Q.chi s hs w
  change s.image (Fx Q.chi F ∘ act Q.cs w) ∈ cpf Q.cs Q.chi
  rw [← Finset.image_image]
  exact ((F56.Base.fx_isSimpAut Q F).2 _ (F56.Base.cpf_face_verts Q _ hact)).mp hact

private theorem mem_cpfY_iff_tmap_square (Q : CoxFactor) (F : Refl) (w : Q.G)
    {s : Finset (CPFVtx Q.B)} :
    s ∈ CAP51K.cpfY Q w ↔
      s ∈ cpf Q.cs Q.chi ∧ ∀ v ∈ s, Tmap Q.chi F w (Tmap Q.chi F w v) = v := by
  rw [CAP51K.cpfY, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hfix⟩
    refine ⟨hs, fun v hv => ?_⟩
    rw [tmap_square Q F w (F56.Base.cpf_face_verts Q s hs hv)]
    change CPFVtx.mk v.root (CoxeterSystem.geometricRepresentation Q.cs (w * w) v.pt) = v
    rw [hfix v hv]
  · rintro ⟨hs, hfix⟩
    refine ⟨hs, fun v hv => ?_⟩
    have hvfix := hfix v hv
    rw [tmap_square Q F w (F56.Base.cpf_face_verts Q s hs hv)] at hvfix
    exact congrArg CPFVtx.pt hvfix

private theorem invariant_mem_cpfY (Q : CoxFactor) (F : Refl) (w : Q.G)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi)
    (hT : s.image (Tmap Q.chi F w) = s) : s ∈ CAP51K.cpfY Q w := by
  refine (mem_cpfY_iff_tmap_square Q F w).mpr ⟨hs, ?_⟩
  have maps : ∀ {v : CPFVtx Q.B}, v ∈ s → Tmap Q.chi F w v ∈ s := by
    intro v hv
    rw [← hT]
    exact Finset.mem_image_of_mem (Tmap Q.chi F w) hv
  intro v hv
  have hsq := tmap_square Q F w (F56.Base.cpf_face_verts Q s hs hv)
  have hroot := congrArg CPFVtx.root hsq
  exact F16.cpf_root_injOn Q.cs Q.chi s hs _ (maps (maps hv)) v hv hroot

theorem tmap_image_mem_cpfY (Q : CoxFactor) (F : Refl) (w : Q.G)
    (s : Finset (CPFVtx Q.B)) (hs : s ∈ CAP51K.cpfY Q w) :
    s.image (Tmap Q.chi F w) ∈ CAP51K.cpfY Q w := by
  have hs' := (mem_cpfY_iff_tmap_square Q F w).mp hs
  refine (mem_cpfY_iff_tmap_square Q F w).mpr ⟨tmap_image_mem_cpf Q F w hs'.1, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact congrArg (Tmap Q.chi F w) (hs'.2 u hu)

theorem tmap_involutive_on_cpfY (Q : CoxFactor) (F : Refl) (w : Q.G)
    (v : CPFVtx Q.B) (hv : v ∈ verts (CAP51K.cpfY Q w)) :
    Tmap Q.chi F w (Tmap Q.chi F w v) = v := by
  have hface := (F18.JoinApi.mem_verts_iff (CAP51K.cpfY Q w) v).mp hv
  exact ((mem_cpfY_iff_tmap_square Q F w).mp hface).2 v (Finset.mem_singleton_self v)

private theorem atoms_cpf_eq_atoms_cpfY (Q : CoxFactor) (F : Refl) (w : Q.G) :
    atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w) = atoms (CAP51K.cpfY Q w) (Tmap Q.chi F w) := by
  apply Finset.ext
  intro s
  simp only [F16.OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨hs, hne, hT, hmin⟩
    refine ⟨invariant_mem_cpfY Q F w hs hT, hne, hT, ?_⟩
    intro t ht hts htn hTt
    exact hmin t ((mem_cpfY_iff_tmap_square Q F w).mp ht).1 hts htn hTt
  · rintro ⟨hs, hne, hT, hmin⟩
    refine ⟨((mem_cpfY_iff_tmap_square Q F w).mp hs).1, hne, hT, ?_⟩
    intro t ht hts htn hTt
    exact hmin t (invariant_mem_cpfY Q F w ht hTt) hts htn hTt

theorem kfw_eq_orbitC_cpfY (Q : CoxFactor) (F : Refl) (w : Q.G) :
    Kfw Q.cs Q.chi F w = orbitC (CAP51K.cpfY Q w) (Tmap Q.chi F w) := by
  unfold Kfw
  apply Finset.ext
  intro A
  simp only [F16.OrbitApi.mem_orbitC_iff, atoms_cpf_eq_atoms_cpfY Q F w]
  constructor
  · rintro ⟨hA, hface⟩
    refine ⟨hA, (mem_cpfY_iff_tmap_square Q F w).mpr ⟨hface, ?_⟩⟩
    intro v hv
    obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hA ha)
    have hfaceY := (F16.atoms_spec (CAP51K.cpfY Q w) (Tmap Q.chi F w) t ht).1
    exact ((mem_cpfY_iff_tmap_square Q F w).mp hfaceY).2 v hva
  · rintro ⟨hA, hface⟩
    exact ⟨hA, ((mem_cpfY_iff_tmap_square Q F w).mp hface).1⟩

end HXCAP51KAux

theorem CAP51K.unitProof_CAP51K : CAP51K.UNIT_CAP51K := by
  intro Q F w
  exact ⟨HXCAP51KAux.tmap_image_mem_cpfY Q F w,
    HXCAP51KAux.tmap_involutive_on_cpfY Q F w,
    HXCAP51KAux.kfw_eq_orbitC_cpfY Q F w⟩
