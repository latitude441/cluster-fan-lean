/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.OrbDefs
public import Library.Base001.Sphere
public import Library.Base002.Main
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base037.Glue
public import Library.Base043.Main
public import Library.Tools028.Main
public import Library.Tools029.Main
public import Library.Tools030.Main
public import Library.Tools031.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Tr

open F1 F2 F16 F18 OrbDefs

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- A vertex of `X` is an element whose singleton is a face. -/
private lemma tr_mem_verts_iff {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (v : V) :
    v ∈ verts X ↔ ({v} : Finset V) ∈ X := by
  unfold verts
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩⟩

/-- the vertices of an induced subcomplex `X[A]` are the vertices of `X` that lie in `A`. -/
private lemma tr_mem_verts_induced {V : Type*} [LinearOrder V] (X : Finset (Finset V))
    (A : Finset V) (v : V) : v ∈ verts (induced X A) ↔ v ∈ verts X ∧ v ∈ A := by
  rw [tr_mem_verts_iff, tr_mem_verts_iff, F1.Sphere.mem_induced, Finset.singleton_subset_iff]

/-- Every Coxeter vertex `⟨t, q⟩` is a vertex of `Σ(W)` (it lies in the chamber of `q.out`). -/
private lemma tr_mem_verts_cox (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)]
    (v : CoxVertex Q.cs) : v ∈ verts (coxeterComplex Q.cs) := by
  rw [tr_mem_verts_iff]
  refine (F2.CoxLinks.mem_coxeterComplex_iff_common Q.cs {v}).mpr ⟨v.2.out, ?_⟩
  intro x hx
  rw [Finset.mem_singleton.mp hx]
  exact QuotientGroup.out_eq' v.2

/-- simple roots are injective. -/
private lemma tr_jCol_iff (Q : CoxFactor) (F : Refl) (t : Q.B) :
    jCol Q F t = true ↔ t ∈ HXT31.Jtype Q.cs Q.chi F := by
  cases F with
  | S =>
    show (!Q.chi.colour t) = true ↔ ∃ i, Q.chi.colour i = false ∧ -simpleRoot t = -simpleRoot i
    constructor
    · intro h
      exact ⟨t, by simpa using h, rfl⟩
    · rintro ⟨i, hi, heq⟩
      rw [HXT31.neg_simple_inj Q heq]
      simpa using hi
  | SR =>
    show Q.chi.colour (opp Q.cs Set.univ t) = true ↔
      ∃ i, Q.chi.colour i = true ∧ -simpleRoot (opp Q.cs Set.univ t) = -simpleRoot i
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨i, hi, heq⟩
      rw [HXT31.neg_simple_inj Q heq]
      exact hi

/-- `J(F)` is stable under a colour-preserving diagram automorphism `d` commuting with `ι`. -/
private lemma tr_jCol_perm (Q : CoxFactor) (F : Refl) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i)) (t : Q.B) :
    jCol Q F (d t) = jCol Q F t := by
  cases F with
  | S =>
    show (!Q.chi.colour (d t)) = !Q.chi.colour t
    rw [hd.2 t]
  | SR =>
    show Q.chi.colour (opp Q.cs Set.univ (d t)) = Q.chi.colour (opp Q.cs Set.univ t)
    rw [hiota t, hd.2]

theorem orbitC_transport_J (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (d : Equiv.Perm Q.B) (hd : IsColDiag Q d)
    (hiota : ∀ i, opp Q.cs Set.univ (d i) = d (opp Q.cs Set.univ i)) :
    SimpIso (orbitC (induced (coxeterComplex Q.cs) (jVerts Q F)) (coxAct Q.cs u d hd.1))
      (orbitC (induced (cpf Q.cs Q.chi) (afVerts Q F)) (pieceT Q (some F) u d)) := by

  obtain ⟨ω, hω⟩ := F37.Glue.exists_isFundamentalWeights Q.cs
  have hω28 : HXT28.IsFundamentalWeights Q.M ω := hω
  have hω29 : HXT29.IsFundamentalWeights Q.M ω := hω
  have hω31 : HXT31.IsFundamentalWeights Q.M ω := hω
  have hinj : Function.Injective (HXT31.coxRay Q.cs ω) := HXT28.coxRay_injective Q.cs ω hω28
  have hmk : ∀ (t : Q.B) (z : Q.G),
      HXT31.coxRay Q.cs ω ⟨t, (QuotientGroup.mk z : Q.G ⧸ maxParabolic Q.cs t)⟩ =
        CoxeterSystem.geometricRepresentation Q.cs z (ω t) :=
    fun t z => HXT29.coxRay_rep Q.cs ω hω29 t z
  have hray : ∀ v : CoxVertex Q.cs,
      HXT31.coxRay Q.cs ω (HXT31.coxAct Q.cs u d hd.1 v) =
        CoxeterSystem.geometricRepresentation Q.cs u
          (Finsupp.mapDomain d (HXT31.coxRay Q.cs ω v)) :=
    fun v => HXT29.coxAct_ray Q.cs u d hd.1 ω hω29 v
  have hsign : ∀ v : CPFVtx Q.B, v ∈ verts (cpf Q.cs Q.chi) → v.root ∈ HXT31.AF Q.chi F →
      pieceT Q (some F) u d v =
        ⟨Finsupp.mapDomain d v.root,
          F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d v.pt)⟩ :=
    fun v hv ha => HXT30.pieceT_of_AF Q F u d hd v hv ha
  -- the two vertex sets: `verts Σ[J(F)]` = the `J(F)`-vertices, `verts CPF[A_F]` = the `A_F`-vertices
  have hvY : ∀ v : CoxVertex Q.cs,
      v ∈ verts (induced (coxeterComplex Q.cs) (jVerts Q F)) ↔ jCol Q F v.1 = true := by
    intro v
    rw [tr_mem_verts_induced, jVerts, Finset.mem_filter]
    exact ⟨fun h => h.2.2, fun h => ⟨tr_mem_verts_cox Q v, tr_mem_verts_cox Q v, h⟩⟩
  have hvY' : ∀ w : CPFVtx Q.B,
      w ∈ verts (induced (cpf Q.cs Q.chi) (afVerts Q F)) ↔
        w ∈ verts (cpf Q.cs Q.chi) ∧ w.root ∈ HXT30.AF Q.chi F := by
    intro w
    classical
    rw [tr_mem_verts_induced, afVerts, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

  have hbij : Set.BijOn (HXT31.cpfOfCox Q.cs ω F)
      ↑(verts (induced (coxeterComplex Q.cs) (jVerts Q F)))
      ↑(verts (induced (cpf Q.cs Q.chi) (afVerts Q F))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hJ : x.1 ∈ HXT31.Jtype Q.cs Q.chi F := (tr_jCol_iff Q F x.1).mp ((hvY x).mp hx)
      have hJ' : (HXT31.cpfOfCox Q.cs ω F x).root ∈ HXT31.AF Q.chi F := hJ
      exact (hvY' (HXT31.cpfOfCox Q.cs ω F x)).mpr
        ⟨HXT31.cpfOfCox_mem_verts Q F ω hω31 x hJ, hJ'⟩
    · intro x _ y _ hxy
      exact HXT31.cpfOfCox_injective Q F ω hinj hxy
    · intro w hw
      obtain ⟨hw1, hw2⟩ := (hvY' w).mp hw
      obtain ⟨x, hx, rfl⟩ := HXT31.cpfOfCox_surj Q F ω hω31 hmk w hw1 hw2
      exact ⟨x, (hvY x).mpr ((tr_jCol_iff Q F x.1).mpr hx), rfl⟩
  refine F43.orbitC_transport (induced (coxeterComplex Q.cs) (jVerts Q F))
    (induced (cpf Q.cs Q.chi) (afVerts Q F)) (coxAct Q.cs u d hd.1) (pieceT Q (some F) u d)
    (HXT31.cpfOfCox Q.cs ω F)
    (F1.Sphere.isComplex_induced _ _ (F2.coxeterComplex_isComplex Q.cs))
    (F1.Sphere.isComplex_induced _ _ (F16.cpf_isComplex Q.cs Q.chi)) ?_ hbij ?_ ?_
  ·
    intro v hv
    have h1 : jCol Q F v.1 = true := (hvY v).mp hv
    refine (hvY (coxAct Q.cs u d hd.1 v)).mpr ?_
    show jCol Q F (d v.1) = true
    rw [tr_jCol_perm Q F d hd hiota]
    exact h1
  ·
    intro t ht
    have hs : ∀ x ∈ t, x.1 ∈ HXT31.Jtype Q.cs Q.chi F :=
      fun x hx => (tr_jCol_iff Q F x.1).mp ((hvY x).mp (ht hx))
    have htJ : t ⊆ jVerts Q F := fun x hx => ((tr_mem_verts_induced _ _ x).mp (ht hx)).2
    have hmaps : ∀ x ∈ t,
        HXT31.cpfOfCox Q.cs ω F x ∈ verts (induced (cpf Q.cs Q.chi) (afVerts Q F)) :=
      fun x hx => Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr (ht hx)))
    have himg : t.image (HXT31.cpfOfCox Q.cs ω F) ⊆ afVerts Q F := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact ((tr_mem_verts_induced _ _ _).mp (hmaps x hx)).2
    have hf := HXT31.cpfOfCox_face_iff Q F ω hω31 hinj hmk t hs
    rw [F1.Sphere.mem_induced, F1.Sphere.mem_induced]
    exact ⟨fun h => ⟨hf.mp h.1, himg⟩, fun h => ⟨hf.mpr h.1, htJ⟩⟩
  ·
    intro v hv
    exact HXT31.cpfOfCox_equivariant Q F ω hω31 u d hd hiota hray hsign v
      ((tr_jCol_iff Q F v.1).mp ((hvY v).mp hv))

end Tr

end F75
