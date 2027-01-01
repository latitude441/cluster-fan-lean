/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base075.Basic
public import Library.Base002.Main
public import Library.Base009.Main
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base037.Glue
public import Library.Tools028.Main
public import Library.Tools029.Main
public import Library.Tools033.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F75

namespace Bal

open F1 F2 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- one colour `c` with `jCol Q F t = true ↔ χ(t) = c` for every type `t`.
`S`: `J(S)` = the white types, `c = false`.  `SR`: `h` even, `χ ∘ ι = χ`, `c = true`; `h` odd, `χ ∘ ι ≠ χ` pointwise, `c = false`. -/
private theorem jCol_iff_colour (Q : CoxFactor) (F : Refl) :
    ∃ c : Bool, ∀ t : Q.B, jCol Q F t = true ↔ Q.chi.colour t = c := by
  cases F with
  | S =>
    refine ⟨false, fun t => ?_⟩
    have key : ∀ b : Bool, (!b) = true ↔ b = false := by decide
    exact key (Q.chi.colour t)
  | SR =>
    have hcc := F9.lemmaCC Q.cs ((F16.Glue.isIrreducible_iff_F9 _).1 Q.irr) (F16.Glue.toF9 Q.chi)
    rcases Nat.even_or_odd (F16.Glue.toF9 Q.chi).order with he | ho
    · refine ⟨true, fun t => ?_⟩
      have h1 : Q.chi.colour (opp Q.cs Set.univ t) = Q.chi.colour t := hcc.1.mp he t
      show Q.chi.colour (opp Q.cs Set.univ t) = true ↔ Q.chi.colour t = true
      rw [h1]
    · refine ⟨false, fun t => ?_⟩
      have h1 : Q.chi.colour (opp Q.cs Set.univ t) ≠ Q.chi.colour t := hcc.2.1.mp ho t
      show Q.chi.colour (opp Q.cs Set.univ t) = true ↔ Q.chi.colour t = false
      have key : ∀ a b : Bool, a ≠ b → (a = true ↔ b = false) := by decide
      exact key _ _ h1

/-- `s` is an atom of the action all of whose
vertices have a type in `J(F)`. -/
private theorem emb_mem_jAtoms_iff (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)] (F : Refl) (u : Q.G)
    (d : Equiv.Perm Q.B) (hd : ∀ i j, Q.M (d i) (d j) = Q.M i j) (s : Finset (CoxVertex Q.cs)) :
    AtomOf.emb _ s ∈ jAtoms Q F u d hd ↔
      s ∈ atoms (coxeterComplex Q.cs) (coxAct Q.cs u d hd) ∧ ∀ v ∈ s, jCol Q F v.1 = true := by
  unfold jAtoms
  rw [Finset.mem_map', Finset.mem_filter]

/--  The library's
statement of `fixedSphere_induced_isCM`, token for token, with the hypothesis `hsph` last. -/
theorem fixedSphere_induced_isCM_of_sph (hT32 : RidgeColourEq) (Q : CoxFactor) [LinearOrder (CoxVertex Q.cs)]
    (F : Refl) (u : Q.G) (d : Equiv.Perm Q.B) (hd : IsColDiag Q d) (hdd : d * d = 1)
    (hneg : ∀ x : Q.B →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation Q.cs u (Finsupp.mapDomain d x) = -x → x = 0)
    (hsph : IsHomologySphere (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1))
      ((Module.finrank ℝ (LinearMap.ker
        ((CoxeterSystem.geometricRepresentation Q.cs u).comp (Finsupp.lmapDomain ℝ ℝ d) - LinearMap.id)) : ℤ) - 1)) :
    IsCM (induced (orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1)) (jAtoms Q F u d hd.1)) := by

  obtain ⟨ω, hω⟩ := F37.Glue.exists_isFundamentalWeights Q.cs
  have hω75 : IsFundamentalWeights Q.M ω := hω
  have hω28 : HXT28.IsFundamentalWeights Q.M ω := hω
  have hω29 : HXT29.IsFundamentalWeights Q.M ω := hω
  have hω33 : HXT33.IsFundamentalWeights Q.M ω := hω
  have hinj28 : Function.Injective (HXT28.coxRay Q.cs ω) := HXT28.coxRay_injective Q.cs ω hω28
  have hinj29 : Function.Injective (HXT29.coxRay Q.cs ω) := hinj28
  have hinj33 : Function.Injective (HXT33.coxRay Q.cs ω) := hinj28

  have hatoms : ∀ s ∈ atoms (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1),
      ∃ v, s = {v} ∧ coxAct Q.cs u d hd.1 v = v :=
    HXT29.atoms_coxAct Q.cs u d hd.1 ω hω29 hinj29 hdd hneg
  have hmap : ∀ t, Finsupp.mapDomain d (ω t) = ω (d t) :=
    HXT29.mapDomain_fundamentalWeights d hd.1 ω hω29
  -- 3. a `Fintype` on the atoms (`AtomOf V ≃ Finset V`)
  have : Fintype (AtomOf (CoxVertex Q.cs)) := by
    haveI : Fintype (CoxVertex Q.cs) := Fintype.ofFinite _
    exact Fintype.ofEquiv (Finset (CoxVertex Q.cs)) ⟨AtomOf.mk, AtomOf.val, fun _ => rfl, fun _ => rfl⟩

  obtain ⟨c, hc⟩ := jCol_iff_colour Q F
  obtain ⟨j, hj⟩ := HXT33.fixedFan_balanced Q.cs Q.chi ω hω33 u d hd.1 hinj33
    (HXT29.coxRay_rep Q.cs ω hω29) (HXT29.coxAct_mk Q.cs u d hd.1)
    (HXT29.geometricRepresentation_diagHom Q.cs d hd.1) hmap hatoms hneg hsph
    (fun K g hg hdK hn hfix ta tb hta htb y hy ha hb hab =>
      hT32 Q.cs Q.chi ω hω75 K g hg d hd.1 hdK hmap hn hfix ta tb hta htb y hy ha hb hab) c

  refine F2.induced_isCM_of_const _ _ (jAtoms Q F u d hd.1) j hsph ?_
  intro s hs
  rw [← hj s hs]
  congr 1

  have hsO : s ∈ orbitC (coxeterComplex Q.cs) (coxAct Q.cs u d hd.1) :=
    (F1.Glue.mem_facets_iff.mp hs).1
  ext a
  simp only [Finset.mem_inter, Finset.mem_filter]
  refine and_congr_right (fun ha => ?_)
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hsO).1 ha)
  obtain ⟨v, rfl, -⟩ := hatoms a' ha'
  rw [emb_mem_jAtoms_iff]
  change _ ↔ ∃ w ∈ ({v} : Finset (CoxVertex Q.cs)), Q.chi.colour w.1 = c
  constructor
  · rintro ⟨-, hJ⟩
    exact ⟨v, Finset.mem_singleton_self v, (hc v.1).mp (hJ v (Finset.mem_singleton_self v))⟩
  · rintro ⟨w, hw, hwc⟩
    rw [Finset.mem_singleton.mp hw] at hwc
    refine ⟨ha', fun x hx => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    exact (hc v.1).mpr hwc

end Bal

end F75
