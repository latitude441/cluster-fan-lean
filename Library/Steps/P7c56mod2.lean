/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base004.RelChain
public import Library.Base052.Shared
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Data.ZMod.Basic
public import Library.Steps.P7pflat
public import Library.Steps.P4rk2
public import Library.StepsTwo.P2cs
public import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperVII

open Classical BigOperators F16 F18

noncomputable section

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- The fixed space of the square in the geometric representation. -/
def fixedSquare (Q : CoxFactor) (w : Q.G) : Submodule ℝ (Q.B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w ^ 2) - LinearMap.id)

/-- The faces of the parking complex whose vertex vectors span a subspace of `Y`. -/
def parkingOn (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    Finset (Finset (CPFVtx Q.B)) :=
  (cpf Q.cs Q.chi).filter fun s => ∀ v ∈ s, v.pt ∈ Y

/-- The contribution of the empty face to reduced Euler characteristic is `-1`. -/
def reducedEuler {V : Type} (X : Finset (Finset V)) : ℤ :=
  -(∑ s ∈ X, (-1 : ℤ) ^ s.card)

/-- The sphere number is the absolute reduced Euler characteristic of the atom complex. -/
def sphereNumber (Q : CoxFactor) (F : Refl) (w : Q.G) : ℕ :=
  (reducedEuler (Kfw Q.cs Q.chi F w)).natAbs

/-- The signed action on augmented simplicial chains descends to integral homology. -/
def relabelHomology {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (e : Equiv.Perm V) (i : ℤ) : F1.homology X i →ₗ[ℤ] F1.homology (F4.relabel e X) i := by
  let X' := F4.relabel e X
  let Z := LinearMap.ker (F1.bd X i (i - 1))
  let Z' := LinearMap.ker (F1.bd X' i (i - 1))
  let φ (j : ℤ) := F4.RelChain.chainEquiv e X j
  let f : Z →ₗ[ℤ] Z' :=
    ((φ i).toLinearMap.comp Z.subtype).codRestrict Z' (fun z => by
      change F1.bd X' i (i - 1) (φ i z.val) = 0
      rw [F4.RelChain.bd_chainEquiv, LinearMap.mem_ker.mp z.property, map_zero])
  refine Submodule.mapQ ((LinearMap.range (F1.bd X (i + 1) i)).comap Z.subtype)
    ((LinearMap.range (F1.bd X' (i + 1) i)).comap Z'.subtype) f ?_
  intro z hz
  change ∃ b, F1.bd X (i + 1) i b = z.val at hz
  obtain ⟨b, hb⟩ := hz
  change ∃ b', F1.bd X' (i + 1) i b' = φ i z.val
  exact ⟨φ (i + 1) b, (F4.RelChain.bd_chainEquiv e X (i + 1) i b).trans
    (congrArg (φ i) hb)⟩

/-- The induced endomorphism when the relabelling preserves the complex. -/
def homologyAction {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (e : Equiv.Perm V) (he : F4.relabel e X = X) (i : ℤ) :
    Module.End ℤ (F1.homology X i) :=
  cast (congrArg (fun L => F1.homology X i →ₗ[ℤ] F1.homology L i) he) (relabelHomology X e i)

/-- `CoxFactor` bundles the finite irreducible Coxeter system and its bipartition.
Here `false` names `J'` and `true` names `J`. The Coxeter number `chi.order` is the
order of the inverse of the paper's Coxeter element. The permutation extends `g`
off the vertices to define the signed simplicial chain relabelling. -/
def Corollary56 : Prop :=
  ∀ (Q : CoxFactor) (_ : 2 ≤ Fintype.card Q.B) (F : Refl) (w : Q.G),
    let Y := fixedSquare Q w
    let d := Module.finrank ℝ Y
    let X := parkingOn Q Y
    let g := Tmap Q.chi F w
    let i : ℤ := (d : ℤ) - 1
    let H_Y := F1.homology X i
    (∀ v ∈ F16.verts X, g (g v) = v) ∧
    ∃ (e : Equiv.Perm (CPFVtx Q.B)) (he : F4.relabel e X = X),
      (∀ v ∈ F16.verts X, e v = g v) ∧
      let gH : Module.End ℤ H_Y := homologyAction X e he i
      let f := (gH - LinearMap.id).baseChange (ZMod 2)
      (sphereNumber Q F w : ℤ) =
        ((Q.chi.order : ℤ) + 1) ^ d - 2 * (Module.finrank (ZMod 2) f.range : ℤ)

private theorem act_sq_on_vertex (Q : CoxFactor) (F : Refl) (w : Q.G)
    {v : CPFVtx Q.B} (hv : v ∈ F16.verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F w (Tmap Q.chi F w v) = act Q.cs (w ^ 2) v := by
  have hw := F52.Shared.act_mem_verts Q w hv
  change Fx Q.chi F (act Q.cs w (Fx Q.chi F (act Q.cs w v))) = _
  rw [← F52.Shared.fx_act Q F w hw,
    F52.Shared.fx_fx Q F (F52.Shared.act_mem_verts Q w hw),
    pow_two, F52.Shared.act_mul]

private theorem mem_fixedSquare_iff (Q : CoxFactor) (w : Q.G) (v : CPFVtx Q.B) :
    v.pt ∈ fixedSquare Q w ↔ act Q.cs (w ^ 2) v = v := by
  cases v
  simp [fixedSquare, act, LinearMap.sub_apply, sub_eq_zero]

private theorem vertex_of_face {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : F1.IsComplex X) {s : Finset V} (hs : s ∈ X) {v : V} (hv : v ∈ s) :
    v ∈ F16.verts X := by
  unfold F16.verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨⟨s, hs, hv⟩, hX.2 s hs {v} (Finset.singleton_subset_iff.mpr hv)⟩

private theorem parkingOn_isComplex (Q : CoxFactor) (Y : Submodule ℝ (Q.B →₀ ℝ)) :
    F1.IsComplex (parkingOn Q Y) := by
  have h := F16.cpf_isComplex Q.cs Q.chi
  refine ⟨Finset.mem_filter.mpr ⟨h.1, by simp⟩, ?_⟩
  intro s hs t ht
  obtain ⟨hs, hy⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨h.2 s hs t ht, fun v hv => hy v (ht hv)⟩

private theorem restricted_square (Q : CoxFactor) (F : Refl) (w : Q.G)
    {v : CPFVtx Q.B} (hv : v ∈ F16.verts (parkingOn Q (fixedSquare Q w))) :
    Tmap Q.chi F w (Tmap Q.chi F w v) = v := by
  have hs := (Finset.mem_filter.mp (show v ∈ F16.verts _ from hv)).2
  obtain ⟨hV, hY⟩ := Finset.mem_filter.mp hs
  rw [act_sq_on_vertex Q F w (F16.cpf_face_subset_verts Q.cs Q.chi _ hV (Finset.mem_singleton_self v))]
  exact (mem_fixedSquare_iff Q w v).mp (hY v (Finset.mem_singleton_self v))

private theorem image_restricted (Q : CoxFactor) (F : Refl) (w : Q.G)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ parkingOn Q (fixedSquare Q w)) :
    s.image (Tmap Q.chi F w) ∈ parkingOn Q (fixedSquare Q w) := by
  obtain ⟨hs', hy⟩ := Finset.mem_filter.mp hs
  have hw := F16.act_mem_cpf Q.cs Q.chi s hs' w
  have hF := (F52.Shared.fx_isSimpAut Q F).2 _
    (F16.cpf_face_subset_verts Q.cs Q.chi _ hw)
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [Finset.image_image] at hF
    exact hF.mp hw
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    have hvX := F16.cpf_face_subset_verts Q.cs Q.chi s hs' hv
    have hgvX : Tmap Q.chi F w v ∈ F16.verts (cpf Q.cs Q.chi) :=
      F52.Shared.fx_mem_verts Q F (F52.Shared.act_mem_verts Q w hvX)
    have hgg := restricted_square Q F w (vertex_of_face (parkingOn_isComplex Q _) hs hv)
    apply (mem_fixedSquare_iff Q w _).mpr
    rw [← act_sq_on_vertex Q F w hgvX, hgg]

private theorem invariant_face_mem_restriction (Q : CoxFactor) (F : Refl) (w : Q.G)
    {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi)
    (hg : s.image (Tmap Q.chi F w) = s) :
    s ∈ parkingOn Q (fixedSquare Q w) := by
  refine Finset.mem_filter.mpr ⟨hs, ?_⟩
  intro v hv
  have hgv := F16.OrbitApi.mem_of_image_eq hg hv
  have hggv := F16.OrbitApi.mem_of_image_eq hg hgv
  have hsq := act_sq_on_vertex Q F w (F16.cpf_face_subset_verts Q.cs Q.chi s hs hv)
  have hroot : (Tmap Q.chi F w (Tmap Q.chi F w v)).root = v.root := by
    rw [hsq]
    rfl
  have hgg := F16.cpf_root_injOn Q.cs Q.chi s hs _ hggv v hv hroot
  exact (mem_fixedSquare_iff Q w v).mpr (hsq.symm.trans hgg)

/-- The orbit complex is already supported on the fixed space of the square. -/
theorem fixedOrbit_restriction (Q : CoxFactor) (F : Refl) (w : Q.G) :
    Kfw Q.cs Q.chi F w =
      orbitC (parkingOn Q (fixedSquare Q w)) (Tmap Q.chi F w) := by
  let K := cpf Q.cs Q.chi
  let X := parkingOn Q (fixedSquare Q w)
  let g := Tmap Q.chi F w
  change orbitC K g = orbitC X g
  have ha : atoms K g = atoms X g := by
    ext s
    rw [F16.OrbitApi.mem_atoms_iff, F16.OrbitApi.mem_atoms_iff]
    constructor
    · rintro ⟨hs, hn, hi, hm⟩
      exact ⟨invariant_face_mem_restriction Q F w hs hi, hn, hi,
        fun t ht => hm t (Finset.mem_filter.mp ht).1⟩
    · rintro ⟨hs, hn, hi, hm⟩
      exact ⟨(Finset.mem_filter.mp hs).1, hn, hi,
        fun t ht hts htn hti => hm t (invariant_face_mem_restriction Q F w ht hti) hts htn hti⟩
  ext A
  rw [F16.OrbitApi.mem_orbitC_iff, F16.OrbitApi.mem_orbitC_iff, ← ha]
  constructor
  · rintro ⟨hA, hU⟩
    have h : A.biUnion AtomOf.val ∈ (orbitC K g).image (fun B => B.biUnion AtomOf.val) :=
      Finset.mem_image_of_mem _ (F16.OrbitApi.mem_orbitC_iff.mpr ⟨hA, hU⟩)
    rw [(F16.OrbitApi.orbitC_faces K g (F16.cpf_isComplex Q.cs Q.chi)).1] at h
    exact ⟨hA, invariant_face_mem_restriction Q F w hU (Finset.mem_filter.mp h).2⟩
  · rintro ⟨hA, hU⟩
    exact ⟨hA, (Finset.mem_filter.mp hU).1⟩

private def extendInvolution {V : Type} [DecidableEq V] (s : Finset V) (g : V → V)
    (hm : ∀ v ∈ s, g v ∈ s) (hg : ∀ v ∈ s, g (g v) = v) : Equiv.Perm V := by
  let f := fun v => if v ∈ s then g v else v
  have hf : Function.Involutive f := by
    intro v
    by_cases hv : v ∈ s
    · simp [f, hv, hm v hv, hg v hv]
    · simp [f, hv]
  exact ⟨f, f, hf, hf⟩

private theorem relabel_eq_of_involution {V : Type} [LinearOrder V] (X : Finset (Finset V))
    (hX : F1.IsComplex X) (g : V → V) (e : Equiv.Perm V)
    (he : ∀ v ∈ F16.verts X, e v = g v) (hg : ∀ v ∈ F16.verts X, g (g v) = v)
    (hm : ∀ s ∈ X, s.image g ∈ X) : F4.relabel e X = X := by
  have hmap : ∀ s ∈ X, s.map e.toEmbedding = s.image g := by
    intro s hs
    rw [Finset.map_eq_image]
    exact Finset.image_congr (fun v hv => he v (vertex_of_face hX hs hv))
  ext s
  unfold F4.relabel
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hmap t ht]
    exact hm t ht
  · intro hs
    refine ⟨s.image g, hm s hs, ?_⟩
    rw [hmap _ (hm s hs), Finset.image_image]
    exact (Finset.image_congr (g := id) (fun v hv => hg v (vertex_of_face hX hs hv))).trans
      Finset.image_id

private theorem orbit_atoms {V : Type} [LinearOrder V] {X : Finset (Finset V)} {g : V → V}
    {A : Finset (AtomOf V)} (hA : A ∈ orbitC X g) {a : AtomOf V} (ha : a ∈ A) :
    a.val ∈ atoms X g := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hA).1 ha)
  exact hs

private theorem orbit_union_nonempty {V : Type} [LinearOrder V] {X : Finset (Finset V)} {g : V → V}
    {A : Finset (AtomOf V)} (hA : A ∈ orbitC X g) :
    (A.biUnion AtomOf.val).Nonempty ↔ A.Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha, _⟩ := Finset.mem_biUnion.mp hv
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.mp (orbit_atoms hA ha)).2.1
    exact ⟨v, Finset.mem_biUnion.mpr ⟨a, ha, hv⟩⟩

private theorem orbit_union_subset {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : F1.IsComplex X) {g : V → V} {A B : Finset (AtomOf V)}
    (hA : A ∈ orbitC X g) (hB : B ∈ orbitC X g)
    (h : A.biUnion AtomOf.val ⊆ B.biUnion AtomOf.val) : A ⊆ B := by
  intro a ha
  have hAtom := orbit_atoms hA ha
  obtain ⟨v, hv⟩ := (F16.OrbitApi.mem_atoms_iff.mp hAtom).2.1
  obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (h (Finset.mem_biUnion.mpr ⟨a, ha, hv⟩))
  have hab : a.val = b.val := F16.OrbitApi.atom_eq_of_mem hX hAtom (orbit_atoms hB hb) hv hvb
  cases a
  cases b
  cases hab
  exact hb

/-- Union of atoms presents the fixed face poset of the involution. -/
private theorem presents_orbit {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : F1.IsComplex X) (τ : LLLATL.SimplicialInvolution X) (g : V → V)
    (he : ∀ v ∈ F16.verts X, τ.perm v = g v) :
    LLLATL.PresentsFixedComplex τ (orbitC X g) := by
  have hi : ∀ s ∈ X, s.map τ.perm.toEmbedding = s.image g := by
    intro s hs
    rw [Finset.map_eq_image]
    exact Finset.image_congr (fun v hv => he v (vertex_of_face hX hs hv))
  obtain ⟨hImage, hInj⟩ := F16.OrbitApi.orbitC_faces X g hX
  let f : LLLATL.FacePoset (orbitC X g) → LLLATL.StableFacePoset τ := fun A =>
    ⟨A.val.biUnion AtomOf.val, by
      have h := Finset.mem_image_of_mem (fun B => B.biUnion AtomOf.val) A.property.1
      rw [hImage] at h
      obtain ⟨hX', hInvariant⟩ := Finset.mem_filter.mp h
      exact ⟨hX', (orbit_union_nonempty A.property.1).mpr A.property.2,
        (hi _ hX').trans hInvariant⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro A B h
      apply Subtype.ext
      exact hInj A.property.1 B.property.1 (congrArg Subtype.val h)
    · intro t
      have ht : t.val ∈ X.filter (fun s => s.image g = s) :=
        Finset.mem_filter.mpr ⟨t.property.1, (hi _ t.property.1).symm.trans t.property.2.2⟩
      rw [← hImage] at ht
      obtain ⟨A, hA, hEq⟩ := Finset.mem_image.mp ht
      have hAn : A.Nonempty := (orbit_union_nonempty hA).mp (hEq.symm ▸ t.property.2.1)
      exact ⟨⟨A, hA, hAn⟩, Subtype.ext hEq⟩
  refine ⟨F16.OrbitApi.orbitC_isComplex X g hX, ⟨⟨Equiv.ofBijective f hf, ?_⟩⟩⟩
  intro A B
  change A.val.biUnion AtomOf.val ⊆ B.val.biUnion AtomOf.val ↔ A.val ⊆ B.val
  exact ⟨orbit_union_subset hX A.property.1 B.property.1,
    Finset.biUnion_subset_biUnion_of_subset_left _⟩

private theorem orbit_dim_le {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : F1.IsComplex X) (g : V → V) : F1.dim (orbitC X g) ≤ F1.dim X := by
  have h : (orbitC X g).sup Finset.card ≤ X.sup Finset.card := by
    apply Finset.sup_le
    intro A hA
    have hDisj : (A : Set (AtomOf V)).PairwiseDisjoint AtomOf.val := by
      intro a ha b hb hab
      change Disjoint a.val b.val
      rw [Finset.disjoint_left]
      intro v hva hvb
      apply hab
      have hev := F16.OrbitApi.atom_eq_of_mem hX (orbit_atoms hA ha) (orbit_atoms hA hb) hva hvb
      cases a
      cases b
      cases hev
      rfl
    exact (Finset.card_le_card_biUnion hDisj
        (fun a ha => (F16.OrbitApi.mem_atoms_iff.mp (orbit_atoms hA ha)).2.1)).trans
      (Finset.le_sup (f := Finset.card) (F16.OrbitApi.mem_orbitC_iff.mp hA).2)
  unfold F1.dim
  omega

private theorem transport_homology_class {V : Type} [LinearOrder V]
    {X X' : Finset (Finset V)} (h : X' = X) (i : ℤ)
    (f : F1.homology X i →ₗ[ℤ] F1.homology X' i) (z c : LLLATL.cycles X i)
    (c' : LLLATL.cycles X' i)
    (hf : f ((LLLATL.boundariesInCycles X i).mkQ z) = (LLLATL.boundariesInCycles X' i).mkQ c')
    (hc : ∀ (t : F1.faces X i) (t' : F1.faces X' i), t.val = t'.val → c.val t = c'.val t') :
    (cast (congrArg (fun L => F1.homology X i →ₗ[ℤ] F1.homology L i) h) f)
      ((LLLATL.boundariesInCycles X i).mkQ z) = (LLLATL.boundariesInCycles X i).mkQ c := by
  subst X'
  change f ((LLLATL.boundariesInCycles X i).mkQ z) = _
  rw [hf]
  exact congrArg (LLLATL.boundariesInCycles X i).mkQ
    (Subtype.ext (funext fun t => (hc t t rfl).symm))

private theorem homologyAction_agrees {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (τ : LLLATL.SimplicialInvolution X) (he : F4.relabel τ.perm X = X) (i : ℤ) :
    homologyAction X τ.perm he i = (LLLATL.homologyAction τ i).act := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (LLLATL.boundariesInCycles X i).mkQ_surjective x
  let c : LLLATL.cycles (F4.relabel τ.perm X) i :=
    ⟨F4.RelChain.chainEquiv τ.perm X i z.val, by
      apply LinearMap.mem_ker.mpr
      rw [F4.RelChain.bd_chainEquiv, LinearMap.mem_ker.mp z.property, map_zero]⟩
  change _ = (LLLATL.boundariesInCycles X i).mkQ (LLLATL.cycleAction τ i z)
  refine transport_homology_class he i (relabelHomology X τ.perm i) z _ c rfl ?_
  intro t t' ht
  let s := LLLATL.facePerm τ i t
  have hImage : F4.RelChain.faceEquiv τ.perm X i s = t' := by
    apply Subtype.ext
    rw [F4.RelChain.faceEquiv_coe]
    exact (LLLATL.map_twice τ t.val).trans ht
  change LLLATL.orientation τ t.val * z.val s = F4.RelChain.chainEquiv τ.perm X i z.val t'
  rw [← hImage, F4.RelChain.chainEquiv_apply_fe]
  have hSign : F4.RelChain.relSign τ.perm s.val = LLLATL.orientation τ s.val :=
    (P4THIVLat.orientation_eq_isgn τ s.val).symm
  rw [hSign]
  exact congrArg (fun b : ℤ => b * z.val s) (LLLATL.orientation_map τ t.val).symm

private theorem sphereNumber_eq_multiplicity (Q : CoxFactor) (F : Refl) (w : Q.G)
    {N : ℕ} (hN : (N : ℚ) = SG3N.NF Q F w) : N = sphereNumber Q F w := by
  let K := Kfw Q.cs Q.chi F w
  have hr : LCTRE.rchi K = reducedEuler K := by
    simp [LCTRE.rchi, reducedEuler, Finset.sum_neg_distrib]
  have hs (j : ℤ) : |LTJ.sg j| = 1 := by
    unfold LTJ.sg
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ j) with h | h <;> simp [h]
  have he := congrArg (fun x : ℚ => |x|) hN
  change |(N : ℚ)| = |SG3N.NF Q F w| at he
  rw [abs_of_nonneg (Nat.cast_nonneg N), SG3N.NF, abs_mul, hs, one_mul, hr] at he
  change (N : ℚ) = |(reducedEuler K : ℚ)| at he
  change N = (reducedEuler K).natAbs
  by_cases hz : 0 ≤ reducedEuler K
  · have hz' : (0 : ℚ) ≤ (reducedEuler K : ℚ) := by exact_mod_cast hz
    rw [abs_of_nonneg hz'] at he
    have hi : (N : ℤ) = reducedEuler K := by exact_mod_cast he
    simpa using congrArg Int.natAbs hi
  · have hz' : (reducedEuler K : ℚ) < 0 := by exact_mod_cast (lt_of_not_ge hz)
    rw [abs_of_neg hz'] at he
    have hi : (N : ℤ) = -reducedEuler K := by exact_mod_cast he
    simpa using congrArg Int.natAbs hi

open private flat_shelling from Library.Steps.P7pflat

private theorem fixedSquare_isFlat (Q : CoxFactor) (w : Q.G) :
    P2T1.IsFlat Q.cs (fixedSquare Q w) := by
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  exact HXP2CSAux.isFlat_fixSp Q.cs (w ^ 2)

set_option maxHeartbeats 1500000 in
private theorem rank_for_fixedOrbit (Q : CoxFactor) (F : Refl) (w : Q.G)
    (τ : LLLATL.SimplicialInvolution (parkingOn Q (fixedSquare Q w)))
    (he : ∀ v ∈ F16.verts (parkingOn Q (fixedSquare Q w)), τ.perm v = Tmap Q.chi F w v)
    (hr : F4.relabel τ.perm (parkingOn Q (fixedSquare Q w)) = parkingOn Q (fixedSquare Q w)) :
    let d := Module.finrank ℝ (fixedSquare Q w)
    let X := parkingOn Q (fixedSquare Q w)
    let f := (homologyAction X τ.perm hr ((d : ℤ) - 1) - LinearMap.id).baseChange (ZMod 2)
    (sphereNumber Q F w : ℤ) =
      ((Q.chi.order : ℤ) + 1) ^ d - 2 * (Module.finrank (ZMod 2) f.range : ℤ) := by
  let Y := fixedSquare Q w
  let e := Module.finrank ℝ Y
  let X := parkingOn Q Y
  let m : ℤ := (e : ℤ) - 1
  let K := Kfw Q.cs Q.chi F w
  let k := F1.dim K
  let N := sphereNumber Q F w
  have hX := parkingOn_isComplex Q Y
  have hY := fixedSquare_isFlat Q w
  have hm : F1.dim X = m := (flat_shelling Q Y hY).2
  have hdim : k ≤ m := by
    rw [← hm]
    change F1.dim (Kfw Q.cs Q.chi F w) ≤ _
    rw [fixedOrbit_restriction Q F w]
    exact orbit_dim_le hX _
  have hLow : -1 ≤ k := by unfold k F1.dim; omega
  have hPresent : LLLATL.PresentsFixedComplex τ K := by
    change LLLATL.PresentsFixedComplex τ (Kfw Q.cs Q.chi F w)
    rw [fixedOrbit_restriction Q F w]
    exact presents_orbit hX τ _ he
  obtain ⟨hAmbient, _, _, hRank⟩ := P7PFLAT.unitProof_P7PFLAT Q Y hY
  obtain ⟨hFixed, N', hN', hFree⟩ := P4THIVLat.kfwHomology Q F w
  have hSphere : N' = N := sphereNumber_eq_multiplicity Q F w hN'
  have hFixedFree : Nonempty (F1.homology K k ≃ₗ[ℤ] (Fin N → ℤ)) := by
    rw [← hSphere]
    exact hFree
  let c := (Module.finrank ℤ (F1.homology X m) - N) / 2
  have hLattice : LLLATL.STMT_LATL.{0, 0} := LULATFU.unitProof_LATFU
  obtain ⟨E, hE⟩ := hLattice X τ K m k N hX hm hPresent hLow hdim hAmbient hFixed hFixedFree
  have hRankSum := E.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hRankSum
  have hRank' : Module.finrank ℤ (F1.homology X m) = (Q.chi.order + 1) ^ e := hRank
  let E' := E.trans (P4THIVLat.tailEquiv N c)
  let s : ℤ := if Even (m - k) then 1 else -1
  have hCoordinates (x : F1.homology X m) :
      E' ((LLLATL.homologyAction τ m).act x) =
        ((fun i => s * (E' x).1 i), fun j => ((E' x).2 j).swap) := by
    rw [LinearEquiv.trans_apply, hE x]
    change P4THIVLat.tailEquiv N c _ = _
    convert P4THIVLat.final_coords N c s (E x) using 1
    · by_cases h : Even (m - k) <;>
        simp [LLLATL.productAction, LLLATL.signedCopies, LLLATL.regularCopies, s, h] <;>
        first | rfl | exact ⟨rfl, rfl⟩
    · rfl
  have hSign : s = 1 ∨ s = -1 := by by_cases h : Even (m - k) <;> simp [s, h]
  have h2 := HXP4RK2Aux.finrank_baseChange_sub_id_of_swap_pairs
    (LLLATL.homologyAction τ m).act E' hCoordinates hSign
  change (N : ℤ) = ((Q.chi.order : ℤ) + 1) ^ e -
    2 * (Module.finrank (ZMod 2)
      ((homologyAction X τ.perm hr m - LinearMap.id).baseChange (ZMod 2)).range : ℤ)
  rw [homologyAction_agrees, h2]
  have hSum : (Q.chi.order + 1) ^ e = N + (c + c) := hRank'.symm.trans hRankSum
  have hSumZ : ((Q.chi.order : ℤ) + 1) ^ e = (N : ℤ) + ((c : ℤ) + (c : ℤ)) := by
    exact_mod_cast hSum
  omega

theorem corollary56 : Corollary56 := by
  intro Q hRank F w
  dsimp only
  let X := parkingOn Q (fixedSquare Q w)
  let g := Tmap Q.chi F w
  have hX := parkingOn_isComplex Q (fixedSquare Q w)
  have hg : ∀ v ∈ F16.verts X, g (g v) = v := fun _ hv => restricted_square Q F w hv
  have hm : ∀ s ∈ X, s.image g ∈ X := fun _ hs => image_restricted Q F w hs
  have hmv : ∀ v ∈ F16.verts X, g v ∈ F16.verts X := by
    intro v hv
    have hs : {v} ∈ X := (Finset.mem_filter.mp hv).2
    have hgs : {g v} ∈ X := by simpa using hm {v} hs
    exact vertex_of_face hX hgs (Finset.mem_singleton_self (g v))
  let e := extendInvolution (F16.verts X) g hmv hg
  have he : ∀ v ∈ F16.verts X, e v = g v := by
    intro v hv
    change (if v ∈ F16.verts X then g v else v) = g v
    simp [hv]
  let τ : LLLATL.SimplicialInvolution X := {
    perm := e
    twice := by
      intro v
      by_cases hv : v ∈ F16.verts X
      · rw [he v hv, he (g v) (hmv v hv), hg v hv]
      · change (if (if v ∈ F16.verts X then g v else v) ∈ F16.verts X
            then g (if v ∈ F16.verts X then g v else v)
            else if v ∈ F16.verts X then g v else v) = v
        simp [hv]
    preserves := by
      intro t ht
      rw [Finset.map_eq_image, Equiv.coe_toEmbedding, Finset.image_congr (g := g)
        (fun v hv => he v (vertex_of_face hX ht hv))]
      exact hm t ht }
  have hr := relabel_eq_of_involution X hX g e he hg hm
  exact ⟨hg, e, hr, he, rank_for_fixedOrbit Q F w τ he hr⟩

/-- When the square is the identity, the restriction is the full parking complex. -/
theorem specialization_sq_eq_one (Q : CoxFactor) (w : Q.G) (hw : w ^ 2 = 1) :
    fixedSquare Q w = ⊤ ∧ Module.finrank ℝ (fixedSquare Q w) = Fintype.card Q.B ∧
      parkingOn Q (fixedSquare Q w) = cpf Q.cs Q.chi := by
  have hY : fixedSquare Q w = ⊤ := by
    apply top_unique
    intro y _
    exact (mem_fixedSquare_iff Q w ⟨0, y⟩).mpr (by
      rw [hw, F52.Shared.act_one])
  refine ⟨hY, ?_, ?_⟩
  · rw [hY, finrank_top, Module.finrank_finsupp_self]
  · simp [parkingOn, hY]

end

end PaperVII
