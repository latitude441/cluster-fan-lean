/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base056.Basic
public import Library.Base016.Main
public import Library.Base016.Glue
public import Library.Base018.Main
public import Library.Base039.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F56

namespace Ocj

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Aux

variable {V : Type*} [LinearOrder V]

/-- `ρ` injective on `S` makes the image map injective on subsets of `S`. -/
theorem oc_image_inj {ρ : V → V} {S : Finset V} (hinj : Set.InjOn ρ (S : Set V)) {s t : Finset V}
    (hs : s ⊆ S) (ht : t ⊆ S) (h : s.image ρ = t.image ρ) : s = t := by
  have h' : ρ '' (s : Set V) = ρ '' (t : Set V) := by
    rw [← Finset.coe_image, ← Finset.coe_image, h]
  apply Finset.coe_injective
  exact (hinj.image_eq_image_iff (Finset.coe_subset.2 hs) (Finset.coe_subset.2 ht)).1 h'

/-- The faces of a complex are sets of vertices; an atom of `Y` is a face. -/
theorem oc_atom_subset {Y : Finset (Finset V)} (hY : IsComplex Y) {T : V → V} {a : Finset V}
    (ha : a ∈ atoms Y T) : a ⊆ verts Y :=
  F18.JoinApi.face_subset_verts Y hY a (F16.atoms_spec Y T a ha).1

/-- `T₂` maps vertices to vertices (from `ρ` onto the vertices and `T₁` into them). -/
theorem oc_t2_mem_verts (Y : Finset (Finset V)) (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ)
    (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y) (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) :
    ∀ w ∈ verts Y, T₂ w ∈ verts Y := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := hρ.1.surjOn (Finset.mem_coe.2 hw)
  have hv' : v ∈ verts Y := Finset.mem_coe.1 hv
  rw [← hc v hv']
  exact Finset.mem_coe.1 (hρ.1.mapsTo (Finset.mem_coe.2 (hT₁ v hv')))

/-- `ρ ∘ T₁ = T₂ ∘ ρ` on a set of vertices: the images of the set commute. -/
theorem oc_image_comm (Y : Finset (Finset V)) (ρ T₁ T₂ : V → V)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) {s : Finset V} (hs : s ⊆ verts Y) :
    (s.image ρ).image T₂ = (s.image T₁).image ρ := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro v hv
  exact (hc v (hs (Finset.mem_coe.1 hv))).symm

/-- A set of vertices is `T₁`-invariant iff its image under `ρ` is `T₂`-invariant. -/
theorem oc_invariant_iff (Y : Finset (Finset V)) (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ)
    (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y) (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v))
    {s : Finset V} (hs : s ⊆ verts Y) :
    (s.image ρ).image T₂ = s.image ρ ↔ s.image T₁ = s := by
  have hsub : s.image T₁ ⊆ verts Y := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact hT₁ v (hs hv)
  rw [oc_image_comm Y ρ T₁ T₂ hc hs]
  constructor
  · intro h
    exact oc_image_inj hρ.1.injOn hsub hs h
  · intro h
    rw [h]

/-- (a) `ρ` carries a `T₁`-atom to a `T₂`-atom. -/
theorem oc_image_mem_atoms (Y : Finset (Finset V)) (hY : IsComplex Y) (ρ T₁ T₂ : V → V)
    (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) {α : Finset V} (hα : α ∈ atoms Y T₁) :
    α.image ρ ∈ atoms Y T₂ := by
  have hαV : α ⊆ verts Y := oc_atom_subset hY hα
  obtain ⟨hαY, hne, hαT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hα
  rw [F16.OrbitApi.mem_atoms_iff]
  refine ⟨(hρ.2 α hαV).1 hαY, hne.image ρ, (oc_invariant_iff Y ρ T₁ T₂ hρ hT₁ hc hαV).2 hαT, ?_⟩
  intro t ht hta htne htT
  -- the preimage of `t` in `α`
  have ht'img : (α.filter fun v => ρ v ∈ t).image ρ = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hv).2
    · intro hx
      obtain ⟨v, hv, hvx⟩ := Finset.mem_image.1 (hta hx)
      exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, hvx ▸ hx⟩, hvx⟩
  have ht'α : (α.filter fun v => ρ v ∈ t) ⊆ α := Finset.filter_subset _ _
  have ht'V : (α.filter fun v => ρ v ∈ t) ⊆ verts Y := ht'α.trans hαV
  have ht'Y : (α.filter fun v => ρ v ∈ t) ∈ Y := (hρ.2 _ ht'V).2 (by rw [ht'img]; exact ht)
  have ht'ne : (α.filter fun v => ρ v ∈ t).Nonempty := by
    rw [← Finset.image_nonempty (f := ρ), ht'img]
    exact htne
  have ht'T : (α.filter fun v => ρ v ∈ t).image T₁ = (α.filter fun v => ρ v ∈ t) := by
    refine (oc_invariant_iff Y ρ T₁ T₂ hρ hT₁ hc ht'V).1 ?_
    rw [ht'img]
    exact htT
  have := hmin _ ht'Y ht'α ht'ne ht'T
  rw [← ht'img, this]

/-- (b) every `T₂`-atom is the image under `ρ` of a `T₁`-atom. -/
theorem oc_exists_preimage_atom (Y : Finset (Finset V)) (hY : IsComplex Y) (ρ T₁ T₂ : V → V)
    (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) {β : Finset V} (hβ : β ∈ atoms Y T₂) :
    ∃ α ∈ atoms Y T₁, α.image ρ = β := by
  have hβV : β ⊆ verts Y := oc_atom_subset hY hβ
  obtain ⟨hβY, hne, hβT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 hβ
  have hαV : ((verts Y).filter fun v => ρ v ∈ β) ⊆ verts Y := Finset.filter_subset _ _
  have himg : ((verts Y).filter fun v => ρ v ∈ β).image ρ = β := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hv).2
    · intro hx
      obtain ⟨v, hv, hvx⟩ := hρ.1.surjOn (Finset.mem_coe.2 (hβV hx))
      exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_coe.1 hv, hvx ▸ hx⟩, hvx⟩
  refine ⟨(verts Y).filter fun v => ρ v ∈ β, ?_, himg⟩
  rw [F16.OrbitApi.mem_atoms_iff]
  have hαY : ((verts Y).filter fun v => ρ v ∈ β) ∈ Y := (hρ.2 _ hαV).2 (by rw [himg]; exact hβY)
  have hαne : ((verts Y).filter fun v => ρ v ∈ β).Nonempty := by
    rw [← Finset.image_nonempty (f := ρ), himg]
    exact hne
  have hαT : ((verts Y).filter fun v => ρ v ∈ β).image T₁ =
      ((verts Y).filter fun v => ρ v ∈ β) := by
    refine (oc_invariant_iff Y ρ T₁ T₂ hρ hT₁ hc hαV).1 ?_
    rw [himg]
    exact hβT
  refine ⟨hαY, hαne, hαT, ?_⟩
  intro t ht hta htne htT
  have htV : t ⊆ verts Y := hta.trans hαV
  have hsub : t.image ρ ⊆ β := by
    rw [← himg]
    exact Finset.image_subset_image hta
  have hTT : (t.image ρ).image T₂ = t.image ρ := (oc_invariant_iff Y ρ T₁ T₂ hρ hT₁ hc htV).2 htT
  have hmeq := hmin (t.image ρ) ((hρ.2 t htV).1 ht) hsub (htne.image ρ) hTT
  exact oc_image_inj hρ.1.injOn htV hαV (hmeq.trans himg.symm)

/-- Kinds `A` / `B`: a singleton atom and its image, with the eigen datum transported. -/
theorem oc_hasKind_single (Y : Finset (Finset V)) (ρ : V → V) (hρ : IsSimpAut Y ρ)
    (E₁ E₂ : V → ℝ → Prop) (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₂ (ρ v) ε ↔ E₁ v ε)
    {α : Finset V} (hαV : α ⊆ verts Y) (ε : ℝ) :
    (∃ w, α.image ρ = {w} ∧ E₂ w ε) ↔ (∃ v, α = {v} ∧ E₁ v ε) := by
  constructor
  · rintro ⟨w, hw, hE2⟩
    have hwmem : w ∈ α.image ρ := by
      rw [hw]
      exact Finset.mem_singleton_self w
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hwmem
    have hαv : α = {v} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hv, fun x hx => ?_⟩
      have hx' : ρ x ∈ α.image ρ := Finset.mem_image_of_mem ρ hx
      rw [hw, Finset.mem_singleton] at hx'
      exact hρ.1.injOn (Finset.mem_coe.2 (hαV hx)) (Finset.mem_coe.2 (hαV hv)) hx'
    exact ⟨v, hαv, (hE v (hαV hv) ε).1 hE2⟩
  · rintro ⟨v, rfl, hE1⟩
    exact ⟨ρ v, Finset.image_singleton ρ v,
      (hE v (hαV (Finset.mem_singleton_self v)) ε).2 hE1⟩

/-- Kind `C`: a two-element orbit and its image. -/
theorem oc_hasKind_pair (Y : Finset (Finset V)) (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ)
    (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y) (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v))
    {α : Finset V} (hαV : α ⊆ verts Y) :
    (∃ w, T₂ w ≠ w ∧ T₂ (T₂ w) = w ∧ α.image ρ = {w, T₂ w}) ↔
      (∃ v, T₁ v ≠ v ∧ T₁ (T₁ v) = v ∧ α = {v, T₁ v}) := by
  have hinj : Set.InjOn ρ (verts Y : Set V) := hρ.1.injOn
  constructor
  · rintro ⟨w, hne, hinv, hw⟩
    have hwmem : w ∈ α.image ρ := by
      rw [hw]
      exact Finset.mem_insert_self _ _
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hwmem
    have hvV : v ∈ verts Y := hαV hv
    have h1V : T₁ v ∈ verts Y := hT₁ v hvV
    have h2V : T₁ (T₁ v) ∈ verts Y := hT₁ _ h1V
    have e1 : T₂ (ρ v) = ρ (T₁ v) := (hc v hvV).symm
    have e2 : T₂ (T₂ (ρ v)) = ρ (T₁ (T₁ v)) := by
      rw [e1]
      exact (hc _ h1V).symm
    refine ⟨v, fun h => hne ?_, ?_, ?_⟩
    · rw [e1, h]
    · apply hinj (Finset.mem_coe.2 h2V) (Finset.mem_coe.2 hvV)
      rw [← e2]
      exact hinv
    · have hsub : ({v, T₁ v} : Finset V) ⊆ verts Y := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hvV
        · rw [Finset.mem_singleton.1 hx]
          exact h1V
      apply oc_image_inj hinj hαV hsub
      rw [hw, Finset.image_insert, Finset.image_singleton, e1]
  · rintro ⟨v, hne, hinv, rfl⟩
    have hvV : v ∈ verts Y := hαV (Finset.mem_insert_self _ _)
    have h1V : T₁ v ∈ verts Y := hT₁ v hvV
    have e1 : T₂ (ρ v) = ρ (T₁ v) := (hc v hvV).symm
    refine ⟨ρ v, ?_, ?_, ?_⟩
    · rw [e1]
      intro h
      exact hne (hinj (Finset.mem_coe.2 h1V) (Finset.mem_coe.2 hvV) h)
    · rw [e1, ← hc _ h1V, hinv]
    · rw [Finset.image_insert, Finset.image_singleton, e1]

/-- (c) the kind of an atom is kept by `ρ` (every `T₁`, `T₂`, `E₁`, `E₂` as in the theorem). -/
theorem oc_hasKind (Y : Finset (Finset V)) (hY : IsComplex Y) (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ)
    (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y) (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v))
    (E₁ E₂ : V → ℝ → Prop) (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₂ (ρ v) ε ↔ E₁ v ε)
    {α : Finset V} (hα : α ∈ atoms Y T₁) (k : Kind) :
    HasKind T₂ E₂ (α.image ρ) k ↔ HasKind T₁ E₁ α k := by
  have hαV : α ⊆ verts Y := oc_atom_subset hY hα
  cases k with
  | A => exact oc_hasKind_single Y ρ hρ E₁ E₂ hE hαV 1
  | B => exact oc_hasKind_single Y ρ hρ E₁ E₂ hE hαV (-1)
  | C => exact oc_hasKind_pair Y ρ T₁ T₂ hρ hT₁ hc hαV

/-- The vertices of `K_T[X]` (the selection of the orbit complex): the atoms with a kind in `X`. -/
theorem oc_mem_verts_kindSel (Y : Finset (Finset V)) (T : V → V) (E : V → ℝ → Prop) (X : Set Kind)
    (a : AtomOf V) :
    a ∈ verts (kindSel (orbitC Y T) T E X) ↔ a.val ∈ atoms Y T ∧ ∃ k ∈ X, HasKind T E a.val k := by
  rw [F18.JoinApi.mem_verts_iff, F39.Shared.mem_kindSel_iff]
  have h1 : a ∈ verts (orbitC Y T) ↔ a.val ∈ atoms Y T := F18.JoinApi.mem_verts_orbitC_iff Y T a
  have h2 : ({a} : Finset (AtomOf V)) ∈ orbitC Y T ↔ a ∈ verts (orbitC Y T) :=
    (F18.JoinApi.mem_verts_iff _ _).symm
  simp only [Finset.mem_singleton, forall_eq]
  rw [h2, h1]
  tauto

/-- A set `s` of atoms (vertices of `O_{T₁}(Y)`) is a face of `O_{T₁}(Y)` iff its image under
`a ↦ ρ(a)` is a face of `O_{T₂}(Y)`. -/
theorem oc_mem_orbitC_image_iff (Y : Finset (Finset V)) (hY : IsComplex Y) (ρ T₁ T₂ : V → V)
    (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) {s : Finset (AtomOf V)}
    (hs : ∀ a ∈ s, a.val ∈ atoms Y T₁) :
    s.image (fun a => AtomOf.mk (a.val.image ρ)) ∈ orbitC Y T₂ ↔ s ∈ orbitC Y T₁ := by
  rw [F16.OrbitApi.mem_orbitC_iff, F16.OrbitApi.mem_orbitC_iff]
  have hsub1 : s ⊆ (atoms Y T₁).map (AtomOf.emb V) := fun a ha =>
    F39.Shared.mem_map_emb.2 (hs a ha)
  have hsub2 : s.image (fun a => AtomOf.mk (a.val.image ρ)) ⊆ (atoms Y T₂).map (AtomOf.emb V) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact F39.Shared.mem_map_emb.2 (oc_image_mem_atoms Y hY ρ T₁ T₂ hρ hT₁ hc (hs a ha))
  have hU : (s.image (fun a => AtomOf.mk (a.val.image ρ))).biUnion AtomOf.val =
      (s.biUnion AtomOf.val).image ρ := by
    ext x
    rw [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, hx⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨v, Finset.mem_biUnion.2 ⟨a, ha, hv⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.1 hv
      exact ⟨AtomOf.mk (a.val.image ρ), Finset.mem_image_of_mem _ ha,
        Finset.mem_image_of_mem ρ hva⟩
  have hUV : s.biUnion AtomOf.val ⊆ verts Y := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    exact oc_atom_subset hY (hs a ha) hxa
  rw [hU]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hsub1, (hρ.2 _ hUV).2 h⟩
  · rintro ⟨-, h⟩
    exact ⟨hsub2, (hρ.2 _ hUV).1 h⟩

/-- The kind selections are isomorphic (the atom bijection `a ↦ ρ(a)`). -/
theorem oc_simpIso_kindSel (Y : Finset (Finset V)) (hY : IsComplex Y) (ρ T₁ T₂ : V → V)
    (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) (E₁ E₂ : V → ℝ → Prop)
    (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₂ (ρ v) ε ↔ E₁ v ε) (X : Set Kind) :
    SimpIso (kindSel (orbitC Y T₁) T₁ E₁ X) (kindSel (orbitC Y T₂) T₂ E₂ X) := by
  have hK1 : IsComplex (orbitC Y T₁) := F16.orbitC_isComplex Y T₁ hY
  have hK2 : IsComplex (orbitC Y T₂) := F16.orbitC_isComplex Y T₂ hY
  have hS1 : IsComplex (kindSel (orbitC Y T₁) T₁ E₁ X) := F39.kindSel_isComplex _ hK1 T₁ E₁ X
  have hS2 : IsComplex (kindSel (orbitC Y T₂) T₂ E₂ X) := F39.kindSel_isComplex _ hK2 T₂ E₂ X
  have hk : ∀ {α : Finset V}, α ∈ atoms Y T₁ → ∀ k : Kind,
      HasKind T₂ E₂ (α.image ρ) k ↔ HasKind T₁ E₁ α k := fun hα k =>
    oc_hasKind Y hY ρ T₁ T₂ hρ hT₁ hc E₁ E₂ hE hα k
  refine F18.JoinApi.simpIso_of_bijOn _ _ (F18.JoinApi.face_subset_verts _ hS1)
    (F18.JoinApi.face_subset_verts _ hS2) (fun a => AtomOf.mk (a.val.image ρ)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [oc_mem_verts_kindSel] at ha ⊢
    obtain ⟨hat, k, hkX, hkk⟩ := ha
    exact ⟨oc_image_mem_atoms Y hY ρ T₁ T₂ hρ hT₁ hc hat, k, hkX, (hk hat k).2 hkk⟩
  · intro a ha a' ha' h
    rw [oc_mem_verts_kindSel] at ha ha'
    have h' : a.val.image ρ = a'.val.image ρ := AtomOf.mk.inj h
    exact congrArg AtomOf.mk
      (oc_image_inj hρ.1.injOn (oc_atom_subset hY ha.1) (oc_atom_subset hY ha'.1) h')
  · intro b hb
    rw [oc_mem_verts_kindSel] at hb
    obtain ⟨hbt, k, hkX, hkk⟩ := hb
    obtain ⟨α, hα, hαb⟩ := oc_exists_preimage_atom Y hY ρ T₁ T₂ hρ hT₁ hc hbt
    refine ⟨AtomOf.mk α, ?_, congrArg AtomOf.mk hαb⟩
    rw [oc_mem_verts_kindSel]
    refine ⟨hα, k, hkX, ?_⟩
    show HasKind T₁ E₁ α k
    rw [← hk hα k, hαb]
    exact hkk
  · intro s hs
    have hsv : ∀ a ∈ s, a.val ∈ atoms Y T₁ ∧ ∃ k ∈ X, HasKind T₁ E₁ a.val k := fun a ha =>
      (oc_mem_verts_kindSel Y T₁ E₁ X a).1 (hs ha)
    have hs' : ∀ a ∈ s, a.val ∈ atoms Y T₁ := fun a ha => (hsv a ha).1
    have him : ∀ b ∈ s.image (fun a => AtomOf.mk (a.val.image ρ)),
        ∃ k ∈ X, HasKind T₂ E₂ b.val k := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨hat, k, hkX, hkk⟩ := hsv a ha
      exact ⟨k, hkX, (hk hat k).2 hkk⟩
    rw [F39.mem_kindSel _ hK1, F39.mem_kindSel _ hK2]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨(oc_mem_orbitC_image_iff Y hY ρ T₁ T₂ hρ hT₁ hc hs').2 h, him⟩
    · rintro ⟨h, -⟩
      exact ⟨(oc_mem_orbitC_image_iff Y hY ρ T₁ T₂ hρ hT₁ hc hs').1 h, fun a ha => (hsv a ha).2⟩

end Aux

theorem orbit_conj {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y)
    (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) :
    atoms Y T₂ = (atoms Y T₁).image (fun α => α.image ρ) ∧ SimpIso (orbitC Y T₁) (orbitC Y T₂) := by
  refine ⟨?_, ?_⟩
  · ext β
    rw [Finset.mem_image]
    constructor
    · intro hβ
      obtain ⟨α, hα, hαβ⟩ := oc_exists_preimage_atom Y hY ρ T₁ T₂ hρ hT₁ hc hβ
      exact ⟨α, hα, hαβ⟩
    · rintro ⟨α, hα, rfl⟩
      exact oc_image_mem_atoms Y hY ρ T₁ T₂ hρ hT₁ hc hα
  · have key := F18.JoinApi.simpIso_orbitC_of_atoms Y T₁ Y T₂ hY hY (fun _ => True)
      (fun a => a.image ρ)
      (fun a ha b hb h => oc_image_inj hρ.1.injOn (oc_atom_subset hY ha) (oc_atom_subset hY hb) h)
      (fun a ha => ⟨oc_image_mem_atoms Y hY ρ T₁ T₂ hρ hT₁ hc ha, trivial⟩)
      (fun a' ha' _ => oc_exists_preimage_atom Y hY ρ T₁ T₂ hρ hT₁ hc ha')
      (fun A hA => by
        have hAV : A.biUnion id ⊆ verts Y := by
          intro x hx
          obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
          exact oc_atom_subset hY (hA ha) hxa
        have hU : (A.image (fun a => a.image ρ)).biUnion id = (A.biUnion id).image ρ := by
          rw [Finset.image_biUnion, Finset.biUnion_image]
          rfl
        rw [hU]
        exact hρ.2 _ hAV)
    have hfil : ((orbitC Y T₂).filter fun A => ∀ a ∈ A, True) = orbitC Y T₂ :=
      Finset.filter_true_of_mem (fun A _ a _ => trivial)
    rw [hfil] at key
    exact key

theorem orbit_conj_kindSel {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (hY : IsComplex Y)
    (ρ T₁ T₂ : V → V) (hρ : IsSimpAut Y ρ) (hT₁ : ∀ v ∈ verts Y, T₁ v ∈ verts Y)
    (hc : ∀ v ∈ verts Y, ρ (T₁ v) = T₂ (ρ v)) (E₁ E₂ : V → ℝ → Prop)
    (hE : ∀ v ∈ verts Y, ∀ ε : ℝ, E₂ (ρ v) ε ↔ E₁ v ε) :
    (∀ α ∈ atoms Y T₁, ∀ k : Kind, HasKind T₂ E₂ (α.image ρ) k ↔ HasKind T₁ E₁ α k) ∧
      ∀ X : Set Kind, SimpIso (kindSel (orbitC Y T₁) T₁ E₁ X) (kindSel (orbitC Y T₂) T₂ E₂ X) := by
  exact ⟨fun α hα k => oc_hasKind Y hY ρ T₁ T₂ hρ hT₁ hc E₁ E₂ hE hα k,
    fun X => oc_simpIso_kindSel Y hY ρ T₁ T₂ hρ hT₁ hc E₁ E₂ hE X⟩

end Ocj

end F56
