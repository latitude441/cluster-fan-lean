/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base016.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HXT27

open F1 F16

attribute [local instance] F16.AtomOf.linearOrder

section Core

variable {V : Type*} [LinearOrder V]

private lemma mem_induced_iff {W : Type*} [LinearOrder W]
    {Δ : Finset (Finset W)} {A s : Finset W} :
    s ∈ induced Δ A ↔ s ∈ Δ ∧ s ⊆ A := by
  unfold induced
  exact Finset.mem_filter

/-- exactly the atoms of `Y` that lie in `A`. -/
theorem atoms_induced (Y : Finset (Finset V)) (T : V → V) (A : Finset V) :
    atoms (induced Y A) T = (atoms Y T).filter (fun s => s ⊆ A) := by
  ext s
  rw [OrbitApi.mem_atoms_iff, Finset.mem_filter, OrbitApi.mem_atoms_iff]
  constructor
  · rintro ⟨hsIA, hsne, hsT, hsmin⟩
    obtain ⟨hsY, hsA⟩ := mem_induced_iff.1 hsIA
    refine ⟨⟨hsY, hsne, hsT, ?_⟩, hsA⟩
    intro t htY hts htne htT
    exact hsmin t (mem_induced_iff.2 ⟨htY, Finset.Subset.trans hts hsA⟩) hts htne htT
  · rintro ⟨⟨hsY, hsne, hsT, hsmin⟩, hsA⟩
    refine ⟨mem_induced_iff.2 ⟨hsY, hsA⟩, hsne, hsT, ?_⟩
    intro t htIA hts htne htT
    exact hsmin t (mem_induced_iff.1 htIA).1 hts htne htT

theorem orbitC_induced (Y : Finset (Finset V)) (T : V → V) (A : Finset V) :
    orbitC (induced Y A) T =
      induced (orbitC Y T) (((atoms Y T).filter (fun s => s ⊆ A)).map (AtomOf.emb V)) := by
  ext S
  rw [OrbitApi.mem_orbitC_iff, atoms_induced]
  constructor
  · rintro ⟨hSF, hUIA⟩
    obtain ⟨hUY, -⟩ := mem_induced_iff.1 hUIA
    exact mem_induced_iff.2 ⟨OrbitApi.mem_orbitC_iff.2
      ⟨Finset.Subset.trans hSF (Finset.map_subset_map.2 (Finset.filter_subset _ _)), hUY⟩, hSF⟩
  · intro hS
    obtain ⟨hSO, hSF⟩ := mem_induced_iff.1 hS
    obtain ⟨-, hUY⟩ := OrbitApi.mem_orbitC_iff.1 hSO
    refine ⟨hSF, mem_induced_iff.2 ⟨hUY, ?_⟩⟩
    intro v hv
    obtain ⟨x, hxS, hvx⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨a, haF, rfl⟩ := Finset.mem_map.1 (hSF hxS)
    exact (Finset.mem_filter.1 haF).2 hvx

theorem orbitC_induced_eq (Y : Finset (Finset V)) (T : V → V) (A : Finset V)
    (h : ∀ s ∈ atoms Y T, s ⊆ A) :
    orbitC (induced Y A) T = orbitC Y T := by
  rw [orbitC_induced]
  ext S
  rw [mem_induced_iff]
  constructor
  · exact fun hS => hS.1
  · intro hS
    refine ⟨hS, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ((OrbitApi.mem_orbitC_iff.1 hS).1 hx)
    exact Finset.mem_map_of_mem (AtomOf.emb V) (Finset.mem_filter.2 ⟨ha, h a ha⟩)

private lemma mem_verts_iff {W : Type*} [LinearOrder W] {X : Finset (Finset W)} {v : W} :
    v ∈ verts X ↔ ({v} : Finset W) ∈ X := by
  unfold verts
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · exact fun h => h.2
  · intro hv
    exact ⟨⟨{v}, hv, Finset.mem_singleton_self v⟩, hv⟩

private lemma mem_verts_induced_fix (Y : Finset (Finset V)) (T : V → V) {v : V} :
    v ∈ verts (induced Y ((verts Y).filter (fun w => T w = w))) ↔
      v ∈ (verts Y).filter (fun w => T w = w) := by
  rw [mem_verts_iff, mem_induced_iff, Finset.singleton_subset_iff, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_verts_iff.1 h.1, h⟩

private lemma verts_induced_fix (Y : Finset (Finset V)) (T : V → V) :
    verts (induced Y ((verts Y).filter (fun v => T v = v))) =
      (verts Y).filter (fun v => T v = v) := by
  ext v
  exact mem_verts_induced_fix Y T

private lemma singleton_mem_atoms_of_mem_fix (Y : Finset (Finset V)) (T : V → V) {v : V}
    (hv : v ∈ (verts Y).filter (fun w => T w = w)) :
    ({v} : Finset V) ∈ atoms Y T := by
  obtain ⟨hvY, hvT⟩ := Finset.mem_filter.1 hv
  rw [OrbitApi.mem_atoms_iff]
  refine ⟨mem_verts_iff.1 hvY, Finset.singleton_nonempty v, ?_, ?_⟩
  · rw [Finset.image_singleton, hvT]
  · intro t _ htv htne _
    obtain ⟨u, hut⟩ := htne
    have huv : u = v := Finset.mem_singleton.1 (htv hut)
    subst huv
    exact Finset.Subset.antisymm htv (Finset.singleton_subset_iff.2 hut)

private lemma eq_singleton_of_mem_atoms {Y : Finset (Finset V)} {T : V → V}
    (h1 : ∀ s ∈ atoms Y T, s.card = 1) {s : Finset V} (hs : s ∈ atoms Y T) :
    ∃ v ∈ (verts Y).filter (fun w => T w = w), s = {v} := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (h1 s hs)
  obtain ⟨hsY, -, hsT, -⟩ := OrbitApi.mem_atoms_iff.1 hs
  have hTv_mem : T v ∈ ({v} : Finset V) := by
    rw [← hsT]
    exact Finset.mem_image_of_mem T (Finset.mem_singleton_self v)
  exact ⟨v, Finset.mem_filter.2 ⟨mem_verts_iff.2 hsY, Finset.mem_singleton.1 hTv_mem⟩, rfl⟩

/-- if every atom has one vertex, the orbit complex is the subcomplex of `Y` induced on the
`T`-fixed vertices, up to `{v} ↦ v`. -/
theorem simpIso_orbitC_of_card_one (Y : Finset (Finset V)) (T : V → V)
    (h1 : ∀ s ∈ atoms Y T, s.card = 1) :
    SimpIso (orbitC Y T) (induced Y ((verts Y).filter (fun v => T v = v))) := by
  let f : verts (induced Y ((verts Y).filter (fun v => T v = v))) → verts (orbitC Y T) :=
    fun v => ⟨AtomOf.emb V {v.1}, by
      rw [OrbitApi.verts_orbitC]
      exact Finset.mem_map_of_mem (AtomOf.emb V)
        (singleton_mem_atoms_of_mem_fix Y T ((mem_verts_induced_fix Y T).1 v.2))⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun v₁ v₂ hfv => ?_, fun x => ?_⟩
    · apply Subtype.ext
      have hval : ({v₁.1} : Finset V) = {v₂.1} := congrArg (fun y => y.1.val) hfv
      have hmem : v₁.1 ∈ ({v₂.1} : Finset V) := by
        rw [← hval]
        exact Finset.mem_singleton_self v₁.1
      exact Finset.mem_singleton.1 hmem
    · have hx_mem : x.1 ∈ (atoms Y T).map (AtomOf.emb V) := by
        rw [← OrbitApi.verts_orbitC Y T]
        exact x.2
      obtain ⟨s, hs, hsx⟩ := Finset.mem_map.1 hx_mem
      obtain ⟨w, hwFix, rfl⟩ := eq_singleton_of_mem_atoms h1 hs
      have hwZ : w ∈ verts (induced Y ((verts Y).filter (fun v => T v = v))) := by
        rw [verts_induced_fix Y T]
        exact hwFix
      exact ⟨⟨w, hwZ⟩, Subtype.ext hsx⟩
  let e' : verts (induced Y ((verts Y).filter (fun v => T v = v))) ≃ verts (orbitC Y T) :=
    Equiv.ofBijective f hbij
  let e : verts (orbitC Y T) ≃ verts (induced Y ((verts Y).filter (fun v => T v = v))) :=
    e'.symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro S hS
    rw [OrbitApi.verts_orbitC]
    exact (OrbitApi.mem_orbitC_iff.1 hS).1
  · intro t ht
    rw [verts_induced_fix]
    exact (mem_induced_iff.1 ht).2
  · intro s
    have hU :
        (s.map (Function.Embedding.subtype (· ∈ verts (orbitC Y T)))).biUnion AtomOf.val =
          (s.map e.toEmbedding).map
            (Function.Embedding.subtype
              (· ∈ verts (induced Y ((verts Y).filter (fun v => T v = v))))) := by
      ext w
      rw [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨a, haS, hwa⟩
        obtain ⟨x, hx, hxa⟩ := Finset.mem_map.1 haS
        have hxfe : f (e x) = x := e'.apply_symm_apply x
        have hval : x.1.val = {(e x).1} := (congrArg (fun z => z.1.val) hxfe).symm
        have hwa' : w ∈ x.1.val := by
          rw [← hxa] at hwa
          exact hwa
        rw [hval] at hwa'
        have hw_eq : w = (e x).1 := Finset.mem_singleton.1 hwa'
        exact ⟨e x, Finset.mem_map_of_mem e.toEmbedding hx, hw_eq.symm⟩
      · rintro ⟨y, hy, hyw⟩
        obtain ⟨x, hx, hexy⟩ := Finset.mem_map.1 hy
        have hxfe : f (e x) = x := e'.apply_symm_apply x
        have hval : ({(e x).1} : Finset V) = x.1.val := congrArg (fun z => z.1.val) hxfe
        have hwy : w = (e x).1 := by
          calc
            w = y.1 := hyw.symm
            _ = (e x).1 := congrArg Subtype.val hexy.symm
        refine ⟨(Function.Embedding.subtype (· ∈ verts (orbitC Y T))) x,
          Finset.mem_map_of_mem (Function.Embedding.subtype _) hx, ?_⟩
        change w ∈ x.1.val
        rw [← hval, hwy]
        exact Finset.mem_singleton_self (e x).1
    have hsub_atoms :
        s.map (Function.Embedding.subtype (· ∈ verts (orbitC Y T))) ⊆
          (atoms Y T).map (AtomOf.emb V) := by
      rw [← OrbitApi.verts_orbitC Y T]
      intro a ha
      obtain ⟨x, -, hxa⟩ := Finset.mem_map.1 ha
      rw [← hxa]
      exact x.2
    have hsub_fix :
        (s.map e.toEmbedding).map
          (Function.Embedding.subtype
            (· ∈ verts (induced Y ((verts Y).filter (fun v => T v = v))))) ⊆
          (verts Y).filter (fun v => T v = v) := by
      intro w hw
      obtain ⟨y, -, hyw⟩ := Finset.mem_map.1 hw
      have hyw' : y.1 = w := hyw
      rw [← hyw']
      exact (mem_verts_induced_fix Y T).1 y.2
    rw [OrbitApi.mem_orbitC_iff, mem_induced_iff, hU]
    exact ⟨fun h => ⟨h.2, hsub_fix⟩, fun h => ⟨hsub_atoms, h.1⟩⟩

end Core

end HXT27
