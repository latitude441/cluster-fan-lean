/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base045.Fibre
public import Library.Base045.AtomJoin
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace OrbitJoin

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Internal

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- `(j, b)` with `b` an atom of `(X j, T_j)`. -/
theorem mem_verts_joinO_iff (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (Tj : ∀ j, V j → V j) (y : Σₗ j, AtomOf (V j)) :
    y ∈ verts (joinF fun j => orbitC (X j) (Tj j)) ↔
      (ofLex y).2.val ∈ atoms (X (ofLex y).1) (Tj (ofLex y).1) := by
  rw [Fibre.mem_verts_joinF_iff _ (fun j => F16.orbitC_isComplex _ _ (hX j)) y]
  exact F18.JoinApi.mem_verts_orbitC_iff _ _ _

theorem atomMap_maps (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩)
    (f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j))
    (hf : ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1))) :
    ∀ y ∈ verts (joinF fun j => orbitC (X j) (Tj j)), f y ∈ verts (orbitC (joinF X) T) := by
  intro y hy
  rw [mem_verts_joinO_iff X hX Tj] at hy
  rw [F18.JoinApi.mem_verts_orbitC_iff, hf]
  exact (AtomJoin.atoms_joinF X hX T Tj hT _).2 ⟨(ofLex y).1, (ofLex y).2.val, hy, rfl⟩

theorem atomMap_inj (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (Tj : ∀ j, V j → V j)
    (f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j))
    (hf : ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1))) :
    ∀ y ∈ verts (joinF fun j => orbitC (X j) (Tj j)), ∀ y' ∈ verts (joinF fun j => orbitC (X j) (Tj j)),
      f y = f y' → y = y' := by
  intro y hy y' hy' h
  rw [mem_verts_joinO_iff X hX Tj] at hy hy'
  obtain ⟨j, b, rfl⟩ := Fibre.exists_eq_toLex y
  obtain ⟨k, b', rfl⟩ := Fibre.exists_eq_toLex y'
  rw [hf, hf] at h
  simp only [ofLex_toLex] at h hy hy'
  have hval : b.val.map (Fibre.emb j) = b'.val.map (Fibre.emb k) := AtomOf.mk.inj h
  have hne : b.val.Nonempty := (F16.atoms_spec _ _ _ hy).2.1
  obtain rfl := Fibre.idx_eq_of_map_emb_eq hne hval
  have hbb : b.val = b'.val := Finset.map_injective _ hval
  cases b
  cases b'
  cases hbb
  rfl

theorem atomMap_surj (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩)
    (f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j))
    (hf : ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1))) :
    ∀ w ∈ verts (orbitC (joinF X) T), ∃ y ∈ verts (joinF fun j => orbitC (X j) (Tj j)), f y = w := by
  intro w hw
  rw [F18.JoinApi.mem_verts_orbitC_iff] at hw
  obtain ⟨j, b, hb, hwb⟩ := (AtomJoin.atoms_joinF X hX T Tj hT _).1 hw
  refine ⟨toLex ⟨j, AtomOf.mk b⟩, ?_, ?_⟩
  · rw [mem_verts_joinO_iff X hX Tj]
    exact hb
  · rw [hf]
    cases w with
    | mk wv =>
      simp only at hwb
      subst hwb
      rfl

/-- the `j`-th fibre of the union of the images of `S` is the union of the atoms in
the `j`-th fibre of `S`; -/
theorem fib_biUnion_image {d : DecidableEq (Σₗ j, V j)} {d' : DecidableEq (AtomOf (Σₗ j, V j))}
    (f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j))
    (hf : ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1)))
    (S : Finset (Σₗ j, AtomOf (V j))) (j : Fin r) :
    Fibre.fib j ((S.image f).biUnion AtomOf.val) = (Fibre.fib j S).biUnion AtomOf.val := by
  ext v
  rw [Fibre.mem_fib]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨y, hy, rfl⟩, hv⟩
    obtain ⟨k, b, rfl⟩ := Fibre.exists_eq_toLex y
    rw [hf] at hv
    simp only [ofLex_toLex] at hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hv
    rw [Fibre.emb_apply] at hwv
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 hwv)
    obtain rfl := eq_of_heq h2
    exact ⟨b, Fibre.mem_fib.2 hy, hw⟩
  · rintro ⟨b, hb, hv⟩
    refine ⟨f (toLex ⟨j, b⟩), ⟨toLex ⟨j, b⟩, Fibre.mem_fib.1 hb, rfl⟩, ?_⟩
    rw [hf]
    simp only [ofLex_toLex]
    exact Finset.mem_map_of_mem _ hv

/-- a set `S` of vertices of `*_j O_{T_j}(X_j)` is a face iff its image under the atom map
is a face of `O_T(*_j X_j)`; the atom-subset halves of `mem_orbitC_iff` follow from `S ⊆ verts`. -/
theorem atomMap_face (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩)
    (f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j))
    (hf : ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1))) :
    ∀ S ⊆ verts (joinF fun j => orbitC (X j) (Tj j)),
      (S ∈ joinF (fun j => orbitC (X j) (Tj j)) ↔ S.image f ∈ orbitC (joinF X) T) := by
  intro S hS
  have hO : ∀ j, IsComplex (orbitC (X j) (Tj j)) := fun j => F16.orbitC_isComplex _ _ (hX j)
  have hSf : ∀ j, Fibre.fib j S ⊆ verts (orbitC (X j) (Tj j)) :=
    (Fibre.subset_verts_joinF_iff _ hO S).1 hS
  have hL : S ∈ joinF (fun j => orbitC (X j) (Tj j)) ↔
      ∀ j, (Fibre.fib j S).biUnion AtomOf.val ∈ X j := by
    rw [Fibre.mem_joinF_iff_fib]
    refine forall_congr' fun j => ?_
    rw [F16.OrbitApi.mem_orbitC_iff]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← F16.verts_orbitC]
    exact hSf j
  have hsub : S.image f ⊆ (atoms (joinF X) T).map (AtomOf.emb _) := by
    rw [← F16.verts_orbitC]
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    exact atomMap_maps X hX T Tj hT f hf y (hS hy)
  rw [hL, F16.OrbitApi.mem_orbitC_iff, Fibre.mem_joinF_iff_fib]
  simp only [fib_biUnion_image f hf S]
  exact ⟨fun h => ⟨hsub, h⟩, fun h => h.2⟩

end Internal

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- for complexes `X j` and a vertex map `T` of `*_j X_j` acting on the `j`-th
factor as `T_j`, the orbit complex of the join is the join of the orbit complexes:  LEM assumes `g` a simplicial automorphism with `g(V_j) = V_j`; -/
theorem orbitC_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) :
    SimpIso (orbitC (joinF X) T) (joinF fun j => orbitC (X j) (Tj j)) := by
  obtain ⟨f, hf⟩ : ∃ f : (Σₗ j, AtomOf (V j)) → AtomOf (Σₗ j, V j),
      ∀ y, f y = AtomOf.mk ((ofLex y).2.val.map (Fibre.emb (ofLex y).1)) := ⟨_, fun _ => rfl⟩
  exact F18.JoinApi.simpIso_symm_aux
    (F18.JoinApi.simpIso_of_bijOn (joinF fun j => orbitC (X j) (Tj j)) (orbitC (joinF X) T)
      (F18.JoinApi.face_subset_verts _ (F18.joinF_isComplex _ fun j => F16.orbitC_isComplex _ _ (hX j)))
      (F18.JoinApi.orbitC_face_subset _ _) f
      (atomMap_maps X hX T Tj hT f hf) (atomMap_inj X hX Tj f hf) (atomMap_surj X hX T Tj hT f hf)
      (atomMap_face X hX T Tj hT f hf))

end Exports

end OrbitJoin

end F45
