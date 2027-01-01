/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base045.Fibre
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace AtomJoin

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- it is a face of L iff of L_j"; count 1): for complexes `X j` and a vertex map
`T` of `*_j X_j` that acts on the vertices of the `j`-th factor as `T_j` (`T (j, v) = (j, T_j v)`), the atoms of
`(*_j X_j, T)` are exactly the atoms of the `(X_j, T_j)`, each placed in its own fibre. -/
theorem atoms_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) (a : Finset (Σₗ j, V j)) :
    a ∈ atoms (joinF X) T ↔
      ∃ j, ∃ b ∈ atoms (X j) (Tj j), a = b.map ((Function.Embedding.sigmaMk j).trans toLex.toEmbedding) := by
  have hface : ∀ j (s : Finset (V j)), s ∈ X j ↔ s.map (Fibre.emb j) ∈ joinF X :=
    fun j s => (Fibre.map_emb_mem_joinF X hX j s).symm
  constructor
  · intro ha
    obtain ⟨haY, ⟨x, hx⟩, haT, hmin⟩ := F16.OrbitApi.mem_atoms_iff.1 ha
    obtain ⟨j, v, rfl⟩ := Fibre.exists_eq_toLex x
    have haV : a ⊆ verts (joinF X) :=
      F18.JoinApi.face_subset_verts _ (F18.joinF_isComplex X hX) a haY
    have hfibV : ∀ k, Fibre.fib k a ⊆ verts (X k) := (Fibre.subset_verts_joinF_iff X hX a).1 haV
    have hT' : ∀ k, ∀ w ∈ Fibre.fib k a, T (toLex ⟨k, w⟩) = toLex ⟨k, Tj k w⟩ :=
      fun k w hw => hT k w (hfibV k hw)
    have hbT : (Fibre.fib j a).image (Tj j) = Fibre.fib j a := by
      have h := congrArg (Fibre.fib j) haT
      rwa [Fibre.fib_image T Tj a hT' j] at h
    have hsub : (Fibre.fib j a).map (Fibre.emb j) ⊆ a := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
      exact Fibre.mem_fib.1 hw
    have heq : (Fibre.fib j a).map (Fibre.emb j) = a := by
      refine hmin _ ((F18.joinF_isComplex X hX).2 a haY _ hsub) hsub
        ⟨Fibre.emb j v, Finset.mem_map_of_mem _ (Fibre.mem_fib.2 hx)⟩ ?_
      rw [F18.JoinApi.image_map_comm (Fibre.emb j) (Tj j) T (hT j) (hfibV j), hbT]
    refine ⟨j, Fibre.fib j a, ?_, heq.symm⟩
    rw [← F18.JoinApi.map_mem_atoms_iff (X j) (Tj j) (joinF X) T (Fibre.emb j) (hface j) (hT j) (hfibV j), heq]
    exact ha
  · rintro ⟨j, b, hb, rfl⟩
    have hbY : b ∈ X j := (F16.OrbitApi.mem_atoms_iff.1 hb).1
    have hbV : b ⊆ verts (X j) := F18.JoinApi.face_subset_verts _ (hX j) b hbY
    exact (F18.JoinApi.map_mem_atoms_iff (X j) (Tj j) (joinF X) T (Fibre.emb j) (hface j) (hT j) hbV).2 hb

end Exports

end AtomJoin

end F45
