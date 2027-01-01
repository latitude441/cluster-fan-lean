/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

namespace Fibre

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {r : ℕ} {V : Fin r → Type*}

/-- The `j`-th fibre embedding `v ↦ (j, v)` of `V j` into `Σₗ j, V j`: the placement map of `atoms_joinF`,
`(Function.Embedding.sigmaMk j).trans toLex.toEmbedding` (reducible). -/
abbrev emb (j : Fin r) : V j ↪ Σₗ j, V j := (Function.Embedding.sigmaMk j).trans toLex.toEmbedding

/-- The fibre of `s` over `j`: the `v` with `(j, v) ∈ s` (the preimage of `s` under `emb j`). -/
noncomputable def fib (j : Fin r) (s : Finset (Σₗ j, V j)) : Finset (V j) :=
  s.preimage (emb j) (emb j).injective.injOn

/-- `emb j v = (j, v)`. -/
theorem emb_apply (j : Fin r) (v : V j) : emb j v = toLex (⟨j, v⟩ : Σ j, V j) := rfl

end Defs

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- every element of `Σₗ j, V j` is some `(j, v)`. -/
theorem exists_eq_toLex (x : Σₗ j, V j) : ∃ (j : Fin r) (v : V j), x = toLex (⟨j, v⟩ : Σ j, V j) := by
  exact ⟨(ofLex x).1, (ofLex x).2, rfl⟩

/-- membership in a fibre. -/
theorem mem_fib {j : Fin r} {s : Finset (Σₗ j, V j)} {v : V j} :
    v ∈ fib j s ↔ toLex (⟨j, v⟩ : Σ j, V j) ∈ s := by
  unfold fib
  rw [Finset.mem_preimage]
  rfl

/-- a finite set of `Σₗ j, V j` is determined by its fibres. -/
theorem fib_ext {s t : Finset (Σₗ j, V j)} : s = t ↔ ∀ j, fib j s = fib j t := by
  constructor
  · rintro rfl j
    rfl
  · intro h
    ext x
    obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
    rw [← mem_fib, ← mem_fib, h j]

theorem fib_enc (σ : ∀ j, Finset (V j)) (j : Fin r) :
    fib j ((Finset.univ.sigma σ).map toLex.toEmbedding) = σ j := by
  ext v
  rw [mem_fib, F18.JoinApi.toLex_mem_map_iff, Finset.mem_sigma]
  simp

/-- every finite set is the encoding of its family of fibres. -/
theorem enc_fib (s : Finset (Σₗ j, V j)) :
    (Finset.univ.sigma fun j => fib j s).map toLex.toEmbedding = s := by
  rw [fib_ext]
  intro j
  rw [fib_enc]

/-- the fibre over `j` of a set placed in fibre `j`. -/
theorem fib_map_emb_self (j : Fin r) (b : Finset (V j)) : fib j (b.map (emb j)) = b := by
  ext v
  rw [mem_fib]
  exact Finset.mem_map' (emb j)

/-- the other fibres of a set placed in fibre `j` are empty. -/
theorem fib_map_emb_ne {j k : Fin r} (hkj : k ≠ j) (b : Finset (V j)) : fib k (b.map (emb j)) = ∅ := by
  ext w
  rw [mem_fib, Finset.mem_map]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro v _ h
  exact F18.JoinApi.toLex_mk_ne (Ne.symm hkj) v w h

/-- a set whose fibres off `j` are empty is its `j`-th fibre placed in fibre `j`. -/
theorem eq_map_emb_of_fib {j : Fin r} {s : Finset (Σₗ j, V j)} (hs : ∀ k, k ≠ j → fib k s = ∅) :
    s = (fib j s).map (emb j) := by
  rw [fib_ext]
  intro k
  by_cases hk : k = j
  · subst hk
    rw [fib_map_emb_self]
  · rw [hs k hk, fib_map_emb_ne hk]

/-- a nonempty set placed in fibre `j` equals one placed in fibre `k` only if
`j = k`. -/
theorem idx_eq_of_map_emb_eq {j k : Fin r} {b : Finset (V j)} {b' : Finset (V k)} (hb : b.Nonempty)
    (h : b.map (emb j) = b'.map (emb k)) : j = k := by
  obtain ⟨v, hv⟩ := hb
  have hmem : emb j v ∈ b'.map (emb k) := by
    rw [← h]
    exact Finset.mem_map_of_mem _ hv
  obtain ⟨w, -, hw⟩ := Finset.mem_map.1 hmem
  by_contra hjk
  exact F18.JoinApi.toLex_mk_ne (Ne.symm hjk) w v hw

/-- fibres of the empty set. -/
theorem fib_empty (j : Fin r) : fib j (∅ : Finset (Σₗ j, V j)) = ∅ := by
  ext v
  rw [mem_fib]
  simp

/-- fibres of a union; ANY `DecidableEq` instance on `Σₗ j, V j` (implicit binder `d`, assigned by unification): -/
theorem fib_union {d : DecidableEq (Σₗ j, V j)} (j : Fin r) (s t : Finset (Σₗ j, V j)) :
    fib j (s ∪ t) = fib j s ∪ fib j t := by
  ext v
  simp only [mem_fib, Finset.mem_union]

/-- fibres of an intersection; ANY instance `d` (as `fib_union`). -/
theorem fib_inter {d : DecidableEq (Σₗ j, V j)} (j : Fin r) (s t : Finset (Σₗ j, V j)) :
    fib j (s ∩ t) = fib j s ∩ fib j t := by
  ext v
  simp only [mem_fib, Finset.mem_inter]

/-- fibres of a union of a family; ANY instance `d` (as `fib_union`). -/
theorem fib_biUnion {d : DecidableEq (Σₗ j, V j)} {ι : Type*} (S : Finset ι) (f : ι → Finset (Σₗ j, V j)) (j : Fin r) :
    fib j (S.biUnion f) = S.biUnion fun i => fib j (f i) := by
  ext v
  simp only [mem_fib, Finset.mem_biUnion]

/-- inclusion fibre by fibre. -/
theorem subset_iff_fib {s t : Finset (Σₗ j, V j)} : s ⊆ t ↔ ∀ j, fib j s ⊆ fib j t := by
  constructor
  · intro h j v hv
    rw [mem_fib] at hv ⊢
    exact h hv
  · intro h x hx
    obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
    rw [← mem_fib] at hx ⊢
    exact h j hx

/-- disjointness fibre by fibre. -/
theorem disjoint_iff_fib {s t : Finset (Σₗ j, V j)} : Disjoint s t ↔ ∀ j, Disjoint (fib j s) (fib j t) := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h j v hvs hvt
    rw [mem_fib] at hvs hvt
    exact h hvs hvt
  · intro h x hxs hxt
    obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
    rw [← mem_fib] at hxs hxt
    exact h j hxs hxt

/-- a set is nonempty iff some fibre is. -/
theorem nonempty_iff_fib {s : Finset (Σₗ j, V j)} : s.Nonempty ↔ ∃ j, (fib j s).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
    exact ⟨j, v, mem_fib.2 hx⟩
  · rintro ⟨j, v, hv⟩
    exact ⟨_, mem_fib.1 hv⟩

/-- no
hypothesis. -/
theorem mem_joinF_iff_fib (X : ∀ j, Finset (Finset (V j))) (s : Finset (Σₗ j, V j)) :
    s ∈ joinF X ↔ ∀ j, fib j s ∈ X j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t, ht, hts⟩ := h j
    have hft : fib j s = t := by
      ext v
      rw [mem_fib]
      exact hts v
    rw [hft]
    exact ht
  · intro h j
    exact ⟨fib j s, h j, fun v => mem_fib.symm⟩

/-- an encoded family is a face of the join iff every member is a face (no
hypothesis). -/
theorem enc_mem_joinF (X : ∀ j, Finset (Finset (V j))) (σ : ∀ j, Finset (V j)) :
    (Finset.univ.sigma σ).map toLex.toEmbedding ∈ joinF X ↔ ∀ j, σ j ∈ X j := by
  rw [mem_joinF_iff_fib]
  simp only [fib_enc]

/-- for complexes, a set placed in fibre `j` is a face of the join iff it is a face
of `X j` (the other fibres are `∅`). -/
theorem map_emb_mem_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (j : Fin r)
    (b : Finset (V j)) : b.map (emb j) ∈ joinF X ↔ b ∈ X j := by
  rw [mem_joinF_iff_fib]
  constructor
  · intro h
    have hj := h j
    rwa [fib_map_emb_self] at hj
  · intro hb k
    by_cases hk : k = j
    · subst hk
      rw [fib_map_emb_self]
      exact hb
    · rw [fib_map_emb_ne hk]
      exact (hX k).1

theorem mem_verts_joinF_iff (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j)) (x : Σₗ j, V j) :
    x ∈ verts (joinF X) ↔ (ofLex x).2 ∈ verts (X (ofLex x).1) := by
  obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
  exact F18.mem_verts_joinF X hX j v

/-- a set of vertices of a join of complexes, fibre by fibre. -/
theorem subset_verts_joinF_iff (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (s : Finset (Σₗ j, V j)) : s ⊆ verts (joinF X) ↔ ∀ j, fib j s ⊆ verts (X j) := by
  constructor
  · intro h j v hv
    exact (F18.mem_verts_joinF X hX j v).1 (h (mem_fib.1 hv))
  · intro h x hx
    obtain ⟨j, v, rfl⟩ := exists_eq_toLex x
    exact (F18.mem_verts_joinF X hX j v).2 (h j (mem_fib.2 hx))

/-- if `T (j, v) = (j, T_j v)`
for every `v` in the `j`-th fibre of `s`, then the fibres of `T(s)` are the `T_j(s_j)`; ANY instance `d` (as
`fib_union`). -/
theorem fib_image {d : DecidableEq (Σₗ j, V j)} (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j) (s : Finset (Σₗ j, V j))
    (hT : ∀ j, ∀ v ∈ fib j s, T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) (j : Fin r) :
    fib j (s.image T) = (fib j s).image (Tj j) := by
  ext w
  rw [mem_fib, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxw⟩
    obtain ⟨k, v, rfl⟩ := exists_eq_toLex x
    have hv : v ∈ fib k s := mem_fib.2 hx
    rw [hT k v hv] at hxw
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 hxw)
    exact ⟨v, hv, eq_of_heq h3⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨toLex ⟨j, v⟩, mem_fib.1 hv, hT j v hv⟩

/-- the image under the factorwise map `(j, v) ↦ (j, Ψ_j v)` (the map of
`joinF_map`), fibre by fibre (no hypothesis); ANY instance `d` on `Σₗ j, W j` (as `fib_union`). -/
theorem fib_image_sigmaMap {W : Fin r → Type*} [∀ j, LinearOrder (W j)] {d : DecidableEq (Σₗ j, W j)}
    (Ψ : ∀ j, V j → W j)
    (s : Finset (Σₗ j, V j)) (j : Fin r) :
    fib j (s.image fun x : Σₗ j, V j => toLex (⟨(ofLex x).1, Ψ (ofLex x).1 (ofLex x).2⟩ : Σ j, W j)) =
      (fib j s).image (Ψ j) := by
  ext w
  rw [mem_fib, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxw⟩
    obtain ⟨k, v, rfl⟩ := exists_eq_toLex x
    have hxw' : toLex (⟨k, Ψ k v⟩ : Σ j, W j) = toLex ⟨j, w⟩ := hxw
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 hxw')
    exact ⟨v, mem_fib.2 hx, eq_of_heq h3⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨toLex ⟨j, v⟩, mem_fib.1 hv, rfl⟩

end Exports

section ExportsGeneric

theorem simpIso_trans' {U V W : Type*} [LinearOrder U] [LinearOrder V] [LinearOrder W]
    {X : Finset (Finset U)} {Y : Finset (Finset V)} {Z : Finset (Finset W)} :
    SimpIso X Y → SimpIso Y Z → SimpIso X Z := by
  intro hxy hyz
  obtain ⟨e1, h1⟩ := hxy
  obtain ⟨e2, h2⟩ := hyz
  unfold IsSimpIsoMap at h1 h2
  obtain ⟨hX, -, h1⟩ := h1
  obtain ⟨-, hZ, h2⟩ := h2
  refine ⟨e1.trans e2, ?_⟩
  unfold IsSimpIsoMap
  refine ⟨hX, hZ, fun s => ?_⟩
  rw [h1 s, h2 (s.map e1.toEmbedding)]
  simp only [Finset.map_map]
  try rfl

end ExportsGeneric

end Fibre

end F45
