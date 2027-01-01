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

namespace Reindex

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Internal

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- the fibre type over
`k` is `V (e k)`. -/
theorem reindex_inj {r' : ℕ} (e : Fin r' ≃ Fin r) (f : (Σₗ k, V (e k)) → Σₗ j, V j)
    (hf : ∀ (k : Fin r') (v : V (e k)), f (toLex (⟨k, v⟩ : Σ k, V (e k))) = toLex (⟨e k, v⟩ : Σ j, V j))
    (x y : Σₗ k, V (e k)) (hxy : f x = f y) : x = y := by
  obtain ⟨k, v, rfl⟩ := Fibre.exists_eq_toLex x
  obtain ⟨k', w, rfl⟩ := Fibre.exists_eq_toLex y
  rw [hf, hf] at hxy
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 hxy)
  have hk : k = k' := e.injective h1
  subst hk
  rw [eq_of_heq h2]

/-- ANY
`DecidableEq` instance `d` on `Σₗ j, V j` (implicit, assigned by unification). -/
theorem fib_image_reindex {r' : ℕ} {d : DecidableEq (Σₗ j, V j)} (e : Fin r' ≃ Fin r)
    (f : (Σₗ k, V (e k)) → Σₗ j, V j)
    (hf : ∀ (k : Fin r') (v : V (e k)), f (toLex (⟨k, v⟩ : Σ k, V (e k))) = toLex (⟨e k, v⟩ : Σ j, V j))
    (s : Finset (Σₗ k, V (e k))) (k : Fin r') :
    Fibre.fib (e k) (s.image f) = Fibre.fib k s := by
  ext v
  rw [Fibre.mem_fib, Finset.mem_image, Fibre.mem_fib]
  constructor
  · rintro ⟨x, hx, hxv⟩
    have hx' : x = toLex (⟨k, v⟩ : Σ k, V (e k)) := by
      apply reindex_inj e f hf
      rw [hxv, hf]
    rw [← hx']
    exact hx
  · intro hv
    exact ⟨toLex ⟨k, v⟩, hv, hf k v⟩

end Internal

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- "CPF(P) = *_j CPF(P_j)" with the factors in any
order: for complexes `X j` and an equivalence `e : Fin r' ≃ Fin r`, `*_{j : Fin r} X_j ≅ *_{k : Fin r'} X_{e k}`. -/
theorem simpIso_joinF_reindex {r' : ℕ} (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (e : Fin r' ≃ Fin r) : SimpIso (joinF X) (joinF fun k => X (e k)) := by
  have hXe : ∀ k, IsComplex (X (e k)) := fun k => hX (e k)

  obtain ⟨f, hf⟩ : ∃ f : (Σₗ k, V (e k)) → Σₗ j, V j, ∀ (k : Fin r') (v : V (e k)),
      f (toLex (⟨k, v⟩ : Σ k, V (e k))) = toLex (⟨e k, v⟩ : Σ j, V j) :=
    ⟨fun x => toLex (⟨e (ofLex x).1, (ofLex x).2⟩ : Σ j, V j), fun _ _ => rfl⟩
  refine F18.JoinApi.simpIso_symm_aux (F18.JoinApi.simpIso_of_bijOn (joinF fun k => X (e k)) (joinF X)
    (F18.JoinApi.face_subset_verts _ (F18.joinF_isComplex _ hXe))
    (F18.JoinApi.face_subset_verts _ (F18.joinF_isComplex _ hX)) f ?_ ?_ ?_ ?_)
  · -- maps the vertices into the vertices
    intro x hx
    obtain ⟨k, v, rfl⟩ := Fibre.exists_eq_toLex x
    have hv : v ∈ verts (X (e k)) := (F18.mem_verts_joinF (fun k => X (e k)) hXe k v).1 hx
    rw [hf]
    exact (F18.mem_verts_joinF X hX (e k) v).2 hv
  · -- injective (on all of `Σₗ k, V (e k)`)
    intro x _ y _ hxy
    exact reindex_inj e f hf x y hxy
  · -- onto the vertices: `j = e k`
    intro y hy
    obtain ⟨j, v, rfl⟩ := Fibre.exists_eq_toLex y
    obtain ⟨k, rfl⟩ := e.surjective j
    have hv : v ∈ verts (X (e k)) := (F18.mem_verts_joinF X hX (e k) v).1 hy
    exact ⟨toLex (⟨k, v⟩ : Σ k, V (e k)), (F18.mem_verts_joinF (fun k => X (e k)) hXe k v).2 hv, hf k v⟩
  · -- faces iff, fibre by fibre: the `e k`-th fibre of the image is the `k`-th fibre
    intro s _
    rw [Fibre.mem_joinF_iff_fib, Fibre.mem_joinF_iff_fib]
    constructor
    · intro h j
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [fib_image_reindex e f hf s k]
      exact h k
    · intro h k
      have hk := h (e k)
      rw [fib_image_reindex e f hf s k] at hk
      exact hk

end Exports

end Reindex

end F45
