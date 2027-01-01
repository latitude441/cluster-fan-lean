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

namespace CongJoin

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Exports

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- if every `Ψ j` maps the vertices of `X j` bijectively onto those of `Y j` with
faces iff, then the fibrewise map `(j, v) ↦ (j, Ψ_j v)` does so from `*_j X_j` onto `*_j Y_j`, and it intertwines
fibrewise maps `T`, `T'` (acting on the `j`-th factors as `T_j`, `T'_j`) whenever every `Ψ j` intertwines `T_j` and
`T'_j` on the vertices of `X j`. -/
theorem joinF_map {W : Fin r → Type*} [∀ j, LinearOrder (W j)]
    (X : ∀ j, Finset (Finset (V j))) (Y : ∀ j, Finset (Finset (W j)))
    (hX : ∀ j, IsComplex (X j)) (hY : ∀ j, IsComplex (Y j)) (Ψ : ∀ j, V j → W j)
    (hbij : ∀ j, Set.BijOn (Ψ j) ↑(verts (X j)) ↑(verts (Y j)))
    (hface : ∀ j, ∀ t ⊆ verts (X j), t ∈ X j ↔ t.image (Ψ j) ∈ Y j) :
    Set.BijOn (fun x : Σₗ j, V j => toLex (⟨(ofLex x).1, Ψ (ofLex x).1 (ofLex x).2⟩ : Σ j, W j))
        ↑(verts (joinF X)) ↑(verts (joinF Y)) ∧
      (∀ t ⊆ verts (joinF X), t ∈ joinF X ↔
        t.image (fun x : Σₗ j, V j => toLex (⟨(ofLex x).1, Ψ (ofLex x).1 (ofLex x).2⟩ : Σ j, W j)) ∈ joinF Y) ∧
      ∀ (T : (Σₗ j, V j) → Σₗ j, V j) (T' : (Σₗ j, W j) → Σₗ j, W j) (Tj : ∀ j, V j → V j) (Tj' : ∀ j, W j → W j),
        (∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) →
        (∀ j, ∀ w ∈ verts (Y j), T' (toLex ⟨j, w⟩) = toLex ⟨j, Tj' j w⟩) →
        (∀ j, ∀ v ∈ verts (X j), Ψ j (Tj j v) = Tj' j (Ψ j v)) →
        ∀ x ∈ verts (joinF X),
          toLex (⟨(ofLex (T x)).1, Ψ (ofLex (T x)).1 (ofLex (T x)).2⟩ : Σ j, W j) =
            T' (toLex (⟨(ofLex x).1, Ψ (ofLex x).1 (ofLex x).2⟩ : Σ j, W j)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, v, rfl⟩ := Fibre.exists_eq_toLex x
    have hv : v ∈ verts (X j) := (F18.mem_verts_joinF X hX j v).1 hx
    exact (F18.mem_verts_joinF Y hY j (Ψ j v)).2 ((hbij j).mapsTo hv)
  · intro x hx y hy hxy
    obtain ⟨j, v, rfl⟩ := Fibre.exists_eq_toLex x
    obtain ⟨k, w, rfl⟩ := Fibre.exists_eq_toLex y
    have hv : v ∈ verts (X j) := (F18.mem_verts_joinF X hX j v).1 hx
    have hw : w ∈ verts (X k) := (F18.mem_verts_joinF X hX k w).1 hy
    have hxy' : toLex (⟨j, Ψ j v⟩ : Σ j, W j) = toLex ⟨k, Ψ k w⟩ := hxy
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (toLex_inj.1 hxy')
    rw [(hbij _).injOn hv hw (eq_of_heq h2)]
  · intro y hy
    obtain ⟨j, w, rfl⟩ := Fibre.exists_eq_toLex y
    have hw : w ∈ verts (Y j) := (F18.mem_verts_joinF Y hY j w).1 hy
    obtain ⟨v, hv, rfl⟩ := (hbij j).surjOn hw
    exact ⟨toLex ⟨j, v⟩, (F18.mem_verts_joinF X hX j v).2 hv, rfl⟩
  · intro t ht
    have htf : ∀ j, Fibre.fib j t ⊆ verts (X j) := (Fibre.subset_verts_joinF_iff X hX t).1 ht
    rw [Fibre.mem_joinF_iff_fib, Fibre.mem_joinF_iff_fib]
    refine forall_congr' fun j => ?_
    rw [Fibre.fib_image_sigmaMap]
    exact hface j _ (htf j)
  · intro T T' Tj Tj' hT hT' hΨ x hx
    obtain ⟨j, v, rfl⟩ := Fibre.exists_eq_toLex x
    have hv : v ∈ verts (X j) := (F18.mem_verts_joinF X hX j v).1 hx
    have hw : Ψ j v ∈ verts (Y j) := (hbij j).mapsTo hv
    have e1 : T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩ := hT j v hv
    have e2 : T' (toLex (⟨j, Ψ j v⟩ : Σ j, W j)) = toLex ⟨j, Tj' j (Ψ j v)⟩ := hT' j _ hw
    simp only [ofLex_toLex]
    rw [e1]
    simp only [ofLex_toLex]
    rw [e2, hΨ j v hv]

end Exports

end CongJoin

end F45
