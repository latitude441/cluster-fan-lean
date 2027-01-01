/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base045.Basic
public import Library.Base045.LinkJoin
public import Library.Base045.AtomJoin
public import Library.Base045.CongJoin
public import Library.Base045.OrbitJoin
public import Library.Base045.CycleOrbit
public import Library.Base045.FacPerm
public import Library.Base018.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F45

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section JoinF

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/--  No hypothesis. -/
theorem link_joinF (X : ∀ j, Finset (Finset (V j))) (σ : ∀ j, Finset (V j)) :
    link (joinF X) ((Finset.univ.sigma σ).map toLex.toEmbedding) = joinF fun j => link (X j) (σ j) := by
  exact LinkJoin.link_joinF X σ

/-- it is a face of L iff of L_j"; count 1): for complexes `X j` and a vertex map
`T` of `*_j X_j` that acts on the vertices of the `j`-th factor as `T_j` (`T (j, v) = (j, T_j v)`), the atoms of
`(*_j X_j, T)` are exactly the atoms of the `(X_j, T_j)`, each placed in its own fibre. -/
theorem atoms_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) (a : Finset (Σₗ j, V j)) :
    a ∈ atoms (joinF X) T ↔
      ∃ j, ∃ b ∈ atoms (X j) (Tj j), a = b.map ((Function.Embedding.sigmaMk j).trans toLex.toEmbedding) := by
  exact AtomJoin.atoms_joinF X hX T Tj hT a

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
  exact CongJoin.joinF_map X Y hX hY Ψ hbij hface

end JoinF

section JoinF

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- for complexes `X j` and a vertex map `T` of `*_j X_j` acting on the `j`-th
factor as `T_j`, the orbit complex of the join is the join of the orbit complexes:  LEM assumes `g` a simplicial automorphism with `g(V_j) = V_j`; -/
theorem orbitC_joinF (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (T : (Σₗ j, V j) → Σₗ j, V j) (Tj : ∀ j, V j → V j)
    (hT : ∀ j, ∀ v ∈ verts (X j), T (toLex ⟨j, v⟩) = toLex ⟨j, Tj j v⟩) :
    SimpIso (orbitC (joinF X) T) (joinF fun j => orbitC (X j) (Tj j)) := by
  exact OrbitJoin.orbitC_joinF X hX T Tj hT

end JoinF

section Cycle

variable {V : Type*} [LinearOrder V]

/-- count 1; then
`O_g(L) ≅ O_{g^c}(L[U 0])` (`h_Cy = g^c` restricted to `V_{j_Cy} = U 0`). -/
theorem orbitC_cycle (L : Finset (Finset V)) (hL : IsComplex L) {c : ℕ} (hc : 0 < c) (U : Fin c → Finset V)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (U k) (U k'))
    (hcov : verts L = Finset.univ.biUnion U)
    (hjoin : ∀ s ⊆ verts L, s ∈ L ↔ ∀ k, s ∩ U k ∈ L)
    (g : V → V) (hg : IsSimpAut L g) (hgU : ∀ k, ∀ v ∈ U k, g v ∈ U (finRotate c k)) :
    SimpIso (orbitC L g) (orbitC (induced L (U ⟨0, hc⟩)) g^[c]) := by
  exact CycleOrbit.orbitC_cycle L hL hc U hdisj hcov hjoin g hg hgU

end Cycle

section JoinFac

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

/-- in a join of complexes with connected complement graphs,
the complement graph has exactly the factors' vertex sets as components, so ... every automorphism permutes the
factors"; if every factor `X j` is a complex whose complement graph
(vertices: the vertices of `X j`; edges: the pairs that are NOT an edge of `X j`) is connected, then every simplicial
automorphism `T` of `*_j X_j` permutes the factors: -/
theorem factor_perm (X : ∀ j, Finset (Finset (V j))) (hX : ∀ j, IsComplex (X j))
    (hco : ∀ j, (SimpleGraph.fromRel fun u v : ↥(verts (X j)) =>
      ({u.1, v.1} : Finset (V j)) ∉ X j).Preconnected)
    (T : (Σₗ j, V j) → Σₗ j, V j) (hT : IsSimpAut (joinF X) T) :
    ∃ π : Equiv.Perm (Fin r), ∀ v ∈ verts (joinF X), (ofLex (T v)).1 = π (ofLex v).1 := by
  exact FacPerm.factor_perm X hX hco T hT

end JoinFac

end F45
