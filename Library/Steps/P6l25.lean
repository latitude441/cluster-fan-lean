/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6tr2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6L25

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- First sentence. `Y` is a finite simplicial complex (the empty face included) on a finite linearly ordered vertex set and
`g` a permutation of the vertices that maps faces to faces. The maps `φ k` induced by `g` exist, and for the induced maps
`∑_j (-1)^j tr(g | H~_j(Y; ℚ)) = χ~(K)`, `K` the orbit-face complex of `g`.

Source. Lemma 8.5 of "Cluster parking functions and the doubled cluster fan".

Hand proof. `g` maps faces to faces, so it acts on the simplicial chains with rational coefficients by signed permutation matrices, and these maps commute with the boundary. So the maps on homology exist. By the
Hopf trace formula the alternating sum of the traces on homology is the alternating sum of the traces on chains. The trace on the chains of the faces with `l` vertices is the sum of the signs of `g` on the faces
that `g` keeps. If `g` has `r` orbits on a kept face with `l` vertices, this sign is `(-1)^(l-r)`. Together with the sign of the degree, a kept face contributes `(-1)^(r-1)`. The kept faces with
`r` orbits are the faces with `r` vertices of the orbit complex. So the sum is its reduced Euler number.

Fidelity. As printed. The index is shifted by one: `H V Y k` is the reduced homology in degree `k-1`, so the sign is `(-1)^(k+1)`. The complex is finite and contains the empty face; the statement holds for every family
of maps that is induced by `g`, and it says that one exists. -/
def GeneralTrace : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (Y : Finset (Finset V)) (g : Equiv.Perm V),
    LCTRO.IsCx Y → (∀ s ∈ Y, s.map g.toEmbedding ∈ Y) →
    (∃ φ : (k : ℕ) → (LCTRO.H V Y k →ₗ[ℚ] LCTRO.H V Y k),
      ∀ (k : ℕ) (z z' : LCTRO.Z V Y k), (z' : LCTRO.Fc V Y k → ℚ) = LCTRO.gC Y g k z →
        φ k (LCTRO.hcls V Y k z) = LCTRO.hcls V Y k z') ∧
    ∀ φ : (k : ℕ) → (LCTRO.H V Y k →ₗ[ℚ] LCTRO.H V Y k),
      (∀ (k : ℕ) (z z' : LCTRO.Z V Y k), (z' : LCTRO.Fc V Y k → ℚ) = LCTRO.gC Y g k z →
        φ k (LCTRO.hcls V Y k z) = LCTRO.hcls V Y k z') →
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ (LCTRO.H V Y k) (φ k) =
        LCTRO.rchiK Y g

/-- Second sentence. For every finite irreducible Coxeter system of rank `n ≥ 2`, either colouring, `F ∈ {S, SR}` and `u ∈ W`:
`F ∘ u` is a permutation `g` of the vertices of `X = CPF(W)`, its induced maps `φ` exist, and
`χ~(K(F, u)) = (-1)^(n-1) tr(g | H~_(n-1)(X; ℚ))`. -/
def ParkingTrace : Prop :=
  ∀ (Q : CoxFactor) (F : Refl) (u : Q.G), 2 ≤ Fintype.card Q.B →
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F u v) →
      (∃ φ, LTJ.Induced Q g φ) ∧
      ∀ φ, LTJ.Induced Q g φ →
        ((LCTRE.rchi (Kfw Q.cs Q.chi F u) : ℤ) : ℚ) =
          LTJ.sg ((Fintype.card Q.B : ℤ) - 1) * LinearMap.trace ℚ _ (φ (Fintype.card Q.B))

/-- Lemma 2.5: both sentences.

Source. Lemma 8.5 of "Cluster parking functions and the doubled cluster fan" (the first member), with its use for the complex of cluster parking functions (the second member).

Hand proof. The first member is `P6L25.GeneralTrace`. For the second member, `F u` with `F = S` or `F = SR` permutes the vertices of the complex of cluster parking functions and keeps its faces. The complex
has reduced homology only in degree `n-1`, so only one trace is left in the sum of the first member, with the sign `(-1)^(n-1)`.

Fidelity. The first member is the printed lemma. The second member is not in the printed lemma; it is stated for the rank `n >= 2`, both colourings and the two reflections. -/
def UNIT_P6L25 : Prop := GeneralTrace ∧ ParkingTrace

end P6L25

theorem P6L25.unitProof_P6L25 : P6L25.UNIT_P6L25 :=
  ⟨LCTRO.unitProof_TRO, P6TR2.unitProof_P6TR2⟩
