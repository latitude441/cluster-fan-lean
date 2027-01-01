/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Viii10c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The lemma on the mirrors: the printed clauses alone, and the further clauses

The theorem `VIII10C.UNIT_VIII10C` puts together the lemma on the mirrors, facts on its objects, a fact on quivers, and a clause that assumes a published theorem. This file states these parts one by one.
Only `stab_of_bridgeland_ruddat` has a published theorem as a hypothesis.
-/

namespace MIRRORLEM
open F1 F16 F74 CLCHART VIII10C
open FANCHAR (Lists IsWindow)

section
variable (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- **The lemma on the mirrors**, with the printed clauses only and with no cited theorem.
Source: the paper on the geometry of the doubled cluster fan, Section 8, the lemma after the theorem on the map `Π`: for `z ∈ V_ℂ`, `(φ, ψ) = Π(z)` and `A = supp ψ` the following are equivalent. (1) A reflection of `W` fixes `z`. (2) There are a
cluster `C ⊇ A` and a label `x ∈ C ∖ A` with `q_C(φ)_x = 0`. (3) The point `(ϑ × ϑ)(φ, ψ)` is not in `𝒮`.
Hand proof. (1) implies (2): choose a cluster `C ⊇ A` that is adapted to `z`. The reflection is conjugate to one that fixes the point in the form given by `C`, and the theorem on the stabilizers of such points gives a label `x` of `C` outside `A` with
`q_C(φ)_x = 0`. (2) implies (1): write `z` with the cluster `C`. As `q_C(φ)_x = 0`, the reflection in the dual root of `x` fixes the point in this form, and a conjugate of it fixes `z`. (1) and (3): the inverse image of `𝒮` under `(ϑ × ϑ) ∘ Π` is the set of
the points of `V_ℂ` that no reflection of `W` fixes (the theorem on the charts).
Fidelity. `W` is a finite irreducible Coxeter group, `ω` its fundamental weights and `k` the decoration of the doubled cluster fan. `P` is the map `Π` (`IsPi`: its values on the cones of the fan), `(P z).1` is `φ` and `(P z).2` is `ψ`. The exchange graph
`A` belongs to `W` (`Belongs`), and `θ` is the map `ϑ` (`IsTheta`: its chart at the vertex `s₀` is `q_O`). `Mir1` is (1), `Mir2` is (2), and `A.S` is `𝒮`. The print assumes part (1) of the theorem on `Π`; here nothing is assumed, and `mirror_objects` says that `P`
and `θ` exist and are unique. The route from (1) to (3) differs from the print, which goes through (2). -/
theorem mirror_lemma (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    (P : VC cs → TT cs χ × TT cs χ) (hP : IsPi cs χ k P) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀) (hA : Belongs χ A s₀ e) (θ : TT cs χ → A.X) (hθ : IsTheta cs χ A s₀ e θ) (z : VC cs) :
    [Mir1 cs z, Mir2 cs χ (P z).1.1 (P z).2.1, (θ (P z).1, θ (P z).2) ∉ A.S].TFAE := by
  obtain ⟨-, -, -, -, h⟩ := unitProof_VIII10C.1 B W M cs hM χ ω hω k hk
  obtain ⟨h1, h2⟩ := h P hP z
  tfae_have 1 ↔ 2 := h1
  tfae_have 1 ↔ 3 := h2 A s₀ e hA θ hθ
  tfae_finish

/-- **The objects of the lemma on the mirrors exist and are unique.**
Source: the same section, the definition of `Π`, of `q_C` and of `ϑ`. The clauses: there is exactly one map `Π` with the printed values on the cones of the fan; `q_C(φ)_i = ∑_b G_ib φ(b)` with the window matrix `G`; there is an exchange graph that belongs
to `W`; for each such graph there is exactly one map `ϑ` with the coordinates `q_O` at the vertex `s₀`, and it is bijective.
Hand proof. The doubled fan covers the space, and two descriptions of one point give the same pair of functions, so `Π` exists and is unique. The coordinates of an exchange graph are determined by those at one vertex, and `q_O` is bijective on the tropical
points, so `ϑ` exists, is unique and is bijective.
Fidelity. The notions are those of `mirror_lemma`. The print has these facts in the text before the lemma, not in the lemma. No cited theorem. -/
theorem mirror_objects (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    (∃! P, IsPi cs χ k P) ∧
    (∀ (c b : B → B →₀ ℝ) (G : Matrix B B ℝ), Lists χ c → Lists χ b → IsWindow χ c b G → ∀ (x : B → ℝ) (i : B), qC cs χ c (∑ j, Finsupp.single (b j) (x j)) i = ∑ j, G i j * x j) ∧
    (∃ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), Belongs χ A s₀ e) ∧
    ∀ (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀), Belongs χ A s₀ e → (∃! θ, IsTheta cs χ A s₀ e θ) ∧ ∀ θ, IsTheta cs χ A s₀ e θ → Function.Bijective θ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := unitProof_VIII10C.1 B W M cs hM χ ω hω k hk
  exact ⟨h1, h2, h3, h4⟩

/-- **Quivers of the type of `W`.** If `W` is simply laced and `Q` is a quiver whose underlying graph is the diagram of `W`, then each exchange graph of `Q` belongs to `W`.
Source: the proof of the corollary on the space of stability conditions, in the same section. It is not a clause of the lemma on the mirrors.
Hand proof. The exchange matrix of an orientation of the diagram, which is a tree, goes to the matrix of the bipartite orientation by mutations at sources, and this matrix is `B^O`.
Fidelity. `quivM B i j` is the number of the arrows from `i` to `j` minus the number of the arrows from `j` to `i`; `IsOrient M` says that the underlying graph is the diagram of `M`. No cited theorem. -/
theorem quiver_belongs (hM : IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : IsOrient M) (χ : Bicolouring cs) (A : TropAtlas) (s₀ : A.V) (e : B ≃ A.I s₀)
    (he : ∀ i j, A.v s₀ (e i) (e j) = quivM B i j) : ∃ (t : A.V) (f : B ≃ A.I t), Belongs χ A t f :=
  unitProof_VIII10C.2.1 B W M cs hM hs hQ χ A s₀ e he

/-- **The corollary on the space of stability conditions, with the published theorem as a hypothesis.** If the theorem of Bridgeland and Ruddat holds, then for each quiver whose underlying graph is a connected simply laced Dynkin diagram the space
`Stab(D)/Br(D)` is homeomorphic to `V_ℂ^reg/W`.
Source: the corollary in the same section. It is not a clause of the lemma on the mirrors.
Hand proof. The hypothesis gives a homeomorphism from `Stab(D)/Br(D)` onto the space `𝒮` of the exchange graph of the quiver. The exchange graph belongs to `W` (`quiver_belongs`), so the theorem on the charts identifies `𝒮` with `V_ℂ^reg/W`.
Fidelity. `BridgelandRuddat94` is the cited theorem, T. Bridgeland and H. Ruddat, as a named hypothesis; nothing else is assumed. -/
theorem stab_of_bridgeland_ruddat (hBR : BridgelandRuddat94) (hM : IsIrreducible M) (hs : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : IsOrient M) :
    Nonempty (DG.StabBr B ≃ₜ MulAction.orbitRel.Quotient W (Reg cs)) :=
  unitProof_VIII10C.2.2 hBR B W M cs hM hs hQ

end

end MIRRORLEM
