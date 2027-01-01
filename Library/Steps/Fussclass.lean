/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fusscltool
public import Library.Steps.Fusscldiag

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Statement numbers in the comments of this file are those of an earlier version of the text, unless the comment names the fan paper or the geometry paper.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-! # The classification at all levels: which fans of clusters are fans of convex polytopes -/

namespace FUSSCLASS

open F1 F16 F74 FUSS FUSSRED FUSSNP
open FANONE (one)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- the diagram `M` is, up to the names of the nodes, the diagram `N` with the nodes `0, …, n - 1` -/
def OfType {B : Type} (M : CoxeterMatrix B) {n : ℕ} (N : CoxeterMatrix (Fin n)) : Prop := ∃ e : B ≃ Fin n, ∀ i j, M i j = N (e i) (e j)

/-- **the list**: the rank is at most two, or the type is `A_3`, or `m = 1` and the type is `A_4` or `B_3` -/
def Listed {B : Type} [Fintype B] (M : CoxeterMatrix B) (m : ℕ) : Prop :=
  Fintype.card B ≤ 2 ∨ OfType M (_root_.CoxeterMatrix.A 3) ∨ (m = 1 ∧ (OfType M (_root_.CoxeterMatrix.A 4) ∨ OfType M (_root_.CoxeterMatrix.B 3)))

/-- **Which fans of clusters are fans of convex polytopes: all finite irreducible Coxeter groups, all levels `m ≥ 1`.**

*What is stated.* Let `(W, S)` be a finite irreducible Coxeter system with the diagram `M` and the set of nodes `B`, of rank `n = |B|`. It has a two-colouring. Let `χ` be any two-colouring and `m ≥ 1`. Then there is
exactly one fan `Φ` as in `FANONE.IsFan`: a complete simplicial fan in `V ⊕ iV` on the ray vectors `ρ₁(v)`, `ρ₂(v)` of the two copies of the vertices `v` of `CPF^(m)(W)`, such that a set of vertices of one copy spans a cone if and
only if it is a face of `CPF^(m)(W)`. This `Φ` is the doubled fan of level `m`. For `m = 1` it is the doubled cluster fan `Xi` of the fan paper. For `m ≥ 2` it is the fan `X(W, m)` of the linked pairs of facets
(`FUSSNP.IsClusterFan`), and no other set of cones is one.
(a) If `n ≤ 2`, or the type is `A_3`, or `m = 1` and the type is `A_4` or `B_3` (`Listed`), then `Φ` is polytopal (`Polytopal`): there is a function that is linear on each cone, convex, and strictly convex on the fan; `Φ` is the
fan of the faces of a convex polytope with `0` inside; and `Φ` is the normal fan of the convex hull of a finite set of linear functions.
(b) In all other cases each convex function on `V ⊕ iV` that is linear on each cone of `Φ` is linear. So no function is linear on the cones and strictly convex on the fan, and `Φ` is not the fan of the faces of a set `P`
and not the normal fan of a set of linear functions (`FUSSNP.NotPolytopal`).

*Sources.* The printed theorems: Theorem A of the geometry paper (all levels), with Theorems 4.1, 5.2, 5.3 and 6.1 and Proposition 5.1 of that paper. The Lean theorems:
`FANONE.exactlyone` and `FANONE.atone` (existence, uniqueness, `m = 1`), `FUSSNP.unitProof_FUSSNP` (`m ≥ 2`, `h > 4`), `FANEND.answer` (`m = 1`, polytopal), `FANRAD.unitProof_FANRAD` (`m = 1`, more than ten reflections),
`FUSSARM.proof_ONLYA3`, `FUSSI2P.unitProof_FUSSI2POLY` (rank two), `FUSSA1P.unitProof_FUSSA1POLY` (rank one), `A3POLY.unitProof_A3POLY` (type `A_3`, `m ≥ 2`).

*Hand proof.* (1) Existence, uniqueness and the case `m = 1` of the description are the theorems of `FANONE`. For `m ≥ 2` the fan `X(W, m)` exists and satisfies `FANONE.IsFan`; as that fan is unique, the two are equal.
(2) Rank one and two, all `m`: the ray vectors are the vertices of a polytope with the fan of faces `Φ`. The function `f` of these files has `{f ≤ 1} = P` and is positively homogeneous, so each `z` has the positive multiple
`z / (|f z| + 1)` in `P`.
(3) Type `A_3`, `m ≥ 2`. For the standard names `0, 1, 2` of the nodes take the theorem `A3POLY` with the height `b = √2`. It gives `f`, the polytope and an infinite set `Q` of linear functions with normal fan `Φ`; the
finite set of one function `p_c` in `Q` for each maximal cone `c` has the same normal fan, because each `z` is in some maximal cone (`norm_fin`). For other names, let `e` be the bijection of the nodes. The linear map
`α_i ↦ α_(e i)` carries the form, the representation, the roots, the weights, the rotation of the coloured labels, their compatibility and positions, hence `CPF^(m)`, the ray vectors and `Φ` (`isFan_re`). A linear isomorphism carries
the three properties (`poly_pull`).
(4) `m = 1`. On the list `Φ` is polytopal by `FANEND.answer`. If `W` is not on the list, then `n ≥ 3`, and `W` has more than ten reflections: their number is `n h / 2`, and an irreducible diagram with `n ≥ 3` and `n h ≤ 20` is a path with
three or four nodes and simple edges, or `B_3` (`FANTHM3.shape20`: with no big node the diagram is a path and `h = n + 1`; with a big node `h ≥ 6`, so `n = 3`, `h = 6`). For more than ten reflections `FANRAD` gives (b).
(5) `m ≥ 2` and not on the list: `n ≥ 3`, and the type is not `A_3`, so `h > 4` by `FUSSARM.proof_ONLYA3`, and `FUSSNP` gives (b).

*Fidelity.* The sentence has no hypothesis except "finite, irreducible, two-coloured, `m ≥ 1`", and a two-colouring exists by the first clause. The existence of `Φ` is a part of the sentence, so it is not empty. "Type `A_3`" is said for any names
of the nodes: there is a bijection of the nodes to `0, 1, 2` that carries the Coxeter matrix to the matrix of Mathlib (`OfType`); the same for `A_4` and `B_3`. "`0` inside" is `FANATYPEA.IsPolytope0`: `P` is the convex hull of a finite set, and
each vector has a positive multiple in `P`; in a space of finite dimension this says that `0` is an interior point. "Fan of the faces" is `FUSSNP.IsFaceFan`: each maximal cone is the cone over the points of `P` where a linear function that is
at most `1` on `P` is `1`. Not stated here: the vertices and the heights of the polytopes (see the files on the single types), and the fans of reducible groups. -/
def UNIT_FUSSCLASS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    Nonempty (Bicolouring cs) ∧ ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      (∃! Φ, FANONE.IsFan cs χ m Φ) ∧ ∀ Φ, FANONE.IsFan cs χ m Φ →
        (m = 1 → ∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → Φ = (Xi cs χ ω k).image fun c => c.image one) ∧
        (2 ≤ m → ∀ Ψ, IsClusterFan cs χ m Ψ ↔ Ψ = Φ) ∧
        (Listed M m → Polytopal (rays χ m) Φ) ∧
        (¬ Listed M m → NotPolytopal (rays χ m) Φ)

set_option linter.unusedSectionVars false

section Main
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem poly_rays {χ : Bicolouring cs} {m : ℕ} {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) (h : FUSSI2P.PolyAtRays cs χ m Φ) : Polytopal (rays χ m) Φ := by
  obtain ⟨⟨f, h1, h2, h3, -, h5⟩, h6, h7, -, ⟨N, h8, h9⟩, -⟩ := h
  refine ⟨⟨f, h1, h2, h3⟩, ⟨_, ⟨⟨_, h6, rfl⟩, fun z => ?_⟩, h7⟩, N, h8, h9⟩
  obtain ⟨t, ht, h⟩ := absorb (r := rays χ m) hΦ.1 h1 z
  exact ⟨t, ht, by rw [h5]; exact h⟩

theorem cluster_iff (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ)
    (Ψ : Finset (Finset (Cop Bool (FussVtx B)))) : IsClusterFan cs χ m Ψ ↔ Ψ = Φ := by
  obtain ⟨g1, g2⟩ := (FUSSNP.unitProof_FUSSNP B W M cs hM χ).2 m hm
  have u := (FANONE.exactlyone B W M cs hM χ m (by omega)).1
  have key : ∀ Ψ, IsClusterFan cs χ m Ψ → Ψ = Φ := fun Ψ h => u.unique ⟨(g2 Ψ h).1.1.1, (g2 Ψ h).1.1.2.1⟩ hΦ
  refine ⟨key Ψ, ?_⟩
  rintro rfl
  obtain ⟨Ψ', h, -⟩ := g1
  rwa [← key Ψ' h]

/-- type `A_3` with the standard names of the nodes -/
theorem a3_std {M : CoxeterMatrix (Fin 3)} (h : M = _root_.CoxeterMatrix.A 3) (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (hm : 2 ≤ m)
    {Φ : Finset (Finset (Cop Bool (FussVtx (Fin 3))))} (hΦ : FANONE.IsFan cs χ m Φ) : Polytopal (rays χ m) Φ := by
  subst h
  have hC := (cluster_iff cs A3POLY.irr3 χ hm hΦ Φ).2 rfl
  obtain ⟨h1, h2, h3⟩ := A3POLY.unitProof_A3POLY W cs χ m hm Φ hC
  obtain ⟨f, f1, f2, -, f3, f4, f5, -, f6⟩ := h1 (√2) h2 h3
  refine ⟨⟨f, f1, conv_of (r := rays χ m) hΦ.1 f1 f2.1, f2⟩, ⟨_, ⟨⟨_, f3, rfl⟩, fun z => ?_⟩, f5⟩, norm_fin (r := rays χ m) hΦ.1 f6⟩
  obtain ⟨t, ht, h⟩ := absorb (r := rays χ m) hΦ.1 f1 z
  exact ⟨t, ht, (f4 _).1 h⟩

theorem a3_all {χ : Bicolouring cs} {m : ℕ} (hm : 2 ≤ m) (h : OfType M (_root_.CoxeterMatrix.A 3)) {Φ : Finset (Finset (Cop Bool (FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) :
    Polytopal (rays χ m) Φ := by
  obtain ⟨e, he⟩ := h
  have hM : M.reindex e = _root_.CoxeterMatrix.A 3 := by
    ext i j
    rw [CoxeterMatrix.reindex_apply, he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact poly_pull (same_im (cm_inj e) (E2 e) fun c _ a _ => ray_re cs χ e m a.cp a.vx) (a3_std hM (cs.reindex e) (UCore.reindexCol χ e) hm (isFan_re cs χ e hΦ))

/-- the list at `m = 1` is the list of the library -/
theorem listed_one : Listed M 1 ↔ FANEND.SmallType M := by
  unfold Listed FANEND.SmallType OfType
  simp only [true_and]

/-- `n ≥ 3` and not on the list for `m = 1`: more than ten reflections -/
theorem many (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (h : ¬ FANEND.SmallType M) :
    3 ≤ Fintype.card B ∧ 10 < Nat.card {t : W // cs.IsReflection t} := by
  have hc : 3 ≤ Fintype.card B := by
    by_contra h3; exact h (Or.inl (by omega))
  refine ⟨hc, ?_⟩
  by_contra h10
  have hr := FANRAD.refl_count cs χ hM
  have h2 := FANRHO.ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := VIII93U.perron cs χ hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  obtain ⟨n3, n4, n5⟩ := FANB3H.unitProof_FANB3H.2.2.1 B M
  rcases FANTHM3.shape20 (cs := cs) (χ := χ) hω hM (by omega) hc G with ⟨e, -, S, -⟩ | ⟨e, -, S, -⟩ | ⟨e, q, -, -, -, -, -, S, -⟩
  · obtain ⟨e, -, he⟩ := (n3 _ _ _).1 S; exact h (Or.inr (Or.inl ⟨e, he⟩))
  · obtain ⟨e, -, he⟩ := (n4 _ _ _ _).1 S; exact h (Or.inr (Or.inr (Or.inl ⟨e, he⟩)))
  · obtain ⟨e, -, he⟩ := (n5 _ _ _).1 S; exact h (Or.inr (Or.inr (Or.inr ⟨e, he⟩)))

theorem level_one (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration cs χ k) :
    (FANEND.SmallType M → Polytopal (rays χ 1) ((Xi cs χ ω k).image fun c => c.image one)) ∧
      (¬ FANEND.SmallType M → NotPolytopal (rays χ 1) ((Xi cs χ ω k).image fun c => c.image one)) := by
  have hr : ∀ c ∈ Xi cs χ ω k, ∀ a ∈ c, rays χ 1 (one a) = LinearEquiv.refl ℝ ((B →₀ ℝ) × (B →₀ ℝ)) (xiRay χ k a) := fun c hc a ha =>
    (FANONE.atone B W M cs hM χ ω hω k hk).1.2.2 a (FANONE.xi_v cs χ hc ha)
  have S1 := same_im FANONE.one_inj _ hr
  have S2 := same_symm FANONE.one_inj _ hr
  have hF : IsCompleteFan ⊤ (xiRay χ k) (Xi cs χ ω k) := (FANONE.xi_fan cs χ hM hω hk).1
  have ln : ∀ f, FANPOLY.LinearOnCones cs χ ω k f ↔ LinearOnFan (xiRay χ k) (Xi cs χ ω k) f := fun f =>
    ⟨fun h c hc => h _ ⟨c, hc, rfl⟩, by rintro h _ ⟨c, hc, rfl⟩; exact h c hc⟩
  have st : ∀ f, FANPOLY.StrictlyConvex cs χ ω k f ↔ StrictlyConvexOnFan (xiRay χ k) (Xi cs χ ω k) f := fun f =>
    and_congr Iff.rfl (forall_congr' fun z => forall_congr' fun z' => imp_congr Iff.rfl
      ⟨by rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, h⟩, fun ⟨c, hc, h⟩ => ⟨_, ⟨c, hc, rfl⟩, h⟩⟩)
  constructor
  · intro h
    obtain ⟨N, hN, -⟩ := (FANEND.matn (cs := cs) (χ := χ) hω hM).2
    obtain ⟨a1, a2, a3, -⟩ := FANEND.answer B W M cs hM χ ω hω k hk N hN
    obtain ⟨f, h1, h2⟩ := a2.2 h
    exact poly_pull S2 ⟨⟨f, (ln f).1 h1, conv_of hF ((ln f).1 h1) h2.1, (st f).1 h2⟩, a1.2 h, a3.2 h⟩
  · intro h
    obtain ⟨hc, h10⟩ := many cs hM χ hω h
    obtain ⟨⟨N, hN, -⟩, g⟩ := FANRAD.unitProof_FANRAD B W M cs hM hc h10 χ ω hω
    obtain ⟨-, g⟩ := g N hN
    obtain ⟨g1, g2, g3, g4⟩ := g k hk
    exact (rigid_pull S1 ⟨fun f h1 => g1 f ((ln f).2 h1), fun ⟨f, h1, h2⟩ => g2 ⟨f, (ln f).2 h1, (st f).2 h2⟩, g3, g4⟩).resolve_right fun h => h S2

/-- The proof of `UNIT_FUSSCLASS`; the hand proof is in the comment of the statement. -/
theorem unitProof_FUSSCLASS : UNIT_FUSSCLASS := by
  intro B W _ _ M _ _ cs hM
  obtain ⟨χ0, ω, -, -, hω, -, -⟩ := FANRHO.data_exist B W M cs hM
  refine ⟨⟨χ0⟩, fun χ m hm => ⟨(FANONE.exactlyone B W M cs hM χ m hm).1, fun Φ hΦ => ?_⟩⟩
  have one' : m = 1 → ∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → Φ = (Xi cs χ ω k).image fun c => c.image one := by
    rintro rfl ω hω k hk
    exact ((FANONE.atone B W M cs hM χ ω hω k hk).2.1 Φ).1 hΦ
  refine ⟨one', fun h2 => cluster_iff cs hM χ h2 hΦ, fun h => ?_, fun h => ?_⟩
  · rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
      rw [one' rfl ω hω k hk]
      exact (level_one cs hM χ hω hk).1 (listed_one.1 h)
    · rcases h with h | h | h
      · have : 0 < Fintype.card B := by have := hM.1; exact Fintype.card_pos
        rcases (by omega : Fintype.card B = 1 ∨ Fintype.card B = 2) with h1 | h1
        · exact poly_rays cs hΦ ((FUSSA1P.unitProof_FUSSA1POLY B W M cs hM h1 χ m hm).2.1 Φ hΦ)
        · exact poly_rays cs hΦ ((FUSSI2P.unitProof_FUSSI2POLY B W M cs hM h1 χ m hm).2.1 Φ hΦ)
      · exact a3_all cs h2 h hΦ
      · omega
  · rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
      rw [one' rfl ω hω k hk]
      exact (level_one cs hM χ hω hk).2 fun h' => h (listed_one.2 h')
    · have hc : 3 ≤ Fintype.card B := by
        by_contra h3; exact h (Or.inl (by omega))
      have ho : 4 < χ.order := by
        by_contra h4
        obtain ⟨a, b, c, -, -, hac, all, l1, l2, l3⟩ := (FUSSARM.proof_ONLYA3 B W M cs hM χ hc).1 h4
        have S : FANTHM3.IsA3 M a b c := ⟨all, hac, FUSSARM.gm_three l1, FUSSARM.gm_three l2, by by_contra h; exact (FANRAD.adj_of_Gm h).2 l3⟩
        obtain ⟨e, -, he⟩ := ((FANB3H.unitProof_FANB3H.2.2.1 B M).1 a b c).1 S
        exact h (Or.inr (Or.inl ⟨e, he⟩))
      exact (((FUSSNP.unitProof_FUSSNP B W M cs hM χ).2 m h2).2 Φ ((cluster_iff cs hM χ h2 hΦ Φ).2 rfl)).2.2 hc ho

/-- **The same as three equivalences.** The fan of level `m` exists; it is the fan of the faces of a convex polytope with `0` inside if and only if the group and the level are on the list; it is the normal fan of a convex polytope if
and only if they are on the list; and each convex function that is linear on its cones is linear if and only if they are not on the list.

*Hand proof.* `UNIT_FUSSCLASS`, and one more step: on the list there is a function `f` that is linear on the cones and strictly convex on the fan. If `f` were linear, then `f (z + (-z)) = f z + f (-z)`, so `z` and `-z` would lie in one
cone; the rays of a cone are independent, so `z = 0`. But the space is not `0`.

*Fidelity.* The sentence is the headline "polytopal if and only if" for all finite irreducible groups, both colourings and all `m ≥ 1`; `Φ` is unique by `UNIT_FUSSCLASS`. -/
theorem classification (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Φ, FANONE.IsFan cs χ m Φ ∧ ((∃ P, FANATYPEA.IsPolytope0 P ∧ IsFaceFan (rays χ m) Φ P) ↔ Listed M m) ∧
      ((∃ S : Set (((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ), S.Finite ∧ IsNormalFan (rays χ m) Φ (convexHull ℝ S)) ↔ Listed M m) ∧
      ((∀ f, LinearOnFan (rays χ m) Φ f → ConvexOn ℝ Set.univ f → ∃ L : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, ∀ z, f z = L z) ↔ ¬ Listed M m) := by
  obtain ⟨⟨Φ, hΦ, -⟩, h⟩ := (unitProof_FUSSCLASS B W M cs hM).2 χ m hm
  obtain ⟨-, -, h1, h2⟩ := h Φ hΦ
  refine ⟨Φ, hΦ, ⟨fun ⟨P, _, h3⟩ => by_contra fun h4 => (h2 h4).2.2.1 ⟨P, h3⟩, fun h3 => (h1 h3).2.1⟩,
    ⟨fun ⟨S, _, h3⟩ => by_contra fun h4 => (h2 h4).2.2.2 ⟨_, h3⟩, fun h3 => (h1 h3).2.2⟩, ⟨fun h3 h4 => ?_, fun h3 => (h2 h3).1⟩⟩
  obtain ⟨⟨f, f1, f2, f3⟩, -, -⟩ := h1 h4
  obtain ⟨L, hL⟩ := h3 f f1 f2
  obtain ⟨i⟩ := hM.1
  have h5 := not_linear (r := rays χ m) hΦ.1 f3 hL ((simpleRoot i, 0) : (B →₀ ℝ) × (B →₀ ℝ))
  have h6 := DFunLike.congr_fun (congrArg Prod.fst h5) i
  simp [simpleRoot] at h6

end Main
end FUSSCLASS
