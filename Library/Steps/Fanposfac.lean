/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fcjoinf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

/-!
# Theorem 12.3, new claim (3): arbitrary positive factors

SOURCE: the paper, Theorem 12.3 in the form of three claims. Claim (3): let `m ≥ 1` and `ε ∈ {1, -1}`, and for each vertex `v` and each `ν` let `r_ν(v)` be a positive multiple of
`ε ρ_ν(v)`. Then `(Ξ_m, r)` is a labelled fan, where `Ξ_m` is `Fan(W)` for `m = 1` and `Fan_m` for `m ≥ 2`.

The hand proof and the statement of fidelity are in the doc comment of the main theorem at the end of this file.
-/

namespace FANPOSFAC

open F1 F16 F74 FUSS FUSSRAY FUSSRED

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder Cop.linearOrder F16.CPFVtx.linearOrder F74.XiVtx.linearOrder

/-- Theorem 12.3, claim (3): `W` is finite irreducible with a two-colouring, `m ≥ 1`, `e = 1` or `e = -1`, and `r_ν(v)` is a positive multiple of `e ρ_ν(v)` for each vertex `v` and each copy `ν`.
Then the fan `Fan_m` (for `m ≥ 2`), `Fan(W)` (for `m = 1`), with the vectors `r`, is a labelled fan. -/
def UNIT_FANPOSFAC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ (r : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)) (e : ℝ), (e = 1 ∨ e = -1) →
      (∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ ν : Bool, ∃ t : ℝ, 0 < t ∧ r ⟨ν, v⟩ = t • (e • ray χ m ν v)) →
      ∃ X, FANUNIQ.LabFan cs χ m r X ∧
        (2 ≤ m → ∀ st, FUSSLEM.IsStar χ st → {σ | ∃ c ∈ X, σ = coneOf r c} = VIII11M.Fanm χ st m) ∧
        (m = 1 → ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → {σ | ∃ c ∈ X, σ = coneOf r c} = FANZETA.cones cs χ ω k)

/-- step 3 of the hand proof: a law of the rays up to a positive factor does not change with the factors -/
theorem step {E ι : Type} [AddCommGroup E] [Module ℝ E] {r r0 : ι → E} {s : ℝ} {L : E → E} (hL : ∀ (c : ℝ) x, L (c • x) = c • L x) {a a' : ι}
    (ha : ∃ t : ℝ, 0 < t ∧ r a = t • (s • r0 a)) (ha' : ∃ t : ℝ, 0 < t ∧ r a' = t • (s • r0 a')) (hk : ∃ k : ℝ, 0 < k ∧ r0 a' = k • L (r0 a)) :
    ∃ k : ℝ, 0 < k ∧ r a' = k • L (r a) := by
  obtain ⟨t, ht, e1⟩ := ha
  obtain ⟨t', ht', e2⟩ := ha'
  obtain ⟨k, hk, e3⟩ := hk
  refine ⟨t' * k * t⁻¹, mul_pos (mul_pos ht' hk) (inv_pos.2 ht), ?_⟩
  rw [e2, e3, e1, hL, hL, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have := ht.ne'
  field_simp

/-- the same for a linear map -/
theorem stepL {E ι : Type} [AddCommGroup E] [Module ℝ E] {r r0 : ι → E} {s : ℝ} (L : E →ₗ[ℝ] E) {a a' : ι}
    (ha : ∃ t : ℝ, 0 < t ∧ r a = t • (s • r0 a)) (ha' : ∃ t : ℝ, 0 < t ∧ r a' = t • (s • r0 a')) (hk : ∃ k : ℝ, 0 < k ∧ r0 a' = k • L (r0 a)) :
    ∃ k : ℝ, 0 < k ∧ r a' = k • L (r a) := step (L := L) (fun c x => L.map_smul c x) ha ha' hk

section
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ}
variable {r r0 : Cop Bool (FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ)} {X : Finset (Finset (Cop Bool (FussVtx B)))}

omit [DecidableEq B] in
/-- positive factors and one common sign do not change the property to be a labelled fan -/
theorem lab_pos (h : FANUNIQ.LabFan cs χ m r0 X) {s : ℝ} (hs : s = 1 ∨ s = -1) (hr : ∀ v ∈ verts (P1OF.cpfL cs χ m), ∀ b : Bool, ∃ t : ℝ, 0 < t ∧ r ⟨b, v⟩ = t • (s • r0 ⟨b, v⟩)) :
    FANUNIQ.LabFan cs χ m r X := by
  classical
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have h1 : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (P1OF.cpfL cs χ m) → ({a} : Finset (Cop Bool (FussVtx B))) ∈ X := fun a ha => by
    have h2 := (h.cop a.cp {a.vx}).2 ((FANUNIQ.vert_iff _ _).1 ha)
    rwa [Finset.image_singleton] at h2
  have h3 : ∀ a : Cop Bool (FussVtx B), ({a} : Finset (Cop Bool (FussVtx B))) ∈ X → a.vx ∈ verts (P1OF.cpfL cs χ m) := fun a ha =>
    FANUNIQ.vx_vert cs χ h ha (Finset.mem_singleton_self _)
  have h4 : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (P1OF.cpfL cs χ m) → ∃ t : ℝ, 0 < t ∧ r a = t • (s • r0 a) := fun a ha => hr a.vx ha a.cp
  refine ⟨FANUNIQ.rescale h.fan hs fun c hc a ha => ?_, h.cop, h.setW, h.setZ, h.setC, fun w a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨t, ht, e⟩ := h4 a (FANUNIQ.vx_vert cs χ h hc ha)
    refine ⟨t⁻¹, inv_pos.2 ht, ?_⟩
    rw [e, smul_smul, smul_smul, smul_smul, show t⁻¹ * s * t * s = 1 by rw [mul_right_comm t⁻¹ s t, inv_mul_cancel₀ ht.ne', one_mul, hss], one_smul]
  · have h5 := h.setW w _ (h1 a ha)
    rw [Finset.image_singleton] at h5
    exact stepL (wL cs w) (h4 a ha) (h4 _ (h3 _ h5)) (h.rayW w a ha)
  · have h5 := h.setZ _ (h1 a ha)
    rw [Finset.image_singleton] at h5
    have h6 := h4 _ (h3 _ h5)
    have h7 := h4 a ha
    have h8 := h.rayZ a ha
    generalize FUSSA1.zt χ m a = a' at h6 h8 ⊢
    exact stepL _ h7 h6 h8
  · have h5 := h.setC _ (h1 a ha)
    rw [Finset.image_singleton] at h5
    exact step (r := r) (r0 := r0) (L := cj) (fun c x => by unfold cj; ext <;> simp) (h4 a ha) (h4 _ (h3 _ h5)) (h.rayC a ha)

end

/-- HAND PROOF. Let `ρ` be the family of the vectors `ρ_ν(v)`. By the theorem `FANONE.EXACTLYONE` there is a set `X` of sets of pairs `(ν, v)` such that `(X, ρ)` is a labelled fan.
Let `r_ν(v) = t_ν(v) ε ρ_ν(v)` with `t_ν(v) > 0`. We show that `(X, r)` is a labelled fan.
1. The fan. Each cone of `(X, r)` is `ε` times the cone of `(X, ρ)` with the same index set. The map `z ↦ εz` is linear and bijective. So the cones are again a complete simplicial fan (`FANUNIQ.rescale`).
2. The conditions on the index sets (each copy induces `K`; `W`, `ζ` and the conjugation keep `X`) do not contain the vectors.
3. The rays. Let `L` be one of the maps `w`, `ζ`, conjugation, and let `a ↦ a'` be its map of the pairs. If `a` is a vertex, then `{a} ∈ X`, so `{a'} ∈ X` and `a'` is a vertex. We have `ρ(a') = k L ρ(a)` with `k > 0`,
and `L` is real linear. So `r(a') = t(a') ε k L ρ(a) = t(a') k t(a)⁻¹ L r(a)`, and the factor is positive (`step`).
4. The set of the cones. The cones of each labelled fan are the cones of `Fan_m` for `m ≥ 2` (`FCJOINF.LABELLED`), and those of `Fan(W)` for `m = 1` (`FANONE.ATONE`). Apply this to `(X, r)`. QED

FIDELITY. `LabFan` is Definition 12.2 (see `FANUNIQ`). The factor `t` can depend on `ν` and on `v`. `r` has no condition at a pair whose second part is not a vertex; the paper has no such vectors.
"`(Ξ_m, r)` is a labelled fan" is: there is an index set `X` such that `(X, r)` is a labelled fan and the set of its cones is `Ξ_m`. `VIII11M.Fanm` is `Fan_m`, `FANZETA.cones` is `Fan(W)`. `st` is `i ↦ i*`, `ω` are the
fundamental weights, `k` is a decoration; each of them exists, and the claim holds for each choice. No hypothesis is added, and no published theorem is assumed. -/
theorem unitProof_FANPOSFAC : UNIT_FANPOSFAC := by
  intro B W _ _ M _ _ cs hM χ m hm r e he hr
  obtain ⟨⟨X, hX, -⟩, h2, -⟩ := FANONE.unitProof_FANONE.1 B W M cs hM χ m hm
  have hL := lab_pos cs χ (h2 X hX) he hr
  refine ⟨X, hL, fun hm2 st hst => ((FCJOINF.unitProof_FCJOINF.2.2.2 B W M cs hM χ m hm2 st hst).2 r X hL).1, fun h1 ω hω k hk => ?_⟩
  subst h1
  exact (FANONE.unitProof_FANONE.2.1 B W M cs hM χ ω hω k hk).2.2.1 r X hL

end FANPOSFAC
