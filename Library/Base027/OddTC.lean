/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace OddTC

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- For every real vector space `V`, every
linear map `g` with `g ^ m = 1` for an odd `m`: an eigenvector of eigenvalue `-1` is `0`. -/
theorem oddFactor {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.End ℝ V) {m : ℕ} (hm : Odd m)
    (hg : g ^ m = 1) (v : V) (hv : g v = -v) : v = 0 := by
  -- `g ^ n` acts on `v` as the scalar `(-1) ^ n`.
  have hpow : ∀ n : ℕ, (g ^ n) v = ((-1 : ℝ) ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ g n, Module.End.mul_apply, hv, map_neg, ih, pow_succ (-1 : ℝ) n, mul_neg_one,
        neg_smul]
  -- At `n = m` (odd): `v = -v`.
  have h1 : v = -v := by
    have h := hpow m
    rwa [hg, Module.End.one_apply, (hm.neg_one_pow : (-1 : ℝ) ^ m = -1), neg_one_smul] at h
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    simp
  calc v = ((1 / 2 : ℝ) * 2) • v := by norm_num
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • v) := by rw [smul_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- For every Coxeter system (no finiteness: `σ(w)` has no nonzero vector with `σ(w) v = -v`. -/
theorem oddFactor_rep (cs : CoxeterSystem M W) (w : W) (hw : Odd (orderOf w)) (v : B →₀ ℝ)
    (hv : CoxeterSystem.geometricRepresentation cs w v = -v) : v = 0 := by
  refine oddFactor (CoxeterSystem.geometricRepresentation cs w) hw ?_ v hv
  rw [← map_pow, pow_orderOf_eq_one, map_one]

/-- Vertices `V`, types `τ : V → T`, a set of facets with distinct vertex types on
each facet (`hdist`), a type `t` present in every facet (`hpin`); a ridge `R` lying in the two facets `R + x`
and `R + x'` (`x, x' ∉ R`) whose link types differ (`htc`: type-changing). Then neither link type is `t`.
(No purity or closure under subsets is needed: the proof uses the two facets through `R` only.) -/
theorem fullTypeTC {V T : Type*} [DecidableEq V] (τ : V → T) (facets : Set (Finset V))
    (hdist : ∀ F ∈ facets, Set.InjOn τ (F : Set V)) (t : T) (hpin : ∀ F ∈ facets, ∃ v ∈ F, τ v = t)
    (R : Finset V) (x x' : V) (hx : x ∉ R) (hx' : x' ∉ R) (hRx : insert x R ∈ facets)
    (hRx' : insert x' R ∈ facets) (htc : τ x ≠ τ x') : τ x ≠ t ∧ τ x' ≠ t := by
  -- One conjunct; the other by swapping `x` and `x'`.
  have key : ∀ y y' : V, y ∉ R → insert y R ∈ facets → insert y' R ∈ facets → τ y ≠ τ y' →
      τ y ≠ t := by
    intro y y' hy hRy hRy' hyy' hyt
    -- the facet `insert y' R` has a vertex `v` of type `t`
    obtain ⟨v, hv, hvt⟩ := hpin _ hRy'
    rcases Finset.mem_insert.mp hv with hvy' | hvR
    · -- `v = y'`: then `τ y = t = τ y'`, against `hyy'`
      subst hvy'
      exact hyy' (hyt.trans hvt.symm)
    · -- `v ∈ R`: `v` and `y` lie in the facet `insert y R` and have the same type, so `v = y ∈ R`
      have hvy : v = y :=
        hdist _ hRy (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hvR))
          (Finset.mem_coe.mpr (Finset.mem_insert_self y R)) (hvt.trans hyt.symm)
      exact hy (hvy ▸ hvR)
  exact ⟨key x x' hx hRx hRx' htc, key x' x hx' hRx' hRx htc.symm⟩

end Exports

end OddTC

end F27
