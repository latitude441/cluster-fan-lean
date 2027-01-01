/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base036.Glue
public import Library.Base036.PathBallAuxDet

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F36

namespace PathBallAuxChain

open Polynomial

section Chain

variable {B : Type*}

/-- The chain hypotheses: `e 0, .., e L` enumerate `K` injectively, two of them are adjacent iff their indices are
consecutive, their Coxeter-graph distance is the index difference, and every edge between them has label `3`. -/
structure IsChain (M : CoxeterMatrix B) (K : Set B) (e : ℕ → B) (L : ℕ) : Prop where
  inj : ∀ a b, a ≤ L → b ≤ L → e a = e b → a = b
  mem : ∀ a, a ≤ L → e a ∈ K
  cover : ∀ x ∈ K, ∃ a, a ≤ L ∧ e a = x
  adj : ∀ a b, a ≤ L → b ≤ L → ((coxeterGraph M).Adj (e a) (e b) ↔ a + 1 = b ∨ b + 1 = a)
  dist : ∀ a b, a ≤ L → b ≤ L → (coxeterGraph M).dist (e a) (e b) + min a b = max a b
  label : ∀ a b, a ≤ L → b ≤ L → (coxeterGraph M).Adj (e a) (e b) → M (e a) (e b) = 3

variable {M : CoxeterMatrix B} {K : Set B} {e : ℕ → B} {L : ℕ}

/-- The chain walk inside `K`: from `e a` to `e (a + k)` in `k` steps. -/
theorem exists_walk (hc : IsChain M K e L) (k : ℕ) :
    ∀ a, a + k ≤ L → ∀ u v : K, (u : B) = e a → (v : B) = e (a + k) →
      ∃ p : ((coxeterGraph M).induce K).Walk u v, p.length = k := by
  induction k with
  | zero =>
    intro a _ u v hu hv
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro a hak u v hu hv
    obtain ⟨p, hp⟩ := ih a (by omega) u ⟨e (a + k), hc.mem _ (by omega)⟩ hu rfl
    have hadj : ((coxeterGraph M).induce K).Adj ⟨e (a + k), hc.mem _ (by omega)⟩ v := by
      rw [SimpleGraph.induce_adj]
      show (coxeterGraph M).Adj (e (a + k)) (v : B)
      rw [hv]
      exact (hc.adj (a + k) (a + (k + 1)) (by omega) (by omega)).mpr (Or.inl (by omega))
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hp]⟩

theorem dist_induce (hc : IsChain M K e L) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (u v : K)
    (hu : (u : B) = e a) (hv : (v : B) = e b) :
    ((coxeterGraph M).induce K).dist u v + min a b = max a b := by
  have hwalk : ∃ p : ((coxeterGraph M).induce K).Walk u v, p.length + min a b = max a b := by
    rcases le_total a b with hab | hab
    · obtain ⟨p, hp⟩ := exists_walk hc (b - a) a (by omega) u v hu
        (by rw [hv, show a + (b - a) = b by omega])
      exact ⟨p, by rw [hp]; omega⟩
    · obtain ⟨p, hp⟩ := exists_walk hc (a - b) b (by omega) v u hv
        (by rw [hu, show b + (a - b) = a by omega])
      exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]; omega⟩
  obtain ⟨p, hp⟩ := hwalk
  have hle : ((coxeterGraph M).induce K).dist u v ≤ p.length := SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hge : (coxeterGraph M).dist (e a) (e b) ≤ q.length := by
    have h := SimpleGraph.dist_le (q.map (SimpleGraph.Embedding.induce K).toHom)
    rw [SimpleGraph.Walk.length_map] at h
    rw [← hu, ← hv]
    exact h
  have hd := hc.dist a b ha hb
  omega

/-- i ≤ c ≤ i + d}`. -/
theorem mem_pathSet_iff [Fintype K] (hc : IsChain M K e L) {i d : ℕ} (hid : i + d ≤ L) (s' t' : K)
    (hs : (s' : B) = e i) (ht : (t' : B) = e (i + d)) {c : ℕ} (hcL : c ≤ L) (u : K)
    (hu : (u : B) = e c) :
    u ∈ pathSet (restrictMatrix M K) s' t' ↔ i ≤ c ∧ c ≤ i + d := by
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and, Glue.coxeterGraph_restrictMatrix]
  have h1 := dist_induce hc (by omega) hcL s' u hs hu
  have h2 := dist_induce hc hcL hid u t' hu ht
  have h3 := dist_induce hc (by omega) hid s' t' hs ht
  constructor
  · intro h
    omega
  · intro h
    omega

/-- `1` for consecutive indices, `0` otherwise. -/
theorem two_chebN [DecidableEq K] (hc : IsChain M K e L) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (u v : K)
    (hu : (u : B) = e a) (hv : (v : B) = e b) :
    2 * chebN (restrictMatrix M K) u v = if a + 1 = b ∨ b + 1 = a then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    subst huv
    have hn : ¬ (a + 1 = a ∨ a + 1 = a) := by omega
    rw [ite_eq_right hn]
    simp [chebN]
  · have huv : u ≠ v := fun h =>
      hab (hc.inj a b ha hb (hu.symm.trans ((congrArg Subtype.val h).trans hv)))
    have hcheb : chebN (restrictMatrix M K) u v = Real.cos (Real.pi / (M (e a) (e b) : ℝ)) := by
      simp only [chebN, Matrix.of_apply, ite_eq_right huv, Glue.restrictMatrix_apply, hu, hv]
    rw [hcheb]
    by_cases hcons : a + 1 = b ∨ b + 1 = a
    · rw [ite_eq_left hcons, hc.label a b ha hb ((hc.adj a b ha hb).mpr hcons)]
      norm_num [Real.cos_pi_div_three]
    · rw [ite_eq_right hcons]
      have hnadj : ¬ (coxeterGraph M).Adj (e a) (e b) := fun h => hcons ((hc.adj a b ha hb).mp h)
      have hne : e a ≠ e b := fun h => hab (hc.inj a b ha hb h)
      have h2 : M (e a) (e b) = 2 := by
        by_contra h2
        exact hnadj (Glue.coxeterGraph_adj_iff.mpr ⟨hne, h2⟩)
      rw [h2]
      norm_num [Real.cos_pi_div_two]

/-- ι ≃ Y` of `Y` by chain indices `idx` is the
determinant of the chain matrix `idxMat idx`. -/
theorem detPoly_eq [DecidableEq K] (hc : IsChain M K e L) (Y : Finset K) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (φ : ι ≃ Y) (idx : ι → ℕ) (hidx : ∀ k, idx k ≤ L)
    (hφ : ∀ k, (((φ k : K)) : B) = e (idx k)) :
    detPoly (restrictMatrix M K) Y = (PathBallAuxDet.idxMat idx).det := by
  unfold detPoly
  rw [← Matrix.det_submatrix_equiv_self φ]
  congr 1
  refine Matrix.ext fun k k' => ?_
  have h2 := two_chebN hc (hidx k) (hidx k') (φ k : K) (φ k' : K) (hφ k) (hφ k')
  rw [Matrix.submatrix_apply, Matrix.of_apply]
  simp only [h2]
  have hiff : φ k = φ k' ↔ idx k = idx k' := by
    constructor
    · intro h
      exact hc.inj _ _ (hidx k) (hidx k')
        ((hφ k).symm.trans ((congrArg (fun z : Y => ((z : K) : B)) h).trans (hφ k')))
    · intro h
      exact Subtype.ext (Subtype.ext ((hφ k).trans ((congrArg e h).trans (hφ k').symm)))
  by_cases hkk : idx k = idx k'
  · rw [ite_eq_left (hiff.mpr hkk)]
    show _ = (if idx k = idx k' then 1 + X ^ 2 else 0) -
      C (if idx k + 1 = idx k' ∨ idx k' + 1 = idx k then (1 : ℝ) else 0) * X
    rw [ite_eq_left hkk]
  · rw [ite_eq_right (fun h => hkk (hiff.mp h))]
    show _ = (if idx k = idx k' then 1 + X ^ 2 else 0) -
      C (if idx k + 1 = idx k' ∨ idx k' + 1 = idx k then (1 : ℝ) else 0) * X
    rw [ite_eq_right hkk]

theorem detPoly_univ [Fintype K] [DecidableEq K] (hc : IsChain M K e L) :
    detPoly (restrictMatrix M K) Finset.univ = PathBallAuxDet.Q (L + 1) := by
  let f : Fin (L + 1) → (Finset.univ : Finset K) := fun a =>
    ⟨⟨e a, hc.mem a (Nat.le_of_lt_succ a.isLt)⟩, Finset.mem_univ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg (fun z : (Finset.univ : Finset K) => ((z : K) : B)) hab
      exact Fin.ext (hc.inj a b (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) h)
    · intro z
      obtain ⟨c, hcL, hcz⟩ := hc.cover (z : K) (z : K).2
      exact ⟨⟨c, Nat.lt_succ_of_le hcL⟩, Subtype.ext (Subtype.ext hcz)⟩
  rw [detPoly_eq hc Finset.univ (Equiv.ofBijective f hf) (fun a => (a : ℕ))
    (fun a => Nat.le_of_lt_succ a.isLt) (fun a => rfl)]
  exact PathBallAuxDet.det_tri (L + 1)

/--
`detPoly (M|_K) (univ \ [s, t]) = Q i * Q j`. -/
theorem detPoly_tails [Fintype K] [DecidableEq K] (hc : IsChain M K e L) {i d j : ℕ} (hL : L = i + d + j)
    (s' t' : K) (hs : (s' : B) = e i) (ht : (t' : B) = e (i + d)) :
    detPoly (restrictMatrix M K) (Finset.univ \ pathSet (restrictMatrix M K) s' t') =
      PathBallAuxDet.Q i * PathBallAuxDet.Q j := by
  have hmem : ∀ c, c ≤ L → (c < i ∨ i + d < c) → ∀ u : K, (u : B) = e c →
      u ∈ Finset.univ \ pathSet (restrictMatrix M K) s' t' := by
    intro c hcL hc' u hu
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun h => ?_⟩
    have := (mem_pathSet_iff hc (by omega) s' t' hs ht hcL u hu).mp h
    omega
  let idx : Fin i ⊕ Fin j → ℕ := Sum.elim (fun a : Fin i => (a : ℕ)) (fun b : Fin j => (i + d + 1) + (b : ℕ))
  have hidx : ∀ k, idx k ≤ L := by
    intro k
    rcases k with a | b
    · have := a.isLt
      show (a : ℕ) ≤ L
      omega
    · have := b.isLt
      show i + d + 1 + (b : ℕ) ≤ L
      omega
  have hout : ∀ k, idx k < i ∨ i + d < idx k := by
    intro k
    rcases k with a | b
    · exact Or.inl a.isLt
    · right
      show i + d < i + d + 1 + (b : ℕ)
      omega
  let g : Fin i ⊕ Fin j → (Finset.univ \ pathSet (restrictMatrix M K) s' t' : Finset K) := fun k =>
    ⟨⟨e (idx k), hc.mem _ (hidx k)⟩, hmem (idx k) (hidx k) (hout k) _ rfl⟩
  have hidx_inj : Function.Injective idx := by
    intro k k' h
    rcases k with a | b <;> rcases k' with a' | b'
    · exact congrArg Sum.inl (Fin.ext h)
    · have := a.isLt
      change (a : ℕ) = i + d + 1 + (b' : ℕ) at h
      omega
    · have := a'.isLt
      change i + d + 1 + (b : ℕ) = (a' : ℕ) at h
      omega
    · change i + d + 1 + (b : ℕ) = i + d + 1 + (b' : ℕ) at h
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hg : Function.Bijective g := by
    constructor
    · intro k k' h
      have h' := congrArg (fun z : (Finset.univ \ pathSet (restrictMatrix M K) s' t' : Finset K) =>
        ((z : K) : B)) h
      exact hidx_inj (hc.inj _ _ (hidx k) (hidx k') h')
    · intro z
      obtain ⟨c, hcL, hcz⟩ := hc.cover (z : K) (z : K).2
      have hz := (Finset.mem_sdiff.mp z.2).2
      have hnot : ¬ (i ≤ c ∧ c ≤ i + d) := fun h =>
        hz ((mem_pathSet_iff hc (by omega) s' t' hs ht hcL (z : K) hcz.symm).mpr h)
      by_cases hci : c < i
      · refine ⟨Sum.inl ⟨c, hci⟩, Subtype.ext (Subtype.ext ?_)⟩
        exact hcz
      · refine ⟨Sum.inr ⟨c - (i + d + 1), by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        show e (i + d + 1 + (c - (i + d + 1))) = ((z : K) : B)
        rw [show i + d + 1 + (c - (i + d + 1)) = c by omega]
        exact hcz
  rw [detPoly_eq hc _ (Equiv.ofBijective g hg) idx hidx (fun k => rfl)]
  exact PathBallAuxDet.det_idxMat_sum i j (i + d + 1) (by omega)

end Chain

end PathBallAuxChain

end F36
