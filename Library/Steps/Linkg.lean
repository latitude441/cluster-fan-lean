/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base001.Main
public import Library.Base075.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace LINKG

open Classical Filter

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- The vectors `ρ v`, `v ∈ s`, in the increasing order of the index. -/
noncomputable def srt (n : ℕ) (ρ : ι → U) (s : Finset ι) : Fin n → U := if h : s.card = n then ρ ∘ s.orderEmbOfFin h else 0

/-- The sign of the determinant of the rays of `s`, then the rays of `t`, each set in the increasing order. -/
noncomputable def sgJ (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (s t : Finset ι) : ℤ :=
  (SignType.sign (β.det (Fin.append (srt n ρ s) (srt n ρ t))) : ℤ)

/-- (`dim U = 2n` is the type of the basis `β` below.) -/
structure TwoClass (n : ℕ) (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop where
  fan : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ
  disj : Disjoint A1 A2
  cov : ∀ c ∈ Φ, c ⊆ A1 ∪ A2
  n1 : ∀ c ∈ F1.facets Φ, (c ∩ A1).card = n
  n2 : ∀ c ∈ F1.facets Φ, (c ∩ A2).card = n

/-- The simplices of dimension `n - 1` of the complex `X_k` of the cones with all rays in the class `A`. -/
def tp (Φ : Finset (Finset ι)) (A : Finset ι) (n : ℕ) : Finset (Finset ι) := F1.faces (F1.induced Φ A) ((n : ℤ) - 1)

def IsTop (Φ : Finset (Finset ι)) (A : Finset ι) (n : ℕ) (x : Finset ι → ℤ) : Prop :=
  F1.bd (F1.induced Φ A) ((n : ℤ) - 1) ((n : ℤ) - 2) (fun s => x s.1) = 0

/-- The joining map `F`: the value at the facet `s` of `X_1` is the sum of `e(s, t) φ(t)` over the facets `t` of `X_2` for which
`s` and `t` together span a cone. -/
noncomputable def FF (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (A2 : Finset ι) (φ : Finset ι → ℤ)
    (s : Finset ι) : ℤ :=
  ∑ t ∈ tp Φ A2 n, if s ∪ t ∈ Φ then sgJ β ρ s t * φ t else 0

/-- `q` is in general position: it is in no subspace that is spanned by fewer than `2n` of the rays. -/
def Gen (n : ℕ) (ρ : ι → U) (V : Finset ι) (q : U) : Prop :=
  ∀ S ⊆ V, S.card < n + n → q ∉ Submodule.span ℝ (ρ '' (S : Set ι))

/-- The cone from the point `q` over the simplex `s` meets the open simplex `t`: `q + Σ r_i s_i = Σ r'_j t_j` with positive coefficients. -/
def Hit (n : ℕ) (ρ : ι → U) (q : U) (s t : Finset ι) : Prop :=
  ∃ r r' : Fin n → ℝ, (∀ i, 0 < r i) ∧ (∀ i, 0 < r' i) ∧ q + ∑ i, r i • srt n ρ s i = ∑ i, r' i • srt n ρ t i

/-- the signed number of the
points in which the cone `q * x`, whose boundary is `x`, meets `z`. -/
noncomputable def lkAt (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (T1 T2 : Finset (Finset ι)) (q : U) (x z : Finset ι → ℤ) : ℤ :=
  ∑ s ∈ T1, ∑ t ∈ T2, if Hit n ρ q s t then (-1) ^ n * sgJ β ρ s t * x s * z t else 0

/-- the linking count from a point in general position. -/
noncomputable def lk (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) (x z : Finset ι → ℤ) : ℤ :=
  if h : ∃ q, Gen n ρ (A1 ∪ A2) q then lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) h.choose x z else 0

/-- The sign of the re-sorting of the vertices of `s` under the vertex map `γ`. -/
def vs (γ : ι → ι) (s : Finset ι) : ℤ := (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ γ p.2 < γ p.1)).card

end Defs

section Statement

def WellDefined {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  (∃ q, Gen n ρ (A1 ∪ A2) q) ∧ ∀ x z, IsTop Φ A1 n x → IsTop Φ A2 n z → ∀ q, Gen n ρ (A1 ∪ A2) q →
    lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q x z = lk β ρ Φ A1 A2 x z

/-- with the signs `e(s, t)`, each `1` or `-1`, they form a top cycle of `X_1`. -/
def G1 {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  ∀ t ∈ tp Φ A2 n, (∀ s, Disjoint s t → s ∪ t ∈ Φ → s ⊆ A1) ∧
    (∀ s ∈ tp Φ A1 n, s ∪ t ∈ Φ → sgJ β ρ s t = 1 ∨ sgJ β ρ s t = -1) ∧
    IsTop Φ A1 n (fun s => if s ∪ t ∈ Φ then sgJ β ρ s t else 0)

def G2 {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  ∀ φ z, IsTop Φ A2 n z → lk β ρ Φ A1 A2 (FF β ρ Φ A2 φ) z = (-1) ^ n * ∑ t ∈ tp Φ A2 n, φ t * z t

/-- `F` is onto the group of these cycles; it is zero exactly on the cochains with the pairing zero
with each top cycle of `X_2`; and the linking form is perfect: each homomorphism from one group of top cycles to `ℤ` is the linking number with
one and only one top cycle of the other complex. -/
def G3 {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  (∀ φ, IsTop Φ A1 n (FF β ρ Φ A2 φ)) ∧
  (∀ x, IsTop Φ A1 n x → ∃ φ, ∀ s ∈ tp Φ A1 n, x s = FF β ρ Φ A2 φ s) ∧
  (∀ φ, (∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ s = 0) ↔ ∀ z, IsTop Φ A2 n z → ∑ t ∈ tp Φ A2 n, φ t * z t = 0) ∧
  (∀ l : LinearMap.ker (F1.bd (F1.induced Φ A2) ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ,
    ∃ x, IsTop Φ A1 n x ∧ (∀ (z : Finset ι → ℤ) (hz : IsTop Φ A2 n z), lk β ρ Φ A1 A2 x z = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, IsTop Φ A1 n y → (∀ (z : Finset ι → ℤ) (hz : IsTop Φ A2 n z), lk β ρ Φ A1 A2 y z = l ⟨fun s => z s.1, hz⟩) →
        ∀ s ∈ tp Φ A1 n, y s = x s) ∧
  ∀ l : LinearMap.ker (F1.bd (F1.induced Φ A1) ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ,
    ∃ z, IsTop Φ A2 n z ∧ (∀ (x : Finset ι → ℤ) (hx : IsTop Φ A1 n x), lk β ρ Φ A1 A2 x z = l ⟨fun s => x s.1, hx⟩) ∧
      ∀ y, IsTop Φ A2 n y → (∀ (x : Finset ι → ℤ) (hx : IsTop Φ A1 n x), lk β ρ Φ A1 A2 x y = l ⟨fun s => x s.1, hx⟩) →
        ∀ t ∈ tp Φ A2 n, y t = z t

/-- `F φ = 0` exactly if `φ` is a coboundary of `X_2`. So `F` induces an isomorphism
`H^(n-1)(X_2; ℤ) → H_(n-1)(X_1; ℤ)`. -/
def G3K {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  ∀ φ, (∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ s = 0) ↔ ∃ η : Finset ι → ℤ, ∀ t ∈ tp Φ A2 n, φ t = ∑ v ∈ t, F1.sign t v * η (t.erase v)

/-- `g_* F = s F g_*`, `s` the sign of `det g`. Here
`φ'` is the cochain `g_* φ`, with the values `φ'(γ(t)) = ± φ(t)`, and the sign `vs γ t` is that of the re-sorting of the vertices. -/
def G4 {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  ∀ (g : U →ₗ[ℝ] U) (γ : ι → ι), Set.InjOn γ (A1 ∪ A2 : Finset ι) → (∀ v ∈ A1 ∪ A2, ρ (γ v) = g (ρ v)) → A1.image γ ⊆ A1 → A2.image γ ⊆ A2 →
    (∀ c ∈ Φ, c.image γ ∈ Φ) → ∀ φ φ' : Finset ι → ℤ, (∀ t ∈ tp Φ A2 n, φ' (t.image γ) = vs γ t * φ t) →
      ∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ' (s.image γ) = (SignType.sign (LinearMap.det g) : ℤ) * vs γ s * FF β ρ Φ A2 φ s

def G5 {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) : Prop :=
  ∀ x z, IsTop Φ A1 n x → IsTop Φ A2 n z → lk β ρ Φ A1 A2 x z = (-1) ^ n * lk β ρ Φ A2 A1 z x

def UNIT_LINKG : Prop :=
  ∀ (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ), 1 ≤ n → ∀ (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι), TwoClass n ρ Φ A1 A2 →
      WellDefined n β ρ Φ A1 A2 ∧ G1 n β ρ Φ A1 A2 ∧ G2 n β ρ Φ A1 A2 ∧ G3 n β ρ Φ A1 A2 ∧ G3K n β ρ Φ A1 A2 ∧
        G4 n β ρ Φ A1 A2 ∧ G5 n β ρ Φ A1 A2

end Statement

section Part1

section Count

variable {ι : Type*} [Fintype ι]

/-- `1` if the row `i` is positive off the diagonal, `-1` if it is negative there, `0` otherwise. -/
noncomputable def rowSign (G : ι → ι → ℝ) (i : ι) : ℤ :=
  if ∀ j, j ≠ i → 0 < G i j then 1 else if ∀ j, j ≠ i → G i j < 0 then -1 else 0

theorem exists_neg_row (G : ι → ι → ℝ) (K : Submodule ℝ (ι → ℝ)) (anti : ∀ i j, G i j = -G j i) (row : ∀ i, G i ∈ K)
    (uniq : ∀ i j, G i j ≠ 0 → ∀ p ∈ K, p i = 0 → p j = 0 → p = 0)
    (gen : ∀ p ∈ K, (∀ i, 0 ≤ p i) → (∃ i j, i ≠ j ∧ p i = 0 ∧ p j = 0) → p = 0)
    (i : ι) (hi : ∀ j, j ≠ i → 0 < G i j) (hne : ∃ j, j ≠ i) : ∃ k, k ≠ i ∧ ∀ j, j ≠ k → G k j < 0 := by
  obtain ⟨j0, hj0⟩ := hne
  have diag : ∀ i, G i i = 0 := fun i => by have := anti i i; linarith
  have hE : (Finset.univ.erase i).Nonempty := ⟨j0, Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) (fun j => G j0 j / G i j) hE
  have hki : k ≠ i := (Finset.mem_erase.1 hk).1
  have hGk := hi k hki
  let l : ℝ := G j0 k / G i k
  let p : ι → ℝ := l • G i - G j0
  have hp : p ∈ K := K.sub_mem (K.smul_mem _ (row i)) (row j0)
  have pv : ∀ j, p j = l * G i j - G j0 j := fun j => by simp [p]
  have p_i : 0 < p i := by
    rw [pv, diag, mul_zero, zero_sub, ← anti]; exact hi j0 hj0
  have p_k : p k = 0 := by
    rw [pv]; simp only [l]; field_simp; ring
  have p_nn : ∀ j, 0 ≤ p j := fun j => by
    by_cases h : j = i
    · rw [h]; exact p_i.le
    · have h1 := hmax j (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
      have h2 := hi j h
      rw [pv]
      have h3 : G j0 j = G j0 j / G i j * G i j := by field_simp
      have h4 : G j0 j / G i j * G i j ≤ l * G i j := mul_le_mul_of_nonneg_right h1 h2.le
      linarith
  have p_pos : ∀ j, j ≠ k → 0 < p j := fun j h => by
    rcases (p_nn j).lt_or_eq with h1 | h1
    · exact h1
    · have := gen p hp p_nn ⟨j, k, h, h1.symm, p_k⟩
      rw [this] at p_i
      exact absurd p_i (lt_irrefl _)
  have hneg : G k i < 0 := by rw [anti]; linarith
  have hq := uniq i k hGk.ne' (p i • G k - G k i • p) (K.sub_mem (K.smul_mem _ (row k)) (K.smul_mem _ hp))
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p_k, diag]; ring)
  refine ⟨k, hki, fun j hj => ?_⟩
  have h1 := congrFun hq j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  have h2 : G k i * p j < 0 := mul_neg_of_neg_of_pos hneg (p_pos j hj)
  by_contra h3
  have h4 : 0 ≤ p i * G k j := mul_nonneg p_i.le (not_lt.1 h3)
  linarith

theorem rowSign_sum (G : ι → ι → ℝ) (K : Submodule ℝ (ι → ℝ)) (anti : ∀ i j, G i j = -G j i) (row : ∀ i, G i ∈ K)
    (uniq : ∀ i j, G i j ≠ 0 → ∀ p ∈ K, p i = 0 → p j = 0 → p = 0)
    (gen : ∀ p ∈ K, (∀ i, 0 ≤ p i) → (∃ i j, i ≠ j ∧ p i = 0 ∧ p j = 0) → p = 0)
    (hne : ∀ i : ι, ∃ j, j ≠ i) : ∑ i, rowSign G i = 0 := by
  have main : (∃ i, ∀ j, j ≠ i → 0 < G i j) → ∑ i, rowSign G i = 0 := by
    rintro ⟨i, hi⟩
    obtain ⟨k, hki, hk⟩ := exists_neg_row G K anti row uniq gen i hi (hne i)
    have e1 : rowSign G i = 1 := if_pos hi
    have e2 : rowSign G k = -1 := by
      unfold rowSign
      rw [if_neg (fun h => absurd (h i hki.symm) (not_lt.2 (hk i hki.symm).le)), if_pos hk]
    rw [Finset.sum_eq_add i k hki.symm (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h), e1, e2]
    · norm_num
    · unfold rowSign
      rw [if_neg, if_neg]
      · intro h
        have h1 := h k hc.2.symm
        have h2 := hk c hc.2
        rw [anti] at h2
        linarith
      · intro h
        have h1 := h i hc.1.symm
        have h2 := hi c hc.1
        rw [anti] at h2
        linarith
  by_cases h1 : ∃ i, ∀ j, j ≠ i → 0 < G i j
  · exact main h1
  by_cases h2 : ∃ i, ∀ j, j ≠ i → G i j < 0
  · exfalso
    obtain ⟨i, hi⟩ := h2
    obtain ⟨k, _, hk⟩ := exists_neg_row (fun i j => -G i j) K (fun i j => by rw [anti i j]) (fun i => K.neg_mem (row i))
      (fun i j h => uniq i j (neg_ne_zero.1 h)) gen i (fun j hj => neg_pos.2 (hi j hj)) (hne i)
    exact h1 ⟨k, fun j hj => neg_neg_iff_pos.1 (hk j hj)⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    unfold rowSign
    rw [if_neg (fun h => h1 ⟨i, h⟩), if_neg (fun h => h2 ⟨i, h⟩)]

end Count

section Vectors

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : ℕ}

/-- The signed count of a tuple `u_0, ..., u_N` of `N + 1` vectors in a space with the oriented basis `β` of `N` vectors:
`1` if all the numbers `(-1)^k det(u without u_k)` are positive, `-1` if all are negative, `0` otherwise. It is not zero exactly
if the `u_k` span the space and have a relation with positive coefficients. -/
noncomputable def P (β : Module.Basis (Fin N) ℝ U) (u : Fin (N + 1) → U) : ℤ :=
  if ∀ k : Fin (N + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * β.det (u ∘ k.succAbove) then 1
  else if ∀ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) * β.det (u ∘ k.succAbove) < 0 then -1 else 0

/-- Cramer's relation. -/
theorem cramer (β : Module.Basis (Fin N) ℝ U) (u : Fin (N + 1) → U) :
    ∑ k : Fin (N + 1), ((-1 : ℝ) ^ (k : ℕ) * β.det (u ∘ k.succAbove)) • u k = 0 := by
  apply β.repr.injective
  ext r
  rw [map_sum, map_zero, Finset.sum_apply', Finsupp.zero_apply]
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun a k =>
    (Fin.cons (β.repr (u k) r) (fun s => β.repr (u k) s) : Fin (N + 1) → ℝ) a
  have h0 : A.det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm ?_
    funext k
    simp [A]
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : A.submatrix Fin.succ k.succAbove = β.toMatrix (u ∘ k.succAbove) := by
    ext a b
    simp [A, Module.Basis.toMatrix_apply]
  rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.det_apply]
  simp only [A, Matrix.of_apply, Fin.cons_zero]
  ring

theorem sa_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) : (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  unfold Fin.succAbove
  by_cases h : (i : ℕ) < p
  · rw [if_pos (by simpa [Fin.lt_def] using h), if_pos h]; simp
  · rw [if_neg (by simpa [Fin.lt_def] using h), if_neg h]; simp

/-- The matrix of the minors of `N + 2` vectors: the entry `(i, j)` is `±det` of the family without `w_i` and `w_j`. -/
noncomputable def mm (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U) (i : Fin (N + 2)) : Fin (N + 2) → ℝ :=
  i.insertNth (α := fun _ => ℝ) 0
    (fun k => (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (k : ℕ) * β.det ((w ∘ i.succAbove) ∘ k.succAbove)))

theorem mm_same (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U) (i : Fin (N + 2)) : mm β w i i = 0 := by
  unfold mm; rw [Fin.insertNth_apply_same]

theorem mm_sa (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U) (i : Fin (N + 2)) (k : Fin (N + 1)) :
    mm β w i (i.succAbove k) = (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (k : ℕ) * β.det ((w ∘ i.succAbove) ∘ k.succAbove)) := by
  unfold mm; rw [Fin.insertNth_apply_succAbove]

theorem mm_lt (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U) {i j : Fin (N + 2)} (h : (i : ℕ) < j) :
    mm β w i j = -mm β w j i := by
  have hj := j.isLt
  let k : Fin (N + 1) := ⟨(j : ℕ) - 1, by omega⟩
  let l : Fin (N + 1) := ⟨(i : ℕ), by omega⟩
  have e1 : j = i.succAbove k := by
    apply Fin.ext; rw [sa_val]; simp only [k]; rw [if_neg (by omega)]; omega
  have e2 : i = j.succAbove l := by
    apply Fin.ext; rw [sa_val]; simp only [l]; rw [if_pos h]
  have e3 : (w ∘ i.succAbove) ∘ k.succAbove = (w ∘ j.succAbove) ∘ l.succAbove := by
    funext x
    simp only [Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [sa_val, sa_val, sa_val, sa_val]
    simp only [k, l]
    split_ifs <;> omega
  have a1 := mm_sa β w i k
  have a2 := mm_sa β w j l
  rw [← e1] at a1
  rw [← e2] at a2
  rw [a1, a2, e3]
  simp only [k, l]
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  ring

theorem mm_anti (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U) (i j : Fin (N + 2)) : mm β w i j = -mm β w j i := by
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
  · exact mm_lt β w h
  · rw [Fin.ext h, mm_same, neg_zero]
  · rw [mm_lt β w h, neg_neg]

theorem indep_of_det {β : Module.Basis (Fin N) ℝ U} {v : Fin N → U} (h : β.det v ≠ 0) : LinearIndependent ℝ v :=
  ((Module.Basis.is_basis_iff_det β).2 (isUnit_iff_ne_zero.2 h)).1

/-- for `N + 2` vectors in general position the alternating sum of the counts is zero. -/
theorem cocycle (β : Module.Basis (Fin N) ℝ U) (w : Fin (N + 2) → U)
    (gen : ∀ p : Fin (N + 2) → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i • w i = 0 → (∃ i j, i ≠ j ∧ p i = 0 ∧ p j = 0) → p = 0) :
    ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) * P β (w ∘ i.succAbove) = 0 := by
  let K : Submodule ℝ (Fin (N + 2) → ℝ) := LinearMap.ker (Fintype.linearCombination ℝ w)
  have hK : ∀ p, p ∈ K ↔ ∑ i, p i • w i = 0 := fun p => by
    simp only [K, LinearMap.mem_ker, Fintype.linearCombination_apply]
  have h := rowSign_sum (mm β w) K (mm_anti β w)
    (fun i => by
      rw [hK, Fin.sum_univ_succAbove _ i, mm_same, zero_smul, zero_add]
      have h1 := congrArg (fun x => (-1 : ℝ) ^ (i : ℕ) • x) (cramer β (w ∘ i.succAbove))
      simp only [smul_zero, Finset.smul_sum, smul_smul] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun k _ => by rw [mm_sa]; rfl)
    (fun i j hij p hp hi hj => by
      have hne : j ≠ i := by rintro rfl; exact hij (mm_same β w j)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [mm_sa] at hij
      have hd : β.det ((w ∘ i.succAbove) ∘ k.succAbove) ≠ 0 := fun h0 => hij (by rw [h0, mul_zero, mul_zero])
      have hl := Fintype.linearIndependent_iff.1 (indep_of_det hd) (fun x => p (i.succAbove (k.succAbove x))) (by
        rw [hK, Fin.sum_univ_succAbove _ i, hi, zero_smul, zero_add, Fin.sum_univ_succAbove _ k, hj, zero_smul, zero_add] at hp
        exact hp)
      funext x
      rcases Fin.eq_self_or_eq_succAbove i x with rfl | ⟨y, rfl⟩
      · exact hi
      · rcases Fin.eq_self_or_eq_succAbove k y with rfl | ⟨z, rfl⟩
        · exact hj
        · exact hl z)
    (fun p hp h0 h1 => gen p h0 ((hK p).1 hp) h1)
    (fun i => ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩)
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have q1 : (∀ j, j ≠ i → 0 < mm β w i j) ↔ ∀ k : Fin (N + 1), 0 < mm β w i (i.succAbove k) :=
    ⟨fun h k => h _ (Fin.succAbove_ne i k), fun h j hj => by obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h k⟩
  have q2 : (∀ j, j ≠ i → mm β w i j < 0) ↔ ∀ k : Fin (N + 1), mm β w i (i.succAbove k) < 0 :=
    ⟨fun h k => h _ (Fin.succAbove_ne i k), fun h j hj => by obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; exact h k⟩
  unfold rowSign P
  simp only [q1, q2, mm_sa]
  rcases Nat.even_or_odd (i : ℕ) with e | e
  · simp only [e.neg_one_pow, one_mul]
  · simp only [e.neg_one_pow, neg_mul, one_mul, Left.neg_pos_iff, Left.neg_neg_iff]
    by_cases c1 : ∀ k : Fin (N + 1), 0 < (-1 : ℝ) ^ (k : ℕ) * β.det ((w ∘ i.succAbove) ∘ k.succAbove)
    · have c2 : ¬ ∀ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) * β.det ((w ∘ i.succAbove) ∘ k.succAbove) < 0 :=
        fun h => absurd (h 0) (not_lt.2 (c1 0).le)
      rw [if_pos c1, if_neg c2, if_pos c1]
    · by_cases c2 : ∀ k : Fin (N + 1), (-1 : ℝ) ^ (k : ℕ) * β.det ((w ∘ i.succAbove) ∘ k.succAbove) < 0
      · rw [if_neg c1, if_pos c2, if_pos c2, neg_neg]
      · rw [if_neg c1, if_neg c2, if_neg c2, if_neg c1, neg_zero]

end Vectors

end Part1

section Part2

section Tuples

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {N : ℕ}

def GenT (q : U) (u : Fin N → U) : Prop := ∀ j, q ∉ Submodule.span ℝ (u '' {j}ᶜ)

def Gen2T (q' q : U) (u : Fin N → U) : Prop := ∀ j k, j ≠ k → q' ∉ Submodule.span ℝ (insert q (u '' {j, k}ᶜ))

def Pointed (u : Fin N → U) : Prop := ∀ p : Fin N → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i • u i = 0 → p = 0

theorem sum_mem_span (u : Fin N → U) (c : Fin N → ℝ) (S : Set (Fin N)) (h : ∀ i, i ∉ S → c i = 0) :
    ∑ i, c i • u i ∈ Submodule.span ℝ (u '' S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [h i hi, zero_smul]; exact Submodule.zero_mem _

theorem gen_tuple (u : Fin N → U) (q q' : U) (hp : Pointed u) (h1 : GenT q u) (h2 : GenT q' u) (h3 : Gen2T q' q u)
    (p : Fin (N + 2) → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hs : ∑ i, p i • (Fin.cons (-q') (Fin.cons (-q) u) : Fin (N + 2) → U) i = 0)
    (hz : ∃ i j, i ≠ j ∧ p i = 0 ∧ p j = 0) : p = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  simp only [Fin.cons_zero, Fin.cons_succ] at hs
  obtain ⟨a, ha⟩ : ∃ a, p 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, p (Fin.succ 0) = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin N → ℝ, ∀ j, p j.succ.succ = c j := ⟨_, fun _ => rfl⟩
  rw [ha, hb] at hs
  simp only [hc] at hs
  have done : a = 0 → b = 0 → c = 0 → p = 0 := fun h1 h2 h3 => by
    funext i
    refine Fin.cases (by rw [ha, h1]; rfl) (fun i => Fin.cases (by rw [hb, h2]; rfl) (fun i => by rw [hc, h3]; rfl) i) i
  have c1 : a = 0 → b = 0 → p = 0 := fun h1 h2 => done h1 h2 (hp c (fun i => by rw [← hc]; exact hp0 _) (by
    rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at hs; exact hs))
  have c2 : a = 0 → (∃ k, c k = 0) → p = 0 := by
    rintro h4 ⟨k, hk⟩
    by_cases h5 : b = 0
    · exact c1 h4 h5
    · exfalso
      refine h1 k ?_
      have h6 : q = b⁻¹ • ∑ i, c i • u i := by
        have : b • q = ∑ i, c i • u i := by
          rw [h4, zero_smul, zero_add, smul_neg, neg_add_eq_zero] at hs; exact hs
        rw [← this, smul_smul, inv_mul_cancel₀ h5, one_smul]
      rw [h6]
      exact Submodule.smul_mem _ _ (sum_mem_span u c _ fun i hi => by
        have : i = k := by simpa using hi
        rw [this, hk])
  have c3 : b = 0 → (∃ k, c k = 0) → p = 0 := by
    rintro h4 ⟨k, hk⟩
    by_cases h5 : a = 0
    · exact c1 h5 h4
    · exfalso
      refine h2 k ?_
      have h6 : q' = a⁻¹ • ∑ i, c i • u i := by
        have : a • q' = ∑ i, c i • u i := by
          rw [h4, zero_smul, zero_add, smul_neg, neg_add_eq_zero] at hs; exact hs
        rw [← this, smul_smul, inv_mul_cancel₀ h5, one_smul]
      rw [h6]
      exact Submodule.smul_mem _ _ (sum_mem_span u c _ fun i hi => by
        have : i = k := by simpa using hi
        rw [this, hk])
  have c4 : (∃ k l, k ≠ l ∧ c k = 0 ∧ c l = 0) → p = 0 := by
    rintro ⟨k, l, hkl, hk, hl⟩
    by_cases h5 : a = 0
    · exact c2 h5 ⟨k, hk⟩
    · exfalso
      refine h3 k l hkl ?_
      have h6 : q' = a⁻¹ • (-(b • q) + ∑ i, c i • u i) := by
        have : a • q' = -(b • q) + ∑ i, c i • u i := by
          rw [smul_neg, smul_neg, neg_add_eq_zero] at hs; exact hs
        rw [← this, smul_smul, inv_mul_cancel₀ h5, one_smul]
      rw [h6]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert _ _)))) (Submodule.span_mono (Set.subset_insert _ _) (sum_mem_span u c _ fun i hi => ?_)))
      have : i = k ∨ i = l := by
        by_contra h
        exact hi (by simpa using h)
      rcases this with h | h <;> rw [h] <;> assumption
  obtain ⟨i, j, hij, hi, hj⟩ := hz
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd rfl hij
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact c1 (ha.symm.trans hi) (hb.symm.trans hj)
      · exact c2 (ha.symm.trans hi) ⟨j, (hc j).symm.trans hj⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact c1 (ha.symm.trans hj) (hb.symm.trans hi)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact absurd rfl hij
        · exact c3 (hb.symm.trans hi) ⟨j, (hc j).symm.trans hj⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · exact c2 (ha.symm.trans hj) ⟨i, (hc i).symm.trans hi⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · exact c3 (hb.symm.trans hj) ⟨i, (hc i).symm.trans hi⟩
        · exact c4 ⟨i, j, fun h => hij (by rw [h]), (hc i).symm.trans hi, (hc j).symm.trans hj⟩

theorem diff {M : ℕ} (β : Module.Basis (Fin (M + 1)) ℝ U) (u : Fin (M + 1) → U) (q q' : U) (hp : Pointed u) (h1 : GenT q u)
    (h2 : GenT q' u) (h3 : Gen2T q' q u) :
    P β (Fin.cons (-q) u) - P β (Fin.cons (-q') u) +
      ∑ i : Fin (M + 1), (-1 : ℤ) ^ (i : ℕ) * P β (Fin.cons (-q') (Fin.cons (-q) (u ∘ i.succAbove))) = 0 := by
  have h := cocycle β (Fin.cons (-q') (Fin.cons (-q) u)) (gen_tuple u q q' hp h1 h2 h3)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  have e0 : (Fin.cons (-q') (Fin.cons (-q) u) : Fin (M + 1 + 2) → U) ∘ Fin.succAbove 0 = Fin.cons (-q) u := by
    funext x; simp
  have e1 : (Fin.cons (-q') (Fin.cons (-q) u) : Fin (M + 1 + 2) → U) ∘ Fin.succAbove (Fin.succ 0) = Fin.cons (-q') u := by
    funext x; refine Fin.cases ?_ (fun x => ?_) x <;> simp
  have e2 : ∀ i : Fin (M + 1), (Fin.cons (-q') (Fin.cons (-q) u) : Fin (M + 1 + 2) → U) ∘ Fin.succAbove i.succ.succ =
      Fin.cons (-q') (Fin.cons (-q) (u ∘ i.succAbove)) := fun i => by
    funext x; refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun x => ?_) x) x <;> simp
  rw [e0, e1] at h
  simp only [e2] at h
  have e3 : ∀ i : Fin (M + 1), (-1 : ℤ) ^ ((i.succ.succ : Fin (M + 1 + 2)) : ℕ) = (-1) ^ (i : ℕ) := fun i => by
    rw [Fin.val_succ, Fin.val_succ, pow_succ, pow_succ]; ring
  simp only [e3] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one] at h
  linear_combination h

/-- The count `P` of `(-q, u)` is the sign of `det u` if `q` is a positive combination of the `u_k`, and `0` if it is not. -/
theorem P_eq (β : Module.Basis (Fin N) ℝ U) (q : U) (u : Fin N → U) :
    P β (Fin.cons (-q) u) = if ∃ c : Fin N → ℝ, (∀ k, 0 < c k) ∧ q = ∑ k, c k • u k then (SignType.sign (β.det u) : ℤ) else 0 := by
  have hind : β.det u ≠ 0 → LinearIndependent ℝ u := indep_of_det
  have h := cramer β (Fin.cons (-q) u)
  rw [Fin.sum_univ_succ] at h
  unfold P
  simp only [Fin.forall_fin_succ]
  have e0 : (Fin.cons (-q) u : Fin (N + 1) → U) ∘ Fin.succAbove 0 = u := by funext x; simp
  obtain ⟨m, hm⟩ : ∃ m : Fin N → ℝ, ∀ k : Fin N,
      (-1 : ℝ) ^ ((k.succ : Fin (N + 1)) : ℕ) * β.det ((Fin.cons (-q) u : Fin (N + 1) → U) ∘ k.succ.succAbove) = m k :=
    ⟨_, fun _ => rfl⟩
  simp only [hm, e0, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.cons_succ] at h ⊢
  generalize β.det u = d at *
  have hq : d • q = ∑ k, m k • u k := by
    rw [smul_neg, neg_add_eq_zero] at h; exact h
  by_cases hd : d = 0
  · subst hd
    rw [if_neg (fun h => lt_irrefl _ h.1), if_neg (fun h => lt_irrefl _ h.1), sign_zero]
    split_ifs <;> rfl
  by_cases hc : ∃ c : Fin N → ℝ, (∀ k, 0 < c k) ∧ q = ∑ k, c k • u k
  · rw [if_pos hc]
    obtain ⟨c, hc0, hc1⟩ := hc
    have hmc : ∀ k, m k = d * c k := fun k => by
      have h1 := Fintype.linearIndependent_iff.1 (hind hd) (fun k => m k - d * c k) (by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
        rw [← Finset.smul_sum, ← hc1, hq, sub_self]) k
      linarith
    rcases lt_or_gt_of_ne hd with h1 | h1
    · rw [if_neg (fun h => absurd h.1 (not_lt.2 h1.le)), if_pos ⟨h1, fun k => by rw [hmc]; exact mul_neg_of_neg_of_pos h1 (hc0 k)⟩,
        sign_neg h1]
      rfl
    · rw [if_pos ⟨h1, fun k => by rw [hmc]; exact mul_pos h1 (hc0 k)⟩, sign_pos h1]
      rfl
  · have key : ∀ k, (d⁻¹ * m k) • u k = d⁻¹ • m k • u k := fun k => by rw [smul_smul]
    have hq' : q = ∑ k, (d⁻¹ * m k) • u k := by
      simp only [key]
      rw [← Finset.smul_sum, ← hq, smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [if_neg hc, if_neg, if_neg]
    · rintro ⟨h1, h2⟩
      exact hc ⟨_, fun k => mul_pos_of_neg_of_neg (inv_lt_zero.2 h1) (h2 k), hq'⟩
    · rintro ⟨h1, h2⟩
      exact hc ⟨_, fun k => mul_pos (inv_pos.2 h1) (h2 k), hq'⟩

end Tuples

section Sorted

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {κ : Type*} [LinearOrder κ]

theorem srt_of {n : ℕ} (ρ : κ → U) {s : Finset κ} (h : s.card = n) : srt n ρ s = ρ ∘ s.orderEmbOfFin h := dif_pos h

theorem srt_erase {n : ℕ} (ρ : κ → U) {s : Finset κ} (h : s.card = n + 1) (i : Fin (n + 1)) :
    srt n ρ (s.erase (s.orderEmbOfFin h i)) = srt (n + 1) ρ s ∘ i.succAbove := by
  have h1 : (s.erase (s.orderEmbOfFin h i)).card = n := by
    rw [Finset.card_erase_of_mem (s.orderEmbOfFin_mem h i), h]; rfl
  have h2 := Finset.orderEmbOfFin_unique h1 (f := s.orderEmbOfFin h ∘ i.succAbove)
    (fun x => Finset.mem_erase.2 ⟨fun e => Fin.succAbove_ne i x ((s.orderEmbOfFin h).injective e), s.orderEmbOfFin_mem h _⟩)
    ((s.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove i))
  rw [srt_of ρ h1, srt_of ρ h, Function.comp_assoc, h2]

theorem sign_at {n : ℕ} {s : Finset κ} (h : s.card = n) (i : Fin n) : F1.sign s (s.orderEmbOfFin h i) = (-1) ^ (i : ℕ) := by
  unfold F1.sign
  congr 1
  have h1 : s.filter (fun u => u < s.orderEmbOfFin h i) = (Finset.Iio i).map (s.orderEmbOfFin h).toEmbedding := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨hu, hlt⟩
      have : u ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hu
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, (s.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨s.orderEmbOfFin_mem h j, (s.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [h1, Finset.card_map, Fin.card_Iio]

theorem sum_srt {n : ℕ} {A : Type*} [AddCommMonoid A] {s : Finset κ} (h : s.card = n) (f : κ → A) :
    ∑ v ∈ s, f v = ∑ i, f (s.orderEmbOfFin h i) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s h]
  rw [Finset.sum_map]
  rfl

theorem count_step {M : ℕ} (β : Module.Basis (Fin (M + 1)) ℝ U) (ρ : κ → U) {J : Type*} (T : Finset J) (f : J → Finset κ)
    (hT : ∀ j ∈ T, (f j).card = M + 1) (c : J → ℤ)
    (hc : ∀ g : Finset κ → ℤ, ∑ j ∈ T, c j * ∑ v ∈ f j, F1.sign (f j) v * g ((f j).erase v) = 0) (q q' : U)
    (hp : ∀ j ∈ T, Pointed (srt (M + 1) ρ (f j))) (h1 : ∀ j ∈ T, GenT q (srt (M + 1) ρ (f j)))
    (h2 : ∀ j ∈ T, GenT q' (srt (M + 1) ρ (f j))) (h3 : ∀ j ∈ T, Gen2T q' q (srt (M + 1) ρ (f j))) :
    ∑ j ∈ T, c j * P β (Fin.cons (-q) (srt (M + 1) ρ (f j))) = ∑ j ∈ T, c j * P β (Fin.cons (-q') (srt (M + 1) ρ (f j))) := by
  have h4 := hc (fun r => P β (Fin.cons (-q') (Fin.cons (-q) (srt M ρ r))))
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h4]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h5 := diff β _ q q' (hp j hj) (h1 j hj) (h2 j hj) (h3 j hj)
  rw [sum_srt (hT j hj)]
  simp only [sign_at, srt_erase]
  linear_combination (-c j) * h5

theorem span_ne_top {N : ℕ} (β : Module.Basis (Fin N) ℝ U) (S : Finset U) (h : S.card < N) : Submodule.span ℝ (S : Set U) ≠ ⊤ := by
  intro h1
  have h2 := finrank_span_finset_le_card (R := ℝ) S
  rw [Set.finrank, h1, finrank_top, Module.finrank_eq_card_basis β, Fintype.card_fin] at h2
  omega

theorem exists_avoid {I : Type*} [Finite I] (p : I → Submodule ℝ U) (h : ∀ i, p i ≠ ⊤) : ∃ q : U, ∀ i, q ∉ p i := by
  by_contra hn
  push Not at hn
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun q => Set.mem_iUnion.2 (hn q))
  exact h i hi

theorem ne_top_one {N : ℕ} (β : Module.Basis (Fin N) ℝ U) (u : Fin N → U) (j : Fin N) :
    Submodule.span ℝ (u '' {j}ᶜ) ≠ ⊤ := by
  have h := span_ne_top β ((Finset.univ.erase j).image u) (lt_of_le_of_lt Finset.card_image_le (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := j.isLt; omega))
  convert h using 2
  ext x; simp

theorem ne_top_two {N : ℕ} (β : Module.Basis (Fin N) ℝ U) (u : Fin N → U) (q : U) {j k : Fin N} (hjk : j ≠ k) :
    Submodule.span ℝ (insert q (u '' {j, k}ᶜ)) ≠ ⊤ := by
  have hc : ((Finset.univ.erase j).erase k).card = N - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hN : 2 ≤ N := by
    have h1 := j.isLt
    have h2 := k.isLt
    have h3 : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    omega
  have h := span_ne_top β (insert q (((Finset.univ.erase j).erase k).image u)) (lt_of_le_of_lt (Finset.card_insert_le _ _) (by
    have := Finset.card_image_le (s := (Finset.univ.erase j).erase k) (f := u)
    omega))
  convert h using 2
  ext x
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_erase, Finset.coe_univ]
  congr! 3
  ext y
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_diff, Set.mem_univ, true_and]
  tauto

theorem count_indep {M : ℕ} (β : Module.Basis (Fin (M + 1)) ℝ U) (ρ : κ → U) {J : Type*} (T : Finset J) (f : J → Finset κ)
    (hT : ∀ j ∈ T, (f j).card = M + 1) (c : J → ℤ)
    (hc : ∀ g : Finset κ → ℤ, ∑ j ∈ T, c j * ∑ v ∈ f j, F1.sign (f j) v * g ((f j).erase v) = 0) (q q'' : U)
    (hp : ∀ j ∈ T, Pointed (srt (M + 1) ρ (f j))) (h1 : ∀ j ∈ T, GenT q (srt (M + 1) ρ (f j)))
    (h2 : ∀ j ∈ T, GenT q'' (srt (M + 1) ρ (f j))) :
    ∑ j ∈ T, c j * P β (Fin.cons (-q) (srt (M + 1) ρ (f j))) = ∑ j ∈ T, c j * P β (Fin.cons (-q'') (srt (M + 1) ρ (f j))) := by
  let I := (T × Fin (M + 1)) ⊕ (T × {p : Fin (M + 1) × Fin (M + 1) // p.1 ≠ p.2}) ⊕ (T × {p : Fin (M + 1) × Fin (M + 1) // p.1 ≠ p.2})
  let p : I → Submodule ℝ U := Sum.elim (fun x => Submodule.span ℝ (srt (M + 1) ρ (f x.1) '' {x.2}ᶜ))
    (Sum.elim (fun x => Submodule.span ℝ (insert q (srt (M + 1) ρ (f x.1) '' {x.2.1.1, x.2.1.2}ᶜ)))
      (fun x => Submodule.span ℝ (insert q'' (srt (M + 1) ρ (f x.1) '' {x.2.1.1, x.2.1.2}ᶜ))))
  obtain ⟨q', hq'⟩ := exists_avoid p (by
    rintro (x | x | x)
    · exact ne_top_one β _ _
    · exact ne_top_two β _ _ x.2.2
    · exact ne_top_two β _ _ x.2.2)
  have g1 : ∀ j ∈ T, GenT q' (srt (M + 1) ρ (f j)) := fun j hj i => hq' (Sum.inl (⟨j, hj⟩, i))
  have g2 : ∀ j ∈ T, Gen2T q' q (srt (M + 1) ρ (f j)) := fun j hj i k hik => hq' (Sum.inr (Sum.inl (⟨j, hj⟩, ⟨(i, k), hik⟩)))
  have g3 : ∀ j ∈ T, Gen2T q' q'' (srt (M + 1) ρ (f j)) := fun j hj i k hik => hq' (Sum.inr (Sum.inr (⟨j, hj⟩, ⟨(i, k), hik⟩)))
  exact (count_step β ρ T f hT c hc q q' hp h1 g1 g2).trans (count_step β ρ T f hT c hc q'' q' hp h2 g1 g3).symm

end Sorted

end Part2

section Part3

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

section Join

def jn (s t : Finset ι) : Finset (ι ⊕ₗ ι) := (s.disjSum t).map toLex.toEmbedding

theorem mem_jl {s t : Finset ι} {v : ι} : toLex (Sum.inl v) ∈ jn s t ↔ v ∈ s := by simp [jn]

theorem mem_jr {s t : Finset ι} {v : ι} : toLex (Sum.inr v) ∈ jn s t ↔ v ∈ t := by simp [jn]

theorem card_jn (s t : Finset ι) : (jn s t).card = s.card + t.card := by
  unfold jn; rw [Finset.card_map, Finset.card_disjSum]

theorem jn_ext {A C : Finset (ι ⊕ₗ ι)} (h1 : ∀ v, toLex (Sum.inl v) ∈ A ↔ toLex (Sum.inl v) ∈ C)
    (h2 : ∀ v, toLex (Sum.inr v) ∈ A ↔ toLex (Sum.inr v) ∈ C) : A = C := by
  ext x
  obtain ⟨y, rfl⟩ := toLex.surjective x
  rcases y with v | v
  · exact h1 v
  · exact h2 v

theorem jn_erase_l (s t : Finset ι) (v : ι) : (jn s t).erase (toLex (Sum.inl v)) = jn (s.erase v) t := by
  apply jn_ext <;> intro w <;> rw [Finset.mem_erase] <;> simp [mem_jl, mem_jr]

theorem jn_erase_r (s t : Finset ι) (v : ι) : (jn s t).erase (toLex (Sum.inr v)) = jn s (t.erase v) := by
  apply jn_ext <;> intro w <;> rw [Finset.mem_erase] <;> simp [mem_jl, mem_jr]

theorem sign_jl (s t : Finset ι) (v : ι) : F1.sign (jn s t) (toLex (Sum.inl v)) = F1.sign s v := by
  unfold F1.sign
  congr 1
  have h : (jn s t).filter (fun u => u < toLex (Sum.inl v)) = jn (s.filter (fun u => u < v)) ∅ := by
    apply jn_ext <;> intro w <;> rw [Finset.mem_filter] <;> simp [mem_jl, mem_jr, Sum.Lex.inl_lt_inl_iff, Sum.Lex.not_inr_lt_inl]
  rw [h, card_jn, Finset.card_empty, add_zero]

theorem sign_jr (s t : Finset ι) (v : ι) : F1.sign (jn s t) (toLex (Sum.inr v)) = (-1) ^ s.card * F1.sign t v := by
  unfold F1.sign
  rw [← pow_add]
  congr 1
  have h : (jn s t).filter (fun u => u < toLex (Sum.inr v)) = jn s (t.filter (fun u => u < v)) := by
    apply jn_ext <;> intro w <;> rw [Finset.mem_filter] <;> simp [mem_jl, mem_jr, Sum.Lex.inr_lt_inr_iff, Sum.Lex.inl_lt_inr]
  rw [h, card_jn]

theorem sum_jn {A : Type*} [AddCommMonoid A] (s t : Finset ι) (f : ι ⊕ₗ ι → A) :
    ∑ x ∈ jn s t, f x = ∑ v ∈ s, f (toLex (Sum.inl v)) + ∑ v ∈ t, f (toLex (Sum.inr v)) := by
  unfold jn
  rw [Finset.sum_map, Finset.sum_disjSum]
  rfl

/-- `x` is a cycle on the set `T` of simplices: its pairing with every coboundary is zero. -/
def PC (T : Finset (Finset ι)) (x : Finset ι → ℤ) : Prop :=
  ∀ g : Finset ι → ℤ, ∑ s ∈ T, x s * ∑ v ∈ s, F1.sign s v * g (s.erase v) = 0

theorem join_cycle {n : ℕ} {T1 T2 : Finset (Finset ι)} (hT1 : ∀ s ∈ T1, s.card = n) {x z : Finset ι → ℤ} (hx : PC T1 x) (hz : PC T2 z)
    (g : Finset (ι ⊕ₗ ι) → ℤ) :
    ∑ p ∈ T1 ×ˢ T2, (x p.1 * z p.2) * ∑ v ∈ jn p.1 p.2, F1.sign (jn p.1 p.2) v * g ((jn p.1 p.2).erase v) = 0 := by
  have h1 : ∀ t, ∑ s ∈ T1, x s * ∑ v ∈ s, F1.sign s v * g (jn (s.erase v) t) = 0 := fun t => hx (fun r => g (jn r t))
  have h2 : ∀ s, ∑ t ∈ T2, z t * ∑ v ∈ t, F1.sign t v * g (jn s (t.erase v)) = 0 := fun s => hz (fun r => g (jn s r))
  have e : ∀ s ∈ T1, ∀ t, (x s * z t) * ∑ v ∈ jn s t, F1.sign (jn s t) v * g ((jn s t).erase v) =
      z t * (x s * ∑ v ∈ s, F1.sign s v * g (jn (s.erase v) t)) + ((-1) ^ n * x s) * (z t * ∑ v ∈ t, F1.sign t v * g (jn s (t.erase v))) := by
    intro s hs t
    rw [sum_jn]
    simp only [sign_jl, sign_jr, jn_erase_l, jn_erase_r, hT1 s hs, mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_product]
  rw [Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t _ => e s hs t]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h1, h2, mul_zero, Finset.sum_const_zero, add_zero]

def rj (ρ : ι → U) (x : ι ⊕ₗ ι) : U := Sum.elim (fun v => -ρ v) ρ (ofLex x)

theorem srt_jn {n : ℕ} (ρ : ι → U) {s t : Finset ι} (hs : s.card = n) (ht : t.card = n) :
    srt (n + n) (rj ρ) (jn s t) = Fin.append (fun i => -srt n ρ s i) (srt n ρ t) := by
  have hc : (jn s t).card = n + n := by rw [card_jn, hs, ht]
  let f : Fin (n + n) → ι ⊕ₗ ι := Fin.append (fun i => toLex (Sum.inl (s.orderEmbOfFin hs i))) (fun i => toLex (Sum.inr (t.orderEmbOfFin ht i)))
  have hf := Finset.orderEmbOfFin_unique hc (f := f)
    (fun x => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · simp only [f, Fin.append_left]; exact mem_jl.2 (s.orderEmbOfFin_mem hs i)
      · simp only [f, Fin.append_right]; exact mem_jr.2 (t.orderEmbOfFin_mem ht i))
    (fun a b => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> intro hab
      · simp only [f, Fin.append_left]
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hab
        exact Sum.Lex.inl_lt_inl_iff.2 ((s.orderEmbOfFin hs).lt_iff_lt.2 (Fin.lt_def.2 hab))
      · simp only [f, Fin.append_left, Fin.append_right]
        exact Sum.Lex.inl_lt_inr _ _
      · exfalso
        have h1 := i.isLt
        have h2 := j.isLt
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
        omega
      · simp only [f, Fin.append_right]
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hab
        exact Sum.Lex.inr_lt_inr_iff.2 ((t.orderEmbOfFin ht).lt_iff_lt.2 (Fin.lt_def.2 (by omega))))
  rw [srt_of _ hc, ← hf, srt_of ρ hs, srt_of ρ ht]
  funext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · simp only [Function.comp_apply, f, Fin.append_left]; rfl
  · simp only [Function.comp_apply, f, Fin.append_right]; rfl

end Join

section Def

variable {n : ℕ}

theorem exists_gen (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (V : Finset ι) : ∃ q, Gen n ρ V q := by
  obtain ⟨q, hq⟩ := exists_avoid (I := {S : Finset ι // S ∈ V.powerset.filter (fun S : Finset ι => S.card < n + n)})
    (fun S => Submodule.span ℝ (ρ '' (S.1 : Set ι))) (fun S => by
      have h := span_ne_top β (S.1.image ρ) (lt_of_le_of_lt Finset.card_image_le (Finset.mem_filter.1 S.2).2)
      rwa [Finset.coe_image] at h)
  exact ⟨q, fun S hS hc => hq ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hc⟩⟩⟩

theorem gen_neg {ρ : ι → U} {V : Finset ι} {q : U} (h : Gen n ρ V q) : Gen n ρ V (-q) := fun S hS hc hm =>
  h S hS hc (by have := Submodule.neg_mem _ hm; rwa [neg_neg] at this)

theorem genT_of_gen {ρ : ι → U} {V : Finset ι} {q : U} (h : Gen n ρ V q) {s t : Finset ι} (hs : s.card = n) (ht : t.card = n)
    (hsV : s ⊆ V) (htV : t ⊆ V) : GenT q (Fin.append (fun i => -srt n ρ s i) (srt n ρ t)) := by
  intro j hj
  let w : Fin (n + n) → ι := Fin.append (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)
  have hw : ∀ k, w k ∈ V := fun k => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [w, Fin.append_left]; exact hsV (s.orderEmbOfFin_mem hs i)
    · simp only [w, Fin.append_right]; exact htV (t.orderEmbOfFin_mem ht i)
  refine h ((Finset.univ.erase j).image w) (fun x hx => ?_) (lt_of_le_of_lt Finset.card_image_le (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have := j.isLt; omega)) (Submodule.span_le.2 ?_ hj)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx
    exact hw k
  · rintro _ ⟨k, hk, rfl⟩
    have hk' : ρ (w k) ∈ Submodule.span ℝ (ρ '' (((Finset.univ.erase j).image w : Finset ι) : Set ι)) :=
      Submodule.subset_span ⟨w k, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)), rfl⟩
    revert hk'
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [w, Fin.append_left, srt_of ρ hs, Function.comp_apply]
      exact fun h => Submodule.neg_mem _ h
    · simp only [w, Fin.append_right, srt_of ρ ht, Function.comp_apply]
      exact fun h => h

theorem det_neg_left (β : Module.Basis (Fin (n + n)) ℝ U) (a b : Fin n → U) :
    β.det (Fin.append (fun i => -a i) b) = (-1) ^ n * β.det (Fin.append a b) := by
  have h : Fin.append (fun i => -a i) b = fun k => (Fin.append (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) : Fin (n + n) → ℝ) k • Fin.append a b k := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left, neg_smul, one_smul]
    · simp only [Fin.append_right, one_smul]
  rw [h]
  have h1 := β.det.toMultilinearMap.map_smul_univ (Fin.append (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) : Fin (n + n) → ℝ) (Fin.append a b)
  rw [Fin.prod_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h1
  exact h1

theorem sign_pm (d : ℝ) : (SignType.sign ((-1) ^ n * d) : ℤ) = (-1) ^ n * (SignType.sign d : ℤ) := by
  rcases Nat.even_or_odd n with e | e
  · rw [e.neg_one_pow, e.neg_one_pow, one_mul, one_mul]
  · rw [e.neg_one_pow, e.neg_one_pow, neg_one_mul, neg_one_mul, Left.sign_neg, SignType.coe_neg]

theorem hit_eq (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (q : U) (s t : Finset ι) :
    P β (Fin.cons (-q) (Fin.append (fun i => -srt n ρ s i) (srt n ρ t))) = if Hit n ρ q s t then (-1) ^ n * sgJ β ρ s t else 0 := by
  have h : (∃ c : Fin (n + n) → ℝ, (∀ k, 0 < c k) ∧ q = ∑ k, c k • Fin.append (fun i => -srt n ρ s i) (srt n ρ t) k) ↔ Hit n ρ q s t := by
    constructor
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun i => c (Fin.castAdd n i), fun i => c (Fin.natAdd n i), fun i => h1 _, fun i => h1 _, ?_⟩
      rw [Fin.sum_univ_add] at h2
      simp only [Fin.append_left, Fin.append_right, smul_neg, Finset.sum_neg_distrib] at h2
      rw [h2]; abel
    · rintro ⟨r, r', h1, h2, h3⟩
      refine ⟨Fin.append r r', fun k => ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · rw [Fin.append_left]; exact h1 i
        · rw [Fin.append_right]; exact h2 i
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, smul_neg, Finset.sum_neg_distrib]
        rw [← h3]; abel
  rw [P_eq, det_neg_left, sign_pm]
  unfold sgJ
  by_cases h1 : Hit n ρ q s t
  · rw [if_pos h1, if_pos (h.2 h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.1 h2))]

/-- for two cycles whose carriers do not meet, the linking count does not depend on the point in general position. -/
theorem lk_indep (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) {T1 T2 : Finset (Finset ι)} {V : Finset ι}
    (hT1 : ∀ s ∈ T1, s.card = n ∧ s ⊆ V) (hT2 : ∀ t ∈ T2, t.card = n ∧ t ⊆ V)
    (hp : ∀ s ∈ T1, ∀ t ∈ T2, Pointed (Fin.append (fun i => -srt n ρ s i) (srt n ρ t)))
    {x z : Finset ι → ℤ} (hx : PC T1 x) (hz : PC T2 z) {q q' : U} (hq : Gen n ρ V q) (hq' : Gen n ρ V q') :
    lkAt β ρ T1 T2 q x z = lkAt β ρ T1 T2 q' x z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : ∀ q, lkAt β ρ T1 T2 q x z = ∑ p ∈ T1 ×ˢ T2, (x p.1 * z p.2) *
      P (N := m + 1 + m + 1) β (Fin.cons (-q) (srt (m + 1 + m + 1) (rj ρ) (jn p.1 p.2))) := fun q => by
    unfold lkAt
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    have h1 := srt_jn ρ (hT1 s hs).1 (hT2 t ht).1
    have h2 := hit_eq β ρ q s t
    rw [← h1] at h2
    refine Eq.trans ?_ (congrArg (fun y => (x s * z t) * y) h2).symm
    split_ifs <;> ring
  rw [e, e]
  refine count_indep (M := m + 1 + m) β (rj ρ) (T1 ×ˢ T2) (fun p => jn p.1 p.2) (fun p hp => ?_) (fun p => x p.1 * z p.2)
    (join_cycle (fun s hs => (hT1 s hs).1) hx hz) q q' (fun p hp' => ?_) (fun p hp' => ?_) (fun p hp' => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [card_jn, (hT1 _ h1).1, (hT2 _ h2).1]; rfl
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp'
    have h3 := srt_jn ρ (hT1 _ h1).1 (hT2 _ h2).1
    have h4 := hp _ h1 _ h2
    rw [← h3] at h4
    exact h4
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp'
    have h3 := srt_jn ρ (hT1 _ h1).1 (hT2 _ h2).1
    have h4 := genT_of_gen hq (hT1 _ h1).1 (hT2 _ h2).1 (hT1 _ h1).2 (hT2 _ h2).2
    rw [← h3] at h4
    exact h4
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp'
    have h3 := srt_jn ρ (hT1 _ h1).1 (hT2 _ h2).1
    have h4 := genT_of_gen hq' (hT1 _ h1).1 (hT2 _ h2).1 (hT1 _ h1).2 (hT2 _ h2).2
    rw [← h3] at h4
    exact h4

/-- The determinant sign after the exchange of the two sets. -/
theorem sgJ_swap (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (s t : Finset ι) : sgJ β ρ t s = (-1) ^ n * sgJ β ρ s t := by
  let σ : Equiv.Perm (Fin (n + n)) := finAddFlip
  have a1 : ∀ i : Fin n, σ (Fin.castAdd n i) = Fin.natAdd n i := fun i => finAddFlip_apply_castAdd i n
  have a2 : ∀ i : Fin n, σ (Fin.natAdd n i) = Fin.castAdd n i := fun i => finAddFlip_apply_natAdd i n
  have h1 : Fin.append (srt n ρ t) (srt n ρ s) = Fin.append (srt n ρ s) (srt n ρ t) ∘ σ := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [Function.comp_apply, a1, Fin.append_left, Fin.append_right]
    · rw [Function.comp_apply, a2, Fin.append_left, Fin.append_right]
  have h2 : σ ^ 2 = 1 := by
    ext x
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [a1, a2]
    · rw [a2, a1]
  have h3 : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    revert hx
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;> intro hx
    · have h4 : σ (Fin.castAdd n i) = Fin.castAdd n i := hx
      rw [a1] at h4
      have h5 := congrArg Fin.val h4
      rw [Fin.val_natAdd, Fin.val_castAdd] at h5
      have := i.isLt
      omega
    · have h4 : σ (Fin.natAdd n i) = Fin.natAdd n i := hx
      rw [a2] at h4
      have h5 := congrArg Fin.val h4
      rw [Fin.val_natAdd, Fin.val_castAdd] at h5
      have := i.isLt
      omega
  have h6 : Equiv.Perm.sign σ = (-1) ^ n := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one h2, h3, Fintype.card_fin]
    congr 1
    omega
  unfold sgJ
  rw [h1, AlternatingMap.map_perm, h6, ← sign_pm]
  congr 2
  rcases Nat.even_or_odd n with e | e <;> simp [e.neg_one_pow]

theorem lk_symm (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U) (T1 T2 : Finset (Finset ι)) (x z : Finset ι → ℤ) (q : U) :
    lkAt β ρ T1 T2 q x z = (-1) ^ n * lkAt β ρ T2 T1 (-q) z x := by
  have h : ∀ s t, Hit n ρ q s t ↔ Hit n ρ (-q) t s := fun s t => by
    constructor
    · rintro ⟨r, r', h1, h2, h3⟩
      exact ⟨r', r, h2, h1, by rw [← h3]; abel⟩
    · rintro ⟨r, r', h1, h2, h3⟩
      exact ⟨r', r, h2, h1, by rw [← h3]; abel⟩
  unfold lkAt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  by_cases h1 : Hit n ρ q s t
  · rw [if_pos h1, if_pos ((h s t).1 h1), sgJ_swap β ρ s t]
    linear_combination (-((-1) ^ n * sgJ β ρ s t * x s * z t)) * hs
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h s t).2 h2)), mul_zero]

end Def

end Part3

section Part4

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

section Fan

variable {ρ : ι → U} {Φ : Finset (Finset ι)} {n : ℕ} {V : Finset ι}

theorem li_zero {c : Finset ι} (h : LinearIndependent ℝ (fun a : c => ρ (a : ι))) (f : ι → ℝ) (h0 : ∑ v ∈ c, f v • ρ v = 0) :
    ∀ v ∈ c, f v = 0 := by
  intro v hv
  have h1 : ∑ i : c, f i.1 • ρ i.1 = 0 := by rw [← h0]; exact Finset.sum_coe_sort c (fun v => f v • ρ v)
  exact Fintype.linearIndependent_iff.1 h (fun a => f a.1) h1 ⟨v, hv⟩

theorem li_eq {c : Finset ι} (h : LinearIndependent ℝ (fun a : c => ρ (a : ι))) (f g : ι → ℝ)
    (h0 : ∑ v ∈ c, f v • ρ v = ∑ v ∈ c, g v • ρ v) : ∀ v ∈ c, f v = g v := by
  intro v hv
  have := li_zero h (fun v => f v - g v) (by simp only [sub_smul, Finset.sum_sub_distrib, h0, sub_self]) v hv
  linarith

theorem sum_ite_sub {s c : Finset ι} (h : s ⊆ c) (f : ι → ℝ) :
    ∑ v ∈ s, f v • ρ v = ∑ v ∈ c, (if v ∈ s then f v else 0) • ρ v :=
  (Finset.sum_congr rfl fun v hv => by rw [if_pos hv]).trans (Finset.sum_subset h fun v _ hv => by rw [if_neg hv, zero_smul])

theorem span_coef {c : Finset ι} {y : U} (h : y ∈ Submodule.span ℝ (ρ '' (c : Set ι))) : ∃ f : ι → ℝ, y = ∑ v ∈ c, f v • ρ v := by
  obtain ⟨f, hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 h
  exact ⟨f, hf.symm⟩

theorem sum_in_span (c : Finset ι) (f : ι → ℝ) : ∑ v ∈ c, f v • ρ v ∈ Submodule.span ℝ (ρ '' (c : Set ι)) :=
  Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)

theorem pos_face (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (f : ι → ℝ)
    (hf : ∀ v ∈ c, 0 < f v) (hy : ∑ v ∈ c, f v • ρ v ∈ F75.coneOf ρ c') : c ⊆ c' := by
  have h1 : ∑ v ∈ c, f v • ρ v ∈ F75.coneOf ρ (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']
    exact ⟨⟨f, fun v hv => (hf v hv).le, rfl⟩, hy⟩
  obtain ⟨g, -, e⟩ := h1
  rw [sum_ite_sub Finset.inter_subset_left g] at e
  intro v hv
  have h2 := li_eq (hF.2.2.1 c hc) _ _ e v hv
  by_contra h3
  rw [if_neg (fun h => h3 (Finset.mem_inter.1 h).2)] at h2
  exact absurd (hf v hv) (by rw [h2]; exact lt_irrefl _)

theorem bigK (s : Finset ι) (f : ι → ℝ) : ∀ᶠ K : ℕ in atTop, ∀ v ∈ s, 0 < (K : ℝ) + f v :=
  (eventually_all_finset s).2 fun v _ => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (-f v)] with K hK
    linarith

theorem freq_ge {a b : ℝ} (h : ∃ᶠ K : ℕ in atTop, 0 ≤ (K : ℝ) * a + b) : 0 ≤ a := by
  by_contra hn
  rw [not_le] at hn
  apply h
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (b / (-a))] with K hK
  rw [div_lt_iff₀ (by linarith)] at hK
  intro h2
  linarith

theorem freq_two {p : ℕ → Prop} (h : ∃ᶠ K in atTop, p K) : ∃ K1 K2, K1 < K2 ∧ p K1 ∧ p K2 := by
  obtain ⟨K1, -, h1⟩ := (frequently_atTop.1 h) 0
  obtain ⟨K2, h2, h3⟩ := (frequently_atTop.1 h) (K1 + 1)
  exact ⟨K1, K2, by omega, h1, h3⟩

theorem span_two {S : Submodule ℝ U} {b d : U} {K1 K2 : ℕ} (h : K1 < K2) (h1 : (K1 : ℝ) • b + d ∈ S) (h2 : (K2 : ℝ) • b + d ∈ S) :
    b ∈ S ∧ d ∈ S := by
  have h3 : ((K2 : ℝ) - K1) • b ∈ S := by
    have h5 := S.sub_mem h2 h1
    have h6 : ((K2 : ℝ) - K1) • b = ((K2 : ℝ) • b + d) - ((K1 : ℝ) • b + d) := by rw [sub_smul]; abel
    rw [h6]; exact h5
  have h4 : ((K2 : ℝ) - K1) ≠ 0 := by
    have : (K1 : ℝ) < K2 := by exact_mod_cast h
    exact sub_ne_zero.2 this.ne'
  have hb : b ∈ S := (S.smul_mem_iff h4).1 h3
  refine ⟨hb, ?_⟩
  have h5 := S.sub_mem h1 (S.smul_mem (K1 : ℝ) hb)
  rwa [add_sub_cancel_left] at h5

theorem gen_ev {b d : U} (hd : Gen n ρ V d) : ∀ᶠ K : ℕ in atTop, Gen n ρ V ((K : ℝ) • b + d) := by
  have h0 : ∀ S ∈ V.powerset.filter (fun S : Finset ι => S.card < n + n),
      ∀ᶠ K : ℕ in atTop, (K : ℝ) • b + d ∉ Submodule.span ℝ (ρ '' (S : Set ι)) := by
    intro S hS
    by_contra hn
    obtain ⟨K1, K2, h, h1, h2⟩ := freq_two (p := fun K : ℕ => (K : ℝ) • b + d ∈ Submodule.span ℝ (ρ '' (S : Set ι))) hn
    exact hd S (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1) (Finset.mem_filter.1 hS).2 (span_two h h1 h2).2
  filter_upwards [(eventually_all_finset _).2 h0] with K hK S hS hc
  exact hK S (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS, hc⟩)

/-- `d` points from the face `r` into the cone `c`: the coordinates of `d` at the rays of `c` outside `r` are positive. -/
def Into (ρ : ι → U) (r c : Finset ι) (d : U) : Prop := ∃ a : ι → ℝ, d = ∑ v ∈ c, a v • ρ v ∧ ∀ v ∈ c, v ∉ r → 0 < a v

theorem into_ev {r c : Finset ι} {d : U} (hr : r ⊆ c) (h : Into ρ r c d) :
    ∀ᶠ K : ℕ in atTop, ∃ f : ι → ℝ, (∀ v ∈ c, 0 < f v) ∧ (K : ℝ) • (∑ v ∈ r, (1 : ℝ) • ρ v) + d = ∑ v ∈ c, f v • ρ v := by
  obtain ⟨a, h1, h2⟩ := h
  filter_upwards [bigK c a] with K hK
  refine ⟨fun v => (K : ℝ) * (if v ∈ r then 1 else 0) + a v, fun v hv => ?_, ?_⟩
  · by_cases h3 : v ∈ r
    · simp only [if_pos h3, mul_one]; exact hK v hv
    · simp only [if_neg h3, mul_zero, zero_add]; exact h2 v hv h3
  · rw [sum_ite_sub hr, h1, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [add_smul, mul_smul]

theorem into_unique (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {r c c' : Finset ι} {d : U} (hc : c ∈ Φ) (hc' : c' ∈ Φ)
    (hr : r ⊆ c) (hr' : r ⊆ c') (h : Into ρ r c d) (h' : Into ρ r c' d) : c = c' := by
  obtain ⟨K, ⟨f, f1, f2⟩, g, g1, g2⟩ := ((into_ev hr h).and (into_ev hr' h')).exists
  refine Finset.Subset.antisymm (pos_face hF hc hc' f f1 ?_) (pos_face hF hc' hc g g1 ?_)
  · rw [← f2, g2]; exact ⟨g, fun v hv => (g1 v hv).le, rfl⟩
  · rw [← g2, f2]; exact ⟨f, fun v hv => (f1 v hv).le, rfl⟩

theorem card_le (β : Module.Basis (Fin (n + n)) ℝ U) (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c : Finset ι} (hc : c ∈ Φ) :
    c.card ≤ n + n := by
  have : Module.Finite ℝ U := Module.Finite.of_basis β
  have h := (hF.2.2.1 c hc).fintype_card_le_finrank
  rwa [Module.finrank_eq_card_basis β, Fintype.card_fin, Fintype.card_coe] at h

/-- At each face `r` and for each direction `d` in general position there is a maximal cone at `r` into which `d` points. -/
theorem into_exists (β : Module.Basis (Fin (n + n)) ℝ U) (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) (hV : ∀ c ∈ Φ, c ⊆ V)
    {r : Finset ι} (hr : r ∈ Φ) {d : U} (hd : Gen n ρ V d) : ∃ c ∈ Φ, r ⊆ c ∧ c.card = n + n ∧ Into ρ r c d := by
  obtain ⟨b, hb0⟩ : ∃ b, b = ∑ v ∈ r, (1 : ℝ) • ρ v := ⟨_, rfl⟩
  have h1 : ∃ c ∈ Φ, ∃ᶠ K : ℕ in atTop, (K : ℝ) • b + d ∈ F75.coneOf ρ c := by
    by_contra hn
    have h2 : ∀ c ∈ Φ, ∀ᶠ K : ℕ in atTop, ¬ ((K : ℝ) • b + d ∈ F75.coneOf ρ c) := fun c hc => by
      by_contra h3; exact hn ⟨c, hc, h3⟩
    obtain ⟨K, hK⟩ := ((eventually_all_finset Φ).2 h2).exists
    obtain ⟨c, hc, h4⟩ := hF.2.2.2.2 ((K : ℝ) • b + d) Submodule.mem_top
    exact hK c hc h4
  obtain ⟨c, hc, hf⟩ := h1
  have hsp : ∀ y ∈ F75.coneOf ρ c, y ∈ Submodule.span ℝ (ρ '' (c : Set ι)) := by
    rintro _ ⟨l, -, rfl⟩; exact sum_in_span c l
  obtain ⟨K1, K2, h, h1, h2⟩ := freq_two hf
  obtain ⟨hb, hd'⟩ := span_two h (hsp _ h1) (hsp _ h2)
  have hcard : c.card = n + n := by
    by_contra h3
    exact hd c (hV c hc) (lt_of_le_of_ne (card_le β hF hc) h3) hd'
  obtain ⟨B, hB⟩ := span_coef hb
  obtain ⟨a, ha⟩ := span_coef hd'
  have hli := hF.2.2.1 c hc
  have hf' : ∃ᶠ K : ℕ in atTop, ∀ v ∈ c, 0 ≤ (K : ℝ) * B v + a v := hf.mono fun K hK => by
    obtain ⟨l, l1, l2⟩ := hK
    have h3 : ∑ v ∈ c, ((K : ℝ) * B v + a v) • ρ v = ∑ v ∈ c, l v • ρ v := by
      rw [← l2]
      conv_rhs => rw [hB, ha]
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [add_smul, mul_smul]
    intro v hv
    have h4 := li_eq hli (fun v => (K : ℝ) * B v + a v) l h3 v hv
    rw [h4]; exact l1 v hv
  have hB0 : ∀ v ∈ c, 0 ≤ B v := fun v hv => freq_ge (hf'.mono fun K h => h v hv)
  have hrc : r ⊆ c := pos_face hF hr hc (fun _ => 1) (fun _ _ => one_pos) (by rw [← hb0]; exact ⟨B, hB0, hB⟩)
  have hB1 : ∀ v ∈ c, B v = if v ∈ r then 1 else 0 := li_eq hli B _ (by
    rw [← hB, hb0]; exact sum_ite_sub hrc (fun _ => 1))
  refine ⟨c, hc, hrc, hcard, a, ha, fun v hv hvr => ?_⟩
  have h5 : 0 ≤ a v := by
    obtain ⟨K, hK⟩ := hf'.exists
    have := hK v hv
    rwa [hB1 v hv, if_neg hvr, mul_zero, zero_add] at this
  refine lt_of_le_of_ne h5 fun h6 => hd (c.erase v) ((Finset.erase_subset _ _).trans (hV c hc)) (by
    rw [← hcard]; exact Finset.card_erase_lt_of_mem hv) ?_
  rw [ha, ← Finset.add_sum_erase c _ hv, ← h6, zero_smul, zero_add]
  exact sum_in_span _ a

end Fan

section Two

variable {n : ℕ}

theorem mem_tp {Φ : Finset (Finset ι)} {A s : Finset ι} : s ∈ tp Φ A n ↔ s ∈ Φ ∧ s ⊆ A ∧ s.card = n := by
  unfold tp F1.faces F1.induced
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩

variable {ρ : ι → U} {Φ : Finset (Finset ι)} {A1 A2 : Finset ι}

theorem TwoClass.facet (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {c : Finset ι} (hc : c ∈ Φ) (h : c.card = n + n) :
    (c ∩ A1).card = n ∧ (c ∩ A2).card = n := by
  have h1 : c ∈ F1.facets Φ := Finset.mem_filter.2 ⟨hc, fun t ht hct => Finset.eq_of_subset_of_card_le hct (by
    rw [h]; exact card_le β H.fan ht)⟩
  exact ⟨H.n1 c h1, H.n2 c h1⟩

theorem TwoClass.disj' (H : TwoClass n ρ Φ A1 A2) {s t : Finset ι} (hs : s ∈ tp Φ A1 n) (ht : t ∈ tp Φ A2 n) : Disjoint s t :=
  Finset.disjoint_of_subset_left (mem_tp.1 hs).2.1 (Finset.disjoint_of_subset_right (mem_tp.1 ht).2.1 H.disj)

theorem append_update (a b : Fin n → U) (i : Fin n) (x : U) (inst : DecidableEq (Fin n)) :
    Fin.append (@Function.update (Fin n) (fun _ => U) inst a i x) b = Function.update (Fin.append a b) (Fin.castAdd n i) x := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    by_cases h : j = i
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne (fun h1 => h (Fin.castAdd_injective n n h1)), Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne, Fin.append_right]
    intro h
    have h1 := congrArg Fin.val h
    rw [Fin.val_natAdd, Fin.val_castAdd] at h1
    have := i.isLt
    omega

/-- The determinant as an alternating function of the first `n` vectors. -/
noncomputable def detL (β : Module.Basis (Fin (n + n)) ℝ U) (b : Fin n → U) : U [⋀^Fin n]→ₗ[ℝ] ℝ where
  toFun a := β.det (Fin.append a b)
  map_update_add' a i x y := by simp only [append_update, AlternatingMap.map_update_add]
  map_update_smul' a i c x := by simp only [append_update, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' a i j h hij := by
    refine AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.castAdd n i) (j := Fin.castAdd n j) ?_ (fun h1 => hij (Fin.castAdd_injective n n h1))
    rw [Fin.append_left, Fin.append_left, h]

theorem detL_apply (β : Module.Basis (Fin (n + n)) ℝ U) (a b : Fin n → U) : detL β b a = β.det (Fin.append a b) := rfl

theorem link_cycle (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {t : Finset ι} (ht : t ∈ tp Φ A2 n) :
    PC (tp Φ A1 n) (fun s => if s ∪ t ∈ Φ then sgJ β ρ s t else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro g
  obtain ⟨ht1, ht2, ht3⟩ := mem_tp.1 ht
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  rw [← Finset.sum_fiberwise_of_maps_to (t := ((tp Φ A1 (m + 1)).sigma (fun s => s)).image (fun p : (_ : Finset ι) × ι => p.1.erase p.2))
    (g := fun p => p.1.erase p.2) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_eq_zero fun r _ => ?_
  -- the terms of the ridge `r`
  by_cases hr : ∃ p ∈ ((tp Φ A1 (m + 1)).sigma (fun s => s)).filter (fun p : (_ : Finset ι) × ι => p.1.erase p.2 = r), p.1 ∪ t ∈ Φ
  swap
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg (fun h => hr ⟨p, hp, h⟩), zero_mul]
  obtain ⟨⟨s0, v0⟩, hp0, hst0⟩ := hr
  obtain ⟨hp1, hr0⟩ := Finset.mem_filter.1 hp0
  obtain ⟨hs0, hv0⟩ := Finset.mem_sigma.1 hp1
  simp only at hr0 hs0 hv0 hst0
  obtain ⟨hs1, hs2, hs3⟩ := mem_tp.1 hs0
  have hrA : r ⊆ A1 := by rw [← hr0]; exact (Finset.erase_subset _ _).trans hs2
  have hrc : r.card = m := by rw [← hr0, Finset.card_erase_of_mem hv0, hs3]; rfl
  have hrt : r ∪ t ∈ Φ := H.fan.1.2 _ hst0 _ (Finset.union_subset_union (by rw [← hr0]; exact Finset.erase_subset _ _) (Finset.Subset.refl _))
  have hAt : ∀ v ∈ A1, v ∉ t := fun v h1 h2 => (Finset.disjoint_left.1 H.disj h1) (ht2 h2)
  obtain ⟨d, hd⟩ := exists_gen β ρ (A1 ∪ A2)
  -- the linear function `L`
  let L : U →ₗ[ℝ] ℝ :=
    { toFun := fun y => (detL β (srt (m + 1) ρ t)).curryLeft y (srt m ρ r)
      map_add' := fun x y => by rw [map_add, AlternatingMap.add_apply]
      map_smul' := fun c x => by rw [map_smul, AlternatingMap.smul_apply]; rfl }
  have hL : ∀ y, L y = detL β (srt (m + 1) ρ t) (Matrix.vecCons y (srt m ρ r)) := fun _ => rfl
  have hLr : ∀ w ∈ r, L (ρ w) = 0 := by
    intro w hw
    have h1 : w ∈ Set.range (r.orderEmbOfFin hrc) := by rw [Finset.range_orderEmbOfFin]; exact hw
    obtain ⟨j, rfl⟩ := h1
    rw [hL]
    refine AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := j.succ) ?_ (Fin.succ_ne_zero j).symm
    rw [Matrix.cons_val_zero, Matrix.cons_val_succ, srt_of ρ hrc]; rfl
  have hLt : ∀ w ∈ t, L (ρ w) = 0 := by
    intro w hw
    have h1 : w ∈ Set.range (t.orderEmbOfFin ht3) := by rw [Finset.range_orderEmbOfFin]; exact hw
    obtain ⟨j, rfl⟩ := h1
    rw [hL, detL_apply]
    refine AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.castAdd (m + 1) 0) (j := Fin.natAdd (m + 1) j) ?_ ?_
    · rw [Fin.append_left, Fin.append_right, srt_of ρ ht3]; rfl
    · intro h
      have h2 := congrArg Fin.val h
      rw [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at h2
      omega
  have hval : ∀ v, v ∉ r → insert v r ∈ tp Φ A1 (m + 1) →
      sgJ β ρ (insert v r) t * F1.sign (insert v r) v = (SignType.sign (L (ρ v)) : ℤ) := by
    intro v hvr hs
    have hc := (mem_tp.1 hs).2.2
    have h0 : v ∈ Set.range ((insert v r).orderEmbOfFin hc) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
    obtain ⟨i, hi⟩ := h0
    have he : (insert v r).erase ((insert v r).orderEmbOfFin hc i) = r := by rw [hi, Finset.erase_insert hvr]
    have h1 := srt_erase ρ hc i
    rw [he] at h1
    have h2 : srt (m + 1) ρ (insert v r) = i.insertNth (α := fun _ => U) (ρ v) (srt m ρ r) := by
      refine (Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩).symm
      · rw [srt_of ρ hc, Function.comp_apply, hi]
      · exact h1
    have h3 := sign_at hc i
    rw [hi] at h3
    have h4 : β.det (Fin.append (srt (m + 1) ρ (insert v r)) (srt (m + 1) ρ t)) = (-1) ^ (i : ℕ) * L (ρ v) := by
      rw [← detL_apply, h2, AlternatingMap.map_insertNth, hL]
      rcases Nat.even_or_odd (i : ℕ) with e | e
      · rw [e.neg_one_pow, e.neg_one_pow, one_smul, one_mul]
      · rw [e.neg_one_pow, e.neg_one_pow, neg_smul, one_smul, neg_one_mul]
    unfold sgJ
    rw [h3, h4, sign_pm]
    have h5 : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((SignType.sign (L (ρ v)) : ℤ)) * h5
  have hLd : ∀ v ∈ A1, v ∉ r → ∀ a : ι → ℝ, L (∑ w ∈ insert v r ∪ t, a w • ρ w) = a v * L (ρ v) := by
    intro v hvA hvr a
    rw [map_sum, Finset.sum_eq_single_of_mem v (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), map_smul, smul_eq_mul]
    intro w hw hwv
    rw [map_smul]
    rcases Finset.mem_union.1 hw with h | h
    · rw [hLr w (Finset.mem_of_mem_insert_of_ne h hwv), smul_zero]
    · rw [hLt w h, smul_zero]
  have hex : ∀ e, Gen (m + 1) ρ (A1 ∪ A2) e → ∃ v ∈ A1, v ∉ r ∧ insert v r ∈ tp Φ A1 (m + 1) ∧ insert v r ∪ t ∈ Φ ∧
      Into ρ (r ∪ t) (insert v r ∪ t) e := by
    intro e he
    obtain ⟨c, hc, hrc', hcc, hin⟩ := into_exists β H.fan H.cov hrt he
    obtain ⟨hcA, hcB⟩ := H.facet β hc hcc
    have hct : t = c ∩ A2 := Finset.eq_of_subset_of_card_le (Finset.subset_inter (Finset.union_subset_right hrc') ht2) (by rw [hcB, ht3])
    have hrs : r ⊆ c ∩ A1 := Finset.subset_inter (Finset.union_subset_left hrc') hrA
    obtain ⟨v, hv, hvr⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := r) (t := c ∩ A1) (by rw [hcA, hrc]; exact Nat.lt_succ_self m)
    have e1 : insert v r = c ∩ A1 := Finset.eq_of_subset_of_card_le (Finset.insert_subset hv hrs) (by
      rw [hcA, Finset.card_insert_of_notMem hvr, hrc])
    have e2 : insert v r ∪ t = c := by
      rw [e1, hct, ← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 (H.cov c hc)
    refine ⟨v, (Finset.mem_inter.1 hv).2, hvr, mem_tp.2 ⟨H.fan.1.2 _ hc _ ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e1]; exact Finset.inter_subset_left
    · rw [e1]; exact Finset.inter_subset_right
    · rw [e1]; exact hcA
    · rw [e2]; exact hc
    · rw [e2]; exact hin
  have hnt : ∀ v ∈ A1, v ∉ r → v ∉ r ∪ t := fun v h1 h2 h3 => (Finset.mem_union.1 h3).elim h2 (hAt v h1)
  have hsgn : ∀ v ∈ A1, v ∉ r → ∀ e, Into ρ (r ∪ t) (insert v r ∪ t) e → SignType.sign (L (ρ v)) = SignType.sign (L e) := by
    rintro v hvA hvr e ⟨a, rfl, h2⟩
    rw [hLd v hvA hvr a, sign_mul, sign_pos (h2 v (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (hnt v hvA hvr)), one_mul]
  obtain ⟨v1, a1, a2, a3, a4, a5⟩ := hex d hd
  obtain ⟨v2, b1, b2, b3, b4, b5⟩ := hex (-d) (gen_neg hd)
  have h12 : v1 ≠ v2 := by
    rintro rfl
    obtain ⟨a, e1, p1⟩ := a5
    obtain ⟨a', e2, p2⟩ := b5
    have hv := Finset.mem_union_left t (Finset.mem_insert_self v1 r)
    have h1 := li_zero (H.fan.2.2.1 _ a4) (fun v => a v + a' v) (by
      simp only [add_smul, Finset.sum_add_distrib]
      rw [← e1, ← e2, add_neg_cancel]) v1 hv
    have h2 := p1 v1 hv (hnt v1 a1 a2)
    have h3 := p2 v1 hv (hnt v1 a1 a2)
    linarith
  have hdich : ∀ v ∈ A1, v ∉ r → insert v r ∈ tp Φ A1 (m + 1) → insert v r ∪ t ∈ Φ → v = v1 ∨ v = v2 := by
    intro v hvA hvr hs hc
    have hv := Finset.mem_union_left t (Finset.mem_insert_self v r)
    have hcc : (insert v r ∪ t).card = m + 1 + (m + 1) := by
      rw [Finset.card_union_of_disjoint (H.disj' hs ht), (mem_tp.1 hs).2.2, ht3]
    obtain ⟨c', -, h2, h3, a, h4, -⟩ := into_exists β H.fan H.cov hc hd
    have h5 := Finset.eq_of_subset_of_card_le h2 (by rw [h3, hcc])
    rw [← h5] at h4
    have hother : ∀ w ∈ insert v r ∪ t, w ∉ r ∪ t → w = v := by
      intro w hw hw'
      rcases Finset.mem_union.1 hw with h | h
      · rcases Finset.mem_insert.1 h with h | h
        · exact h
        · exact absurd (Finset.mem_union_left _ h) hw'
      · exact absurd (Finset.mem_union_right _ h) hw'
    have hrs : r ∪ t ⊆ insert v r ∪ t := Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
    have hrs' : ∀ w, r ∪ t ⊆ insert w r ∪ t := fun w => Finset.union_subset_union (Finset.subset_insert _ _) (Finset.Subset.refl _)
    have hfin : ∀ w, insert v r ∪ t = insert w r ∪ t → v = w := by
      intro w hw
      rw [hw] at hv
      rcases Finset.mem_union.1 hv with h | h
      · exact (Finset.mem_insert.1 h).resolve_right hvr
      · exact absurd h (hAt v hvA)
    rcases lt_trichotomy (a v) 0 with h | h | h
    · right
      refine hfin v2 (into_unique H.fan hc b4 hrs (hrs' v2) (d := -d) ⟨fun w => -a w, ?_, fun w hw hw' => ?_⟩ b5)
      · simp only [neg_smul, Finset.sum_neg_distrib]; rw [← h4]
      · rw [hother w hw hw']; exact neg_pos.2 h
    · exfalso
      refine hd ((insert v r ∪ t).erase v) ((Finset.erase_subset _ _).trans (H.cov _ hc)) (by
        rw [← hcc]; exact Finset.card_erase_lt_of_mem hv) ?_
      rw [h4, ← Finset.add_sum_erase _ _ hv, h, zero_smul, zero_add]
      exact sum_in_span _ a
    · left
      exact hfin v1 (into_unique H.fan hc a4 hrs (hrs' v1) (d := d) ⟨a, h4, fun w hw hw' => by rw [hother w hw hw']; exact h⟩ a5)
  have hmem : ∀ v ∉ r, insert v r ∈ tp Φ A1 (m + 1) → (⟨insert v r, v⟩ : (_ : Finset ι) × ι) ∈
      ((tp Φ A1 (m + 1)).sigma (fun s => s)).filter (fun p : (_ : Finset ι) × ι => p.1.erase p.2 = r) := fun v h1 h2 =>
    Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨h2, Finset.mem_insert_self _ _⟩, Finset.erase_insert h1⟩
  rw [Finset.sum_eq_add (⟨insert v1 r, v1⟩ : (_ : Finset ι) × ι) ⟨insert v2 r, v2⟩ (fun h => h12 (by
      have h1 := congrArg Sigma.snd h
      exact h1)) ?_ (fun h => absurd (hmem v1 a2 a3) h) (fun h => absurd (hmem v2 b2 b3) h)]
  · simp only
    rw [if_pos a4, if_pos b4, Finset.erase_insert a2, Finset.erase_insert b2, ← mul_assoc, ← mul_assoc, hval v1 a2 a3, hval v2 b2 b3,
      hsgn v1 a1 a2 d a5, hsgn v2 b1 b2 (-d) b5, map_neg, Left.sign_neg, SignType.coe_neg]
    ring
  · rintro ⟨s, v⟩ hp ⟨hp1, hp2⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 h1
    simp only at h2 h3 h4 ⊢
    by_cases h5 : s ∪ t ∈ Φ
    · exfalso
      have h6 : insert v r = s := by rw [← h2]; exact Finset.insert_erase h4
      have h7 : v ∉ r := by rw [← h2]; exact Finset.notMem_erase v s
      subst h6
      rcases hdich v ((mem_tp.1 h3).2.1 h4) h7 h3 h5 with h | h
      · subst h; exact hp1 rfl
      · subst h; exact hp2 rfl
    · rw [if_neg h5, zero_mul]

end Two

end Part4

section Part5

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]
  {ρ : ι → U} {Φ : Finset (Finset ι)} {n : ℕ} {V : Finset ι}

theorem pos_face2 (hF : F75.IsCompleteFan (⊤ : Submodule ℝ U) ρ Φ) {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) (f : ι → ℝ)
    (hf : ∀ v ∈ c, 0 ≤ f v) (hy : ∑ v ∈ c, f v • ρ v ∈ F75.coneOf ρ c') : ∀ v ∈ c, f v ≠ 0 → v ∈ c' := by
  have h1 : ∑ v ∈ c, f v • ρ v ∈ F75.coneOf ρ (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']
    exact ⟨⟨f, hf, rfl⟩, hy⟩
  obtain ⟨g, -, e⟩ := h1
  rw [sum_ite_sub Finset.inter_subset_left g] at e
  intro v hv hne
  have h2 := li_eq (hF.2.2.1 c hc) _ _ e v hv
  by_contra h3
  rw [if_neg (fun h => h3 (Finset.mem_inter.1 h).2)] at h2
  exact hne h2

theorem fin_coef (ρ : ι → U) {s : Finset ι} (hs : s.card = n) (r : Fin n → ℝ) :
    ∃ f : ι → ℝ, (∀ i, f (s.orderEmbOfFin hs i) = r i) ∧ ∑ i, r i • srt n ρ s i = ∑ v ∈ s, f v • ρ v := by
  have h1 : ∀ i, Function.extend (s.orderEmbOfFin hs) r 0 (s.orderEmbOfFin hs i) = r i := fun i =>
    (s.orderEmbOfFin hs).injective.extend_apply r 0 i
  refine ⟨Function.extend (s.orderEmbOfFin hs) r 0, h1, ?_⟩
  rw [sum_srt hs, srt_of ρ hs]
  exact Finset.sum_congr rfl fun i _ => by rw [h1]; rfl

theorem coef_fin (ρ : ι → U) {s : Finset ι} (hs : s.card = n) (f : ι → ℝ) :
    ∑ i, f (s.orderEmbOfFin hs i) • srt n ρ s i = ∑ v ∈ s, f v • ρ v := by
  rw [sum_srt hs, srt_of ρ hs]; rfl

theorem mem_enum {s : Finset ι} (hs : s.card = n) {v : ι} (hv : v ∈ s) : ∃ i, s.orderEmbOfFin hs i = v := by
  have h1 : v ∈ Set.range (s.orderEmbOfFin hs) := by rw [Finset.range_orderEmbOfFin]; exact hv
  exact h1

theorem hit_iff (ρ : ι → U) (q : U) {s t : Finset ι} (hs : s.card = n) (ht : t.card = n) :
    Hit n ρ q s t ↔ ∃ f g : ι → ℝ, (∀ v ∈ s, 0 < f v) ∧ (∀ v ∈ t, 0 < g v) ∧ q + ∑ v ∈ s, f v • ρ v = ∑ v ∈ t, g v • ρ v := by
  constructor
  · rintro ⟨r, r', h1, h2, h3⟩
    obtain ⟨f, f1, f2⟩ := fin_coef ρ hs r
    obtain ⟨g, g1, g2⟩ := fin_coef ρ ht r'
    refine ⟨f, g, fun v hv => ?_, fun v hv => ?_, by rw [← f2, ← g2, h3]⟩
    · obtain ⟨i, rfl⟩ := mem_enum hs hv
      rw [f1]; exact h1 i
    · obtain ⟨i, rfl⟩ := mem_enum ht hv
      rw [g1]; exact h2 i
  · rintro ⟨f, g, h1, h2, h3⟩
    exact ⟨fun i => f (s.orderEmbOfFin hs i), fun i => g (t.orderEmbOfFin ht i), fun i => h1 _ (s.orderEmbOfFin_mem hs i),
      fun i => h2 _ (t.orderEmbOfFin_mem ht i), by rw [coef_fin, coef_fin, h3]⟩

variable {A1 A2 : Finset ι}

theorem pointed (H : TwoClass n ρ Φ A1 A2) {s t : Finset ι} (hs : s ∈ tp Φ A1 n) (ht : t ∈ tp Φ A2 n) :
    Pointed (Fin.append (fun i => -srt n ρ s i) (srt n ρ t)) := by
  intro p hp0 hp
  obtain ⟨s1, s2, s3⟩ := mem_tp.1 hs
  obtain ⟨t1, t2, t3⟩ := mem_tp.1 ht
  rw [Fin.sum_univ_add] at hp
  simp only [Fin.append_left, Fin.append_right, smul_neg, Finset.sum_neg_distrib] at hp
  rw [neg_add_eq_zero] at hp
  obtain ⟨f, f1, f2⟩ := fin_coef ρ s3 (fun i => p (Fin.castAdd n i))
  obtain ⟨g, g1, g2⟩ := fin_coef ρ t3 (fun i => p (Fin.natAdd n i))
  rw [f2, g2] at hp
  have h1 : ∑ v ∈ s, f v • ρ v ∈ F75.coneOf ρ (s ∩ t) := by
    rw [← H.fan.2.2.2.1 s s1 t t1]
    refine ⟨⟨f, fun v hv => ?_, rfl⟩, ⟨g, fun v hv => ?_, hp⟩⟩
    · obtain ⟨i, rfl⟩ := mem_enum s3 hv
      rw [f1]; exact hp0 _
    · obtain ⟨i, rfl⟩ := mem_enum t3 hv
      rw [g1]; exact hp0 _
  rw [Finset.disjoint_iff_inter_eq_empty.1 (H.disj' hs ht)] at h1
  obtain ⟨l, -, h2⟩ := h1
  rw [Finset.sum_empty] at h2
  have h3 := li_zero (H.fan.2.2.1 s s1) f h2
  have h4 := li_zero (H.fan.2.2.1 t t1) g (by rw [← hp, h2])
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · rw [Pi.zero_apply, ← h3 _ (s.orderEmbOfFin_mem s3 i), f1]
  · rw [Pi.zero_apply, ← h4 _ (t.orderEmbOfFin_mem t3 i), g1]

theorem det_ne (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {s t : Finset ι} (hs : s ∈ tp Φ A1 n) (ht : t ∈ tp Φ A2 n)
    (hst : s ∪ t ∈ Φ) : β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0 := by
  obtain ⟨s1, s2, s3⟩ := mem_tp.1 hs
  obtain ⟨t1, t2, t3⟩ := mem_tp.1 ht
  have hd := H.disj' hs ht
  have hli : LinearIndependent ℝ (Fin.append (srt n ρ s) (srt n ρ t)) := by
    rw [Fintype.linearIndependent_iff]
    intro p hp
    rw [Fin.sum_univ_add] at hp
    simp only [Fin.append_left, Fin.append_right] at hp
    obtain ⟨f, f1, f2⟩ := fin_coef ρ s3 (fun i => p (Fin.castAdd n i))
    obtain ⟨g, g1, g2⟩ := fin_coef ρ t3 (fun i => p (Fin.natAdd n i))
    rw [f2, g2] at hp
    have h1 := li_zero (H.fan.2.2.1 _ hst) (fun v => if v ∈ s then f v else g v) (by
      rw [Finset.sum_union hd, ← hp]
      congr 1
      · exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
      · exact Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.disjoint_right.1 hd hv)])
    intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · have h2 := h1 _ (Finset.mem_union_left _ (s.orderEmbOfFin_mem s3 i))
      rw [if_pos (s.orderEmbOfFin_mem s3 i), f1] at h2
      exact h2
    · have h2 := h1 _ (Finset.mem_union_right _ (t.orderEmbOfFin_mem t3 i))
      rw [if_neg (Finset.disjoint_right.1 hd (t.orderEmbOfFin_mem t3 i)), g1] at h2
      exact h2
  have : Module.Finite ℝ U := Module.Finite.of_basis β
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_eq_card_basis β])
  exact ((Module.Basis.is_basis_iff_det β).1 ⟨hli, hsp⟩).ne_zero

theorem sgJ_sq (β : Module.Basis (Fin (n + n)) ℝ U) {s t : Finset ι} (h : β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0) :
    sgJ β ρ s t * sgJ β ρ s t = 1 := by
  unfold sgJ
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [sign_neg h1]; rfl
  · rw [sign_pos h1]; rfl

/-- If the determinant of `(s, t)` is not zero, each vector has unique coordinates in `(-s, t)`. -/
theorem coords (β : Module.Basis (Fin (n + n)) ℝ U) {s t : Finset ι} (hs : s.card = n) (ht : t.card = n)
    (h : β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0) :
    (∀ y : U, ∃ f g : ι → ℝ, y + ∑ v ∈ s, f v • ρ v = ∑ v ∈ t, g v • ρ v) ∧
    ∀ f g : ι → ℝ, ∑ v ∈ s, f v • ρ v = ∑ v ∈ t, g v • ρ v → (∀ v ∈ s, f v = 0) ∧ ∀ v ∈ t, g v = 0 := by
  obtain ⟨hli, hsp⟩ := (Module.Basis.is_basis_iff_det β).2 (isUnit_iff_ne_zero.2 h)
  constructor
  · intro y
    have hy : y ∈ Submodule.span ℝ (Set.range (Fin.append (srt n ρ s) (srt n ρ t))) := by rw [hsp]; exact Submodule.mem_top
    obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
    rw [Fin.sum_univ_add] at hp
    simp only [Fin.append_left, Fin.append_right] at hp
    obtain ⟨f, f1, f2⟩ := fin_coef ρ hs (fun i => p (Fin.castAdd n i))
    obtain ⟨g, g1, g2⟩ := fin_coef ρ ht (fun i => p (Fin.natAdd n i))
    refine ⟨fun v => -f v, g, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib]
    rw [← hp, f2, g2]; abel
  · intro f g hfg
    have h1 := Fintype.linearIndependent_iff.1 hli
      (Fin.append (fun i => f (s.orderEmbOfFin hs i)) (fun i => -g (t.orderEmbOfFin ht i))) (by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
        rw [coef_fin, coef_fin, hfg, add_neg_cancel])
    constructor
    · intro v hv
      obtain ⟨i, rfl⟩ := mem_enum hs hv
      have := h1 (Fin.castAdd n i)
      rwa [Fin.append_left] at this
    · intro v hv
      obtain ⟨i, rfl⟩ := mem_enum ht hv
      have := h1 (Fin.natAdd n i)
      rw [Fin.append_right] at this
      exact neg_eq_zero.1 this

theorem far_hit (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {s t t0 : Finset ι} (hs : s ∈ tp Φ A1 n)
    (ht : t ∈ tp Φ A2 n) (ht0 : t0 ∈ tp Φ A2 n) (hst0 : s ∪ t0 ∈ Φ) (d : U)
    (h : β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0) :
    ∀ᶠ K : ℕ in atTop, Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) s t → t = t0 := by
  by_contra hn
  obtain ⟨s1, s2, s3⟩ := mem_tp.1 hs
  obtain ⟨t1, t2, t3⟩ := mem_tp.1 ht
  obtain ⟨u1, u2, u3⟩ := mem_tp.1 ht0
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ v ∈ t0, (1 : ℝ) • ρ v := ⟨_, rfl⟩
  rw [← hb] at hn
  have hf : ∃ᶠ K : ℕ in atTop, Hit n ρ ((K : ℝ) • b + d) s t ∧ t ≠ t0 := by
    refine (Filter.not_eventually.1 hn).mono fun K hK => ?_
    exact Classical.not_imp.1 hK
  obtain ⟨hc1, hc2⟩ := coords β s3 t3 h
  obtain ⟨fb, gb, hb1⟩ := hc1 b
  obtain ⟨fd, gd, hd1⟩ := hc1 d
  have hf' : ∃ᶠ K : ℕ in atTop, (∀ v ∈ s, 0 ≤ (K : ℝ) * fb v + fd v) ∧ (∀ v ∈ t, 0 ≤ (K : ℝ) * gb v + gd v) := hf.mono fun K hK => by
    obtain ⟨f, g, f1, g1, e1⟩ := (hit_iff ρ _ s3 t3).1 hK.1
    have e2 : (K : ℝ) • b + d + ∑ v ∈ s, ((K : ℝ) * fb v + fd v) • ρ v = ∑ v ∈ t, ((K : ℝ) * gb v + gd v) • ρ v := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [← hb1, ← hd1, smul_add]; abel
    obtain ⟨e3, e4⟩ := hc2 (fun v => f v - ((K : ℝ) * fb v + fd v)) (fun v => g v - ((K : ℝ) * gb v + gd v)) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← e1, ← e2]; abel)
    constructor
    · intro v hv
      have h5 := e3 v hv
      have h6 := f1 v hv
      linarith
    · intro v hv
      have h5 := e4 v hv
      have h6 := g1 v hv
      linarith
  have hfb : ∀ v ∈ s, 0 ≤ fb v := fun v hv => freq_ge (hf'.mono fun K h => h.1 v hv)
  have hgb : ∀ v ∈ t, 0 ≤ gb v := fun v hv => freq_ge (hf'.mono fun K h => h.2 v hv)
  have hdj := H.disj' hs ht0
  have h1 := pos_face2 H.fan hst0 t1 (fun v => if v ∈ s then fb v else 1) (fun v hv => by
    by_cases h7 : v ∈ s
    · simp only [if_pos h7]; exact hfb v h7
    · simp only [if_neg h7]; exact zero_le_one) (by
    refine ⟨gb, hgb, ?_⟩
    rw [← hb1, hb, Finset.sum_union hdj, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.disjoint_right.1 hdj hv)]
    · exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv])
  have h2 : t0 ⊆ t := fun v hv => h1 v (Finset.mem_union_right _ hv) (by
    simp only [if_neg (Finset.disjoint_right.1 hdj hv)]; exact one_ne_zero)
  obtain ⟨K, hK⟩ := hf.exists
  exact hK.2 (Finset.eq_of_subset_of_card_le h2 (by rw [t3, u3])).symm

/-- The value for one facet: `lk(LK(t0), z) = (-1)^n z(t0)`. -/
theorem lk_link (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {t0 : Finset ι} (ht0 : t0 ∈ tp Φ A2 n)
    {z : Finset ι → ℤ} (hz : PC (tp Φ A2 n) z) {q : U} (hq : Gen n ρ (A1 ∪ A2) q) :
    lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q (fun s => if s ∪ t0 ∈ Φ then sgJ β ρ s t0 else 0) z = (-1) ^ n * z t0 := by
  obtain ⟨u1, u2, u3⟩ := mem_tp.1 ht0
  obtain ⟨d, hd⟩ := exists_gen β ρ (A1 ∪ A2)
  obtain ⟨c, hc, hrc, hcc, hin⟩ := into_exists β H.fan H.cov u1 (gen_neg hd)
  obtain ⟨hcA, hcB⟩ := H.facet β hc hcc
  have hct : t0 = c ∩ A2 := Finset.eq_of_subset_of_card_le (Finset.subset_inter hrc u2) (by rw [hcB, u3])
  have hsc : c ∩ A1 ∪ t0 = c := by
    conv_lhs => rw [hct]
    rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 (H.cov c hc)
  have hs0 : c ∩ A1 ∈ tp Φ A1 n := mem_tp.2 ⟨H.fan.1.2 _ hc _ Finset.inter_subset_left, Finset.inter_subset_right, hcA⟩
  have ev2 : ∀ᶠ K : ℕ in atTop, Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) (c ∩ A1) t0 := by
    obtain ⟨a, h1, h2⟩ := hin
    filter_upwards [bigK t0 (fun v => -a v)] with K hK
    refine (hit_iff ρ _ hcA u3).2 ⟨a, fun v => (K : ℝ) + -a v, fun v hv => h2 v (Finset.mem_inter.1 hv).1 (fun h =>
      Finset.disjoint_left.1 H.disj (Finset.mem_inter.1 hv).2 (u2 h)), hK, ?_⟩
    have h3 : ∑ v ∈ c, a v • ρ v = ∑ v ∈ c ∩ A1, a v • ρ v + ∑ v ∈ t0, a v • ρ v := by
      conv_lhs => rw [← hsc]
      exact Finset.sum_union (H.disj' hs0 ht0)
    rw [h3] at h1
    have h4 : d = -(∑ v ∈ c ∩ A1, a v • ρ v + ∑ v ∈ t0, a v • ρ v) := by rw [← h1, neg_neg]
    simp only [add_smul, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib, one_smul, ← Finset.smul_sum]
    rw [h4]; abel
  have ev3 : ∀ᶠ K : ℕ in atTop, ∀ s ∈ tp Φ A1 n, ∀ t ∈ tp Φ A2 n, s ∪ t0 ∈ Φ → β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0 →
      Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) s t → t = t0 := by
    refine (eventually_all_finset _).2 fun s hs => (eventually_all_finset _).2 fun t ht => ?_
    by_cases h1 : s ∪ t0 ∈ Φ ∧ β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0
    · filter_upwards [far_hit β H hs ht ht0 h1.1 d h1.2] with K hK _ _ h2
      exact hK h2
    · exact Filter.Eventually.of_forall fun K h2 h3 => absurd ⟨h2, h3⟩ h1
  have cl4 : ∀ K : ℕ, ∀ s ∈ tp Φ A1 n, s ∪ t0 ∈ Φ → Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) s t0 → s = c ∩ A1 := by
    intro K s hs hst h1
    have hdj := H.disj' hs ht0
    obtain ⟨f, g, f1, -, e1⟩ := (hit_iff ρ _ (mem_tp.1 hs).2.2 u3).1 h1
    have h2 : s ∪ t0 = c := into_unique H.fan hst hc Finset.subset_union_right hrc (d := -d)
      ⟨fun v => if v ∈ s then f v else (K : ℝ) - g v, by
        rw [Finset.sum_union hdj]
        have e2 : ∑ v ∈ s, (if v ∈ s then f v else (K : ℝ) - g v) • ρ v = ∑ v ∈ s, f v • ρ v :=
          Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
        have e3 : ∑ v ∈ t0, (if v ∈ s then f v else (K : ℝ) - g v) • ρ v = (K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) - ∑ v ∈ t0, g v • ρ v := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v hv => by rw [if_neg (Finset.disjoint_right.1 hdj hv), sub_smul, one_smul]
        rw [e2, e3, ← e1]; abel,
      fun v hv hv' => by
        have h3 : v ∈ s := (Finset.mem_union.1 hv).resolve_right hv'
        simp only [if_pos h3]; exact f1 v h3⟩ hin
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter ?_ (mem_tp.1 hs).2.1) (by rw [hcA, (mem_tp.1 hs).2.2]))
    rw [← h2]; exact Finset.subset_union_left
  obtain ⟨K, ⟨hK1, hK2⟩, hK3⟩ := (((gen_ev hd).and ev2).and ev3).exists
  rw [lk_indep hn β ρ (fun s hs => ⟨(mem_tp.1 hs).2.2, (mem_tp.1 hs).2.1.trans Finset.subset_union_left⟩)
    (fun t ht => ⟨(mem_tp.1 ht).2.2, (mem_tp.1 ht).2.1.trans Finset.subset_union_right⟩) (fun s hs t ht => pointed H hs ht)
    (link_cycle hn β H ht0) hz hq hK1]
  unfold lkAt
  rw [Finset.sum_eq_single_of_mem _ hs0, Finset.sum_eq_single_of_mem _ ht0]
  · beta_reduce
    rw [if_pos hK2, hsc, if_pos hc]
    linear_combination ((-1) ^ n * z t0) * sgJ_sq β (det_ne β H hs0 ht0 (by rw [hsc]; exact hc))
  · intro t ht hne
    by_cases h1 : Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) (c ∩ A1) t
    · rw [if_pos h1]
      have h2 : β.det (Fin.append (srt n ρ (c ∩ A1)) (srt n ρ t)) = 0 := by
        by_contra h3
        exact hne (hK3 _ hs0 t ht (by rw [hsc]; exact hc) h3 h1)
      have h3 : sgJ β ρ (c ∩ A1) t = 0 := by unfold sgJ; rw [h2, sign_zero]; rfl
      rw [h3]; ring
    · rw [if_neg h1]
  · intro s hs hne
    refine Finset.sum_eq_zero fun t ht => ?_
    by_cases h0 : s ∪ t0 ∈ Φ
    · by_cases h1 : Hit n ρ ((K : ℝ) • (∑ v ∈ t0, (1 : ℝ) • ρ v) + d) s t
      · rw [if_pos h1]
        have h2 : β.det (Fin.append (srt n ρ s) (srt n ρ t)) = 0 := by
          by_contra h3
          have h4 := hK3 s hs t ht h0 h3 h1
          rw [h4] at h1
          exact hne (cl4 K s hs h0 h1)
        have h3 : sgJ β ρ s t = 0 := by unfold sgJ; rw [h2, sign_zero]; rfl
        rw [h3]; ring
      · rw [if_neg h1]
    · beta_reduce
      rw [if_neg h0]
      split_ifs <;> ring

theorem lk_FF (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ)
    {z : Finset ι → ℤ} (hz : PC (tp Φ A2 n) z) {q : U} (hq : Gen n ρ (A1 ∪ A2) q) :
    lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q (FF β ρ Φ A2 φ) z = (-1) ^ n * ∑ t ∈ tp Φ A2 n, φ t * z t := by
  rw [Finset.mul_sum]
  have h1 : lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q (FF β ρ Φ A2 φ) z =
      ∑ t0 ∈ tp Φ A2 n, φ t0 * lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q (fun s => if s ∪ t0 ∈ Φ then sgJ β ρ s t0 else 0) z := by
    unfold lkAt FF
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (s := tp Φ A2 n) (t := fun _ => tp Φ A1 n) (t' := tp Φ A1 n) (s' := fun _ => tp Φ A2 n) (by intro x y; tauto)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : Hit n ρ q s t
    · simp only [if_pos h]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t0 _ => by split_ifs <;> ring
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
  rw [h1]
  exact Finset.sum_congr rfl fun t0 ht0 => by rw [lk_link hn β H ht0 hz hq]; ring

theorem FF_cycle (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ) :
    PC (tp Φ A1 n) (FF β ρ Φ A2 φ) := by
  intro g
  unfold FF
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h1 := congrArg (fun y => φ t * y) (link_cycle hn β H ht g)
  simp only [mul_zero, Finset.mul_sum] at h1
  refine Eq.trans ?_ h1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring

end Part5

section Part6

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]
  {ρ : ι → U} {Φ : Finset (Finset ι)} {n : ℕ} {A1 A2 : Finset ι}

theorem bd_iff {Δ : Finset (Finset ι)} (hΔ : F1.IsComplex Δ) (k k' : ℤ) (hk : k' = k - 1) (x : Finset ι → ℤ) :
    F1.bd Δ k k' (fun s => x s.1) = 0 ↔ PC (F1.faces Δ k) x := by
  subst hk
  have hb : ∀ t : F1.faces Δ (k - 1), F1.bd Δ k (k - 1) (fun s => x s.1) t =
      ∑ s ∈ F1.faces Δ k, (∑ v ∈ s, if s.erase v = t.1 then F1.sign s v else 0) * x s := by
    intro t
    change (F1.bdMatrix Δ k (k - 1)).mulVec _ t = _
    unfold Matrix.mulVec dotProduct F1.bdMatrix
    exact Finset.sum_coe_sort (F1.faces Δ k) (fun s => (∑ v ∈ s, if s.erase v = t.1 then F1.sign s v else 0) * x s)
  constructor
  · intro h g
    have h1 : ∑ t ∈ F1.faces Δ (k - 1), g t * ∑ s ∈ F1.faces Δ k, (∑ v ∈ s, if s.erase v = t then F1.sign s v else 0) * x s = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have h2 := congrFun h ⟨t, ht⟩
      rw [hb] at h2
      have h3 : ∑ s ∈ F1.faces Δ k, (∑ v ∈ s, if s.erase v = t then F1.sign s v else 0) * x s = 0 := h2
      rw [h3, mul_zero]
    rw [← h1]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h4 : s.erase v ∈ F1.faces Δ (k - 1) := by
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hs
      refine Finset.mem_filter.2 ⟨hΔ.2 s h5 _ (Finset.erase_subset _ _), ?_⟩
      have h7 := Finset.card_erase_add_one hv
      omega
    rw [Finset.sum_eq_single_of_mem _ h4]
    · rw [if_pos rfl]; ring
    · intro t _ hne
      rw [if_neg hne.symm]; ring
  · intro h
    funext t
    rw [hb]
    have h1 := h (fun r => if r = t.1 then 1 else 0)
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h2 : s.erase v = t.1 <;> simp [h2]

theorem TwoClass.symm (H : TwoClass n ρ Φ A1 A2) : TwoClass n ρ Φ A2 A1 :=
  ⟨H.fan, H.disj.symm, fun c hc => by rw [Finset.union_comm]; exact H.cov c hc, H.n2, H.n1⟩

theorem lk_eq (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {x z : Finset ι → ℤ}
    (hx : PC (tp Φ A1 n) x) (hz : PC (tp Φ A2 n) z) {q : U} (hq : Gen n ρ (A1 ∪ A2) q) :
    lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q x z = lk β ρ Φ A1 A2 x z := by
  have h : ∃ q, Gen n ρ (A1 ∪ A2) q := ⟨q, hq⟩
  unfold lk
  rw [dif_pos h]
  exact lk_indep hn β ρ (fun s hs => ⟨(mem_tp.1 hs).2.2, (mem_tp.1 hs).2.1.trans Finset.subset_union_left⟩)
    (fun t ht => ⟨(mem_tp.1 ht).2.2, (mem_tp.1 ht).2.1.trans Finset.subset_union_right⟩) (fun s hs t ht => pointed H hs ht)
    hx hz hq h.choose_spec

theorem lk_F (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ)
    {z : Finset ι → ℤ} (hz : PC (tp Φ A2 n) z) :
    lk β ρ Φ A1 A2 (FF β ρ Φ A2 φ) z = (-1) ^ n * ∑ t ∈ tp Φ A2 n, φ t * z t := by
  obtain ⟨q, hq⟩ := exists_gen β ρ (A1 ∪ A2)
  rw [← lk_eq hn β H (FF_cycle hn β H φ) hz hq, lk_FF hn β H φ hz hq]

theorem lk_swap (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {x z : Finset ι → ℤ}
    (hx : PC (tp Φ A1 n) x) (hz : PC (tp Φ A2 n) z) : lk β ρ Φ A1 A2 x z = (-1) ^ n * lk β ρ Φ A2 A1 z x := by
  obtain ⟨q, hq⟩ := exists_gen β ρ (A1 ∪ A2)
  rw [← lk_eq hn β H hx hz hq, ← lk_eq hn β H.symm hz hx (by rw [Finset.union_comm]; exact gen_neg hq), lk_symm]

/-- A cycle of `X_1` with linking number zero with every cycle of `X_2` is zero. -/
theorem lk_inj (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {x : Finset ι → ℤ}
    (hx : PC (tp Φ A1 n) x) (h : ∀ z, PC (tp Φ A2 n) z → lk β ρ Φ A1 A2 x z = 0) : ∀ s ∈ tp Φ A1 n, x s = 0 := by
  intro s hs
  have h1 := h _ (FF_cycle hn β H.symm (fun t => if t = s then 1 else 0))
  rw [lk_swap hn β H hx (FF_cycle hn β H.symm _), lk_F hn β H.symm _ hx, ← mul_assoc, ← mul_pow] at h1
  simp only [ite_mul, one_mul, zero_mul, mul_neg, mul_one, neg_neg, one_pow] at h1
  rwa [Finset.sum_ite_eq' (tp Φ A1 n) s x, if_pos hs] at h1

theorem PC_sub {T : Finset (Finset ι)} {x y : Finset ι → ℤ} (hx : PC T x) (hy : PC T y) (e : ℤ) : PC T (fun s => x s - e * y s) := by
  intro g
  have h1 := hx g
  have h2 := congrArg (fun w => e * w) (hy g)
  simp only [mul_zero, Finset.mul_sum] at h2
  calc _ = ∑ s ∈ T, x s * ∑ v ∈ s, F1.sign s v * g (s.erase v) - ∑ s ∈ T, e * (y s * ∑ v ∈ s, F1.sign s v * g (s.erase v)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    _ = 0 := by
        rw [h1, zero_sub, neg_eq_zero, ← h2]
        exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum, Finset.mul_sum]

theorem lkAt_sub (β : Module.Basis (Fin (n + n)) ℝ U) (T1 T2 : Finset (Finset ι)) (q : U) (x y z : Finset ι → ℤ) (e : ℤ) :
    lkAt β ρ T1 T2 q (fun s => x s - e * y s) z = lkAt β ρ T1 T2 q x z - e * lkAt β ρ T1 T2 q y z := by
  unfold lkAt
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring

theorem lkAt_ev (β : Module.Basis (Fin (n + n)) ℝ U) (T1 T2 : Finset (Finset ι)) (q : U) (x z : Finset ι → ℤ) :
    lkAt β ρ T1 T2 q x z = ∑ t ∈ T2, (∑ s ∈ T1, if Hit n ρ q s t then (-1) ^ n * sgJ β ρ s t * x s else 0) * z t := by
  unfold lkAt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

/-- If two cycles of `X_1` have the same linking numbers with all cycles of `X_2`, they are equal. -/
theorem lk_ext (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {x y : Finset ι → ℤ}
    (hx : PC (tp Φ A1 n) x) (hy : PC (tp Φ A1 n) y) (e : ℤ)
    (h : ∀ z, PC (tp Φ A2 n) z → lk β ρ Φ A1 A2 x z = e * lk β ρ Φ A1 A2 y z) : ∀ s ∈ tp Φ A1 n, x s = e * y s := by
  intro s hs
  obtain ⟨q, hq⟩ := exists_gen β ρ (A1 ∪ A2)
  have h1 := lk_inj hn β H (PC_sub hx hy e) (fun z hz => by
    rw [← lk_eq hn β H (PC_sub hx hy e) hz hq, lkAt_sub, lk_eq hn β H hx hz hq, lk_eq hn β H hy hz hq, h z hz, sub_self]) s hs
  linarith

/-- `F` is onto the group of the top cycles of `X_1`. -/
theorem FF_onto (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) {x : Finset ι → ℤ}
    (hx : PC (tp Φ A1 n) x) : ∃ φ : Finset ι → ℤ, ∀ s ∈ tp Φ A1 n, x s = FF β ρ Φ A2 φ s := by
  obtain ⟨q, hq⟩ := exists_gen β ρ (A1 ∪ A2)
  let φ : Finset ι → ℤ := fun t => (-1) ^ n * ∑ s ∈ tp Φ A1 n, if Hit n ρ q s t then (-1) ^ n * sgJ β ρ s t * x s else 0
  refine ⟨φ, fun s hs => ?_⟩
  have h1 := lk_ext hn β H hx (FF_cycle hn β H φ) 1 (fun z hz => by
    rw [one_mul, lk_F hn β H φ hz, ← lk_eq hn β H hx hz hq, lkAt_ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    simp only [φ]
    linear_combination (-((∑ s ∈ tp Φ A1 n, if Hit n ρ q s t then (-1) ^ n * sgJ β ρ s t * x s else 0) * z t)) * h2) s hs
  rw [h1, one_mul]

/-- `F φ = 0` exactly if `φ` has the pairing zero with every top cycle of `X_2`. -/
theorem FF_ker (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ) :
    (∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ s = 0) ↔ ∀ z, PC (tp Φ A2 n) z → ∑ t ∈ tp Φ A2 n, φ t * z t = 0 := by
  have hu : ((-1 : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  constructor
  · intro h z hz
    have h1 := lk_F hn β H φ hz
    obtain ⟨q, hq⟩ := exists_gen β ρ (A1 ∪ A2)
    rw [← lk_eq hn β H (FF_cycle hn β H φ) hz hq] at h1
    have h2 : lkAt β ρ (tp Φ A1 n) (tp Φ A2 n) q (FF β ρ Φ A2 φ) z = 0 := by
      unfold lkAt
      exact Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t _ => by rw [h s hs]; split_ifs <;> ring
    rw [h2] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hu
  · intro h
    exact lk_inj hn β H (FF_cycle hn β H φ) fun z hz => by rw [lk_F hn β H φ hz, h z hz, mul_zero]

/-! ### Automorphisms -/

theorem det_swap (β : Module.Basis (Fin (n + n)) ℝ U) (a b : Fin n → U) : β.det (Fin.append b a) = (-1) ^ n * β.det (Fin.append a b) := by
  let σ : Equiv.Perm (Fin (n + n)) := finAddFlip
  have a1 : ∀ i : Fin n, σ (Fin.castAdd n i) = Fin.natAdd n i := fun i => finAddFlip_apply_castAdd i n
  have a2 : ∀ i : Fin n, σ (Fin.natAdd n i) = Fin.castAdd n i := fun i => finAddFlip_apply_natAdd i n
  have h1 : Fin.append b a = Fin.append a b ∘ σ := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [Function.comp_apply, a1, Fin.append_left, Fin.append_right]
    · rw [Function.comp_apply, a2, Fin.append_left, Fin.append_right]
  have h2 : σ ^ 2 = 1 := by
    ext x
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [a1, a2]
    · rw [a2, a1]
  have h3 : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    revert hx
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;> intro hx
    · have h4 : σ (Fin.castAdd n i) = Fin.castAdd n i := hx
      rw [a1] at h4
      have h5 := congrArg Fin.val h4
      rw [Fin.val_natAdd, Fin.val_castAdd] at h5
      have := i.isLt
      omega
    · have h4 : σ (Fin.natAdd n i) = Fin.natAdd n i := hx
      rw [a2] at h4
      have h5 := congrArg Fin.val h4
      rw [Fin.val_natAdd, Fin.val_castAdd] at h5
      have := i.isLt
      omega
  have h6 : Equiv.Perm.sign σ = (-1) ^ n := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one h2, h3, Fintype.card_fin]
    congr 1
    omega
  rw [h1, AlternatingMap.map_perm, h6]
  rcases Nat.even_or_odd n with e | e <;> simp [e.neg_one_pow]

noncomputable def imageEquiv (s : Finset ι) (f : ι → ι) (hf : Set.InjOn f s) : s ≃ s.image f :=
  Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem f a.2⟩) ⟨
    fun a b hab => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val hab)),
    fun ⟨_, hb⟩ => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩⟩

noncomputable def sortPerm (s : Finset ι) (f : ι → ι) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : Equiv.Perm (Fin n) :=
  ((s.orderIsoOfFin hn).toEquiv.trans (imageEquiv s f hf)).trans
    ((s.image f).orderIsoOfFin ((Finset.card_image_of_injOn hf).trans hn)).symm.toEquiv

theorem sortPerm_apply (s : Finset ι) (f : ι → ι) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) (i : Fin n) :
    (s.image f).orderEmbOfFin ((Finset.card_image_of_injOn hf).trans hn) (sortPerm s f hf hn i) =
      f (s.orderEmbOfFin hn i) := by
  let h : (s.image f).card = n := (Finset.card_image_of_injOn hf).trans hn
  change (↑((s.image f).orderIsoOfFin h (((s.image f).orderIsoOfFin h).symm
    (imageEquiv s f hf (s.orderIsoOfFin hn i)))) : ι) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem vs_eq_perm (s : Finset ι) (f : ι → ι) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : vs f s = (Equiv.Perm.sign (sortPerm s f hf hn) : ℤ) := by
  let p := sortPerm s f hf hn
  let e := s.orderEmbOfFin hn
  have hmem (i : Fin n) : e i ∈ s := Finset.orderEmbOfFin_mem s hn i
  have hlt (i j : Fin n) : p i ≤ p j ↔ f (e i) ≤ f (e j) := by
    rw [← sortPerm_apply s f hf hn i, ← sortPerm_apply s f hf hn j]
    exact ((s.image f).orderEmbOfFin _).le_iff_le.symm
  let a := (Equiv.Perm.finPairsLT n).filter (fun x => p x.1 ≤ p x.2)
  have hc : a.card = ((s ×ˢ s).filter fun x => x.1 < x.2 ∧ f x.2 < f x.1).card := by
    apply Finset.card_nbij (fun (x : Σ _ : Fin n, Fin n) => (e x.2, e x.1))
    · rintro ⟨i, j⟩ hx
      have hx' : j < i ∧ p i ≤ p j := by simpa [a, Equiv.Perm.mem_finPairsLT] using hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _, hmem _⟩,
        e.strictMono hx'.1, lt_of_le_of_ne ((hlt i j).mp hx'.2)
          (fun h => hx'.1.ne (e.injective (hf (hmem i) (hmem j) h)).symm)⟩
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      have hi := e.injective (congrArg Prod.snd h)
      have hj := e.injective (congrArg Prod.fst h)
      change i = i' at hi
      change j = j' at hj
      subst i'
      subst j'
      rfl
    · rintro ⟨x, y⟩ hx
      obtain ⟨hh, hxy, hyx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hh
      obtain ⟨i, hi⟩ := (s.orderIsoOfFin hn).surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hn).surjective ⟨y, hy⟩
      have hi' : e i = x := congrArg Subtype.val hi
      have hj' : e j = y := congrArg Subtype.val hj
      refine ⟨⟨j, i⟩, ?_, Prod.ext hi' hj'⟩
      simp only [a, Finset.mem_coe, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      rw [hlt, hi', hj']
      exact ⟨e.lt_iff_lt.mp (hi'.symm ▸ hj'.symm ▸ hxy), hyx.le⟩
  change vs f s = (Equiv.Perm.sign p : ℤ)
  have hsign : Equiv.Perm.sign p =
      ∏ x ∈ Equiv.Perm.finPairsLT n, if p x.1 ≤ p x.2 then (-1 : ℤˣ) else 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma']
    refine Finset.prod_congr (by ext x; simp [Equiv.Perm.mem_finPairsLT]) fun x _ => ?_
    by_cases h : p x.1 ≤ p x.2
    · rw [if_pos h, if_neg (not_lt.mpr h)]
    · rw [if_neg h, if_pos (not_le.mp h)]
  rw [hsign, ← Finset.prod_filter, Finset.prod_const]
  change vs f s = ((-1 : ℤˣ) ^ a.card : ℤ)
  simp [vs, hc]

theorem vs_sq (γ : ι → ι) (s : Finset ι) : vs γ s * vs γ s = 1 := by unfold vs; rw [← mul_pow]; norm_num

theorem sort_left (β : Module.Basis (Fin (n + n)) ℝ U) (γ : ι → ι) {s : Finset ι} (hs : s.card = n) (hγ : Set.InjOn γ s) (b : Fin n → U) :
    β.det (Fin.append (fun i => ρ (γ (s.orderEmbOfFin hs i))) b) = (vs γ s : ℝ) * β.det (Fin.append (srt n ρ (s.image γ)) b) := by
  have hc : (s.image γ).card = n := (Finset.card_image_of_injOn hγ).trans hs
  have h1 : (fun i => ρ (γ (s.orderEmbOfFin hs i))) = srt n ρ (s.image γ) ∘ (sortPerm s γ hγ hs) := by
    funext i
    rw [Function.comp_apply, srt_of ρ hc, Function.comp_apply]
    exact congrArg ρ (sortPerm_apply s γ hγ hs i).symm
  have h2 : (vs γ s : ℤ) = (Equiv.Perm.sign (sortPerm s γ hγ hs) : ℤ) := vs_eq_perm s γ hγ hs
  rw [← detL_apply, h1, AlternatingMap.map_perm, detL_apply, h2]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (sortPerm s γ hγ hs)) with h | h <;> rw [h] <;> simp

theorem sgJ_aut (β : Module.Basis (Fin (n + n)) ℝ U) (g : U →ₗ[ℝ] U) (γ : ι → ι) {s t : Finset ι} (hs : s.card = n) (ht : t.card = n)
    (h1 : Set.InjOn γ s) (h2 : Set.InjOn γ t) (e1 : ∀ v ∈ s, ρ (γ v) = g (ρ v)) (e2 : ∀ v ∈ t, ρ (γ v) = g (ρ v)) :
    sgJ β ρ (s.image γ) (t.image γ) = (SignType.sign (LinearMap.det g) : ℤ) * vs γ s * vs γ t * sgJ β ρ s t := by
  have a1 := sort_left (ρ := ρ) β γ hs h1 (srt n ρ (t.image γ))
  have a2 := sort_left (ρ := ρ) β γ ht h2 (fun i => ρ (γ (s.orderEmbOfFin hs i)))
  have a3 : Fin.append (fun i => ρ (γ (s.orderEmbOfFin hs i))) (fun i => ρ (γ (t.orderEmbOfFin ht i))) =
      g ∘ Fin.append (srt n ρ s) (srt n ρ t) := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [Function.comp_apply, Fin.append_left, Fin.append_left, srt_of ρ hs]; exact e1 _ (s.orderEmbOfFin_mem hs i)
    · rw [Function.comp_apply, Fin.append_right, Fin.append_right, srt_of ρ ht]; exact e2 _ (t.orderEmbOfFin_mem ht i)
  have a4 := det_swap β (fun i => ρ (γ (s.orderEmbOfFin hs i))) (fun i => ρ (γ (t.orderEmbOfFin ht i)))
  have a5 := det_swap β (fun i => ρ (γ (s.orderEmbOfFin hs i))) (srt n ρ (t.image γ))
  rw [a3, Module.Basis.det_comp] at a4
  have hn1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have a6 : LinearMap.det g * β.det (Fin.append (srt n ρ s) (srt n ρ t)) =
      (vs γ t : ℝ) * ((vs γ s : ℝ) * β.det (Fin.append (srt n ρ (s.image γ)) (srt n ρ (t.image γ)))) := by
    rw [← a1]
    rw [a4, a5] at a2
    linear_combination (-1) ^ n * a2 - (LinearMap.det g * β.det (Fin.append (srt n ρ s) (srt n ρ t)) -
      (vs γ t : ℝ) * β.det (Fin.append (fun i => ρ (γ (s.orderEmbOfFin hs i))) (srt n ρ (t.image γ)))) * hn1
  have hs1 := vs_sq γ s
  have ht1 := vs_sq γ t
  have b1 : β.det (Fin.append (srt n ρ (s.image γ)) (srt n ρ (t.image γ))) =
      (vs γ t : ℝ) * ((vs γ s : ℝ) * (LinearMap.det g * β.det (Fin.append (srt n ρ s) (srt n ρ t)))) := by
    have hs2 : (vs γ s : ℝ) * vs γ s = 1 := by exact_mod_cast hs1
    have ht2 : (vs γ t : ℝ) * vs γ t = 1 := by exact_mod_cast ht1
    rw [a6]
    linear_combination (-(β.det (Fin.append (srt n ρ (s.image γ)) (srt n ρ (t.image γ))))) * hs2 -
      ((vs γ s : ℝ) * vs γ s * β.det (Fin.append (srt n ρ (s.image γ)) (srt n ρ (t.image γ)))) * ht2
  have hsv : ∀ (γ' : ι → ι) (r : Finset ι), vs γ' r = 1 ∨ vs γ' r = -1 := fun γ' r => by unfold vs; exact neg_one_pow_eq_or ℤ _
  unfold sgJ
  rw [b1]
  rcases hsv γ s with h | h <;> rcases hsv γ t with h' | h' <;> rw [h, h'] <;>
    simp [sign_mul, Left.sign_neg]

/-- `g_* F = s F g_*`, `s` the sign of `det g`. -/
theorem FF_aut (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (g : U →ₗ[ℝ] U) (γ : ι → ι)
    (hγ : Set.InjOn γ (A1 ∪ A2 : Finset ι)) (hg : ∀ v ∈ A1 ∪ A2, ρ (γ v) = g (ρ v)) (h1 : A1.image γ ⊆ A1) (h2 : A2.image γ ⊆ A2)
    (hΦ : ∀ c ∈ Φ, c.image γ ∈ Φ) (φ φ' : Finset ι → ℤ) (hφ : ∀ t ∈ tp Φ A2 n, φ' (t.image γ) = vs γ t * φ t) :
    ∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ' (s.image γ) = (SignType.sign (LinearMap.det g) : ℤ) * vs γ s * FF β ρ Φ A2 φ s := by
  have hinj : ∀ c ⊆ A1 ∪ A2, ∀ c' ⊆ A1 ∪ A2, c.image γ = c'.image γ → c = c' := by
    have key : ∀ c ⊆ A1 ∪ A2, ∀ c' ⊆ A1 ∪ A2, c.image γ = c'.image γ → c ⊆ c' := by
      intro c hc c' hc' h v hv
      have h3 : γ v ∈ c'.image γ := by rw [← h]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h3
      rwa [← hγ (hc' hw) (hc hv) hwv]
    exact fun c hc c' hc' h => Finset.Subset.antisymm (key c hc c' hc' h) (key c' hc' c hc h.symm)
  have hΦs : Φ.image (fun c => c.image γ) = Φ := Finset.eq_of_subset_of_card_le (fun d hd => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd; exact hΦ c hc) (by
    rw [Finset.card_image_of_injOn (fun c hc c' hc' h => hinj c (H.cov c hc) c' (H.cov c' hc') h)])
  have hΦi : ∀ c ⊆ A1 ∪ A2, (c.image γ ∈ Φ ↔ c ∈ Φ) := fun c hc => ⟨fun h => by
      rw [← hΦs] at h
      obtain ⟨c', hc', h3⟩ := Finset.mem_image.1 h
      rwa [← hinj c' (H.cov c' hc') c hc h3], hΦ c⟩
  have hTm : ∀ t ∈ tp Φ A2 n, t.image γ ∈ tp Φ A2 n := fun t ht => by
    obtain ⟨a, b, c⟩ := mem_tp.1 ht
    refine mem_tp.2 ⟨hΦ t a, (Finset.image_subset_image b).trans h2, ?_⟩
    rw [Finset.card_image_of_injOn (hγ.mono fun x hx => H.cov t a hx), c]
  have hTi : Set.InjOn (fun t : Finset ι => t.image γ) (tp Φ A2 n) := fun t ht t' ht' h =>
    hinj t (H.cov t (mem_tp.1 ht).1) t' (H.cov t' (mem_tp.1 ht').1) h
  have hTs : (tp Φ A2 n).image (fun t => t.image γ) = tp Φ A2 n := Finset.eq_of_subset_of_card_le (fun d hd => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd; exact hTm c hc) (by rw [Finset.card_image_of_injOn hTi])
  intro s hs
  obtain ⟨s1, s2, s3⟩ := mem_tp.1 hs
  unfold FF
  conv_lhs => rw [← hTs]
  rw [Finset.sum_image hTi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨t1, t2, t3⟩ := mem_tp.1 ht
  have hs' := H.cov s s1
  have ht' := H.cov t t1
  have hst : (s.image γ ∪ t.image γ ∈ Φ) ↔ s ∪ t ∈ Φ := by
    rw [← Finset.image_union]; exact hΦi _ (Finset.union_subset hs' ht')
  by_cases h : s ∪ t ∈ Φ
  · rw [if_pos h, if_pos (hst.2 h), hφ t ht, sgJ_aut β g γ s3 t3 (hγ.mono fun x hx => hs' hx) (hγ.mono fun x hx => ht' hx)
      (fun v hv => hg v (hs' hv)) (fun v hv => hg v (ht' hv))]
    linear_combination ((SignType.sign (LinearMap.det g) : ℤ) * vs γ s * sgJ β ρ s t * φ t) * vs_sq γ t
  · rw [if_neg h, if_neg (fun h' => h (hst.1 h')), mul_zero]

end Part6

section Part7

/-- A functional on the kernel of a map into a finite free group extends to the whole group. -/
theorem extend_fun {C D : Type*} [AddCommGroup C] [AddCommGroup D] [Module.Free ℤ D] [Module.Finite ℤ D] (f : C →ₗ[ℤ] D)
    (l : LinearMap.ker f →ₗ[ℤ] ℤ) : ∃ L : C →ₗ[ℤ] ℤ, ∀ x : LinearMap.ker f, L x = l x := by
  have h1 : Module.Free ℤ (LinearMap.range f) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id f.surjective_rangeRestrict
  have hs' : ∀ y, f (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  let p : C →ₗ[ℤ] LinearMap.ker f := LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s.comp f.rangeRestrict) (fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply, hs']; exact sub_self _)
  refine ⟨l.comp p, fun x => ?_⟩
  rw [LinearMap.comp_apply]
  congr 1
  apply Subtype.ext
  have h2 : f.rangeRestrict x.1 = 0 := Subtype.ext x.2
  change x.1 - s (f.rangeRestrict x.1) = x.1
  rw [h2, map_zero, sub_zero]

section Perfect

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]
  {ρ : ι → U} {Φ : Finset (Finset ι)} {n : ℕ} {A1 A2 : Finset ι}

theorem ind_complex (H : TwoClass n ρ Φ A1 A2) (A : Finset ι) : F1.IsComplex (F1.induced Φ A) :=
  ⟨Finset.mem_filter.2 ⟨H.fan.1.1, Finset.empty_subset _⟩, fun s hs t hts => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2 ⟨H.fan.1.2 s h1 t hts, hts.trans h2⟩⟩

theorem isTop_iff (H : TwoClass n ρ Φ A1 A2) (A : Finset ι) (x : Finset ι → ℤ) : IsTop Φ A n x ↔ PC (tp Φ A n) x :=
  bd_iff (ind_complex H A) _ _ (by ring) x

/-- each homomorphism from the group of the top cycles of `X_2` to `ℤ`
is the linking number with one and only one top cycle of `X_1`. -/
theorem lk_perfect (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2)
    (l : LinearMap.ker (F1.bd (F1.induced Φ A2) ((n : ℤ) - 1) ((n : ℤ) - 2)) →ₗ[ℤ] ℤ) :
    ∃ x, IsTop Φ A1 n x ∧ (∀ (z : Finset ι → ℤ) (hz : IsTop Φ A2 n z), lk β ρ Φ A1 A2 x z = l ⟨fun s => z s.1, hz⟩) ∧
      ∀ y, IsTop Φ A1 n y → (∀ (z : Finset ι → ℤ) (hz : IsTop Φ A2 n z), lk β ρ Φ A1 A2 y z = l ⟨fun s => z s.1, hz⟩) →
        ∀ s ∈ tp Φ A1 n, y s = x s := by
  obtain ⟨L, hL⟩ := extend_fun _ l
  let φ : Finset ι → ℤ := fun s => if h : s ∈ tp Φ A2 n then
    (-1) ^ n * L (fun j => if (⟨s, h⟩ : F1.faces (F1.induced Φ A2) ((n : ℤ) - 1)) = j then 1 else 0) else 0
  have h1 : ∀ z : Finset ι → ℤ, L (fun s => z s.1) = (-1) ^ n * ∑ t ∈ tp Φ A2 n, φ t * z t := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ L, Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_coe_sort (tp Φ A2 n) (fun t => (-1) ^ n * (φ t * z t)))
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : φ s.1 = (-1) ^ n * L (fun j => if s = j then 1 else 0) := dif_pos s.2
    have h3 : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [h2, smul_eq_mul]
    linear_combination (-(z s.1 * L (fun j => if s = j then 1 else 0))) * h3
  have h4 : ∀ (z : Finset ι → ℤ) (hz : IsTop Φ A2 n z), lk β ρ Φ A1 A2 (FF β ρ Φ A2 φ) z = l ⟨fun s => z s.1, hz⟩ := fun z hz => by
    rw [lk_F hn β H φ ((isTop_iff H A2 z).1 hz), ← hL, ← h1]
  refine ⟨FF β ρ Φ A2 φ, (isTop_iff H A1 _).2 (FF_cycle hn β H φ), h4, fun y hy hyl s hs => ?_⟩
  have h5 := lk_ext hn β H ((isTop_iff H A1 y).1 hy) (FF_cycle hn β H φ) 1 (fun z hz => by
    rw [one_mul, hyl z ((isTop_iff H A2 z).2 hz), h4 z ((isTop_iff H A2 z).2 hz)]) s hs
  rw [h5, one_mul]

end Perfect

section Duality

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] [Fintype ι]
  {ρ : ι → U} {Φ : Finset (Finset ι)} {n : ℕ} {A1 A2 : Finset ι}

/-- By Alexander duality in the sphere of the fan, `X_2` has no reduced homology below its top dimension in the degree `n - 2`. -/
theorem hom_zero (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) :
    Subsingleton (F1.homology (F1.induced Φ A2) ((n : ℤ) - 2)) := by
  have hfin : Module.Finite ℝ U := Module.Finite.of_basis β
  have hsph := F75.fanSphere U ι ⊤ ρ Φ H.fan
  obtain ⟨e⟩ := F1.alexander_duality Φ _ hsph A2 ((n : ℤ) - 2)
  have hd : (((Module.finrank ℝ (⊤ : Submodule ℝ U) : ℕ) : ℤ) - 1) - 1 - ((n : ℤ) - 2) = n := by
    rw [finrank_top, Module.finrank_eq_card_basis β, Fintype.card_fin]; push_cast; ring
  rw [hd] at e
  have hempty : IsEmpty (F1.faces (F1.induced Φ A2ᶜ) (n : ℤ)) := ⟨fun ⟨s, hs⟩ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨d, hdg⟩ := exists_gen β ρ (A1 ∪ A2)
    obtain ⟨c, hc, hsc, hcc, -⟩ := into_exists β H.fan H.cov h3 hdg
    have h5 : s ⊆ c ∩ A1 := fun v hv => Finset.mem_inter.2 ⟨hsc hv, (Finset.mem_union.1 (H.cov s h3 hv)).resolve_right
      (Finset.mem_compl.1 (h4 hv))⟩
    have h6 := Finset.card_le_card h5
    rw [(H.facet β hc hcc).1] at h6
    omega⟩
  have h7 : Subsingleton (F1.Cochains (F1.induced Φ A2ᶜ) (n : ℤ)) := by
    refine ⟨fun a b => LinearMap.ext fun x => ?_⟩
    have : x = 0 := funext fun s => (hempty.false s).elim
    rw [this, map_zero, map_zero]
  have h8 : Subsingleton (F1.cohomology (F1.induced Φ A2ᶜ) (n : ℤ)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact congrArg _ (Subtype.ext (h7.elim _ _))
  exact e.toEquiv.subsingleton

/-- A cochain of `X_2` with the pairing zero with each top cycle is a coboundary. -/
theorem cob_of_perp (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ)
    (hφ : ∀ z, PC (tp Φ A2 n) z → ∑ t ∈ tp Φ A2 n, φ t * z t = 0) :
    ∃ η : Finset ι → ℤ, ∀ t ∈ tp Φ A2 n, φ t = ∑ v ∈ t, F1.sign t v * η (t.erase v) := by
  have hΔ := ind_complex H A2
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (n : ℤ) - 2 := ⟨_, rfl⟩
  have hb1 : (n : ℤ) - 1 = b + 1 := by omega
  have hT : tp Φ A2 n = F1.faces (F1.induced Φ A2) (b + 1) := by unfold tp; rw [hb1]
  have hz := hom_zero β H
  rw [← hb] at hz
  rw [hT] at hφ ⊢
  generalize F1.induced Φ A2 = Δ at *
  let D1 := F1.bd Δ (b + 1) b
  let D0 := F1.bd Δ b (b - 1)
  have hDD : ∀ x, D0 (D1 x) = 0 := fun x => by
    apply F1.Bridge.extZ_inj
    rw [F1.Bridge.extZ_bd Δ hΔ b (b - 1) (by ring), F1.Bridge.extZ_bd Δ hΔ (b + 1) b rfl, F1.Chain.gbd_gbd]
  have hex : ∀ y ∈ LinearMap.ker D0, y ∈ LinearMap.range D1 := by
    intro y hy
    have h1 : (Submodule.Quotient.mk (⟨y, hy⟩ : LinearMap.ker (F1.bd Δ b (b - 1))) : F1.homology Δ b) = 0 := hz.elim _ _
    exact (Submodule.Quotient.mk_eq_zero ((LinearMap.range (F1.bd Δ (b + 1) b)).comap (LinearMap.ker (F1.bd Δ b (b - 1))).subtype)).1 h1
  -- the functional of `φ`
  let F : F1.Chains Δ (b + 1) →ₗ[ℤ] ℤ := ∑ t : F1.faces Δ (b + 1), φ t.1 • LinearMap.proj t
  have hF : ∀ x, F x = ∑ t : F1.faces Δ (b + 1), φ t.1 * x t := fun x => by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hF0 : ∀ x, D1 x = 0 → F x = 0 := by
    intro x hx
    let z : Finset ι → ℤ := fun s => if h : s ∈ F1.faces Δ (b + 1) then x ⟨s, h⟩ else 0
    have hzx : (fun s : F1.faces Δ (b + 1) => z s.1) = x := funext fun s => dif_pos s.2
    have h1 := hφ z ((bd_iff hΔ (b + 1) b (by ring) z).1 (by rw [hzx]; exact hx))
    rw [hF, ← h1]
    refine Eq.trans ?_ (Finset.sum_coe_sort (F1.faces Δ (b + 1)) (fun t => φ t * z t))
    exact Finset.sum_congr rfl fun s _ => by rw [← congrFun hzx s]
  have hch : ∀ y : LinearMap.ker D0, ∃ x, D1 x = y.1 := fun y => hex y.1 y.2
  choose pre hpre using hch
  have hFpre : ∀ x (y : LinearMap.ker D0), D1 x = y.1 → F (pre y) = F x := fun x y hxy => by
    have h1 := hF0 (pre y - x) (by rw [map_sub, hpre, hxy, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  let l : LinearMap.ker D0 →ₗ[ℤ] ℤ :=
    { toFun := fun y => F (pre y)
      map_add' := fun y y' => by
        rw [← map_add]; exact hFpre _ _ (by rw [map_add, hpre, hpre]; rfl)
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]; exact hFpre _ _ (by rw [map_smul, hpre]; rfl) }
  obtain ⟨L, hL⟩ := extend_fun D0 l
  let η : Finset ι → ℤ := fun r => if h : r ∈ F1.faces Δ b then L (fun j => if (⟨r, h⟩ : F1.faces Δ b) = j then 1 else 0) else 0
  have hLη : ∀ y : F1.Chains Δ b, L y = ∑ r : F1.faces Δ b, y r * η r.1 := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ L]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : η r.1 = L (fun j => if r = j then 1 else 0) := dif_pos r.2
    rw [h2, smul_eq_mul]
  refine ⟨η, fun t ht => ?_⟩
  let et : F1.Chains Δ (b + 1) := fun j => if j = ⟨t, ht⟩ then 1 else 0
  have h1 : F et = φ t := by
    rw [hF]
    simp only [et, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (⟨t, ht⟩ : F1.faces Δ (b + 1)) (fun j => φ j.1), if_pos (Finset.mem_univ _)]
  have h2 : F et = L (D1 et) := by
    have h3 := hL ⟨D1 et, hDD et⟩
    rw [h3]
    exact (hFpre et ⟨D1 et, hDD et⟩ rfl).symm
  have h4 : ∀ r : F1.faces Δ b, D1 et r = ∑ v ∈ t, if t.erase v = r.1 then F1.sign t v else 0 := by
    intro r
    change (F1.bdMatrix Δ (b + 1) b).mulVec _ r = _
    unfold Matrix.mulVec dotProduct F1.bdMatrix
    simp only [et, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (⟨t, ht⟩ : F1.faces Δ (b + 1)), if_pos (Finset.mem_univ _)]
  rw [← h1, h2, hLη]
  simp only [h4, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h5 : t.erase v ∈ F1.faces Δ b := by
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 ht
    refine Finset.mem_filter.2 ⟨hΔ.2 t h5 _ (Finset.erase_subset _ _), ?_⟩
    have h7 := Finset.card_erase_add_one hv
    omega
  rw [Finset.sum_eq_single_of_mem (⟨t.erase v, h5⟩ : F1.faces Δ b) (Finset.mem_univ _)]
  · rw [if_pos rfl]
  · intro r _ hne
    rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_mul]

theorem PC_cob {T : Finset (Finset ι)} {z : Finset ι → ℤ} (hz : PC T z) (η : Finset ι → ℤ) :
    ∑ t ∈ T, (∑ v ∈ t, F1.sign t v * η (t.erase v)) * z t = 0 := by
  rw [← hz η]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- `F φ = 0` exactly if `φ` is a coboundary of `X_2`. With `FF_onto`: `F` is an isomorphism
`H^(n-1)(X_2; ℤ) → H_(n-1)(X_1; ℤ)`. -/
theorem FF_cob (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ) :
    (∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ s = 0) ↔
      ∃ η : Finset ι → ℤ, ∀ t ∈ tp Φ A2 n, φ t = ∑ v ∈ t, F1.sign t v * η (t.erase v) := by
  rw [FF_ker hn β H φ]
  constructor
  · exact cob_of_perp β H φ
  · rintro ⟨η, hη⟩ z hz
    rw [← PC_cob hz η]
    exact Finset.sum_congr rfl fun t ht => by rw [hη t ht]

end Duality

end Part7

section Part9

variable {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι]
  {ρ : ι → U} {Φ : Finset (Finset ι)} {n m : ℕ} {A1 A2 : Finset ι} {e : Fin m → ι}

/-- The numbers of the names in `s`. -/
def sb (e : Fin m → ι) (s : Finset ι) : Finset (Fin m) := Finset.univ.filter fun i => e i ∈ s

theorem mem_sb {s : Finset ι} {i : Fin m} : i ∈ sb e s ↔ e i ∈ s := by
  unfold sb; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- The faces of the fan, as sets of numbers of names. -/
def res (e : Fin m → ι) (Φ : Finset (Finset ι)) : Finset (Finset (Fin m)) := Finset.univ.filter fun s => s.image e ∈ Φ

theorem mem_res {s : Finset (Fin m)} : s ∈ res e Φ ↔ s.image e ∈ Φ := by
  unfold res; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ s)]

theorem back (hV : ∀ v ∈ A1 ∪ A2, ∃ i, e i = v) {s : Finset ι} (h : s ⊆ A1 ∪ A2) : (sb e s).image e = s := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact mem_sb.1 hw
  · intro hv; obtain ⟨i, rfl⟩ := hV v (h hv); exact ⟨i, mem_sb.2 hv, rfl⟩

theorem sb_image (he : StrictMono e) (s : Finset (Fin m)) : sb e (s.image e) = s := by
  ext i
  rw [mem_sb, Finset.mem_image]
  exact ⟨fun ⟨j, hj, h⟩ => he.injective h ▸ hj, fun h => ⟨i, h, rfl⟩⟩

theorem cone_res (he : StrictMono e) (s : Finset (Fin m)) : F75.coneOf (ρ ∘ e) s = F75.coneOf ρ (s.image e) := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨fun v => ∑ i ∈ s, if e i = v then l i else 0, fun v _ => Finset.sum_nonneg fun i hi => by split_ifs; exacts [hl i hi, le_rfl], ?_⟩
    rw [Finset.sum_image he.injective.injOn]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [Function.comp_apply]
    congr 1
    change l w = ∑ i ∈ s, if e i = e w then l i else 0
    rw [Finset.sum_eq_single w]
    · rw [if_pos rfl]
    · intro b _ hne; rw [if_neg fun h => hne (he.injective h)]
    · intro h; exact absurd hw h
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun v => l (e v), fun v hv => hl _ (Finset.mem_image_of_mem _ hv), Finset.sum_image he.injective.injOn⟩

theorem res_class (he : StrictMono e) (hV : ∀ v ∈ A1 ∪ A2, ∃ i, e i = v) (hV' : ∀ i, e i ∈ A1 ∪ A2) (H : TwoClass n ρ Φ A1 A2) :
    TwoClass n (ρ ∘ e) (res e Φ) (sb e A1) (sb e A2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.fan
  have hfac : ∀ c ∈ F1.facets (res e Φ), c.image e ∈ F1.facets Φ := by
    intro c hc
    simp only [F1.facets, Finset.mem_filter] at hc ⊢
    obtain ⟨hc1, hc2⟩ := hc
    refine ⟨mem_res.1 hc1, fun t ht hct => ?_⟩
    have ht' := back hV (H.cov t ht)
    have h6 := hc2 (sb e t) (mem_res.2 (by rw [ht']; exact ht)) (fun v hv => mem_sb.2 (hct (Finset.mem_image_of_mem _ hv)))
    rw [h6, ht']
  have hcard : ∀ (c : Finset (Fin m)) (A : Finset ι), (c ∩ sb e A).card = (c.image e ∩ A).card := by
    intro c A
    rw [← Finset.card_image_of_injective _ he.injective]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_inter, mem_sb]
    constructor
    · rintro ⟨w, ⟨a, b⟩, rfl⟩
      exact ⟨⟨w, a, rfl⟩, b⟩
    · rintro ⟨⟨w, hw, rfl⟩, hA⟩
      exact ⟨w, ⟨hw, hA⟩, rfl⟩
  refine ⟨⟨⟨mem_res.2 (by rw [Finset.image_empty]; exact h1.1), fun s hs t hts => mem_res.2 (h1.2 _ (mem_res.1 hs) _ (Finset.image_subset_image hts))⟩,
    fun _ _ _ _ => Submodule.mem_top, fun c hc => ?_, fun c hc c' hc' => ?_, fun x hx => ?_⟩, ?_, fun c _ v _ => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have h6 := h3 _ (mem_res.1 hc)
    exact h6.comp (fun v : c => (⟨e v.1, Finset.mem_image_of_mem _ v.2⟩ : (c.image e : Finset ι)))
      fun a b h => Subtype.ext (he.injective (Subtype.mk.inj h))
  · rw [cone_res he, cone_res he, cone_res he, h4 _ (mem_res.1 hc) _ (mem_res.1 hc')]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, b, hb, h⟩
      exact ⟨a, ⟨ha, he.injective h ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, a, hb, rfl⟩
  · obtain ⟨c, hc, hx⟩ := h5 x hx
    exact ⟨sb e c, mem_res.2 (by rw [back hV (H.cov c hc)]; exact hc), by rw [cone_res he, back hV (H.cov c hc)]; exact hx⟩
  · exact Finset.disjoint_left.2 fun v h h' => Finset.disjoint_left.1 H.disj (mem_sb.1 h) (mem_sb.1 h')
  · rcases Finset.mem_union.1 (hV' v) with h | h
    · exact Finset.mem_union_left _ (mem_sb.2 h)
    · exact Finset.mem_union_right _ (mem_sb.2 h)
  · have := hcard c A1
    exact this.trans (H.n1 _ (hfac c hc))
  · have := hcard c A2
    exact this.trans (H.n2 _ (hfac c hc))

theorem tp_res (he : StrictMono e) (hV : ∀ v ∈ A1 ∪ A2, ∃ i, e i = v) (H : TwoClass n ρ Φ A1 A2) {A : Finset ι} (hA : A ⊆ A1 ∪ A2) :
    tp Φ A n = (tp (res e Φ) (sb e A) n).image (fun s => s.image e) := by
  ext c
  rw [Finset.mem_image, mem_tp]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := back hV (h2.trans hA)
    refine ⟨sb e c, mem_tp.2 ⟨mem_res.2 (by rw [h4]; exact h1), fun v hv => mem_sb.2 (h2 (mem_sb.1 hv)), ?_⟩, h4⟩
    rw [← Finset.card_image_of_injective _ he.injective, h4, h3]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_tp.1 hs
    refine ⟨mem_res.1 h1, fun v hv => ?_, by rw [Finset.card_image_of_injective _ he.injective, h3]⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact mem_sb.1 (h2 hw)

theorem sign_val (he : StrictMono e) (s : Finset (Fin m)) (v : Fin m) : F1.sign (s.image e) (e v) = F1.sign s v := by
  unfold F1.sign
  congr 1
  rw [← Finset.card_image_of_injective (s.filter _) he.injective]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, he.lt_iff_lt.1 h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, he h⟩

/-- `F φ = 0` exactly if `φ` is a coboundary of `X_2`. -/
theorem FF_cob' (hn : 1 ≤ n) (β : Module.Basis (Fin (n + n)) ℝ U) (H : TwoClass n ρ Φ A1 A2) (φ : Finset ι → ℤ) :
    (∀ s ∈ tp Φ A1 n, FF β ρ Φ A2 φ s = 0) ↔
      ∃ η : Finset ι → ℤ, ∀ t ∈ tp Φ A2 n, φ t = ∑ v ∈ t, F1.sign t v * η (t.erase v) := by
  rw [FF_ker hn β H φ]
  constructor
  · intro h
    let e : Fin (A1 ∪ A2).card → ι := (A1 ∪ A2).orderEmbOfFin rfl
    have he : StrictMono e := ((A1 ∪ A2).orderEmbOfFin rfl).strictMono
    have hV' : ∀ i, e i ∈ A1 ∪ A2 := fun i => Finset.orderEmbOfFin_mem _ rfl i
    have hV : ∀ v ∈ A1 ∪ A2, ∃ i, e i = v := fun v hv => by
      have h1 := Finset.range_orderEmbOfFin (A1 ∪ A2) rfl
      have h2 : v ∈ Set.range ((A1 ∪ A2).orderEmbOfFin rfl) := by rw [h1]; exact hv
      exact h2
    have H' := res_class he hV hV' H
    have hT := tp_res he hV H (Finset.subset_union_right : A2 ⊆ A1 ∪ A2)
    have hii : Function.Injective (fun s : Finset (Fin (A1 ∪ A2).card) => s.image e) := Finset.image_injective he.injective
    have her : ∀ (s : Finset (Fin (A1 ∪ A2).card)) v, (s.image e).erase (e v) = (s.erase v).image e := fun s v => (Finset.image_erase he.injective s v).symm
    obtain ⟨η, hη⟩ := cob_of_perp β H' (fun s => φ (s.image e)) (fun z hz => by
      have h1 := h (fun s => z (sb e s)) (fun g => by
        rw [hT, Finset.sum_image hii.injOn, ← hz (fun s => g (s.image e))]
        refine Finset.sum_congr rfl fun s _ => ?_
        beta_reduce
        rw [sb_image he, Finset.sum_image he.injective.injOn]
        congr 1
        exact Finset.sum_congr rfl fun v _ => by rw [sign_val he, her])
      rw [hT, Finset.sum_image hii.injOn] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun s _ => by rw [sb_image he])
    refine ⟨fun r => η (sb e r), fun t ht => ?_⟩
    rw [hT] at ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.sum_image he.injective.injOn]
    refine (hη s hs).trans (Finset.sum_congr rfl fun v _ => ?_)
    beta_reduce
    rw [sign_val he, her, sb_image he]
  · rintro ⟨η, hη⟩ z hz
    rw [← hz η]
    exact Finset.sum_congr rfl fun t ht => by rw [hη t ht]; ring

end Part9

section Final

theorem sgJ_pm {U ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] {n : ℕ} (β : Module.Basis (Fin (n + n)) ℝ U) {ρ : ι → U} {s t : Finset ι}
    (h : β.det (Fin.append (srt n ρ s) (srt n ρ t)) ≠ 0) : sgJ β ρ s t = 1 ∨ sgJ β ρ s t = -1 := by
  unfold sgJ
  rcases lt_or_gt_of_ne h with h1 | h1
  · right; rw [sign_neg h1]; rfl
  · left; rw [sign_pos h1]; rfl

/-- Source. A step towards the fan paper, Proposition 9.9: the linking form of two complementary halves of any complete simplicial fan in dimension 2n in which each maximal cone has n rays of each class.
The clauses on a linear map (`G4`) and on the exchange (`G5`) are what part (3) uses.

Hand proof. Let X_1, X_2 be the complexes of the cones with all rays in class 1 or class 2. For a cycle x of X_1, a cycle z of X_2 (both of degree n - 1) and a point q in general position, lk(x, z) is the
signed number of the pairs (s, t) with s in x, t in z such that the cone from q over s meets the open simplex t, weighted with x_s z_t.
Independence of q. Cramer's relation gives, for N + 2 vectors in general position in a space of dimension N, that the alternating sum of the counts of the (N+1)-tuples is 0. Summed over the simplices of the two cycles, all terms
except the two for q and q' cancel, because x and z are cycles. A point in general position exists, because finitely many proper subspaces do not cover the space.
`G1`. Let t be a facet of X_2. The sets s with s + t a facet of the fan are the facets of the link of t; this link is a sphere, all its rays are in class 1, and with the signs e(s, t) of the determinants of (s, t) it is a cycle LK(t).
`G2`. lk(LK(t), z) = (-1)^n z_t: choose q near a point of the open simplex t; the cone of t is met exactly once. By linearity lk(F phi, z) = (-1)^n times the pairing of phi with z, where F phi is the sum of phi(t) LK(t).
`G3`. If lk(x, z) = 0 for all z, then x = 0. This and `G2` show: F is onto the group of the cycles of X_1, F phi = 0 exactly if phi has the pairing 0 with all cycles z, and each homomorphism on the cycles of X_2 is lk(x, -) for exactly one x; it first extends
to a cochain phi, because the group of the cycles is a direct summand, and x = (-1)^n F phi. The second variable follows with `G5`.
`G3K`. By Alexander duality X_2 has no reduced homology in degree n - 2, so a cochain with the pairing 0 with all cycles is a coboundary. The complex is first carried over to a complex on numbers, to use the duality theorem.
`G4`. A linear map g that permutes the rays and keeps both classes and the fan multiplies each determinant by det g, and the sorting of the vertices gives the two re-sorting signs. `G5`. Exchange of the two blocks of n vectors in the determinant, with the
sign of q, gives lk(x, z) = (-1)^n lk(z, x).

Fidelity. The statement is for a general fan, not for K. Homology in degree n - 1 is the group of the cycles, because there are no simplices of dimension n. The clauses of part (3) for K = CPF(W) follow with g = w and with complex conjugation, whose
determinant on V_C is (-1)^n; this last step is not in this theorem. -/
theorem unitProof_LINKG : UNIT_LINKG := by
  intro U ι _ _ _ n hn β ρ Φ A1 A2 H
  refine ⟨⟨exists_gen β ρ _, fun x z hx hz q hq => lk_eq hn β H ((isTop_iff H A1 x).1 hx) ((isTop_iff H A2 z).1 hz) hq⟩, fun t ht => ⟨fun s hst hs => ?_,
    fun s hs hst => sgJ_pm β (det_ne β H hs ht hst), (isTop_iff H A1 _).2 (link_cycle hn β H ht)⟩, fun φ z hz => lk_F hn β H φ ((isTop_iff H A2 z).1 hz),
    ⟨fun φ => (isTop_iff H A1 _).2 (FF_cycle hn β H φ), fun x hx => FF_onto hn β H ((isTop_iff H A1 x).1 hx), fun φ => ?_, lk_perfect hn β H, fun l => ?_⟩,
    fun φ => FF_cob' hn β H φ, fun g γ h1 h2 h3 h4 h5 φ φ' h6 => FF_aut β H g γ h1 h2 h3 h4 h5 φ φ' h6,
    fun x z hx hz => lk_swap hn β H ((isTop_iff H A1 x).1 hx) ((isTop_iff H A2 z).1 hz)⟩
  · obtain ⟨d, hd⟩ := exists_gen β ρ (A1 ∪ A2)
    obtain ⟨c, hc, hsc, hcc, -⟩ := into_exists β H.fan H.cov hs hd
    obtain ⟨-, t2, t3⟩ := mem_tp.1 ht
    have h1 : t = c ∩ A2 := Finset.eq_of_subset_of_card_le (Finset.subset_inter (Finset.union_subset_right hsc) t2) (by rw [(H.facet β hc hcc).2, t3])
    intro v hv
    refine (Finset.mem_union.1 (H.cov _ hs (Finset.mem_union_left _ hv))).resolve_right fun h2 => ?_
    refine Finset.disjoint_left.1 hst hv ?_
    rw [h1]; exact Finset.mem_inter.2 ⟨hsc (Finset.mem_union_left _ hv), h2⟩
  · rw [FF_ker hn β H φ]
    exact ⟨fun h z hz => h z ((isTop_iff H A2 z).1 hz), fun h z hz => h z ((isTop_iff H A2 z).2 hz)⟩
  · obtain ⟨z, h1, h2, h3⟩ := lk_perfect hn β H.symm (((-1 : ℤ) ^ n) • l)
    have hu : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsw : ∀ x y, IsTop Φ A1 n x → IsTop Φ A2 n y → lk β ρ Φ A1 A2 x y = (-1) ^ n * lk β ρ Φ A2 A1 y x := fun x y hx hy =>
      lk_swap hn β H ((isTop_iff H A1 x).1 hx) ((isTop_iff H A2 y).1 hy)
    refine ⟨z, h1, fun x hx => ?_, fun y hy hyl => h3 y hy fun x hx => ?_⟩
    · rw [hsw x z hx h1, h2 x hx, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hu, one_mul]
    · rw [LinearMap.smul_apply, smul_eq_mul, ← hyl x hx, hsw x y hx hy, ← mul_assoc, hu, one_mul]

theorem plant_G2 (U ι : Type) [AddCommGroup U] [Module ℝ U] [LinearOrder ι] (n : ℕ) (hn : Odd n) (β : Module.Basis (Fin (n + n)) ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) (A1 A2 : Finset ι) (H : TwoClass n ρ Φ A1 A2) :
    ¬ ∀ φ z, IsTop Φ A2 n z → lk β ρ Φ A1 A2 (FF β ρ Φ A2 φ) z = ∑ t ∈ tp Φ A2 n, φ t * z t := by
  intro h
  have hn1 : 1 ≤ n := hn.pos
  obtain ⟨d, hd⟩ := exists_gen β ρ (A1 ∪ A2)
  obtain ⟨c, hc, -, hcc, -⟩ := into_exists β H.fan H.cov H.fan.1.1 hd
  obtain ⟨h1, h2⟩ := H.facet β hc hcc
  have hs : c ∩ A1 ∈ tp Φ A1 n := mem_tp.2 ⟨H.fan.1.2 _ hc _ Finset.inter_subset_left, Finset.inter_subset_right, h1⟩
  have ht : c ∩ A2 ∈ tp Φ A2 n := mem_tp.2 ⟨H.fan.1.2 _ hc _ Finset.inter_subset_left, Finset.inter_subset_right, h2⟩
  have hu : c ∩ A2 ∪ c ∩ A1 = c := by
    rw [← Finset.inter_union_distrib_left, Finset.union_comm]; exact Finset.inter_eq_left.2 (H.cov c hc)
  have hz := link_cycle hn1 β H.symm hs
  have h3 := h (fun t => if t = c ∩ A2 then 1 else 0) _ ((isTop_iff H A2 _).2 hz)
  rw [lk_F hn1 β H _ hz, hn.neg_one_pow] at h3
  simp only [ite_mul, one_mul, zero_mul] at h3
  rw [Finset.sum_ite_eq' (tp Φ A2 n) (c ∩ A2), if_pos ht, hu, if_pos hc] at h3
  rcases sgJ_pm β (det_ne β H.symm ht hs (by rw [hu]; exact hc)) with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3

end Final

end LINKG
