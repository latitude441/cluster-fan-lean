/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.StepsL3s.Shfin
public import Library.Base002.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace REDJ

open F1 F2 SHL

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

/-- The vertex map of a join that acts as `T` on the first factor and as `T'` on the second:
`T ⊔ T'` on the lexicographic sum `V ⊕ₗ V'`. -/
def sumMap {V V' : Type*} (T : V → V) (T' : V' → V') : V ⊕ₗ V' → V ⊕ₗ V' :=
  fun z => toLex (Sum.map T T' (ofLex z))

/-- An atom of a factor as a set of vertices of the join: an atom `a` of the first factor goes to the
face `a ⊔ ∅`, an atom `b` of the second factor to `∅ ⊔ b`. -/
def atomIn {V V' : Type*} [LinearOrder V] [LinearOrder V'] :
    F16.AtomOf V ⊕ₗ F16.AtomOf V' → F16.AtomOf (V ⊕ₗ V') :=
  fun z => Sum.elim (fun a => ⟨joinFace a.val ∅⟩) (fun b => ⟨joinFace ∅ b.val⟩) (ofLex z)

/--  For complexes `Y` (on `V`) and `Z` (on `V'`) that contain the
empty face and vertex maps `T`, `T'`, the orbit complex of `T ⊔ T'` on the join `Y * Z` is the join of
the orbit complexes of `T` on `Y` and of `T'` on `Z`, each atom of a factor read as a face of the join
(`atomIn`). -/
def ORBJ_A.{u, v} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (V' : Type v) [LinearOrder V'] (Y : Finset (Finset V)) (Z : Finset (Finset V'))
    (T : V → V) (T' : V' → V'), ∅ ∈ Y → ∅ ∈ Z →
      F16.orbitC (join Y Z) (sumMap T T') =
        (join (F16.orbitC Y T) (F16.orbitC Z T')).image (Finset.image atomIn)

/-- (B) If the two orbit complexes are pure and shellable, so is the orbit complex of `T ⊔ T'` on `Y * Z`;
its dimension is the sum of their dimensions plus one, and it is Cohen-Macaulay over `ℤ`. -/
def ORBJ_B.{u, v} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (V' : Type v) [LinearOrder V'] (Y : Finset (Finset V)) (Z : Finset (Finset V'))
    (T : V → V) (T' : V' → V'), ∅ ∈ Y → ∅ ∈ Z →
      Shellable (F16.orbitC Y T) → Shellable (F16.orbitC Z T') →
        Shellable (F16.orbitC (join Y Z) (sumMap T T')) ∧
        dim (F16.orbitC (join Y Z) (sumMap T T')) = dim (F16.orbitC Y T) + dim (F16.orbitC Z T') + 1 ∧
        IsCM (F16.orbitC (join Y Z) (sumMap T T'))

/--  `Red V o Y T` says: `Y` (a complex on the linearly ordered type `(V, o)`) with the
vertex map `T` is CPF of a finite product of finite irreducible coloured Coxeter systems, written as the
iterated join of their complexes `CPF(W_i)`, with `T` acting on the vertices of `CPF(W_i)` as `F_i ∘ w_i`
(`F_i ∈ {S, SR}` and `w_i ∈ W_i` chosen for each factor independently).
`base`: one factor, `(CPF(W), F ∘ w)` (the library's `cpf` and `Tmap`), `W` finite irreducible.
`join`: from two such data `(Y, T)` and `(Z, T')`, the join `Y * Z` with `T ⊔ T'`. -/
inductive Red : (V : Type) → LinearOrder V → Finset (Finset V) → (V → V) → Prop
  | base (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
      (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (F : F16.Refl) (w : W) :
      Red (F16.CPFVtx B) (F16.CPFVtx.linearOrder B) (F16.cpf cs χ) (F16.Tmap χ F w)
  | join (V V' : Type) (o : LinearOrder V) (o' : LinearOrder V') (Y : Finset (Finset V)) (Z : Finset (Finset V'))
      (T : V → V) (T' : V' → V') :
      Red V o Y T → Red V' o' Z T' →
      Red (V ⊕ₗ V') (@Sum.Lex.linearOrder V V' o o') (@join V V' o o' Y Z) (sumMap T T')

/-- for every reducible datum
`(Y, T)`, the orbit complex `K = O_T(Y)` is pure and shellable, and Cohen-Macaulay over `ℤ`. -/
def RED_MAIN : Prop :=
  ∀ (V : Type) (o : LinearOrder V) (Y : Finset (Finset V)) (T : V → V), Red V o Y T →
    letI := o; Shellable (F16.orbitC Y T) ∧ IsCM (F16.orbitC Y T)

def UNIT_REDJ.{u, v} : Prop := ORBJ_A.{u, v} ∧ ORBJ_B.{u, v} ∧ RED_MAIN

end REDJ

namespace HXREDJSJ

open F1 F2 SHL

section Faces

set_option linter.unusedSectionVars false

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem mem_inl (s : Finset V) (t : Finset V') (x : V) :
    toLex (Sum.inl x : V ⊕ V') ∈ joinFace s t ↔ x ∈ s := by
  simp [joinFace]

theorem mem_inr (s : Finset V) (t : Finset V') (y : V') :
    toLex (Sum.inr y : V ⊕ V') ∈ joinFace s t ↔ y ∈ t := by
  simp [joinFace]

theorem lex_cases (z : V ⊕ₗ V') : (∃ x : V, z = toLex (Sum.inl x)) ∨ ∃ y : V', z = toLex (Sum.inr y) := by
  obtain ⟨z, rfl⟩ := toLex.surjective z
  rcases z with x | y
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem joinFace_subset_iff (s s' : Finset V) (t t' : Finset V') :
    joinFace s t ⊆ joinFace s' t' ↔ s ⊆ s' ∧ t ⊆ t' := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact (mem_inl s' t' x).1 (h ((mem_inl s t x).2 hx))
    · exact (mem_inr s' t' y).1 (h ((mem_inr s t y).2 hy))
  · rintro ⟨hs, ht⟩ z hz
    rcases lex_cases z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (mem_inl _ _ x).2 (hs ((mem_inl _ _ x).1 hz))
    · exact (mem_inr _ _ y).2 (ht ((mem_inr _ _ y).1 hz))

theorem joinFace_inj {s s' : Finset V} {t t' : Finset V'} (h : joinFace s t = joinFace s' t') : s = s' ∧ t = t' := by
  have h1 := (joinFace_subset_iff s s' t t').1 h.le
  have h2 := (joinFace_subset_iff s' s t' t).1 h.ge
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

theorem joinFace_inter [DecidableEq (V ⊕ₗ V')] (s s' : Finset V) (t t' : Finset V') :
    joinFace s t ∩ joinFace s' t' = joinFace (s ∩ s') (t ∩ t') := by
  ext z
  rcases lex_cases z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · simp only [Finset.mem_inter, mem_inl]
  · simp only [Finset.mem_inter, mem_inr]

theorem joinFace_erase_inl [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (x : V) :
    (joinFace s t).erase (toLex (Sum.inl x)) = joinFace (s.erase x) t := by
  ext z
  rcases lex_cases z with ⟨x', rfl⟩ | ⟨y, rfl⟩
  · simp only [Finset.mem_erase, mem_inl, ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
  · simp only [Finset.mem_erase, mem_inr, ne_eq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, not_false_eq_true,
      true_and]

theorem joinFace_erase_inr [DecidableEq (V ⊕ₗ V')] (s : Finset V) (t : Finset V') (y : V') :
    (joinFace s t).erase (toLex (Sum.inr y)) = joinFace s (t.erase y) := by
  ext z
  rcases lex_cases z with ⟨x, rfl⟩ | ⟨y', rfl⟩
  · simp only [Finset.mem_erase, mem_inl, ne_eq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, not_false_eq_true,
      true_and]
  · simp only [Finset.mem_erase, mem_inr, ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]

theorem card_joinFace (s : Finset V) (t : Finset V') : (joinFace s t).card = s.card + t.card := by
  simp [joinFace, Finset.card_disjSum]

/-- A subset of a join face is itself a join face. -/
theorem sub_joinFace {S : Finset (V ⊕ₗ V')} {A : Finset V} {B : Finset V'} (h : S ⊆ joinFace A B) :
    ∃ s ⊆ A, ∃ t ⊆ B, S = joinFace s t := by
  classical
  refine ⟨A.filter (fun x => toLex (Sum.inl x : V ⊕ V') ∈ S), Finset.filter_subset _ _,
    B.filter (fun y => toLex (Sum.inr y : V ⊕ V') ∈ S), Finset.filter_subset _ _, ?_⟩
  ext z
  rcases lex_cases z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [mem_inl, Finset.mem_filter]
    exact ⟨fun hz => ⟨(mem_inl A B x).1 (h hz), hz⟩, fun hz => hz.2⟩
  · rw [mem_inr, Finset.mem_filter]
    exact ⟨fun hz => ⟨(mem_inr A B y).1 (h hz), hz⟩, fun hz => hz.2⟩

theorem mem_join (K : Finset (Finset V)) (L : Finset (Finset V')) (S : Finset (V ⊕ₗ V')) :
    S ∈ join K L ↔ ∃ s ∈ K, ∃ t ∈ L, S = joinFace s t := by
  simp only [join, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
    exact ⟨s, hs, t, ht, rfl⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨s, t, ⟨hs, ht⟩, rfl⟩

end Faces

/-- The dimension from a cover: every face has at most `m` vertices and some face has `m`. -/
theorem dim_eq_of {W : Type*} [LinearOrder W] (Δ : Finset (Finset W)) (m : ℕ) (h1 : ∀ S ∈ Δ, S.card ≤ m)
    (h2 : ∃ S ∈ Δ, S.card = m) : dim Δ = (m : ℤ) - 1 := by
  obtain ⟨S, hS, hc⟩ := h2
  have : Δ.sup Finset.card = m := le_antisymm (Finset.sup_le h1) (hc ▸ Finset.le_sup hS)
  simp [dim, this]

/-- The facets of a shelling have `dim + 1` vertices, and every face has at most that many. -/
theorem card_le_of_shelling {W : Type*} [LinearOrder W] {K : Finset (Finset W)} {N : ℕ} {F : ℕ → Finset W}
    (h : IsShelling K N F) (S : Finset W) (hS : S ∈ K) : (S.card : ℤ) ≤ dim K + 1 := by
  obtain ⟨i, hi, hSi⟩ := (h.2.1 S).1 hS
  rw [← h.2.2.1 i hi]
  exact_mod_cast Finset.card_le_card hSi

/-- Indices: `j + M * i` for `i < N`, `j < M`. -/
theorem idx_div {M i j : ℕ} (hj : j < M) : (j + M * i) / M = i := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hj
  rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hj, zero_add]

theorem idx_mod {M i j : ℕ} (hj : j < M) : (j + M * i) % M = j := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem idx_lt {N M i j : ℕ} (hi : i < N) (hj : j < M) : j + M * i < N * M := by
  have : M * i + M ≤ M * N := by
    calc M * i + M = M * (i + 1) := by ring
      _ ≤ M * N := Nat.mul_le_mul_left _ hi
  calc j + M * i < M + M * i := by omega
    _ ≤ N * M := by rw [Nat.mul_comm N M]; omega

theorem idx_split {M n : ℕ} : n % M + M * (n / M) = n := Nat.mod_add_div n M

theorem idx_order {M n n' : ℕ} (_hM : 0 < M) (h : n < n') :
    n / M < n' / M ∨ (n / M = n' / M ∧ n % M < n' % M) := by
  have hle : n / M ≤ n' / M := Nat.div_le_div_right (le_of_lt h)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have e1 : n % M + M * (n / M) = n := idx_split
    have e2 : n' % M + M * (n' / M) = n' := idx_split
    rw [heq] at e1
    omega

theorem div_lt_of {N M n : ℕ} (h : n < N * M) : n / M < N := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at h
    · exact h0
  exact (Nat.div_lt_iff_lt_mul hM).2 h

theorem mod_lt_of {N M n : ℕ} (h : n < N * M) : n % M < M := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at h
    · exact h0
  exact Nat.mod_lt _ hM

section Main

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The lexicographic shelling of the join: facet number `j + M * i` is `F i ⊔ G j`. -/
theorem join_shelling {K : Finset (Finset V)} {L : Finset (Finset V')} {N M : ℕ} {F : ℕ → Finset V}
    {G : ℕ → Finset V'} (hK : IsShelling K N F) (hL : IsShelling L M G) :
    IsShelling (join K L) (N * M) (fun n => joinFace (F (n / M)) (G (n % M))) ∧
      dim (join K L) = dim K + dim L + 1 := by
  obtain ⟨hN, hKm, hKc, hKs⟩ := hK
  obtain ⟨hM, hLm, hLc, hLs⟩ := hL
  set H : ℕ → Finset (V ⊕ₗ V') := fun n => joinFace (F (n / M)) (G (n % M)) with hH
  -- membership
  have hmem : ∀ S, S ∈ join K L ↔ ∃ n < N * M, S ⊆ H n := by
    intro S
    rw [mem_join]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      obtain ⟨i, hi, hsi⟩ := (hKm s).1 hs
      obtain ⟨j, hj, htj⟩ := (hLm t).1 ht
      refine ⟨j + M * i, idx_lt hi hj, ?_⟩
      simp only [hH, idx_div hj, idx_mod hj]
      exact (joinFace_subset_iff _ _ _ _).2 ⟨hsi, htj⟩
    · rintro ⟨n, hn, hS⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := sub_joinFace hS
      exact ⟨s, (hKm s).2 ⟨n / M, div_lt_of hn, hs⟩, t, (hLm t).2 ⟨n % M, mod_lt_of hn, ht⟩, rfl⟩
  -- the number of vertices of every facet
  have hcardH : ∀ n < N * M, ((H n).card : ℤ) = (dim K + 1) + (dim L + 1) := by
    intro n hn
    simp only [hH, card_joinFace]
    push_cast
    rw [hKc _ (div_lt_of hn), hLc _ (mod_lt_of hn)]
  have hNM : 0 < N * M := Nat.mul_pos hN hM
  -- the dimension of the join
  have hdK : 0 ≤ dim K + 1 := by rw [← hKc 0 hN]; exact Int.natCast_nonneg _
  have hdL : 0 ≤ dim L + 1 := by rw [← hLc 0 hM]; exact Int.natCast_nonneg _
  have hdim : dim (join K L) = dim K + dim L + 1 := by
    have h0 := hcardH 0 hNM
    have key := dim_eq_of (join K L) (H 0).card
      (by
        intro S hS
        obtain ⟨n, hn, hSn⟩ := (hmem S).1 hS
        have := Finset.card_le_card hSn
        have e := hcardH n hn
        rw [← h0] at e
        exact_mod_cast (this.trans (le_of_eq (by exact_mod_cast e))))
      ⟨H 0, (hmem _).2 ⟨0, hNM, le_refl _⟩, rfl⟩
    rw [key, h0]; ring
  refine ⟨⟨hNM, hmem, fun n hn => by rw [hcardH n hn, hdim]; ring, ?_⟩, hdim⟩
  intro n n' hnn' hn'
  have hn : n < N * M := lt_trans hnn' hn'
  have hi : n / M < N := div_lt_of hn
  have hi' : n' / M < N := div_lt_of hn'
  have hj : n % M < M := mod_lt_of hn
  have hj' : n' % M < M := mod_lt_of hn'
  rcases idx_order hM hnn' with hlt | ⟨heq, hlt⟩
  · -- the K-index goes up: use the shelling of K
    obtain ⟨hne, k, hk, hsub, x, hx, hkx⟩ := hKs _ _ hlt hi'
    refine ⟨fun e => hne (joinFace_inj e).1, n' % M + M * k, ?_, ?_⟩
    · have : n' % M + M * k < n' % M + M * (n' / M) := by
        have := Nat.mul_lt_mul_of_pos_left hk (lt_of_le_of_lt (Nat.zero_le _) hj')
        omega
      rw [idx_split] at this
      exact this
    · simp only [hH, idx_div hj', idx_mod hj']
      refine ⟨?_, toLex (Sum.inl x), (mem_inl _ _ x).2 hx, ?_⟩
      · rw [joinFace_inter, joinFace_subset_iff]
        exact ⟨hsub, Finset.inter_subset_right⟩
      · rw [joinFace_inter, hkx, Finset.inter_self, joinFace_erase_inl]
  · -- the same K-index, the L-index goes up: use the shelling of L
    obtain ⟨hne, l, hl, hsub, y, hy, hly⟩ := hLs _ _ hlt hj'
    refine ⟨fun e => hne (joinFace_inj e).2, l + M * (n' / M), ?_, ?_⟩
    · have : l + M * (n' / M) < n' % M + M * (n' / M) := by omega
      rw [idx_split] at this
      exact this
    · have hl' : l < M := lt_trans hl hj'
      simp only [hH, idx_div hl', idx_mod hl']
      refine ⟨?_, toLex (Sum.inr y), (mem_inr _ _ y).2 hy, ?_⟩
      · rw [joinFace_inter, joinFace_subset_iff, heq]
        exact ⟨Finset.inter_subset_right, hsub⟩
      · rw [joinFace_inter, hly, Finset.inter_self, joinFace_erase_inr]

end Main

end HXREDJSJ

namespace HXREDJAux

open F1 F2 SHL REDJ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

set_option linter.unusedSectionVars false

section Faces

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem mem_inl' (s : Finset V) (t : Finset V') (x : V) :
    toLex (Sum.inl x : V ⊕ V') ∈ joinFace s t ↔ x ∈ s := by
  simp [joinFace]

theorem mem_inr' (s : Finset V) (t : Finset V') (y : V') :
    toLex (Sum.inr y : V ⊕ V') ∈ joinFace s t ↔ y ∈ t := by
  simp [joinFace]

theorem lex_cases' (z : V ⊕ₗ V') : (∃ x : V, z = toLex (Sum.inl x)) ∨ ∃ y : V', z = toLex (Sum.inr y) := by
  obtain ⟨z, rfl⟩ := toLex.surjective z
  rcases z with x | y
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

theorem jf_subset_iff (s s' : Finset V) (t t' : Finset V') :
    joinFace s t ⊆ joinFace s' t' ↔ s ⊆ s' ∧ t ⊆ t' := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · exact (mem_inl' s' t' x).1 (h ((mem_inl' s t x).2 hx))
    · exact (mem_inr' s' t' y).1 (h ((mem_inr' s t y).2 hy))
  · rintro ⟨hs, ht⟩ z hz
    rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (mem_inl' _ _ x).2 (hs ((mem_inl' _ _ x).1 hz))
    · exact (mem_inr' _ _ y).2 (ht ((mem_inr' _ _ y).1 hz))

theorem jf_inj {s s' : Finset V} {t t' : Finset V'} (h : joinFace s t = joinFace s' t') : s = s' ∧ t = t' := by
  have h1 := (jf_subset_iff s s' t t').1 h.le
  have h2 := (jf_subset_iff s' s t' t).1 h.ge
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

theorem sub_jf {S : Finset (V ⊕ₗ V')} {A : Finset V} {B : Finset V'} (h : S ⊆ joinFace A B) :
    ∃ s ⊆ A, ∃ t ⊆ B, S = joinFace s t := by
  classical
  refine ⟨A.filter (fun x => toLex (Sum.inl x : V ⊕ V') ∈ S), Finset.filter_subset _ _,
    B.filter (fun y => toLex (Sum.inr y : V ⊕ V') ∈ S), Finset.filter_subset _ _, ?_⟩
  ext z
  rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [mem_inl', Finset.mem_filter]
    exact ⟨fun hz => ⟨(mem_inl' A B x).1 (h hz), hz⟩, fun hz => hz.2⟩
  · rw [mem_inr', Finset.mem_filter]
    exact ⟨fun hz => ⟨(mem_inr' A B y).1 (h hz), hz⟩, fun hz => hz.2⟩

theorem mem_jn (K : Finset (Finset V)) (L : Finset (Finset V')) (S : Finset (V ⊕ₗ V')) :
    S ∈ join K L ↔ ∃ s ∈ K, ∃ t ∈ L, S = joinFace s t := by
  simp only [join, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨s, t, ⟨hs, ht⟩, rfl⟩
    exact ⟨s, hs, t, ht, rfl⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨s, t, ⟨hs, ht⟩, rfl⟩

theorem jf_empty : joinFace (∅ : Finset V) (∅ : Finset V') = ∅ := by
  ext z
  rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · simp [mem_inl']
  · simp [mem_inr']

theorem jf_nonempty (s : Finset V) (t : Finset V') :
    (joinFace s t).Nonempty ↔ s.Nonempty ∨ t.Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, (mem_inl' _ _ _).1 hz⟩
    · exact Or.inr ⟨y, (mem_inr' _ _ _).1 hz⟩
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨_, (mem_inl' s t x).2 hx⟩
    · exact ⟨_, (mem_inr' s t y).2 hy⟩

theorem image_jf (T : V → V) (T' : V' → V') (s : Finset V) (t : Finset V') :
    (joinFace s t).image (sumMap T T') = joinFace (s.image T) (t.image T') := by
  ext z
  rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [mem_inl', Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨z', hz', he⟩
      rcases lex_cases' z' with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · refine ⟨x', (mem_inl' _ _ _).1 hz', ?_⟩
        simpa [sumMap] using he
      · simp [sumMap] at he
    · rintro ⟨x', hx', rfl⟩
      exact ⟨toLex (Sum.inl x'), (mem_inl' _ _ _).2 hx', rfl⟩
  · rw [mem_inr', Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨z', hz', he⟩
      rcases lex_cases' z' with ⟨x', rfl⟩ | ⟨y', rfl⟩
      · simp [sumMap] at he
      · refine ⟨y', (mem_inr' _ _ _).1 hz', ?_⟩
        simpa [sumMap] using he
    · rintro ⟨y', hy', rfl⟩
      exact ⟨toLex (Sum.inr y'), (mem_inr' _ _ _).2 hy', rfl⟩

theorem inv_jf (T : V → V) (T' : V' → V') (s : Finset V) (t : Finset V') :
    (joinFace s t).image (sumMap T T') = joinFace s t ↔ s.image T = s ∧ t.image T' = t := by
  rw [image_jf]
  constructor
  · exact fun h => jf_inj h
  · rintro ⟨h1, h2⟩; rw [h1, h2]

end Faces

section Atoms

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- The atoms of `T ⊔ T'` on `Y * Z` are the faces `a ⊔ ∅`, `a` an atom of `T` on `Y`, and `∅ ⊔ b`, `b` an
atom of `T'` on `Z`. -/
theorem mem_atoms_join (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V')
    (hY : ∅ ∈ Y) (hZ : ∅ ∈ Z) (S : Finset (V ⊕ₗ V')) :
    S ∈ F16.atoms (join Y Z) (sumMap T T') ↔
      (∃ a ∈ F16.atoms Y T, S = joinFace a ∅) ∨ (∃ b ∈ F16.atoms Z T', S = joinFace ∅ b) := by
  simp only [F16.atoms, Finset.mem_filter]
  constructor
  · rintro ⟨hS, hne, hinv, hmin⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := (mem_jn Y Z _).1 hS
    obtain ⟨hsi, hti⟩ := (inv_jf T T' s t).1 hinv
    rcases (jf_nonempty s t).1 hne with hsne | htne
    · -- the first factor carries the atom
      have hs0 : joinFace s ∅ = joinFace s t := hmin _ ((mem_jn Y Z _).2 ⟨s, hs, ∅, hZ, rfl⟩)
        ((jf_subset_iff _ _ _ _).2 ⟨le_rfl, Finset.empty_subset _⟩) ((jf_nonempty _ _).2 (Or.inl hsne))
        ((inv_jf T T' _ _).2 ⟨hsi, by simp⟩)
      have ht0 : t = ∅ := ((jf_inj hs0).2).symm
      subst ht0
      refine Or.inl ⟨s, ⟨hs, hsne, hsi, fun u hu hus hune huinv => ?_⟩, rfl⟩
      have := hmin _ ((mem_jn Y Z _).2 ⟨u, hu, ∅, hZ, rfl⟩)
        ((jf_subset_iff _ _ _ _).2 ⟨hus, le_rfl⟩) ((jf_nonempty _ _).2 (Or.inl hune))
        ((inv_jf T T' _ _).2 ⟨huinv, by simp⟩)
      exact (jf_inj this).1
    · have ht0 : joinFace ∅ t = joinFace s t := hmin _ ((mem_jn Y Z _).2 ⟨∅, hY, t, ht, rfl⟩)
        ((jf_subset_iff _ _ _ _).2 ⟨Finset.empty_subset _, le_rfl⟩) ((jf_nonempty _ _).2 (Or.inr htne))
        ((inv_jf T T' _ _).2 ⟨by simp, hti⟩)
      have hs0 : s = ∅ := ((jf_inj ht0).1).symm
      subst hs0
      refine Or.inr ⟨t, ⟨ht, htne, hti, fun u hu hut hune huinv => ?_⟩, rfl⟩
      have := hmin _ ((mem_jn Y Z _).2 ⟨∅, hY, u, hu, rfl⟩)
        ((jf_subset_iff _ _ _ _).2 ⟨le_rfl, hut⟩) ((jf_nonempty _ _).2 (Or.inr hune))
        ((inv_jf T T' _ _).2 ⟨by simp, huinv⟩)
      exact (jf_inj this).2
  · rintro (⟨a, ⟨ha, hane, hainv, hamin⟩, rfl⟩ | ⟨b, ⟨hb, hbne, hbinv, hbmin⟩, rfl⟩)
    · refine ⟨(mem_jn Y Z _).2 ⟨a, ha, ∅, hZ, rfl⟩, (jf_nonempty _ _).2 (Or.inl hane),
        (inv_jf T T' _ _).2 ⟨hainv, by simp⟩, fun S' hS' hsub hne' hinv' => ?_⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (mem_jn Y Z _).1 hS'
      obtain ⟨hsa, ht0⟩ := (jf_subset_iff _ _ _ _).1 hsub
      have ht0' : t = ∅ := Finset.subset_empty.1 ht0
      subst ht0'
      have hsne : s.Nonempty := by
        rcases (jf_nonempty s ∅).1 hne' with h | h
        · exact h
        · exact absurd h (by simp)
      rw [hamin s hs hsa hsne ((inv_jf T T' _ _).1 hinv').1]
    · refine ⟨(mem_jn Y Z _).2 ⟨∅, hY, b, hb, rfl⟩, (jf_nonempty _ _).2 (Or.inr hbne),
        (inv_jf T T' _ _).2 ⟨by simp, hbinv⟩, fun S' hS' hsub hne' hinv' => ?_⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := (mem_jn Y Z _).1 hS'
      obtain ⟨hs0, htb⟩ := (jf_subset_iff _ _ _ _).1 hsub
      have hs0' : s = ∅ := Finset.subset_empty.1 hs0
      subst hs0'
      have htne : t.Nonempty := by
        rcases (jf_nonempty ∅ t).1 hne' with h | h
        · exact absurd h (by simp)
        · exact h
      rw [hbmin t ht htb htne ((inv_jf T T' _ _).1 hinv').2]

theorem atomIn_inl (a : F16.AtomOf V) :
    (atomIn (toLex (Sum.inl a : F16.AtomOf V ⊕ F16.AtomOf V'))) = ⟨joinFace a.val ∅⟩ := rfl

theorem atomIn_inr (b : F16.AtomOf V') :
    (atomIn (toLex (Sum.inr b : F16.AtomOf V ⊕ F16.AtomOf V'))) = ⟨joinFace ∅ b.val⟩ := rfl

theorem atom_ext {a a' : F16.AtomOf V} (h : a.val = a'.val) : a = a' := by
  cases a; cases a'; cases h; rfl

/-- The union of the atoms of a join face of atom sets. -/
theorem biUnion_atomIn [DecidableEq (V ⊕ₗ V')] [DecidableEq (F16.AtomOf (V ⊕ₗ V'))]
    (A1 : Finset (F16.AtomOf V)) (A2 : Finset (F16.AtomOf V')) :
    ((joinFace A1 A2).image atomIn).biUnion F16.AtomOf.val =
      joinFace (A1.biUnion F16.AtomOf.val) (A2.biUnion F16.AtomOf.val) := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨c, ⟨d, hd, rfl⟩, hz⟩
    rcases lex_cases' d with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [atomIn_inl] at hz
      have ha := (mem_inl' _ _ _).1 hd
      rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact (mem_inl' _ _ _).2 (Finset.mem_biUnion.2 ⟨a, ha, (mem_inl' _ _ _).1 hz⟩)
      · exact absurd ((mem_inr' _ _ _).1 hz) (by simp)
    · rw [atomIn_inr] at hz
      have hb := (mem_inr' _ _ _).1 hd
      rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact absurd ((mem_inl' _ _ _).1 hz) (by simp)
      · exact (mem_inr' _ _ _).2 (Finset.mem_biUnion.2 ⟨b, hb, (mem_inr' _ _ _).1 hz⟩)
  · intro hz
    rcases lex_cases' z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 ((mem_inl' _ _ _).1 hz)
      exact ⟨_, ⟨toLex (Sum.inl a), (mem_inl' _ _ _).2 ha, rfl⟩, by rw [atomIn_inl]; exact (mem_inl' _ _ _).2 hx⟩
    · obtain ⟨b, hb, hy⟩ := Finset.mem_biUnion.1 ((mem_inr' _ _ _).1 hz)
      exact ⟨_, ⟨toLex (Sum.inr b), (mem_inr' _ _ _).2 hb, rfl⟩, by rw [atomIn_inr]; exact (mem_inr' _ _ _).2 hy⟩

theorem orbj_A (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V')
    (hY : ∅ ∈ Y) (hZ : ∅ ∈ Z) :
    F16.orbitC (join Y Z) (sumMap T T') =
      (join (F16.orbitC Y T) (F16.orbitC Z T')).image (Finset.image atomIn) := by
  ext A
  simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hA, hU⟩
    -- the two sides of A
    let A1 := ((F16.atoms Y T).map (F16.AtomOf.emb V)).filter
      (fun a => atomIn (toLex (Sum.inl a : F16.AtomOf V ⊕ F16.AtomOf V')) ∈ A)
    let A2 := ((F16.atoms Z T').map (F16.AtomOf.emb V')).filter
      (fun b => atomIn (toLex (Sum.inr b : F16.AtomOf V ⊕ F16.AtomOf V')) ∈ A)
    have hAeq : (joinFace A1 A2).image atomIn = A := by
      ext c
      rw [Finset.mem_image]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rcases lex_cases' d with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact (Finset.mem_filter.1 ((mem_inl' _ _ _).1 hd)).2
        · exact (Finset.mem_filter.1 ((mem_inr' _ _ _).1 hd)).2
      · intro hc
        have hc' := hA hc
        rw [Finset.mem_map] at hc'
        obtain ⟨S, hS, rfl⟩ := hc'
        rcases (mem_atoms_join Y Z T T' hY hZ S).1 hS with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · refine ⟨toLex (Sum.inl ⟨a⟩), (mem_inl' _ _ _).2 (Finset.mem_filter.2
            ⟨Finset.mem_map.2 ⟨a, ha, rfl⟩, by rw [atomIn_inl]; exact hc⟩), ?_⟩
          rw [atomIn_inl]; rfl
        · refine ⟨toLex (Sum.inr ⟨b⟩), (mem_inr' _ _ _).2 (Finset.mem_filter.2
            ⟨Finset.mem_map.2 ⟨b, hb, rfl⟩, by rw [atomIn_inr]; exact hc⟩), ?_⟩
          rw [atomIn_inr]; rfl
    have hU' := hU
    rw [← hAeq, biUnion_atomIn] at hU'
    obtain ⟨s, hs, t, ht, hst⟩ := (mem_jn Y Z _).1 hU'
    obtain ⟨h1, h2⟩ := jf_inj hst
    refine ⟨joinFace A1 A2, (mem_jn _ _ _).2 ⟨A1, ?_, A2, ?_, rfl⟩, hAeq⟩
    · simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, h1 ▸ hs⟩
    · simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, h2 ▸ ht⟩
  · rintro ⟨J, hJ, rfl⟩
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := (mem_jn _ _ _).1 hJ
    simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset] at hA1 hA2
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_map]
      rcases lex_cases' d with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha := hA1.1 ((mem_inl' _ _ _).1 hd)
        obtain ⟨a0, ha0, rfl⟩ := Finset.mem_map.1 ha
        exact ⟨joinFace a0 ∅, (mem_atoms_join Y Z T T' hY hZ _).2 (Or.inl ⟨a0, ha0, rfl⟩), rfl⟩
      · have hb := hA2.1 ((mem_inr' _ _ _).1 hd)
        obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.1 hb
        exact ⟨joinFace ∅ b0, (mem_atoms_join Y Z T T' hY hZ _).2 (Or.inr ⟨b0, hb0, rfl⟩), rfl⟩
    · rw [biUnion_atomIn]
      exact (mem_jn Y Z _).2 ⟨_, hA1.2, _, hA2.2, rfl⟩

end Atoms

section Transfer

/-- Shellability and dimension go over to the image of a complex under a map that is injective on its vertices. -/
theorem shellable_image {X X' : Type*} [LinearOrder X] [LinearOrder X'] (φ : X → X') (K : Finset (Finset X))
    (hφ : Set.InjOn φ ↑(K.biUnion id)) (hK : Shellable K) :
    Shellable (K.image (Finset.image φ)) ∧ dim (K.image (Finset.image φ)) = dim K := by
  classical
  have hsub : ∀ s ∈ K, ↑s ⊆ (↑(K.biUnion id) : Set X) := by
    intro s hs x hx
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)
  have hcard : ∀ s ∈ K, (s.image φ).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (hφ.mono (hsub s hs))
  have hdim : dim (K.image (Finset.image φ)) = dim K := by
    unfold dim
    congr 2
    rw [Finset.sup_image]
    exact Finset.sup_congr rfl (fun s hs => hcard s hs)
  refine ⟨?_, hdim⟩
  obtain ⟨N, F, hN, hmem, hc, hsh⟩ := hK
  have hFK : ∀ i < N, F i ∈ K := fun i hi => (hmem _).2 ⟨i, hi, le_rfl⟩
  have hinj2 : ∀ i < N, ∀ j < N, Set.InjOn φ (↑(F i) ∪ ↑(F j)) := fun i hi j hj =>
    hφ.mono (Set.union_subset (hsub _ (hFK i hi)) (hsub _ (hFK j hj)))
  refine ⟨N, fun i => (F i).image φ, hN, fun S => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, hi, hsi⟩ := (hmem s).1 hs
      exact ⟨i, hi, Finset.image_subset_image hsi⟩
    · rintro ⟨i, hi, hS⟩
      obtain ⟨s, hs, rfl⟩ := Finset.subset_image_iff.1 hS
      exact ⟨s, (hmem s).2 ⟨i, hi, hs⟩, rfl⟩
  · rw [hdim, hcard _ (hFK i hi)]
    exact hc i hi
  · have hi : i < N := lt_trans hij hj
    obtain ⟨hne, k, hk, hik, x, hx, hkx⟩ := hsh i j hij hj
    have hkN : k < N := lt_trans hk hj
    refine ⟨fun e => hne ?_, k, hk, ?_, φ x, Finset.mem_image_of_mem φ hx, ?_⟩
    · -- injectivity on the union gives equal facets
      have hI := hinj2 i hi j hj
      have e' : (F i).image φ = (F j).image φ := e
      ext y
      constructor
      · intro hy
        have : φ y ∈ (F j).image φ := e' ▸ Finset.mem_image_of_mem φ hy
        obtain ⟨y', hy', hyy⟩ := Finset.mem_image.1 this
        have := hI (Or.inr hy') (Or.inl hy) hyy
        exact this ▸ hy'
      · intro hy
        have : φ y ∈ (F i).image φ := e'.symm ▸ Finset.mem_image_of_mem φ hy
        obtain ⟨y', hy', hyy⟩ := Finset.mem_image.1 this
        have := hI (Or.inl hy') (Or.inr hy) hyy
        exact this ▸ hy'
    · rw [← Finset.image_inter_of_injOn _ _ (hinj2 i hi j hj)]
      exact Finset.image_subset_image hik
    · rw [← Finset.image_inter_of_injOn _ _ (hinj2 k hkN j hj), hkx]
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y', ⟨hy'x, hy'⟩, rfl⟩
        refine ⟨fun e => hy'x ((hinj2 j hj j hj) (Or.inl hy') (Or.inl hx) e), y', hy', rfl⟩
      · rintro ⟨hyx, y', hy', rfl⟩
        exact ⟨y', ⟨fun e => hyx (e ▸ rfl), hy'⟩, rfl⟩

end Transfer

end HXREDJAux

namespace HXREDJAux

open F1 F2 SHL REDJ

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

set_option linter.unusedSectionVars false

section B

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

theorem atom_nonempty {Y : Finset (Finset V)} {T : V → V} {A : Finset (F16.AtomOf V)} (hA : A ∈ F16.orbitC Y T)
    {a : F16.AtomOf V} (ha : a ∈ A) : a.val.Nonempty := by
  simp only [F16.orbitC, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 (hA.1 ha)
  exact (Finset.mem_filter.1 hs).2.1

theorem atomIn_injOn (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V') :
    Set.InjOn (atomIn (V := V) (V' := V'))
      (↑((join (F16.orbitC Y T) (F16.orbitC Z T')).biUnion id) : Set (F16.AtomOf V ⊕ₗ F16.AtomOf V')) := by
  have side : ∀ d ∈ (join (F16.orbitC Y T) (F16.orbitC Z T')).biUnion id,
      (∀ a : F16.AtomOf V, d = toLex (Sum.inl a) → a.val.Nonempty) ∧
      (∀ b : F16.AtomOf V', d = toLex (Sum.inr b) → b.val.Nonempty) := by
    intro d hd
    obtain ⟨J, hJ, hdJ⟩ := Finset.mem_biUnion.1 hd
    obtain ⟨A1, hA1, A2, hA2, rfl⟩ := (mem_jn _ _ _).1 hJ
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · subst ha; exact atom_nonempty hA1 ((mem_inl' _ _ _).1 hdJ)
    · subst hb; exact atom_nonempty hA2 ((mem_inr' _ _ _).1 hdJ)
  intro d1 h1 d2 h2 he
  have s1 := side d1 (Finset.mem_coe.1 h1)
  have s2 := side d2 (Finset.mem_coe.1 h2)
  rcases lex_cases' d1 with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases lex_cases' d2 with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · rw [atomIn_inl, atomIn_inl] at he
    have := (jf_inj (F16.AtomOf.mk.inj he)).1
    rw [atom_ext this]
  · rw [atomIn_inl, atomIn_inr] at he
    have := (jf_inj (F16.AtomOf.mk.inj he)).1
    exact absurd (this ▸ s1.1 a rfl) (by simp)
  · rw [atomIn_inr, atomIn_inl] at he
    have := (jf_inj (F16.AtomOf.mk.inj he)).1
    exact absurd (this.symm ▸ s2.1 a' rfl) (by simp)
  · rw [atomIn_inr, atomIn_inr] at he
    have := (jf_inj (F16.AtomOf.mk.inj he)).2
    rw [atom_ext this]

theorem orbj_B (Y : Finset (Finset V)) (Z : Finset (Finset V')) (T : V → V) (T' : V' → V')
    (hY : ∅ ∈ Y) (hZ : ∅ ∈ Z) (hKY : Shellable (F16.orbitC Y T)) (hKZ : Shellable (F16.orbitC Z T')) :
    Shellable (F16.orbitC (join Y Z) (sumMap T T')) ∧
      dim (F16.orbitC (join Y Z) (sumMap T T')) = dim (F16.orbitC Y T) + dim (F16.orbitC Z T') + 1 ∧
      IsCM (F16.orbitC (join Y Z) (sumMap T T')) := by
  obtain ⟨N, F, hF⟩ := hKY
  obtain ⟨M, G, hG⟩ := hKZ
  have hj := HXREDJSJ.join_shelling hF hG
  rw [orbj_A Y Z T T' hY hZ]
  obtain ⟨hs, hd⟩ := shellable_image atomIn _ (atomIn_injOn Y Z T T') ⟨_, _, hj.1⟩
  exact ⟨hs, hd.trans hj.2, HXSHCMAux.shellable_cm _ _ hs⟩

end B

theorem empty_mem_cpf {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) : (∅ : Finset (F16.CPFVtx B)) ∈ F16.cpf cs χ := by
  have h0 : (∅ : Finset (B →₀ ℝ)) ∈ F16.gammaC χ := by
    unfold F16.gammaC
    simp
  simp only [F16.cpf, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
  exact ⟨∅, 1, h0, Finset.image_empty _⟩

theorem red_aux (V : Type) (o : LinearOrder V) (Y : Finset (Finset V)) (T : V → V) (h : Red V o Y T) :
    letI := o; ∅ ∈ Y ∧ Shellable (F16.orbitC Y T) := by
  induction h with
  | base B W M cs hM χ F w =>
    exact ⟨empty_mem_cpf cs χ, SHFIN.unitProof_SHFIN.1 B W M cs hM χ F w⟩
  | join V V' o o' Y Z T T' _ _ ih1 ih2 =>
    letI := o
    letI := o'
    obtain ⟨hY, hsY⟩ := ih1
    obtain ⟨hZ, hsZ⟩ := ih2
    exact ⟨(mem_jn Y Z _).2 ⟨∅, hY, ∅, hZ, jf_empty.symm⟩, (orbj_B Y Z T T' hY hZ hsY hsZ).1⟩

theorem red_main : REDJ.RED_MAIN := by
  intro V o Y T h
  letI := o
  have := (red_aux V o Y T h).2
  exact ⟨this, HXSHCMAux.shellable_cm _ _ this⟩

theorem orbjA : REDJ.ORBJ_A := by
  intro V _ V' _ Y Z T T' hY hZ
  exact orbj_A Y Z T T' hY hZ

theorem orbjB : REDJ.ORBJ_B := by
  intro V _ V' _ Y Z T T' hY hZ hKY hKZ
  exact orbj_B Y Z T T' hY hZ hKY hKZ

end HXREDJAux

theorem REDJ.unitProof_REDJ : REDJ.UNIT_REDJ := by
  exact ⟨HXREDJAux.orbjA, HXREDJAux.orbjB, HXREDJAux.red_main⟩
