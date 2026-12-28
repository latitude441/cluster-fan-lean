/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.Steps.F53r
import Library.Steps.L93marks2
import Library.Steps.W2
import Library.Base025.TVGraph
import Library.Steps.P1t63
import Library.Steps.P1k57

namespace L93Arms
open Finset

/-- An extended diagram with single edges: the integer form `C`, positive with kernel the multiples of the marks `mu`. -/
structure Ext (I : Type) [Fintype I] [DecidableEq I] where
  C : I → I → ℤ
  mu : I → ℤ
  o : I
  diag : ∀ i, C i i = 2
  symm : ∀ i j, C i j = C j i
  off : ∀ i j, i ≠ j → C i j = 0 ∨ C i j = -1
  harm : ∀ i, ∑ j, C i j * mu j = 0
  pos : ∀ i, 0 < mu i
  mu_o : mu o = 1
  ker : ∀ v : I → ℤ, ∑ i, ∑ j, v i * v j * C i j ≤ 0 → ∀ i j, v i * mu j = v j * mu i
  conn : ∀ S : Finset I, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, C i j = -1

variable {I : Type} [Fintype I] [DecidableEq I] (E : Ext I)

namespace Ext

/-- The neighbours. -/
def N (i : I) : Finset I := Finset.univ.filter (fun j => E.C i j = -1)

theorem mem_N {i j : I} : j ∈ E.N i ↔ E.C i j = -1 := by simp [N]
theorem N_symm {i j : I} : j ∈ E.N i ↔ i ∈ E.N j := by rw [mem_N, mem_N, E.symm]
theorem N_ne {i j : I} (h : j ∈ E.N i) : j ≠ i := by
  rintro rfl; rw [mem_N, E.diag] at h; omega

/-- A row of the form. -/
theorem row (i : I) (g : I → ℤ) : ∑ j, E.C i j * g j = 2 * g i - ∑ j ∈ E.N i, g j := by
  have h1 : ∀ j, E.C i j * g j = (if j = i then 2 * g i else 0) - (if j ∈ E.N i then g j else 0) := by
    intro j
    by_cases h : j = i
    · subst h
      have : j ∉ E.N j := fun h => E.N_ne h rfl
      simp [this, E.diag]
    · rcases E.off i j (Ne.symm h) with h2 | h2
      · have : j ∉ E.N i := by rw [mem_N, h2]; omega
        simp [h, this, h2]
      · have : j ∈ E.N i := by rw [mem_N, h2]
        simp [h, this, h2]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [← Finset.sum_filter]; congr 1; ext j; simp

/-- The energy. -/
def Q (v : I → ℤ) : ℤ := ∑ i, ∑ j, v i * v j * E.C i j

theorem Q_eq (v : I → ℤ) : E.Q v = ∑ i, v i * (2 * v i - ∑ j ∈ E.N i, v j) := by
  unfold Q
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← E.row, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem mu_harm (i : I) : 2 * E.mu i = ∑ j ∈ E.N i, E.mu j := by
  have := E.harm i; rw [E.row] at this; linarith

theorem const_false (h3 : ∃ i, 3 ≤ E.mu i) {v : I → ℤ} (hv : ∀ i, v i = 1 ∨ v i = 2) (hQ : E.Q v ≤ 0) : False := by
  obtain ⟨i, hi⟩ := h3
  have := E.ker v hQ i E.o
  rw [E.mu_o] at this
  rcases hv i with h | h <;> rcases hv E.o with h' | h' <;> rw [h, h'] at this <;> omega

theorem exists_branch (h3 : ∃ i, 3 ≤ E.mu i) : ∃ c, 3 ≤ (E.N c).card := by
  by_contra! hc
  have h1 : ∑ i, E.mu i * (2 - ((E.N i).card : ℤ)) = 0 := by
    have h2 : ∀ i, E.mu i * (2 - ((E.N i).card : ℤ)) = ∑ j, E.C i j * E.mu i := by
      intro i
      have := E.row i (fun _ => 1)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
      rw [← Finset.sum_mul, this]; ring
    simp only [h2]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← E.harm j]
    exact Finset.sum_congr rfl (fun i _ => by rw [E.symm])
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (E.pos i).le (by have := hc i; omega))).mp h1
  apply E.const_false h3 (v := fun _ => 1) (fun _ => Or.inl rfl)
  rw [E.Q_eq]
  apply Finset.sum_nonpos
  intro i hi
  have h4 := h2 i hi
  rcases mul_eq_zero.mp h4 with h5 | h5
  · have := E.pos i; omega
  · simp only [mul_one, Finset.sum_const, nsmul_eq_mul, one_mul]; omega

/-- A depth function from a node. -/
theorem exists_depth (c : I) : ∃ d : I → ℕ, d c = 0 ∧ (∀ i, d i = 0 → i = c) ∧ (∀ i, i ≠ c → ∃ j ∈ E.N i, d j < d i) ∧
    ∀ i, ∀ j ∈ E.N i, d j ≤ d i + 1 := by
  let G : SimpleGraph I := ⟨fun i j => E.C i j = -1, ⟨fun i j h => by rw [E.symm]; exact h⟩, ⟨fun i h => by
    have := E.diag i; change E.C i i = -1 at h; omega⟩⟩
  have hG : G.Connected := by
    have : Nonempty I := ⟨c⟩
    refine ⟨fun a b => ?_⟩
    classical
    by_contra hc
    let S : Finset I := Finset.univ.filter (fun i => G.Reachable a i)
    obtain ⟨i, hi, j, hj, h⟩ := E.conn S ⟨a, by simp [S]⟩ (by
      intro h; have : b ∈ S := by rw [h]; exact Finset.mem_univ _
      exact hc (by simpa [S] using this))
    have h1 : G.Reachable a j := by simpa [S] using hj
    have h2 : G.Adj j i := by change E.C j i = -1; rw [E.symm]; exact h
    exact hi (by simpa [S] using h1.trans h2.reachable)
  refine ⟨fun i => G.dist i c, by simp, fun i h => ?_, fun i hi => ?_, fun i j hj => ?_⟩
  · exact (hG.dist_eq_zero_iff).mp h
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i c
    cases p with
    | nil => exact absurd rfl hi
    | cons h p =>
      rename_i j
      refine ⟨j, E.mem_N.mpr h, ?_⟩
      have := SimpleGraph.dist_le p
      rw [SimpleGraph.Walk.length_cons] at hp
      change G.dist j c < G.dist i c
      omega
  · have h1 : G.Adj j i := by change E.C j i = -1; rw [E.symm]; exact E.mem_N.mp hj
    have h2 := hG.dist_triangle (u := j) (v := i) (w := c)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1] at h2
    change G.dist j c ≤ G.dist i c + 1
    omega

/-- One node with three neighbours, all others with at most two; one neighbour is nearer, the others are farther. -/
theorem shape (h3 : ∃ i, 3 ≤ E.mu i) : ∃ (c : I) (d : I → ℕ), d c = 0 ∧ (∀ i, d i = 0 → i = c) ∧ (E.N c).card = 3 ∧
    (∀ i, i ≠ c → (E.N i).card ≤ 2) ∧ (∀ i, i ≠ c → ∃ j ∈ E.N i, d i = d j + 1 ∧ ∀ k ∈ E.N i, k ≠ j → d k = d i + 1) := by
  obtain ⟨c, hc⟩ := E.exists_branch h3
  obtain ⟨d, d0, d0', dl, du⟩ := E.exists_depth c
  let low (i : I) := (E.N i).filter (fun j => d j < d i)
  let sam (i : I) := (E.N i).filter (fun j => d j = d i)
  let up (i : I) := (E.N i).filter (fun j => d i < d j)
  have hsplit : ∀ i, ((E.N i).card : ℤ) = (low i).card + (sam i).card + (up i).card := by
    intro i
    have h1 : E.N i = low i ∪ sam i ∪ up i := by
      ext j; simp only [low, sam, up, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases lt_trichotomy (d j) (d i) with h' | h' | h' <;> tauto
      · tauto
    have h2 : Disjoint (low i) (sam i) := by
      rw [Finset.disjoint_left]; intro j h h'
      have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h').2; omega
    have h4 : Disjoint (low i ∪ sam i) (up i) := by
      rw [Finset.disjoint_left]; intro j h h'
      have h5 := (Finset.mem_filter.mp h').2
      rcases Finset.mem_union.mp h with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have h5 := congrArg Finset.card h1
    rw [Finset.card_union_of_disjoint h4, Finset.card_union_of_disjoint h2] at h5
    exact_mod_cast h5
  have hswap : ∑ i, ((up i).card : ℤ) = ∑ i, ((low i).card : ℤ) := by
    have h1 : ∀ i, ((up i).card : ℤ) = ∑ j, if (E.C i j = -1 ∧ d i < d j) then 1 else 0 := by
      intro i; rw [Finset.card_eq_sum_ones]; push_cast; rw [Finset.sum_filter, N, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_); split_ifs <;> tauto
    have h2 : ∀ i, ((low i).card : ℤ) = ∑ j, if (E.C j i = -1 ∧ d j < d i) then 1 else 0 := by
      intro i; rw [Finset.card_eq_sum_ones]; push_cast; rw [Finset.sum_filter, N, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_); rw [E.symm j i]; split_ifs <;> tauto
    simp only [h1, h2]
    exact Finset.sum_comm
  have hQ1 : E.Q (fun _ => 1) = ∑ i, (2 - ((E.N i).card : ℤ)) := by
    rw [E.Q_eq]; exact Finset.sum_congr rfl (fun i _ => by simp)
  have hQ2 : E.Q (fun _ => 1) = ∑ i, (2 - 2 * ((low i).card : ℤ) - (sam i).card) := by
    rw [hQ1]; simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]; ring
  have hQpos : 0 < E.Q (fun _ => 1) := by
    by_contra h
    exact E.const_false h3 (v := fun _ => 1) (fun _ => Or.inl rfl) (not_lt.mp h)
  have hlow : ∀ i, i ≠ c → 1 ≤ (low i).card := by
    intro i hi
    obtain ⟨j, hj, h⟩ := dl i hi
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩
  have hterm : ∀ i, (2 - 2 * ((low i).card : ℤ) - (sam i).card) ≤ if i = c then 2 else 0 := by
    intro i
    split_ifs with h
    · have : (0 : ℤ) ≤ (low i).card := by positivity
      have : (0 : ℤ) ≤ (sam i).card := by positivity
      omega
    · have := hlow i h; have : (0 : ℤ) ≤ (sam i).card := by positivity
      omega
  -- no further edge
  have hsam : ∀ i, (sam i).card = 0 := by
    intro i
    by_contra h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    have hij := E.N_ne hj1
    have hj' : 1 ≤ (sam j).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨E.N_symm.mp hj1, hj2.symm⟩⟩
    have h5 : ∑ i, (2 - 2 * ((low i).card : ℤ) - (sam i).card) ≤
        ∑ k, ((if k = c then 2 else 0) - (if k = i then 1 else 0) - (if k = j then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro k _
      have h6 : (0 : ℤ) ≤ (low k).card := by positivity
      by_cases hk : k = i
      · subst hk
        have : ¬ k = j := fun h => hij h.symm
        simp only [this, if_true, if_false]
        by_cases hkc : k = c
        · simp only [hkc, if_true]; rw [hkc] at h; omega
        · have := hlow k hkc; simp only [hkc, if_false]; omega
      · by_cases hk' : k = j
        · subst hk'
          simp only [hk, if_true, if_false]
          by_cases hkc : k = c
          · simp only [hkc, if_true]; rw [hkc] at hj'; omega
          · have := hlow k hkc; simp only [hkc, if_false]; omega
        · have := hterm k
          simp only [hk, hk', if_false]; omega
    rw [← hQ2] at h5
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
    omega
  have hlow1 : ∀ i, i ≠ c → (low i).card = 1 := by
    intro i hi
    by_contra h
    have h2 : 2 ≤ (low i).card := by have := hlow i hi; omega
    have h5 : ∑ i, (2 - 2 * ((low i).card : ℤ) - (sam i).card) ≤
        ∑ k, ((if k = c then 2 else 0) - (if k = i then 2 else 0)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = i
      · subst hk; have := hsam k; simp only [hi, if_true, if_false]; omega
      · have := hterm k; simp only [hk, if_false]; omega
    rw [← hQ2] at h5
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
    omega
  have hQ2' : E.Q (fun _ => 1) ≤ 2 := by
    rw [hQ2]
    refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
    simp
  have hQeq : E.Q (fun _ => 1) = 2 := by
    -- every term but the one of `c` is zero
    rw [hQ2]
    have : ∀ i, (2 - 2 * ((low i).card : ℤ) - (sam i).card) = if i = c then 2 else 0 := by
      intro i
      have h1 := hsam i
      split_ifs with h
      · have h2 : (low i).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _; rw [h, d0]; omega
        omega
      · have := hlow1 i h; omega
    simp [this]
  -- the end nodes
  let L : Finset I := Finset.univ.filter (fun i => (E.N i).card = 1)
  have hL : L.card ≤ 3 := by
    by_contra! hL
    let v : I → ℤ := fun i => if i ∈ L then 1 else 2
    refine E.const_false h3 (v := v) (fun i => by by_cases h : i ∈ L <;> simp [v, h]) ?_
    have h4 : E.Q v = 4 * E.Q (fun _ => 1) - 4 * (∑ i ∈ L, (2 - ((E.N i).card : ℤ))) + ∑ i ∈ L, ∑ j ∈ L, E.C i j := by
      have h5 : ∀ i, v i = 2 - (if i ∈ L then 1 else 0) := by intro i; by_cases h : i ∈ L <;> simp [v, h]
      have h6 : ∑ i ∈ L, (2 - ((E.N i).card : ℤ)) = ∑ i, ∑ j, (if i ∈ L then 1 else 0) * E.C i j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L) (fun i => ∑ j, (if i ∈ L then 1 else 0) * E.C i j)]
        have h7 : ∑ x ∈ Finset.univ.filter (· ∉ L), ∑ j, (if x ∈ L then 1 else 0) * E.C x j = 0 := by
          apply Finset.sum_eq_zero; intro x hx; simp [(Finset.mem_filter.mp hx).2]
        rw [h7, add_zero]
        have h8 : Finset.univ.filter (· ∈ L) = L := by ext; simp
        rw [h8]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have := E.row i (fun _ => 1)
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
        simp only [hi, if_true, one_mul, this]
      have h6' : ∑ i ∈ L, (2 - ((E.N i).card : ℤ)) = ∑ i, ∑ j, (if j ∈ L then 1 else 0) * E.C i j := by
        rw [h6, Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [E.symm]))
      have h9 : ∑ i ∈ L, ∑ j ∈ L, E.C i j = ∑ i, ∑ j, (if i ∈ L then 1 else 0) * (if j ∈ L then 1 else 0) * E.C i j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)
          (fun i => ∑ j, (if i ∈ L then 1 else 0) * (if j ∈ L then 1 else 0) * E.C i j)]
        have h7 : ∑ x ∈ Finset.univ.filter (· ∉ L), ∑ j, (if x ∈ L then 1 else 0) * (if j ∈ L then 1 else 0) * E.C x j = 0 := by
          apply Finset.sum_eq_zero; intro x hx; simp [(Finset.mem_filter.mp hx).2]
        rw [h7, add_zero]
        have h8 : Finset.univ.filter (· ∈ L) = L := by ext; simp
        rw [h8]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        simp only [hi, if_true, one_mul, ite_mul, zero_mul]
        rw [← Finset.sum_filter, h8]
      have h10 : (4 : ℤ) * ∑ i ∈ L, (2 - ((E.N i).card : ℤ)) =
          2 * (∑ i, ∑ j, (if i ∈ L then 1 else 0) * E.C i j) + 2 * ∑ i, ∑ j, (if j ∈ L then 1 else 0) * E.C i j := by
        rw [← h6, ← h6']; ring
      rw [h10, h9]
      unfold Q
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [h5 i, h5 j]; ring
    have h5 : ∑ i ∈ L, (2 - ((E.N i).card : ℤ)) = L.card := by
      rw [Finset.card_eq_sum_ones]; push_cast
      exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]; norm_num)
    have h6 : ∑ i ∈ L, ∑ j ∈ L, E.C i j ≤ 2 * L.card := by
      calc _ ≤ ∑ i ∈ L, (2 : ℤ) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [← Finset.add_sum_erase _ _ hi, E.diag]
            have : ∑ j ∈ L.erase i, E.C i j ≤ 0 := Finset.sum_nonpos (fun j hj => by
              rcases E.off i j (Finset.ne_of_mem_erase hj).symm with h | h <;> omega)
            linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h4, hQeq, h5]
    omega
  have hcard : ∀ i, 1 ≤ (E.N i).card := by
    intro i
    by_cases h : i = c
    · subst h; omega
    · have := hlow i h; exact this.trans (Finset.card_filter_le _ _)
  have hone : ∀ i, (2 - ((E.N i).card : ℤ)) ≤ if i ∈ L then 1 else 0 := by
    intro i
    have := hcard i
    by_cases h : i ∈ L
    · simp only [h, if_true]; omega
    · have : (E.N i).card ≠ 1 := by simpa [L] using h
      simp only [h, if_false]; omega
  have hLs : ∑ i, (if i ∈ L then (1 : ℤ) else 0) = L.card := by simp
  have hcL : c ∉ L := by simp [L]; omega
  refine ⟨c, d, d0, d0', ?_, ?_, ?_⟩
  · by_contra h
    have h5 : ∑ i, (2 - ((E.N i).card : ℤ)) ≤ ∑ i, ((if i ∈ L then (1 : ℤ) else 0) - if i = c then 2 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = c
      · subst hi; simp only [hcL, if_true, if_false]; omega
      · have := hone i; simp only [hi, if_false]; omega
    rw [← hQ1, hQeq, Finset.sum_sub_distrib, hLs] at h5
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
    omega
  · intro i hi
    by_contra! h
    have hiL : i ∉ L := by simp [L]; omega
    have h5 : ∑ k, (2 - ((E.N k).card : ℤ)) ≤
        ∑ k, ((if k ∈ L then (1 : ℤ) else 0) - (if k = c then 1 else 0) - if k = i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = c
      · subst hk; have : ¬ k = i := fun h => hi h.symm
        simp only [hcL, this, if_true, if_false]; omega
      · by_cases hk' : k = i
        · subst hk'; simp only [hiL, hk, if_true, if_false]; omega
        · have := hone k; simp only [hk, hk', if_false]; omega
    rw [← hQ1, hQeq, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hLs] at h5
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h5
    omega
  · intro i hi
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hlow1 i hi)
    have hj' : j ∈ low i := by rw [hj]; simp
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj'
    have h6 := du j i (E.N_symm.mp hj1)
    refine ⟨j, hj1, by omega, fun k hk hkj => ?_⟩
    have h7 := du i k hk
    rcases lt_trichotomy (d k) (d i) with h8 | h8 | h8
    · exfalso
      have : k ∈ low i := Finset.mem_filter.mpr ⟨hk, h8⟩
      rw [hj] at this; exact hkj (Finset.mem_singleton.mp this)
    · exfalso
      have : k ∈ sam i := Finset.mem_filter.mpr ⟨hk, h8⟩
      rw [Finset.card_eq_zero.mp (hsam i)] at this; simp at this
    · omega

end Ext
end L93Arms

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Three arms that start at the branch node `c`; arm `a` has the nodes `y a k`, `1 ≤ k < p a`, and the marks go down by `q a`. -/
structure Arms (E : Ext I) where
  c : I
  y : Fin 3 → ℕ → I
  p : Fin 3 → ℕ
  q : Fin 3 → ℤ
  y0 : ∀ a, y a 0 = c
  hp : ∀ a, 2 ≤ p a
  hq : ∀ a, 1 ≤ q a
  end_ : ∀ a, (p a : ℤ) * q a = E.mu c
  sum : q 0 + q 1 + q 2 = E.mu c
  mark : ∀ a k, k < p a → E.mu (y a k) = E.mu c - k * q a
  ne : ∀ a k, 1 ≤ k → k < p a → y a k ≠ c
  inj : ∀ a k b l, 1 ≤ k → k < p a → 1 ≤ l → l < p b → y a k = y b l → a = b ∧ k = l
  cover : ∀ i, i ≠ c → ∃ a k, 1 ≤ k ∧ k < p a ∧ y a k = i
  Nc : ∀ j, j ∈ E.N c ↔ ∃ a, j = y a 1
  Ny : ∀ a k, 1 ≤ k → k < p a → ∀ j, j ∈ E.N (y a k) ↔ j = y a (k - 1) ∨ (k + 1 < p a ∧ j = y a (k + 1))

theorem exists_arms (E : Ext I) (h3 : ∃ i, 3 ≤ E.mu i) : Nonempty (Arms E) := by
  classical
  obtain ⟨c, d, d0, d0', hc3, h2, hlow⟩ := E.shape h3
  obtain ⟨e⟩ : Nonempty (Fin 3 ≃ E.N c) := ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hc3])).symm⟩
  let x (a : Fin 3) : I := (e a).1
  have hx : ∀ a, x a ∈ E.N c := fun a => (e a).2
  have hxinj : ∀ a b, x a = x b → a = b := fun a b h => e.injective (Subtype.ext h)
  have dne : ∀ i, i ≠ c → 1 ≤ d i := fun i hi => by
    by_contra h; exact hi (d0' i (by omega))
  have hdx : ∀ i ∈ E.N c, d i = 1 := by
    intro i hi
    have hic := E.N_ne hi
    obtain ⟨j, hj, h4, h5⟩ := hlow i hic
    by_cases hcj : c = j
    · rw [h4, ← hcj, d0]
    · have := h5 c (E.N_symm.mp hi) hcj; omega
  let nx (i : I) : I := if h : ∃ j ∈ E.N i, d j = d i + 1 then h.choose else i
  have nx_spec : ∀ i, (∃ j ∈ E.N i, d j = d i + 1) → nx i ∈ E.N i ∧ d (nx i) = d i + 1 := by
    intro i h
    have : nx i = h.choose := by simp only [nx, dif_pos h]
    rw [this]; exact h.choose_spec
  have nx_uniq : ∀ i, i ≠ c → ∀ j ∈ E.N i, d j = d i + 1 → j = nx i := by
    intro i hi j hj hd
    obtain ⟨h4, h5⟩ := nx_spec i ⟨j, hj, hd⟩
    by_contra hne
    obtain ⟨l, hl, h6, _⟩ := hlow i hi
    have : ({l, j, nx i} : Finset I).card ≤ (E.N i).card := Finset.card_le_card (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
    rw [Finset.card_eq_three.mpr ⟨l, j, nx i, by rintro rfl; omega, by intro h; rw [← h] at h5; omega, hne, rfl⟩] at this
    have := h2 i hi; omega
  let y (a : Fin 3) (k : ℕ) : I := match k with
    | 0 => c
    | k + 1 => nx^[k] (x a)
  have y1 : ∀ a, y a 1 = x a := fun a => rfl
  have yS : ∀ a k, 1 ≤ k → y a (k + 1) = nx (y a k) := by
    intro a k hk
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact Function.iterate_succ_apply' nx k (x a)
  let V (a : Fin 3) (k : ℕ) : Prop := d (y a k) = k
  have V1 : ∀ a, V a 1 := fun a => hdx _ (hx a)
  have Vex : ∀ a, ∃ k, 1 ≤ k ∧ ¬ V a k := by
    intro a
    refine ⟨Finset.univ.sup d + 1, by omega, fun h => ?_⟩
    have h1 : d (y a (Finset.univ.sup d + 1)) = Finset.univ.sup d + 1 := h
    have := Finset.le_sup (f := d) (Finset.mem_univ (y a (Finset.univ.sup d + 1)))
    omega
  let p (a : Fin 3) : ℕ := Nat.find (Vex a)
  have pspec : ∀ a, 1 ≤ p a ∧ ¬ V a (p a) := fun a => Nat.find_spec (Vex a)
  have pV : ∀ a k, 1 ≤ k → k < p a → V a k := by
    intro a k hk hl
    by_contra h
    exact Nat.find_min (Vex a) hl ⟨hk, h⟩
  have hp : ∀ a, 2 ≤ p a := by
    intro a
    have h1 := (pspec a).1
    by_contra h
    have : p a = 1 := by omega
    have h3 := (pspec a).2; rw [this] at h3; exact h3 (V1 a)
  have yne : ∀ a k, 1 ≤ k → k < p a → y a k ≠ c := by
    intro a k hk hl h
    have h1 : d (y a k) = k := pV a k hk hl
    rw [h, d0] at h1; omega
  -- predecessor
  have ypred : ∀ a k, 1 ≤ k → k < p a → y a (k - 1) ∈ E.N (y a k) ∧ d (y a (k - 1)) + 1 = d (y a k) := by
    intro a k hk hl
    have hv : d (y a k) = k := pV a k hk hl
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h; exact ⟨E.N_symm.mp (hx a), by rw [hv]; change d c + 1 = 1; rw [d0]⟩
    · have hv' : d (y a (k - 1)) = k - 1 := pV a (k - 1) (by omega) (by omega)
      have h4 := yS a (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at h4
      have h5 : ∃ j ∈ E.N (y a (k - 1)), d j = d (y a (k - 1)) + 1 := by
        by_contra hc
        have : nx (y a (k - 1)) = y a (k - 1) := by simp only [nx, dif_neg hc]
        rw [h4, this, hv'] at hv; omega
      have h6 := (nx_spec _ h5).1
      rw [← h4] at h6
      exact ⟨E.N_symm.mp h6, by omega⟩
  have Ny : ∀ a k, 1 ≤ k → k < p a → ∀ j, j ∈ E.N (y a k) ↔ j = y a (k - 1) ∨ (k + 1 < p a ∧ j = y a (k + 1)) := by
    intro a k hk hl j
    have hv : d (y a k) = k := pV a k hk hl
    obtain ⟨h4, h5⟩ := ypred a k hk hl
    obtain ⟨l, hl1, hl2, hl3⟩ := hlow _ (yne a k hk hl)
    have hlp : y a (k - 1) = l := by
      by_contra h; have := hl3 _ h4 h; omega
    constructor
    · intro hj
      by_cases h : j = l
      · left; rw [hlp, h]
      · right
        have h6 := hl3 j hj h
        have h7 := nx_uniq _ (yne a k hk hl) j hj h6
        rw [← yS a k hk] at h7
        refine ⟨?_, h7⟩
        by_contra hc
        have h8 : p a = k + 1 := by omega
        apply (pspec a).2
        rw [h8]; change d (y a (k + 1)) = k + 1
        rw [← h7, h6, hv]
    · rintro (rfl | ⟨h6, rfl⟩)
      · exact h4
      · have := (ypred a (k + 1) (by omega) h6).1
        exact E.N_symm.mp this
  have Nc : ∀ j, j ∈ E.N c ↔ ∃ a, j = y a 1 := by
    intro j
    constructor
    · intro hj; exact ⟨e.symm ⟨j, hj⟩, by rw [y1]; simp [x]⟩
    · rintro ⟨a, rfl⟩; exact hx a
  let q (a : Fin 3) : ℤ := E.mu c - E.mu (x a)
  have ylt : ∀ a k, k + 1 < p a → y a (k + 1) ≠ y a (k - 1) := by
    intro a k h1 h
    have h3 : d (y a (k + 1)) = k + 1 := pV a (k + 1) (by omega) h1
    rcases Nat.eq_zero_or_pos (k - 1) with h4 | h4
    · rw [h, h4] at h3; change d c = _ at h3; rw [d0] at h3; omega
    · have h5 : d (y a (k - 1)) = k - 1 := pV a (k - 1) h4 (by omega)
      rw [h, h5] at h3; omega
  have harm1 : ∀ a k, 1 ≤ k → k + 1 < p a → 2 * E.mu (y a k) = E.mu (y a (k - 1)) + E.mu (y a (k + 1)) := by
    intro a k hk hl
    have h1 : E.N (y a k) = {y a (k - 1), y a (k + 1)} := by
      ext j; rw [Ny a k hk (by omega)]; simp [hl]
    rw [E.mu_harm, h1, Finset.sum_pair (ylt a k hl).symm]
  have harm2 : ∀ a k, 1 ≤ k → k + 1 = p a → 2 * E.mu (y a k) = E.mu (y a (k - 1)) := by
    intro a k hk hl
    have h1 : E.N (y a k) = {y a (k - 1)} := by
      ext j; rw [Ny a k hk (by omega)]; simp [show ¬ k + 1 < p a by omega]
    rw [E.mu_harm, h1, Finset.sum_singleton]
  have mark : ∀ a k, k < p a → E.mu (y a k) = E.mu c - k * q a := by
    intro a k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · change E.mu c = _; simp
        · rw [y1]; simp [q]
      · have h3 := harm1 a (k - 1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega), ih (k - 1) (by omega) (by omega), ih (k - 1 - 1) (by omega) (by omega)] at h3
        have h4 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
        have h5 : ((k - 1 - 1 : ℕ) : ℤ) = k - 2 := by omega
        rw [h4, h5] at h3
        linarith
  have hend : ∀ a, (p a : ℤ) * q a = E.mu c := by
    intro a
    have h1 := hp a
    have h3 := harm2 a (p a - 1) (by omega) (by omega)
    rw [mark a _ (by omega), mark a _ (by omega)] at h3
    have h4 : ((p a - 1 : ℕ) : ℤ) = p a - 1 := by omega
    have h5 : ((p a - 1 - 1 : ℕ) : ℤ) = p a - 2 := by omega
    rw [h4, h5] at h3
    linarith
  refine ⟨⟨c, y, p, q, fun _ => rfl, hp, fun a => ?_, hend, ?_, mark, yne, ?_, ?_, Nc, Ny⟩⟩
  · have h1 := hend a; have h3 := E.pos c
    by_contra h
    have : (p a : ℤ) * q a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    omega
  · have h1 := E.mu_harm c
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp e, Fin.sum_univ_three] at h1
    change E.mu c - E.mu (x 0) + (E.mu c - E.mu (x 1)) + (E.mu c - E.mu (x 2)) = _
    change 2 * E.mu c = E.mu (x 0) + E.mu (x 1) + E.mu (x 2) at h1
    linarith
  · intro a k b l hk hka hl hlb h
    have h1 : d (y a k) = k := pV a k hk hka
    have h3 : d (y b l) = l := pV b l hl hlb
    have hkl : k = l := by rw [← h1, h, h3]
    subst hkl
    refine ⟨?_, rfl⟩
    clear hl h1 h3
    induction k, hk using Nat.le_induction with
    | base => exact hxinj a b h
    | succ k hk ih =>
      apply ih (by omega) (by omega)
      have h4 := (ypred a (k + 1) (by omega) hka)
      have h5 := (ypred b (k + 1) (by omega) hlb)
      simp only [Nat.add_sub_cancel] at h4 h5
      obtain ⟨l, _, h6, h7⟩ := hlow _ (yne a (k + 1) (by omega) hka)
      have e1 : y a k = l := by
        by_contra hc; have := h7 _ h4.1 hc; omega
      have e2 : y b k = l := by
        by_contra hc
        have h8 := h5.1; rw [← h] at h8
        have := h7 _ h8 hc; rw [h] at this; omega
      rw [e1, e2]
  · intro i hi
    suffices H : ∀ n i, i ≠ c → d i = n → ∃ a k, 1 ≤ k ∧ k < p a ∧ y a k = i from H _ i hi rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hdn
      obtain ⟨j, hj, h4, _⟩ := hlow i hi
      by_cases hjc : j = c
      · obtain ⟨a, ha⟩ := (Nc i).mp (by rw [← hjc]; exact E.N_symm.mp hj)
        exact ⟨a, 1, le_rfl, by have := hp a; omega, ha.symm⟩
      · obtain ⟨a, k, hk, hka, hy⟩ := ih (d j) (by omega) j hjc rfl
        have h5 : i ∈ E.N (y a k) := by rw [hy]; exact E.N_symm.mp hj
        rcases (Ny a k hk hka i).mp h5 with h6 | ⟨h6, h7⟩
        · have h7 := (ypred a k hk hka).2
          rw [← h6, hy] at h7; omega
        · exact ⟨a, k + 1, by omega, h6, h7.symm⟩

namespace Arms
variable {E : Ext I} (A : Arms E)

/-- A sum over the nodes. -/
theorem sum_nodes {R : Type} [AddCommMonoid R] (f : I → R) :
    ∑ i, f i = f A.c + ∑ a, ∑ k ∈ Finset.Ico 1 (A.p a), f (A.y a k) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A.c), Finset.sum_sigma']
  congr 1
  symm
  refine Finset.sum_nbij (fun x => A.y x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, k⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico] at h
    exact Finset.mem_erase.mpr ⟨A.ne a k h.1 h.2, Finset.mem_univ _⟩
  · rintro ⟨a, k⟩ h ⟨b, l⟩ h' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, true_and, Finset.coe_Ico, Set.mem_Ico] at h h'
    obtain ⟨h1, h2⟩ := A.inj a k b l h.1 h.2 h'.1 h'.2 he
    subst h1; subst h2; rfl
  · intro i hi
    obtain ⟨a, k, h1, h2, h3⟩ := A.cover i (Finset.ne_of_mem_erase hi)
    exact ⟨⟨a, k⟩, by simp [h1, h2], h3⟩

theorem card_nodes : (Fintype.card I : ℤ) = A.p 0 + A.p 1 + A.p 2 - 2 := by
  have h := A.sum_nodes (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, Nat.card_Ico, Finset.card_univ, nsmul_eq_mul, mul_one, Fin.sum_univ_three] at h
  have := A.hp 0; have := A.hp 1; have := A.hp 2
  rw [h]; omega

/-- The row of the form at the branch node. -/
theorem row_c (g : I → ℤ) : ∑ j, E.C A.c j * g j = 2 * g A.c - (g (A.y 0 1) + g (A.y 1 1) + g (A.y 2 1)) := by
  classical
  rw [E.row]; congr 1
  have : E.N A.c = Finset.univ.image (fun a => A.y a 1) := by
    ext j; rw [A.Nc]; simp [eq_comm]
  rw [this, Finset.sum_image, Fin.sum_univ_three]
  intro a _ b _ h
  exact (A.inj a 1 b 1 le_rfl (by have := A.hp a; omega) le_rfl (by have := A.hp b; omega) h).1

theorem yy (a : Fin 3) (k : ℕ) (hk : k + 1 < A.p a) : A.y a (k - 1) ≠ A.y a (k + 1) := by
  intro h
  have h1 := A.mark a (k - 1) (by omega)
  have h2 := A.mark a (k + 1) hk
  rw [h, h2] at h1
  have := A.hq a
  have h3 : ((k - 1 : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) := by omega
  nlinarith

/-- The row at an inner node of an arm. -/
theorem row_y (a : Fin 3) (k : ℕ) (hk : 1 ≤ k) (hl : k + 1 < A.p a) (g : I → ℤ) :
    ∑ j, E.C (A.y a k) j * g j = 2 * g (A.y a k) - (g (A.y a (k - 1)) + g (A.y a (k + 1))) := by
  rw [E.row]; congr 1
  have : E.N (A.y a k) = {A.y a (k - 1), A.y a (k + 1)} := by
    ext j; rw [A.Ny a k hk (by omega)]; simp [hl]
  rw [this, Finset.sum_pair (A.yy a k hl)]

/-- The row at the end of an arm. -/
theorem row_end (a : Fin 3) (k : ℕ) (hk : 1 ≤ k) (hl : k + 1 = A.p a) (g : I → ℤ) :
    ∑ j, E.C (A.y a k) j * g j = 2 * g (A.y a k) - g (A.y a (k - 1)) := by
  rw [E.row]; congr 1
  have : E.N (A.y a k) = {A.y a (k - 1)} := by
    ext j; rw [A.Ny a k hk (by omega)]; simp [show ¬ k + 1 < A.p a by omega]
  rw [this, Finset.sum_singleton]

/-- The extra node is the end of an arm with `q = 1`. -/
theorem o_end (h3 : ∃ i, 3 ≤ E.mu i) : ∃ a, A.q a = 1 ∧ E.o = A.y a (A.p a - 1) := by
  have hc : 3 ≤ E.mu A.c := by
    have h0 := A.hq 0; have h1 := A.hq 1; have h2 := A.hq 2; have := A.sum; omega
  have hne : E.o ≠ A.c := by intro h; have := E.mu_o; rw [h] at this; omega
  obtain ⟨a, k, h1, h2, h4⟩ := A.cover _ hne
  have h5 := A.mark a k h2
  rw [h4, E.mu_o, ← A.end_ a] at h5
  have h6 : ((A.p a : ℤ) - k) * A.q a = 1 := by linarith
  have h7 : A.q a = 1 := by
    have := A.hq a
    have h8 : (1 : ℤ) ≤ (A.p a : ℤ) - k := by omega
    nlinarith
  rw [h7, mul_one] at h6
  exact ⟨a, h7, by rw [← h4]; congr 1; omega⟩

end Arms
end L93Arms

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

/-- Renumber the arms. -/
def Arms.perm (A : Arms E) (σ : Equiv.Perm (Fin 3)) : Arms E where
  c := A.c
  y a := A.y (σ a)
  p a := A.p (σ a)
  q a := A.q (σ a)
  y0 a := A.y0 _
  hp a := A.hp _
  hq a := A.hq _
  end_ a := A.end_ _
  sum := by
    have h := Equiv.sum_comp σ A.q
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    rw [h, A.sum]
  mark a k h := A.mark _ k h
  ne a k h h' := A.ne _ k h h'
  inj a k b l h1 h2 h3 h4 h := by
    obtain ⟨h5, h6⟩ := A.inj _ k _ l h1 h2 h3 h4 h
    exact ⟨σ.injective h5, h6⟩
  cover i hi := by
    obtain ⟨a, k, h1, h2, h3⟩ := A.cover i hi
    exact ⟨σ.symm a, k, h1, by simpa using h2, by simpa using h3⟩
  Nc j := by
    rw [A.Nc]
    constructor
    · rintro ⟨a, h⟩; exact ⟨σ.symm a, by simpa using h⟩
    · rintro ⟨a, h⟩; exact ⟨σ a, h⟩
  Ny a k h1 h2 j := A.Ny _ k h1 h2 j

/-- Arms in order: the extra node ends arm 0; `s` and `b` are the gaps of the end marks. -/
structure Std (E : Ext I) extends Arms E where
  s : ℕ
  b : ℕ
  hsb : s ≤ b
  hb : b ≤ 1
  q0 : q 0 = 1
  q1 : q 1 = 1 + s
  q2 : q 2 = 1 + s + b
  p0 : p 0 = 3 + 2 * s + b
  p1 : p 1 + s = 3 + b
  p2 : p 2 + b = 3
  M : E.mu c = 3 + 2 * s + b
  ho : E.o = y 0 (p 0 - 1)

theorem exists_std (h3 : ∃ i, 3 ≤ E.mu i) : Nonempty (Std E) := by
  obtain ⟨A⟩ := exists_arms E h3
  obtain ⟨a, ha, ho⟩ := A.o_end h3
  obtain ⟨σ, h0, h12⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ A.q (σ 1) ≤ A.q (σ 2) := by
    let τ := Equiv.swap (0 : Fin 3) a
    rcases le_total (A.q (τ 1)) (A.q (τ 2)) with h | h
    · exact ⟨τ, by simp [τ], h⟩
    · refine ⟨(Equiv.swap 1 2).trans τ, ?_, ?_⟩
      · have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        rw [Equiv.trans_apply, h0]; simp [τ]
      · have h1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
        have h2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
        rw [Equiv.trans_apply, Equiv.trans_apply, h1, h2]; exact h
  let A' := A.perm σ
  have q0 : A'.q 0 = 1 := by change A.q (σ 0) = 1; rw [h0, ha]
  have hle : A'.q 1 ≤ A'.q 2 := h12
  have hs := A'.sum
  have e0 := A'.end_ 0; have e1 := A'.end_ 1; have e2 := A'.end_ 2
  have h1 := A'.hq 1; have h2 := A'.hq 2
  have p1 := A'.hp 1; have p2 := A'.hp 2
  rw [q0] at hs e0
  rw [← hs] at e0 e1 e2
  have key : (A'.q 1 = 1 ∧ A'.q 2 = 1 ∧ A'.p 1 = 3 ∧ A'.p 2 = 3) ∨ (A'.q 1 = 1 ∧ A'.q 2 = 2 ∧ A'.p 1 = 4 ∧ A'.p 2 = 2) ∨
      (A'.q 1 = 2 ∧ A'.q 2 = 3 ∧ A'.p 1 = 3 ∧ A'.p 2 = 2) := by
    have h4 : A'.p 2 ≤ 3 := by
      by_contra h
      have : (4 : ℤ) ≤ A'.p 2 := by omega
      nlinarith
    have h5 : A'.p 2 = 2 ∨ A'.p 2 = 3 := by omega
    rcases h5 with h5 | h5
    · rw [h5] at e2; push_cast at e2
      have h6 : A'.q 2 = 1 + A'.q 1 := by linarith
      have h7 : ((A'.p 1 : ℤ) - 2) * A'.q 1 = 2 := by rw [h6] at e1; linarith
      have h8 : A'.q 1 ≤ 2 := by
        have : (1 : ℤ) ≤ (A'.p 1 : ℤ) - 2 := by
          by_contra h
          have := mul_nonpos_of_nonpos_of_nonneg (show (A'.p 1 : ℤ) - 2 ≤ 0 by omega) (by omega : 0 ≤ A'.q 1)
          omega
        nlinarith
      have h9 : A'.q 1 = 1 ∨ A'.q 1 = 2 := by omega
      rcases h9 with h9 | h9 <;> rw [h9] at h7 h6
      · right; left; exact ⟨h9, by omega, by omega, h5⟩
      · right; right; exact ⟨h9, by omega, by omega, h5⟩
    · rw [h5] at e2; push_cast at e2
      have h6 : A'.q 2 = 1 := by omega
      have h7 : A'.q 1 = 1 := by omega
      left; refine ⟨h7, h6, ?_, h5⟩
      rw [h7, h6] at e1; omega
  have ho' : E.o = A'.y 0 (A'.p 0 - 1) := by change E.o = A.y (σ 0) (A.p (σ 0) - 1); rw [h0]; exact ho
  have mk : ∀ s b : ℕ, s ≤ b → b ≤ 1 → A'.q 1 = 1 + s → A'.q 2 = 1 + s + b → A'.p 1 + s = 3 + b → A'.p 2 + b = 3 → Nonempty (Std E) := by
    intro s b h1 h2 h3 h4 h5 h6
    refine ⟨⟨A', s, b, h1, h2, q0, h3, h4, ?_, h5, h6, ?_, ho'⟩⟩
    · rw [h3, h4] at e0; omega
    · rw [← hs, h3, h4]; ring
  rcases key with ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩
  · exact mk 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact mk 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact mk 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

namespace Std
variable (A : Std E)

theorem sb : (A.s = 0 ∧ A.b = 0) ∨ (A.s = 0 ∧ A.b = 1) ∨ (A.s = 1 ∧ A.b = 1) := by
  have := A.hsb; have := A.hb; omega

theorem card : Fintype.card I = 7 + A.s + A.b := by
  have h := A.card_nodes
  have := A.p0; have := A.p1; have := A.p2; have := A.hsb; have := A.hb
  omega

/-- A sum of a function of the marks. -/
theorem sum_mu (f : ℤ → ℤ) : ∑ i, f (E.mu i) = f (E.mu A.c) + (∑ k ∈ Finset.Ico 1 (A.p 0), f (E.mu A.c - k * A.q 0) +
    ∑ k ∈ Finset.Ico 1 (A.p 1), f (E.mu A.c - k * A.q 1) + ∑ k ∈ Finset.Ico 1 (A.p 2), f (E.mu A.c - k * A.q 2)) := by
  rw [A.sum_nodes (fun i => f (E.mu i)), Fin.sum_univ_three]
  congr 1
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl (fun k hk => by rw [A.mark 0 k (Finset.mem_Ico.mp hk).2])
    · exact Finset.sum_congr rfl (fun k hk => by rw [A.mark 1 k (Finset.mem_Ico.mp hk).2])
  · exact Finset.sum_congr rfl (fun k hk => by rw [A.mark 2 k (Finset.mem_Ico.mp hk).2])

/-- The deficits of the small marks at the thresholds two, three and four, and the sum of all marks. -/
theorem deficits : ∑ i, max (2 - E.mu i) 0 = 3 - A.s - A.b ∧ ∑ i, max (3 - E.mu i) 0 = 9 - 3 * A.s - 2 * A.b ∧
    ∑ i, max (4 - E.mu i) 0 = 16 - 5 * A.s - 2 * A.b ∧ 2 * ∑ i, E.mu i = (3 + 2 * A.s + A.b) * (8 + A.s + A.b) := by
  have hp0 := A.p0; have hp1 := A.p1; have hp2 := A.p2
  have h2 := A.sum_mu (fun x => max (2 - x) 0)
  have h3 := A.sum_mu (fun x => max (3 - x) 0)
  have h4 := A.sum_mu (fun x => max (4 - x) 0)
  have h1 := A.sum_mu (fun x => x)
  rw [A.M, A.q0, A.q1, A.q2] at h1 h2 h3 h4
  rcases A.sb with ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
  · have e0 : A.p 0 = 3 := by omega
    have e1 : A.p 1 = 3 := by omega
    have e2 : A.p 2 = 3 := by omega
    rw [e0, e1, e2, hs, hb] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, hs, hb]; decide
  · have e0 : A.p 0 = 4 := by omega
    have e1 : A.p 1 = 4 := by omega
    have e2 : A.p 2 = 2 := by omega
    rw [e0, e1, e2, hs, hb] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, hs, hb]; decide
  · have e0 : A.p 0 = 6 := by omega
    have e1 : A.p 1 = 3 := by omega
    have e2 : A.p 2 = 2 := by omega
    rw [e0, e1, e2, hs, hb] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, hs, hb]; decide

omit [DecidableEq I] in
theorem sum_ge (mu : I → ℤ) (S : Finset I) (a : ℤ) : a * S.card - ∑ i, max (a - mu i) 0 ≤ ∑ i ∈ S, mu i := by
  have h1 : ∑ i ∈ S, max (a - mu i) 0 ≤ ∑ i, max (a - mu i) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => le_max_right _ _)
  have h2 : ∑ i ∈ S, (a - mu i) ≤ ∑ i ∈ S, max (a - mu i) 0 := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-- The least sum of `k` marks. -/
theorem sum_low (S : Finset I) : 2 * (S.card : ℤ) - (3 - A.s - A.b) ≤ ∑ i ∈ S, E.mu i ∧
    3 * (S.card : ℤ) - (9 - 3 * A.s - 2 * A.b) ≤ ∑ i ∈ S, E.mu i ∧ 4 * (S.card : ℤ) - (16 - 5 * A.s - 2 * A.b) ≤ ∑ i ∈ S, E.mu i := by
  obtain ⟨h2, h3, h4, _⟩ := A.deficits
  exact ⟨by rw [← h2]; exact sum_ge _ S 2, by rw [← h3]; exact sum_ge _ S 3, by rw [← h4]; exact sum_ge _ S 4⟩

/-- Each mark is a product `j * q` with `j < p`: so an integer prime to six, and to five when `s = 1`, is prime to all marks. -/
theorem coprime {t : ℕ} (h2 : ¬ 2 ∣ t) (h3 : ¬ 3 ∣ t) (h5 : A.s = 1 → ¬ 5 ∣ t) (i : I) : IsCoprime (t : ℤ) (E.mu i) := by
  have c2 : IsCoprime (t : ℤ) 2 := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  have c3 : IsCoprime (t : ℤ) 3 := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
  have c1 : IsCoprime (t : ℤ) 1 := isCoprime_one_right
  have c4 : IsCoprime (t : ℤ) 4 := by have := c2.mul_right c2; norm_num at this; exact this
  have c6 : IsCoprime (t : ℤ) 6 := by have := c2.mul_right c3; norm_num at this; exact this
  have hlt : ∀ i, E.mu i ≤ E.mu A.c ∧ (E.mu i = 5 → A.s = 1) := by
    intro i
    by_cases h : i = A.c
    · subst h; exact ⟨le_rfl, fun h => by have := A.M; have := A.hsb; have := A.hb; omega⟩
    · obtain ⟨a, k, h1, h4, rfl⟩ := A.cover i h
      have h6 := A.mark a k h4
      have h7 := A.hq a
      have h8 : 0 ≤ (k : ℤ) * A.q a := by positivity
      refine ⟨by linarith, fun h => ?_⟩
      have := A.M; have := A.hsb; have := A.hb
      by_contra hs
      have : A.s = 0 := by omega
      omega
  have h1 := E.pos i
  obtain ⟨h4, h6⟩ := hlt i
  have h7 := A.M; have := A.hsb; have := A.hb
  have h8 : E.mu i ≤ 6 := by omega
  have h9 : E.mu i = 1 ∨ E.mu i = 2 ∨ E.mu i = 3 ∨ E.mu i = 4 ∨ E.mu i = 5 ∨ E.mu i = 6 := by omega
  rcases h9 with h | h | h | h | h | h
  · rw [h]; exact c1
  · rw [h]; exact c2
  · rw [h]; exact c3
  · rw [h]; exact c4
  · rw [h]; exact Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (h5 (h6 h))).symm
  · rw [h]; exact c6

/-- `t` is prime to the marks and below each sum of `d + 1` marks. -/
def Good (E : Ext I) (d t : ℕ) : Prop :=
  1 ≤ t ∧ (∀ i, IsCoprime (t : ℤ) (E.mu i)) ∧ ∀ S : Finset I, d + 1 ≤ S.card → (t : ℤ) < ∑ i ∈ S, E.mu i

/-- **Enough zeros.** In dimension `d` there are `d - 1` good integers, except: `d = 3` with `s = b = 0`, and `d = 4 + b - s`; there one
integer is missing and the next candidate meets the bound. (With `s = b = 0`, `d` at least five is also excluded: the full space and a mirror.) -/
theorem enough {d : ℕ} (h3 : 3 ≤ d) (hd : d ≤ 6 + A.s + A.b) (h0 : A.b = 0 → d ≤ 4) :
    (∃ T : Finset ℕ, d ≤ T.card + 1 ∧ ∀ t ∈ T, Good E d t) ∨
    (A.s = 0 ∧ A.b = 0 ∧ d = 3 ∧ Good E d 1 ∧ (∀ i, IsCoprime (5 : ℤ) (E.mu i))) ∨
    (d + A.s = 4 + A.b ∧ (∀ i, IsCoprime ((7 + 4 * A.b : ℕ) : ℤ) (E.mu i)) ∧
      ∃ T : Finset ℕ, d = T.card + 2 ∧ (∀ t ∈ T, Good E d t) ∧ ∀ x : ℤ, ∏ t ∈ T, (x - (t : ℤ)) =
        (x - 1) * (x - (5 + 2 * A.s)) * (if A.b = A.s then 1 else x - 7)) := by
  have cop : ∀ t : ℕ, ¬ 2 ∣ t → ¬ 3 ∣ t → (A.s = 1 → ¬ 5 ∣ t) → ∀ i, IsCoprime (t : ℤ) (E.mu i) := fun t h2 h3 h5 i => A.coprime h2 h3 h5 i
  have good : ∀ t : ℕ, 1 ≤ t → ¬ 2 ∣ t → ¬ 3 ∣ t → (A.s = 1 → ¬ 5 ∣ t) →
      ((t : ℤ) < 2 * (d + 1) - (3 - A.s - A.b) ∨ (t : ℤ) < 3 * (d + 1) - (9 - 3 * A.s - 2 * A.b) ∨
        (t : ℤ) < 4 * (d + 1) - (16 - 5 * A.s - 2 * A.b)) → Good E d t := by
    intro t h1 h2 h3 h5 hb
    refine ⟨h1, cop t h2 h3 h5, fun S hS => ?_⟩
    obtain ⟨h6, h7, h8⟩ := A.sum_low S
    have : ((d : ℤ) + 1) ≤ S.card := by exact_mod_cast hS
    rcases hb with h | h | h <;> omega
  rcases A.sb with ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
  · have hd4 := h0 hb
    have : d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl
    · right; left
      exact ⟨hs, hb, rfl, good 1 le_rfl (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num), cop 5 (by norm_num) (by norm_num) (by omega)⟩
    · right; right
      refine ⟨by omega, cop _ (by rw [hb]; norm_num) (by rw [hb]; norm_num) (by omega), {1, 5}, rfl, ?_, fun x => ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
      · rw [Finset.prod_pair (by norm_num), hs, hb]; simp
  · have h6 : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨{1, 5}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
    · left; refine ⟨{1, 5, 7}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
    · right; right
      refine ⟨by omega, cop _ (by rw [hb]; norm_num) (by rw [hb]; norm_num) (by omega), {1, 5, 7}, rfl, ?_, fun x => ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
      · rw [Finset.prod_insert (by decide), Finset.prod_pair (by norm_num), hs, hb]; simp; ring
    · left; refine ⟨{1, 5, 7, 11, 13}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
    · left; refine ⟨{1, 5, 7, 11, 13, 17}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by omega) (by rw [hs, hb]; norm_num)
  · have h6 : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · left; refine ⟨{1, 7}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)
    · right; right
      refine ⟨by omega, cop _ (by rw [hb]; norm_num) (by rw [hb]; norm_num) (by rw [hb]; norm_num), {1, 7}, rfl, ?_, fun x => ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)
      · rw [Finset.prod_pair (by norm_num), hs, hb]; simp
    · left; refine ⟨{1, 7, 11, 13}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)
    · left; refine ⟨{1, 7, 11, 13, 17}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)
    · left; refine ⟨{1, 7, 11, 13, 17, 19}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)
    · left; refine ⟨{1, 7, 11, 13, 17, 19, 23}, by decide, fun t ht => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact good _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hs, hb]; norm_num)

end Std
end L93Arms

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "α" => F16.simpleRoot

/-- All roots have one length. -/
def SL (M : CoxeterMatrix B) (s : B → ℝ) (Φ : Datum B) : Prop := ∃ L : ℝ, 0 < L ∧ ∀ β ∈ Φ.R, qf M s β β = 2 * L

theorem qf_add_left (s : B → ℝ) (g g' h : B → ℤ) : qf M s (g + g') h = qf M s g h + qf M s g' h := by
  have h1 := qf_sub_left (M := M) s (g + g') g' h
  rw [add_sub_cancel_right] at h1; linarith

theorem qf_add_right (s : B → ℝ) (g h h' : B → ℤ) : qf M s g (h + h') = qf M s g h + qf M s g h' := by
  rw [qf_comm, qf_add_left, qf_comm s h, qf_comm s h']

theorem qf_smul_left (s : B → ℝ) (k : ℤ) (g h : B → ℤ) : qf M s (k • g) h = k * qf M s g h := by
  simp only [qf, sv_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem qf_smul_right (s : B → ℝ) (k : ℤ) (g h : B → ℤ) : qf M s g (k • h) = k * qf M s g h := by
  rw [qf_comm, qf_smul_left, qf_comm]

theorem qf_neg_left (s : B → ℝ) (g h : B → ℤ) : qf M s (-g) h = - qf M s g h := by
  have := qf_smul_left (M := M) s (-1) g h
  simpa using this

theorem qf_neg_right (s : B → ℝ) (g h : B → ℤ) : qf M s g (-h) = - qf M s g h := by
  rw [qf_comm, qf_neg_left, qf_comm]

theorem qf_sum_left {ι : Type} (S : Finset ι) (s : B → ℝ) (g : ι → B → ℤ) (h : B → ℤ) :
    qf M s (∑ i ∈ S, g i) h = ∑ i ∈ S, qf M s (g i) h := by
  induction S using Finset.induction_on with
  | empty => have := qf_smul_left (M := M) s 0 0 h; simpa using this
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qf_add_left, ih]

theorem qf_sum_right {ι : Type} (S : Finset ι) (s : B → ℝ) (h : B → ℤ) (g : ι → B → ℤ) :
    qf M s h (∑ i ∈ S, g i) = ∑ i ∈ S, qf M s h (g i) := by
  rw [qf_comm, qf_sum_left]; exact Finset.sum_congr rfl (fun i _ => qf_comm s _ _)

theorem qf_nonneg (cs : CoxeterSystem M W) {s : B → ℝ} (hs : ∀ i, 0 < s i) {g : B → ℤ} (hg : g ≠ 0) : 0 < qf M s g g := by
  apply F16.Glue.geometricForm_pos cs
  intro h
  apply hg
  apply sv_inj hs
  rw [h]; ext j; rw [sv_apply]; simp

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

/-- The pairing of two roots. -/
theorem pr_qf {L : ℝ} (hL : 0 < L) (h : ∀ β ∈ Φ.R, qf M s β β = 2 * L) {β : B → ℤ} (hβ : β ∈ Φ.R) (γ : B → ℤ) :
    (val (Φ.cor β) γ : ℝ) * L = qf M s β γ := by
  have := cor_form m hβ γ
  rw [h β hβ] at this; linarith

theorem pr_symm (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : val (Φ.cor β) γ = val (Φ.cor γ) β := by
  obtain ⟨L, hL, h⟩ := h
  have h1 := pr_qf m hL h hβ γ
  have h2 := pr_qf m hL h hγ β
  rw [qf_comm, ← h2] at h1
  exact_mod_cast mul_right_cancel₀ hL.ne' h1

/-- Two roots that are not opposite have pairing at least `-1`. -/
theorem pr_ge (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hne : β + γ ≠ 0) : -1 ≤ val (Φ.cor β) γ := by
  obtain ⟨L, hL, h⟩ := h
  have h1 := pr_qf m hL h hβ γ
  have h2 := qf_nonneg cs m.pos hne
  rw [qf_add_left, qf_add_right, qf_add_right, h β hβ, h γ hγ, qf_comm s γ β, ← h1] at h2
  have h3 : (0 : ℝ) < 2 + (val (Φ.cor β) γ : ℝ) := by
    by_contra hc
    have : (2 + (val (Φ.cor β) γ : ℝ)) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) hL.le
    nlinarith
  have h4 : (0 : ℤ) < 2 + val (Φ.cor β) γ := by exact_mod_cast h3
  omega

theorem pr_neg_left (h : SL M s Φ) {β : B → ℤ} (hβ : β ∈ Φ.R) (γ : B → ℤ) : val (Φ.cor (-β)) γ = - val (Φ.cor β) γ := by
  obtain ⟨L, hL, h⟩ := h
  have h1 := pr_qf m hL h hβ γ
  have h2 := pr_qf m hL h (neg_mem Φ hβ) γ
  rw [qf_neg_left, ← h1] at h2
  have : ((val (Φ.cor (-β)) γ : ℤ) : ℝ) * L = ((- val (Φ.cor β) γ : ℤ) : ℝ) * L := by push_cast; linarith
  exact_mod_cast mul_right_cancel₀ hL.ne' this

/-- The nodes of the extended diagram as roots. -/
def nd (mk : B → ℕ) : Option B → B → ℤ
  | none => -(fun i => (mk i : ℤ))
  | some i => Pi.single i 1

def mko (mk : B → ℕ) : Option B → ℤ
  | none => 1
  | some i => mk i

omit m in
theorem nd_sum (mk : B → ℕ) (v : Option B → ℤ) : ∑ j, v j • nd mk j = fun i => v (some i) - v none * mk i := by
  rw [Fintype.sum_option]
  funext i
  simp only [nd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp; ring

omit [Fintype B] [DecidableEq B] m in
theorem val_sum_right [Fintype B] {ι : Type} (S : Finset ι) (Y : B → ℤ) (g : ι → B → ℤ) : val Y (∑ i ∈ S, g i) = ∑ i ∈ S, val Y (g i) := by
  simp only [val, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The extended diagram.** -/
noncomputable def ext (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) : Ext (Option B) := by
  have hR : ∀ i, nd mk i ∈ Φ.R := by
    rintro (_ | i)
    · exact neg_mem Φ hm
    · exact Φ.simple_mem i
  have harm : ∀ i, ∑ j, val (Φ.cor (nd mk i)) (nd mk j) * mko mk j = 0 := by
    intro i
    have h1 := congrArg (val (Φ.cor (nd mk i))) (nd_sum mk (mko mk))
    rw [val_sum_right] at h1
    simp only [val_smul] at h1
    have h3 : (fun i => mko mk (some i) - mko mk none * (mk i : ℤ)) = 0 := by funext j; simp [mko]
    rw [h3] at h1
    have h4 : val (Φ.cor (nd mk i)) 0 = 0 := by simp [val]
    rw [h4] at h1
    rw [← h1]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hdom : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) (fun i => (mk i : ℤ)) := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) _ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    omega
  have hne : ∀ i, (fun i => (mk i : ℤ)) ≠ Pi.single i 1 := by
    intro i he
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    have h1 := congrFun he j
    simp only [Pi.single_apply, hj, if_false] at h1
    have := hmp j; omega
  have hoff0 : ∀ i, val (Φ.cor (Pi.single i 1)) (nd mk none) = 0 ∨ val (Φ.cor (Pi.single i 1)) (nd mk none) = -1 := by
    intro i
    have h1 := hdom i
    have h3 := pr_ge m h (Φ.simple_mem i) (neg_mem Φ hm) (by rw [← sub_eq_add_neg, sub_ne_zero]; exact (hne i).symm)
    change val _ (-_) = 0 ∨ val _ (-_) = -1
    rw [val_neg] at h3 ⊢; omega
  have hsym : ∀ i j, val (Φ.cor (nd mk i)) (nd mk j) = val (Φ.cor (nd mk j)) (nd mk i) := fun i j => pr_symm m h (hR i) (hR j)
  have hoff : ∀ i j, i ≠ j → val (Φ.cor (nd mk i)) (nd mk j) = 0 ∨ val (Φ.cor (nd mk i)) (nd mk j) = -1 := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · rw [hsym]; exact hoff0 j
    · exact hoff0 i
    · have hij' : i ≠ j := fun h => hij (by rw [h])
      have h1 := I.off i j hij'
      have h3 := pr_ge m h (Φ.simple_mem i) (Φ.simple_mem j) (by
        intro he; have := congrFun he i; simp [Pi.single_apply, hij'] at this)
      have e1 : nd mk (some i) = Pi.single i 1 := rfl
      have e2 : nd mk (some j) = Pi.single j 1 := rfl
      rw [e1, e2, val_single]
      rw [val_single] at h3; omega
  have hbig : ∀ i, ∃ j, j ≠ i ∧ val (Φ.cor (nd mk i)) (nd mk j) = -1 := by
    intro i
    by_contra! hc
    have h1 := harm i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h3 : ∑ j ∈ Finset.univ.erase i, val (Φ.cor (nd mk i)) (nd mk j) * mko mk j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      rcases hoff i j hji.symm with h4 | h4
      · rw [h4, zero_mul]
      · exact absurd h4 (hc j hji)
    rw [h3, Φ.cor_self _ (hR i)] at h1
    have : 0 < mko mk i := by
      rcases i with _ | i
      · simp [mko]
      · have := hmp i; simp only [mko]; omega
    omega
  refine
    { C := fun i j => val (Φ.cor (nd mk i)) (nd mk j)
      mu := mko mk
      o := none
      diag := fun i => Φ.cor_self _ (hR i)
      symm := hsym
      off := hoff
      harm := harm
      pos := ?_
      mu_o := rfl
      ker := ?_
      conn := ?_ }
  · rintro (_ | i)
    · simp [mko]
    · have := hmp i; simp only [mko]; omega
  · intro v hv
    obtain ⟨L, hL, hL'⟩ := h
    have h1 : ((∑ i, ∑ j, v i * v j * val (Φ.cor (nd mk i)) (nd mk j) : ℤ) : ℝ) * L =
        qf M s (∑ i, v i • nd mk i) (∑ i, v i • nd mk i) := by
      rw [qf_sum_left]
      simp only [qf_sum_right, qf_smul_left, qf_smul_right]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← pr_qf m hL hL' (hR i)]; ring
    have h3 : (∑ i, v i • nd mk i) = 0 := by
      by_contra hc
      have h4 := qf_nonneg cs m.pos hc
      rw [← h1] at h4
      have h5 : ((∑ i, ∑ j, v i * v j * val (Φ.cor (nd mk i)) (nd mk j) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hv
      nlinarith
    rw [nd_sum] at h3
    have h4 : ∀ i, v (some i) = v none * mk i := fun i => by have := congrFun h3 i; simp only [Pi.zero_apply] at this; linarith
    have h5 : ∀ i, v i = v none * mko mk i := by
      rintro (_ | i)
      · simp [mko]
      · exact h4 i
    intro i j
    rw [h5 i, h5 j]; ring
  · intro S hS hU
    let S' : Finset B := Finset.univ.filter (fun i => some i ∈ S)
    by_cases h1 : S'.Nonempty
    · by_cases h3 : S' = Finset.univ
      · have h4 : none ∉ S := by
          intro h5
          apply hU
          rw [Finset.eq_univ_iff_forall]
          rintro (_ | i)
          · exact h5
          · have : i ∈ S' := by rw [h3]; exact Finset.mem_univ i
            simpa [S'] using this
        obtain ⟨j, hj, h5⟩ := hbig none
        refine ⟨none, h4, j, ?_, h5⟩
        rcases j with _ | j
        · exact absurd rfl hj
        · have : j ∈ S' := by rw [h3]; exact Finset.mem_univ j
          simpa [S'] using this
      · obtain ⟨i, hi, j, hj, h4⟩ := I.conn S' h1 h3
        refine ⟨some i, by simpa [S'] using hi, some j, by simpa [S'] using hj, ?_⟩
        have hij : some i ≠ some j := by rintro h; rw [Option.some_inj] at h; subst h; exact hi hj
        rcases hoff _ _ hij with h5 | h5
        · exfalso
          have e1 : nd mk (some i) = Pi.single i 1 := rfl
          have e2 : nd mk (some j) = Pi.single j 1 := rfl
          rw [e1, e2, val_single] at h5; omega
        · exact h5
    · have h3 : S = {none} := by
        ext i
        rcases i with _ | i
        · simp only [Finset.mem_singleton, iff_true]
          obtain ⟨j, hj⟩ := hS
          rcases j with _ | j
          · exact hj
          · exact absurd ⟨j, by simpa [S'] using hj⟩ h1
        · simp only [Finset.mem_singleton, reduceCtorEq, iff_false]
          intro hi; exact h1 ⟨i, by simpa [S'] using hi⟩
      obtain ⟨j, hj, h5⟩ := hbig none
      refine ⟨j, by rw [h3]; simpa using hj, none, by rw [h3]; simp, ?_⟩
      rw [hsym]; exact h5

/-- Labels at most three: one length. -/
theorem sl_of_labels (hirr : F16.IsIrreducible M) (hint : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3) : SL M s Φ := by
  have hsc : ∀ i j, M i j = 3 → s i = s j := by
    intro i j hij
    have h1 : ∀ i j, M i j = 3 → ∃ z : ℕ, s j = z * s i := by
      intro i j hij
      obtain ⟨w, k, h1, h2⟩ := m.cor _ (Φ.simple_mem i)
      have h3 := h2 (Pi.single j 1)
      rw [val_single, sv_single, map_smul, smul_eq_mul] at h3
      rw [sv_single] at h1
      have hk := m.pos k
      have h4 : (F16.CoxeterSystem.geometricRepresentation cs w (α k) : B →₀ ℝ) = (s i / s k) • α i := by
        rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      have h5 : (s i / s k) ^ 2 = 1 := by
        have h6 := F16.Glue.geometricForm_root_self cs w k
        rw [h4, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at h6
        rw [pow_two]; linarith
      have h7 : s i / s k = 1 := by
        have : 0 < s i / s k := div_pos (m.pos i) hk
        nlinarith
      have h8 : s i = s k := by rwa [div_eq_one_iff_eq hk.ne'] at h7
      rw [h4, h7, one_smul, F16.Glue.geometricForm_simpleRoot_simpleRoot, hij] at h3
      have h9 : Real.cos (Real.pi / ((3 : ℕ) : ℝ)) = 1 / 2 := by push_cast; exact Real.cos_pi_div_three
      rw [h9, ← h8] at h3
      have h10 : s j = -(Φ.cor (Pi.single i 1) j : ℝ) * s i := by linarith
      have h11 : 0 ≤ -(Φ.cor (Pi.single i 1) j) := by
        have h12 : (0 : ℝ) < -(Φ.cor (Pi.single i 1) j : ℝ) * s i := by rw [← h10]; exact m.pos j
        have h13 : (0 : ℝ) < -(Φ.cor (Pi.single i 1) j : ℝ) := pos_of_mul_pos_left h12 (m.pos i).le
        have : (0 : ℤ) < -(Φ.cor (Pi.single i 1) j) := by exact_mod_cast h13
        omega
      refine ⟨(-(Φ.cor (Pi.single i 1) j)).toNat, ?_⟩
      have h12 : (((-(Φ.cor (Pi.single i 1) j)).toNat : ℕ) : ℝ) = ((-(Φ.cor (Pi.single i 1) j) : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg h11)
      rw [h12, h10]; push_cast; ring
    obtain ⟨z, hz⟩ := h1 i j hij
    obtain ⟨z', hz'⟩ := h1 j i (by rw [M.symmetric]; exact hij)
    have hi := m.pos i; have hj := m.pos j
    have hzz : ((z' * z : ℕ) : ℝ) = 1 := by
      push_cast
      have : (z' : ℝ) * z * s i = 1 * s i := by rw [mul_assoc, ← hz, ← hz', one_mul]
      exact mul_right_cancel₀ hi.ne' this
    have : z' * z = 1 := by exact_mod_cast hzz
    have : z = 1 := Nat.eq_one_of_mul_eq_one_left this
    rw [this] at hz; push_cast at hz; linarith
  obtain ⟨i₀⟩ := hirr.1
  have hall : ∀ i, s i = s i₀ := by
    by_contra! hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨d, _, h1, h2⟩ := ((hirr.2.preconnected i₀ b).some).exists_boundary_dart {i | s i = s i₀} rfl hb
    have hadj : (SimpleGraph.fromRel fun i j => M i j ≠ 2).Adj d.fst d.snd := d.adj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, hm⟩ := hadj
    have hm' : M d.fst d.snd ≠ 2 := by
      rcases hm with h | h
      · exact h
      · rwa [M.symmetric d.fst d.snd]
    have h4 : M d.fst d.snd ≠ 1 := M.off_diagonal _ _ hne
    have h3 : M d.fst d.snd = 3 := by rcases hint d.fst d.snd with h | h | h <;> tauto
    apply h2
    change s d.snd = s i₀
    rw [← hsc _ _ h3]; exact h1
  refine ⟨s i₀ * s i₀ / 2, by have := m.pos i₀; positivity, fun β hβ => ?_⟩
  obtain ⟨w, i, h1, _⟩ := m.cor β hβ
  simp only [qf]
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_root_self, mul_one]
  rw [hall i]; ring

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

theorem sv_sum' (s : B → ℝ) (d : B → ℤ) (C : B → B → ℤ) : sv s (∑ i, d i • C i) = ∑ i, (d i : ℝ) • sv s (C i) := by
  ext j
  have h := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) j) (fun i => (d i : ℝ) • sv s (C i)) Finset.univ
  change (∑ i, (d i : ℝ) • sv s (C i)) j = ∑ i, ((d i : ℝ) • sv s (C i)) j at h
  rw [h, sv_apply]
  simp only [Finsupp.smul_apply, sv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)

/-- The action on integer coordinates. -/
noncomputable def ac (w : W) (d : B → ℤ) : B → ℤ := ∑ i, d i • (m.act w i).choose

theorem sv_ac (w : W) (d : B → ℤ) : sv s (ac m w d) = σ w (sv s d) := by
  simp only [ac]
  rw [sv_sum', sv, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(m.act w i).choose_spec, map_smul, map_smul, smul_smul]

theorem ac_mul (v w : W) (d : B → ℤ) : ac m (v * w) d = ac m v (ac m w d) := by
  apply sv_inj m.pos
  rw [sv_ac, sv_ac, sv_ac, F16.Glue.geometricRepresentation_mul_apply]

theorem ac_one (d : B → ℤ) : ac m 1 d = d := by
  apply sv_inj m.pos
  rw [sv_ac, F16.Glue.geometricRepresentation_one_apply]

theorem ac_inv (w : W) (d : B → ℤ) : ac m w (ac m w⁻¹ d) = d := by rw [← ac_mul, mul_inv_cancel, ac_one]
theorem ac_inv' (w : W) (d : B → ℤ) : ac m w⁻¹ (ac m w d) = d := by rw [← ac_mul, inv_mul_cancel, ac_one]

theorem ac_root (w : W) {β : B → ℤ} (h : β ∈ Φ.R) : ac m w β ∈ Φ.R := by
  obtain ⟨v, i, h1⟩ := (m.mem β).mp h
  exact (m.mem _).mpr ⟨w * v, i, by rw [sv_ac, h1, map_smul, F16.Glue.geometricRepresentation_mul_apply]⟩

theorem ac_add (w : W) (d e : B → ℤ) : ac m w (d + e) = ac m w d + ac m w e := by
  simp only [ac, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ac_smul (w : W) (k : ℤ) (d : B → ℤ) : ac m w (k • d) = k • ac m w d := by
  simp only [ac, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem qf_ac (w : W) (d e : B → ℤ) : qf M s (ac m w d) (ac m w e) = qf M s d e := by
  simp only [qf, sv_ac, F16.Glue.geometricForm_geometricRepresentation]

theorem ac_simple (i : B) (d : B → ℤ) : ac m (cs.simple i) d = rf Φ (Pi.single i 1) d := by
  apply sv_inj m.pos
  obtain ⟨w, k, h1, h2⟩ := m.cor _ (Φ.simple_mem i)
  have h3 := h2 d
  rw [sv_single] at h1
  have hk := m.pos k
  have h4 : (σ w (α k) : B →₀ ℝ) = (s i / s k) • α i := by
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have h5 : (s i / s k) ^ 2 = 1 := by
    have h6 := F16.Glue.geometricForm_root_self cs w k
    rw [h4, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self] at h6
    rw [pow_two]; linarith
  rw [h4, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
  rw [sv_ac, F16.Glue.geometricRepresentation_simple_apply, rf, sv_sub, sv_smul, sv_single, smul_smul]
  congr 2
  have h7 : (val (Φ.cor (Pi.single i 1)) d : ℝ) = 2 * (s i / s k * Bf (α i) (sv s d)) / s k := by
    rw [eq_div_iff hk.ne']; exact h3
  rw [h7]
  have h8 : s i / s k * (s i / s k) = 1 := by rw [← pow_two]; exact h5
  have h9 : 2 * (s i / s k * Bf (α i) (sv s d)) / s k * s i = 2 * Bf (α i) (sv s d) * (s i / s k * (s i / s k)) := by
    field_simp
  rw [h9, h8, mul_one]

/-- The functional after `w`. -/
noncomputable def fw (w : W) (Y : B → ℤ) : B → ℤ := fun i => val Y (ac m w (Pi.single i 1))

theorem val_lin (Y : B → ℤ) (d : B → ℤ) : val Y d = ∑ i, d i * Y i := rfl

theorem ac_expand (w : W) (d : B → ℤ) : ac m w d = ∑ i, d i • ac m w (Pi.single i 1) := by
  have h : ∀ i, ac m w (Pi.single i 1) = (m.act w i).choose := by
    intro i
    simp only [ac]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [h]; rfl

theorem val_fw (w : W) (Y d : B → ℤ) : val (fw m w Y) d = val Y (ac m w d) := by
  rw [ac_expand, val_sum_right]
  simp only [val_smul]; rfl

/-- The point after `w`. -/
noncomputable def tw (t : ℕ) (w : W) (y : B → ZMod t) : B → ZMod t := fun i => zv t y (ac m w (Pi.single i 1))

theorem zv_tw (t : ℕ) (w : W) (y : B → ZMod t) (d : B → ℤ) : zv t (tw m t w y) d = zv t y (ac m w d) := by
  rw [ac_expand, zv_sum]; rfl

theorem tw_mul (t : ℕ) (v w : W) (y : B → ZMod t) : tw m t (v * w) y = tw m t w (tw m t v y) := by
  funext i
  change zv t y _ = zv t (tw m t v y) _
  rw [zv_tw, ac_mul]

theorem tw_one (t : ℕ) (y : B → ZMod t) : tw m t 1 y = y := by
  funext i
  change zv t y _ = _
  rw [ac_one, zv_single]

theorem mf_tw (t : ℕ) (w : W) (y : B → ZMod t) : (mf cs s Φ t (tw m t w y)).map (σ w) = mf cs s Φ t y := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_mf m]
    intro β hβ h
    have h1 := (mem_mf m t _ z).mp hz (ac m w⁻¹ β) (ac_root m _ hβ) (by rw [zv_tw, ac_inv]; exact h)
    rw [sv_ac, ← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply] at h1
    exact h1
  · intro hx
    refine ⟨σ w⁻¹ x, (mem_mf m t _ _).mpr (fun β hβ h => ?_), F16.Glue.geometricRepresentation_apply_inv_apply cs w x⟩
    rw [zv_tw] at h
    have h1 := (mem_mf m t y x).mp hx _ (ac_root m w hβ) h
    rw [sv_ac] at h1
    rw [← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply]
    exact h1

/-- The coroot lattice. -/
def QV (Φ : Datum B) (Y : B → ℤ) : Prop := ∃ n : B → ℤ, Y = ∑ i, n i • Φ.cor (Pi.single i 1)

omit m in
theorem QV_add {Y Z : B → ℤ} (h : QV Φ Y) (h' : QV Φ Z) : QV Φ (Y + Z) := by
  obtain ⟨n, rfl⟩ := h; obtain ⟨k, rfl⟩ := h'
  exact ⟨n + k, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩

omit m in
theorem QV_smul {Y : B → ℤ} (k : ℤ) (h : QV Φ Y) : QV Φ (k • Y) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨k • n, by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]⟩

omit m in
theorem QV_sub {Y Z : B → ℤ} (h : QV Φ Y) (h' : QV Φ Z) : QV Φ (Y - Z) := by
  have := QV_add h (QV_smul (-1) h')
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

omit m in
theorem QV_simple (i : B) : QV Φ (Φ.cor (Pi.single i 1)) :=
  ⟨Pi.single i 1, by rw [Finset.sum_eq_single i]; · simp
                     · intro j _ hj; simp [hj]
                     · simp⟩

include m in
theorem cor_expand (h : SL M s Φ) {β : B → ℤ} (hβ : β ∈ Φ.R) : Φ.cor β = ∑ i, β i • Φ.cor (Pi.single i 1) := by
  obtain ⟨L, hL, hL'⟩ := h
  funext j
  have h1 := pr_qf m hL hL' hβ (Pi.single j 1)
  rw [val_single, qf_expand] at h1
  have h2 : ∀ i, qf M s (Pi.single i 1) (Pi.single j 1) = (Φ.cor (Pi.single i 1) j : ℝ) * L := by
    intro i; rw [← pr_qf m hL hL' (Φ.simple_mem i), val_single]
  simp only [h2] at h1
  have h3 : ((Φ.cor β j : ℤ) : ℝ) * L = ((∑ i, β i * Φ.cor (Pi.single i 1) j : ℤ) : ℝ) * L := by
    rw [h1]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have h4 := mul_right_cancel₀ hL.ne' h3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast h4

include m in
theorem QV_cor (h : SL M s Φ) {β : B → ℤ} (hβ : β ∈ Φ.R) : QV Φ (Φ.cor β) := ⟨β, cor_expand m h hβ⟩

theorem fw_sr (i : B) (Y : B → ℤ) : fw m (cs.simple i) Y = sr Φ i Y := by
  funext j
  change val Y (ac m _ _) = _
  rw [ac_simple, ← val_sr, val_single]

/-- The difference of a functional and its image is in the coroot lattice. -/
theorem fw_sub (w : W) (Y : B → ℤ) : QV Φ (fw m w Y - Y) := by
  induction w using cs.simple_induction_left generalizing Y with
  | one =>
    have : fw m 1 Y - Y = 0 := by funext i; simp only [fw, ac_one, val_single, Pi.sub_apply, sub_self, Pi.zero_apply]
    rw [this]; exact ⟨0, by simp⟩
  | mul_simple_left w k ih =>
    have h1 : fw m (cs.simple k * w) Y = fw m w (fw m (cs.simple k) Y) := by
      funext i
      change val Y _ = val (fw m (cs.simple k) Y) _
      rw [val_fw, ac_mul]
    rw [h1]
    have h2 := ih (fw m (cs.simple k) Y)
    have h3 : QV Φ (fw m (cs.simple k) Y - Y) := by
      rw [fw_sr, sr, sub_right_comm, sub_self, zero_sub, ← neg_smul]
      exact QV_smul _ (QV_simple k)
    have := QV_add h2 h3
    rwa [sub_add_sub_cancel] at this

/-- **Normal form.** -/
theorem normal (h : SL M s Φ) {t : ℤ} (ht : 0 < t) (Y₀ : B → ℤ) :
    ∃ (Y : B → ℤ) (w : W), (∀ d, t ∣ val Y₀ (ac m w d) - val Y d) ∧ (QV Φ Y₀ → QV Φ Y) ∧ (∀ i, 0 ≤ Y i) ∧ ∀ β ∈ Φ.R, val Y β ≤ t := by
  let C : Set (B → ℤ) := {Y | ∃ w : W, (∀ d, t ∣ val Y₀ (ac m w d) - val Y d) ∧ (QV Φ Y₀ → QV Φ Y)}
  have hC : Y₀ ∈ C := ⟨1, fun d => by rw [ac_one, sub_self]; exact dvd_zero _, id⟩
  have hCt : ∀ Y ∈ C, ∀ β ∈ Φ.R, Y - t • Φ.cor β ∈ C := by
    rintro Y ⟨w, h1, h2⟩ β hβ
    refine ⟨w, fun d => ?_, fun hq => QV_sub (h2 hq) (QV_smul _ (QV_cor m h hβ))⟩
    rw [val_left_sub, ← sub_add]
    exact dvd_add (h1 d) (Dvd.intro _ rfl)
  have hCs : ∀ Y ∈ C, ∀ i, sr Φ i Y ∈ C := by
    rintro Y ⟨w, h1, h2⟩ i
    refine ⟨w * cs.simple i, fun d => ?_, fun hq => QV_sub (h2 hq) (QV_smul _ (QV_simple i))⟩
    rw [ac_mul, ac_simple, val_sr]
    exact h1 _
  let e : (B → ℤ) → ℕ := fun Y => (En Φ Y).toNat
  obtain ⟨Y₁, hY₁, hmin⟩ : ∃ Y₁ ∈ C, ∀ Y ∈ C, e Y₁ ≤ e Y := by
    obtain ⟨Y₁, h1, h2⟩ := WellFounded.has_min (measure e).wf C ⟨Y₀, hC⟩
    exact ⟨Y₁, h1, fun Y hY => not_lt.mp (h2 Y hY)⟩
  have hminE : ∀ Y ∈ C, En Φ Y₁ ≤ En Φ Y := by
    intro Y hY
    have := hmin Y hY
    have h1 := En_nonneg Φ Y₁
    have h2 := En_nonneg Φ Y
    simp only [e] at this
    omega
  have hle : ∀ Y ∈ C, En Φ Y = En Φ Y₁ → ∀ β ∈ Φ.R, val Y β ≤ t := by
    intro Y hY hE β hb
    by_contra hc
    push Not at hc
    have h2 := hminE _ (hCt Y hY β hb)
    rw [En_trans Φ hb, hE] at h2
    have h3 := En_cor_pos Φ hb
    have h4 : 0 < t * En Φ (Φ.cor β) := mul_pos ht h3
    nlinarith
  obtain ⟨Mx, ⟨Y₂, hY₂, hE₂, hM⟩, hmaxM⟩ :
      ∃ Mx : ℤ, (∃ Y ∈ C, En Φ Y = En Φ Y₁ ∧ Ht Φ Y = Mx) ∧
        ∀ z : ℤ, (∃ Y ∈ C, En Φ Y = En Φ Y₁ ∧ Ht Φ Y = z) → z ≤ Mx := by
    apply Int.exists_greatest_of_bdd
    · refine ⟨((pos Φ).card : ℤ) * t, ?_⟩
      rintro z ⟨Y, hY, hE, rfl⟩
      calc Ht Φ Y ≤ ∑ _β ∈ pos Φ, t := Finset.sum_le_sum (fun β hb => hle Y hY hE β (Finset.mem_filter.mp hb).1)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · exact ⟨_, Y₁, hY₁, rfl, rfl⟩
  have hY₂' := hY₂
  obtain ⟨w, h1, h2⟩ := hY₂'
  refine ⟨Y₂, w, h1, h2, fun i => ?_, hle Y₂ hY₂ hE₂⟩
  have h1 := hmaxM (Ht Φ (sr Φ i Y₂)) ⟨sr Φ i Y₂, hCs Y₂ hY₂ i, by rw [En_sr, hE₂], rfl⟩
  rw [Ht_sr, hM] at h1
  omega

/-- The integer point modulo `t`. -/
def red (t : ℕ) (Y : B → ℤ) : B → ZMod t := fun i => (Y i : ZMod t)

omit [DecidableEq B] m in
theorem zv_red (t : ℕ) (Y d : B → ℤ) : zv t (red t Y) d = ((val Y d : ℤ) : ZMod t) := by
  simp only [zv, red, val]; push_cast; rfl

omit [DecidableEq B] m in
theorem zv_red_zero (t : ℕ) (Y d : B → ℤ) : zv t (red t Y) d = 0 ↔ (t : ℤ) ∣ val Y d := by
  rw [zv_red, ZMod.intCast_zmod_eq_zero_iff_dvd]

include m in
/-- The flat of a point in normal form: either the value at the highest root is below `t` and the flat is the standard flat of the
support, or that value is `t` and the support has more than `dim` nodes. -/
theorem mf_normal {t : ℕ} (ht : 0 < t) {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i) (hle : ∀ β ∈ Φ.R, val Y β ≤ t) :
    (∑ i, (mk i : ℤ) * Y i < t ∧ mf cs s Φ t (red t Y) = Λ (Finset.univ.filter (fun i => Y i ≠ 0))) ∨
    (∑ i, (mk i : ℤ) * Y i = t ∧ Module.finrank ℝ (mf cs s Φ t (red t Y)) + 1 ≤ (Finset.univ.filter (fun i => Y i ≠ 0)).card) := by
  set N := Finset.univ.filter (fun i => Y i ≠ 0) with hN
  have mN : ∀ i, i ∉ N ↔ Y i = 0 := by intro i; simp [hN]
  have hθ : val Y (fun i => (mk i : ℤ)) ≤ t := hle _ hm
  have h1 : mf cs s Φ t (red t Y) ≤ Λ N := by
    intro x hx
    rw [HXP2CFACEAux.mem_YU]
    intro i hi
    have h2 := (mem_mf m t _ x).mp hx _ (Φ.simple_mem i) (by rw [zv_red_zero, val_single, (mN i).mp hi]; exact dvd_zero _)
    rw [sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (m.pos i).ne'
  rcases hθ.lt_or_eq with h2 | h2
  · left
    refine ⟨h2, le_antisymm h1 (fun x hx => ?_)⟩
    rw [mem_mf m]
    have key : ∀ β ∈ Φ.R, (∀ i, 0 ≤ β i) → (t : ℤ) ∣ val Y β → Bf (sv s β) x = 0 := by
      intro β hβ hp hd
      have h3 : 0 ≤ val Y β := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i))
      have h4 : val Y β ≤ val Y (fun i => (mk i : ℤ)) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax β hβ i) (hY i))
      have h5 : val Y β = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt h3 (by omega) hd
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hY i))).mp h5
      rw [sv, map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rcases mul_eq_zero.mp (h6 i (Finset.mem_univ i)) with h7 | h7
      · rw [h7]; simp
      · rw [(HXP2CFACEAux.mem_YU cs N x).mp hx i ((mN i).mpr h7), mul_zero]
    intro β hβ hz
    rw [zv_red_zero] at hz
    rcases Φ.sign β hβ with hp | hn
    · exact key β hβ hp hz
    · have h3 := key (-β) (neg_mem Φ hβ) (fun i => by simp only [Pi.neg_apply]; linarith [hn i]) (by rw [val_neg]; exact (dvd_neg).mpr hz)
      have h4 : sv s (-β) = - sv s β := by have := sv_smul s (-1) β; simpa using this
      rw [h4, map_neg, LinearMap.neg_apply, neg_eq_zero] at h3; exact h3
  · right
    refine ⟨h2, ?_⟩
    have h3 : mf cs s Φ t (red t Y) < Λ N := by
      refine lt_of_le_of_ne h1 (fun he => ?_)
      have hNne : N.Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty] at hc
        have h4 : val Y (fun i => (mk i : ℤ)) = 0 := Finset.sum_eq_zero (fun i _ => by rw [(mN i).mp (by rw [hc]; simp), mul_zero])
        omega
      obtain ⟨i, hi⟩ := hNne
      obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun k => if k = i then 1 else 0)
      have hpJ : p ∈ Λ N := by
        rw [HXP2CFACEAux.mem_YU]
        intro k hk
        rw [hp, ite_eq_right (fun hc => hk (by rw [hc]; exact hi))]
      rw [← he, mem_mf m] at hpJ
      have h5 := hpJ _ hm (by rw [zv_red_zero, h2])
      rw [sv, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h5
      · rw [map_smul, LinearMap.smul_apply, hp, ite_eq_left rfl, smul_eq_mul, mul_one] at h5
        rcases mul_eq_zero.mp h5 with h6 | h6
        · have := hmp i
          have : (mk i : ℝ) = 0 := by exact_mod_cast h6
          have : mk i = 0 := by exact_mod_cast this
          omega
        · exact (m.pos i).ne' h6
      · intro k _ hk
        rw [map_smul, LinearMap.smul_apply, hp, ite_eq_right hk, smul_zero]
      · simp
    have h4 := Submodule.finrank_lt_finrank_of_lt h3
    have h5 : Module.finrank ℝ (Λ N) = N.card := P2DIMYU.unitProof_P2DIMYU B W M cs N
    omega

end
end L93Glue

open scoped BigOperators

namespace L93MolAux
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (X : Submodule ℝ (B →₀ ℝ)) (hμ : P2T1.IsMobius cs μ) (hX : P2T1.IsFlat cs X)
include hμ hX
theorem chiPoly_monic : (P2PF.chiPoly cs μ X).Monic := HXP2C2PFAux.chiPoly_monic cs μ hμ X hX
theorem chiPoly_natDegree : (P2PF.chiPoly cs μ X).natDegree = Module.finrank ℝ X := HXP2C2PFAux.chiPoly_natDegree cs μ hμ X hX
end L93MolAux

namespace L93Mol

open Polynomial

section Statement

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

/-- Invariance under the action on the real reflection representation. -/
def IsInvariant (cs : CoxeterSystem M W) (p : MvPolynomial B ℝ) : Prop :=
  ∀ (w : W) (v : B →₀ ℝ),
    MvPolynomial.eval (fun i => F16.CoxeterSystem.geometricRepresentation cs w v i) p =
      MvPolynomial.eval (fun i => v i) p

/-- Homogeneous, algebraically independent generators of the invariant ring. -/
structure BasicInvariants (cs : CoxeterSystem M W) where
  generators : Fin (Fintype.card B) → MvPolynomial B ℝ
  homogeneous : ∀ i, (generators i).IsHomogeneous (generators i).totalDegree
  independent : Function.Injective (MvPolynomial.aeval (R := ℝ) generators)
  generates : ∀ p : MvPolynomial B ℝ,
    p ∈ Algebra.adjoin ℝ (Set.range generators) ↔ IsInvariant cs p

def BasicInvariants.degree {cs : CoxeterSystem M W} (f : BasicInvariants cs)
    (i : Fin (Fintype.card B)) : ℕ := (f.generators i).totalDegree
/-- Basic invariants exist, and their degrees give the characteristic polynomial of the full space. -/
def Factor : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
      Nonempty (BasicInvariants cs) ∧
      ∀ f : BasicInvariants cs, P2PF.chiPoly cs μ ⊤ = ∏ i, (X - C (f.degree i : ℂ) + 1)

end Statement

section FixedSpaces

attribute [local instance low] Classical.propDecidable

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "V" => Submodule ℝ (B →₀ ℝ)
local notation "Fix" => PRINTBR.fixSp cs

omit [DecidableEq B] [DecidableEq W] in
/-- The fixed space of any group element is a flat of its reflection arrangement. -/
theorem fixedSpace_isFlat (w : W) : P2T1.IsFlat cs (Fix w) := by
  classical
  let T : Finset W := Finset.univ.filter fun t => cs.IsReflection t ∧ Fix w ≤ Fix t
  have hT (t : W) : t ∈ T ↔ cs.IsReflection t ∧ Fix w ≤ Fix t := by simp [T]
  refine ⟨T, fun t ht => ((hT t).mp ht).1, le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun t ht => ((hT t).mp ht).2
  · intro v hv
    simp only [Submodule.mem_iInf] at hv
    obtain ⟨reflection_action, stabilizer⟩ := W2.unitProof_W2 B W M cs
    have hw := (stabilizer (Fix w : Set (B →₀ ℝ)) w).mp (fun x hx => HXPRINTBR.mem_fix.mp hx)
    apply HXPRINTBR.mem_fix.mpr
    refine Subgroup.closure_induction (p := fun g _ => HXPRINTBR.sg cs g v = v) ?_ ?_ ?_ ?_ hw
    · intro t ht
      obtain ⟨r, hr, hrefl, horth⟩ := ht
      have hrt : cs.IsReflection t := by
        obtain ⟨a, i, _, he⟩ := hrefl
        exact ⟨a, i, he⟩
      have hle : Fix w ≤ Fix t := fun x hx => HXPRINTBR.mem_fix.mpr (by
        simpa [horth x hx] using reflection_action r t hr hrefl x)
      exact HXPRINTBR.mem_fix.mp (hv t ((hT t).mpr ⟨hrt, hle⟩))
    · exact HXPRINTBR.sg_one cs v
    · intro g k _ _ hg hk
      rw [HXPRINTBR.sg_mul, hk, hg]
    · intro g _ hg
      exact (congrArg (HXPRINTBR.sg cs g⁻¹) hg).symm.trans (HXPRINTBR.sg_inv_sg cs g v)

omit [Fintype B] [DecidableEq B] in
private theorem simpleSignLiftable : M.IsLiftable (fun _ => (-1 : ℤ)) := by
  intro i j
  norm_num

/-- The sign character sending each simple reflection to `-1`. -/
def reflectionSign : W →* ℤ := cs.lift ⟨fun _ => -1, simpleSignLiftable⟩

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem reflectionSign_simple (i : B) : reflectionSign cs (cs.simple i) = -1 :=
  cs.lift_apply_simple simpleSignLiftable i

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem reflectionSign_reflection {t : W} (ht : cs.IsReflection t) : reflectionSign cs t = -1 := by
  obtain ⟨w, i, rfl⟩ := ht
  calc
    _ = -(reflectionSign cs (w * w⁻¹)) := by
      simp only [map_mul, reflectionSign_simple, mul_neg, mul_one, neg_mul]
    _ = -1 := by simp

omit [Fintype B] [DecidableEq B] in
/-- Multiplication by a reflection pairs opposite signs in every proper flat stabilizer. -/
theorem sum_sign_stabilizer (Y : V) (hY : P2T1.IsFlat cs Y) :
    (∑ w : W, if Y ≤ Fix w then reflectionSign cs w else 0) = if Y = ⊤ then 1 else 0 := by
  classical
  by_cases htop : Y = ⊤
  · subst Y
    have hw (w : W) : (⊤ : V) ≤ Fix w ↔ w = 1 := by
      constructor
      · intro hw
        apply F16.Glue.geometricRepresentation_injective cs
        apply LinearMap.ext
        intro v
        change HXPRINTBR.sg cs w v = HXPRINTBR.sg cs 1 v
        rw [HXPRINTBR.sg_one]
        exact HXPRINTBR.mem_fix.mp (hw (Submodule.mem_top : v ∈ (⊤ : V)))
      · rintro rfl v -
        exact HXPRINTBR.fix_one cs v
    simp [hw]
  · obtain ⟨A, hA, hEq⟩ := hY
    have hNE : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => htop (by simpa [he] using hEq))
    obtain ⟨t, ht⟩ := hNE
    have htY : Y ≤ Fix t := hEq ▸ iInf₂_le t ht
    let f : W → ℤ := fun w => if Y ≤ Fix w then reflectionSign cs w else 0
    have hle (w : W) : Y ≤ Fix (t * w) ↔ Y ≤ Fix w := by
      have htfix (v : B →₀ ℝ) (hv : v ∈ Y) : HXPRINTBR.sg cs t v = v :=
        HXPRINTBR.mem_fix.mp (htY hv)
      constructor
      · intro hw v hv
        apply HXPRINTBR.mem_fix.mpr
        apply F16.Glue.geometricRepresentation_apply_injective cs t
        rw [← HXPRINTBR.sg_mul, htfix v hv]
        exact HXPRINTBR.mem_fix.mp (hw hv)
      · intro hw v hv
        exact HXPRINTBR.mem_fix.mpr (by rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (hw hv), htfix v hv])
    have hneg (w : W) : f (t * w) = -f w := by
      simp only [f, hle, map_mul, reflectionSign_reflection cs (hA t ht), neg_one_mul]
      split_ifs <;> simp
    have hsum : (∑ w : W, f w) = -(∑ w : W, f w) := by
      calc
        (∑ w : W, f w) = ∑ w : W, f (t * w) := (Equiv.sum_comp (Equiv.mulLeft t) f).symm
        _ = -(∑ w : W, f w) := by simp only [hneg, Finset.sum_neg_distrib]
    change (∑ w : W, f w) = _
    rw [ite_eq_right htop]
    omega

/-- Upper-interval sums determine a function on a finite partial order. -/
private theorem eq_of_upper_sums {α : Type*} [Fintype α] [PartialOrder α] (f g : α → ℤ)
    (h : ∀ a, (∑ b, if a ≤ b then f b else 0) = ∑ b, if a ≤ b then g b else 0) (a : α) :
    f a = g a := by
  classical
  let : WellFoundedGT α := Finite.to_wellFoundedGT
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    apply sub_eq_zero.mp
    calc
      f a - g a = ∑ b, if a ≤ b then f b - g b else 0 := by
        symm
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left le_rfl]
        · intro b _ hba
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab, ih b (lt_of_le_of_ne hab hba.symm), sub_self]
          · rw [ite_eq_right hab]
        · simp
      _ = (∑ b, if a ≤ b then f b else 0) - ∑ b, if a ≤ b then g b else 0 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun b _ => by by_cases hab : a ≤ b <;> simp [hab])
      _ = 0 := sub_eq_zero.mpr (h a)

private theorem sum_by_fiber {ι α R : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Semiring R]
    (p : ι → α) (f : ι → R) (g : α → R) :
    (∑ b, (∑ a, if p a = b then f a else 0) * g b) = ∑ a, f a * g (p a) := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => by simp)

open private sum_subtype_filter from Library.StepsTwo.P2l1f

omit [DecidableEq B] in
/-- The ambient characteristic polynomial is the signed enumerator of fixed spaces. -/
theorem characteristic_eq_signed_fixed_spaces (μ : V → V → ℤ) (hμ : P2T1.IsMobius cs μ) :
    P2PF.chiPoly cs μ ⊤ =
      ∑ w : W, C (reflectionSign cs w : ℂ) * X ^ Module.finrank ℝ (Fix w) := by
  classical
  let Flat := {Z : V // P2T1.IsFlat cs Z}
  let : Fintype Flat := (HXP2L1FAux.finite_flats cs).fintype
  let : DecidableEq Flat := Classical.decEq _
  let F : W → Flat := fun w => ⟨Fix w, fixedSpace_isFlat cs w⟩
  let f : Flat → ℤ := fun Z => ∑ w : W, if F w = Z then reflectionSign cs w else 0
  have htop : P2T1.IsFlat cs (⊤ : V) := ⟨∅, by simp, by simp⟩
  let topFlat : Flat := ⟨⊤, htop⟩
  have hμupper (Y : Flat) :
      (∑ Z : Flat, if Y.1 ≤ Z.1 then μ ⊤ Z.1 else 0) = if Y.1 = ⊤ then 1 else 0 := by
    by_cases hY : Y.1 = ⊤
    · have hle (Z : Flat) : Y.1 ≤ Z.1 ↔ Z = topFlat := by
        rw [hY, top_le_iff]
        exact ⟨fun hz => Subtype.ext hz, fun hz => congrArg Subtype.val hz⟩
      simp only [hle]
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hY, topFlat] using hμ.1 _ htop
    · have hz := hμ.2 ⊤ Y.1 htop Y.2 le_top hY
      rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Y.1 ≤ Z ∧ Z ≤ ⊤)] at hz
      simpa only [le_top, and_true, ite_eq_right hY] using hz
  have hfupper (Y : Flat) :
      (∑ Z : Flat, if Y.1 ≤ Z.1 then f Z else 0) = if Y.1 = ⊤ then 1 else 0 := by
    have hs := sum_by_fiber F (reflectionSign cs) (fun Z => if Y.1 ≤ Z.1 then (1 : ℤ) else 0)
    simp only [mul_ite, mul_one, mul_zero] at hs
    exact hs.trans (sum_sign_stabilizer cs Y.1 Y.2)
  have hfμ (Y : Flat) : f Y = μ ⊤ Y.1 :=
    eq_of_upper_sums f (fun Z : Flat => μ ⊤ Z.1) (fun Z => (hfupper Z).trans (hμupper Z).symm) Y
  unfold P2PF.chiPoly
  rw [sum_subtype_filter (P2T1.IsFlat cs) (fun Z => Z ≤ ⊤)]
  simp only [le_top, ite_true, ← hfμ]
  simp only [f, Int.cast_sum, map_sum, apply_ite, Int.cast_zero, C_0]
  simpa only [F] using
    sum_by_fiber F (fun w => C (reflectionSign cs w : ℂ)) (fun Z => X ^ Module.finrank ℝ Z.1)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
/-- The reflection sign is `(-1)` raised to the reflection length. -/
theorem reflectionSign_eq_pow (w : W) : reflectionSign cs w = (-1) ^ F9.reflLength cs w := by
  have hprod (l : List W) (hl : ∀ t ∈ l, cs.IsReflection t) :
      reflectionSign cs l.prod = (-1) ^ l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons, map_mul, List.length_cons, pow_succ']
      rw [reflectionSign_reflection cs (hl a (by simp)), ih (fun t ht => hl t (by simp [ht]))]
  obtain ⟨l, hlen, hl, hw⟩ := F9.Carter.exists_list_reflLength cs w
  rw [← hlen, ← hw]
  exact hprod l hl

omit [DecidableEq B] in
/-- The ambient characteristic polynomial is the parity transform of the fixed-space enumerator. -/
theorem characteristic_eq_fixed_spaces (μ : V → V → ℤ) (hμ : P2T1.IsMobius cs μ) :
    P2PF.chiPoly cs μ ⊤ =
      C ((-1 : ℂ) ^ Fintype.card B) * (∑ w : W, X ^ Module.finrank ℝ (Fix w)).comp (-X) := by
  classical
  rw [characteristic_eq_signed_fixed_spaces cs μ hμ]
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hc : F9.reflLength cs w + Module.finrank ℝ (Fix w) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  have hs : (reflectionSign cs w : ℂ) = (-1) ^ F9.reflLength cs w := by
    exact_mod_cast reflectionSign_eq_pow cs w
  rw [hs, ← hc, neg_eq_neg_one_mul z, mul_pow, pow_add]
  let k := Module.finrank ℝ (Fix w)
  have hkk : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (-1 : ℂ) ^ F9.reflLength cs w * (((-1 : ℂ) ^ k * (-1) ^ k) * z ^ k) := by
      rw [hkk, one_mul]
    _ = _ := by dsimp [k]; ring

end FixedSpaces

section MolienSpecialization

open Filter Topology

local notation "𝓝₁" => 𝓝[≠] (1 : ℂ)

private theorem eventually_ne_one : ∀ᶠ q : ℂ in 𝓝₁, q ≠ 1 := self_mem_nhdsWithin

private theorem molien_eigenvalue_limit (z eigenvalue : ℂ) :
    Tendsto (fun q : ℂ => (1 + (-1 + (1 - q) * z) * eigenvalue) / (1 - q * eigenvalue))
      𝓝₁ (𝓝 (if eigenvalue = 1 then z else 1)) := by
  by_cases hvalue : eigenvalue = 1
  · subst eigenvalue
    simp only [ite_true, mul_one]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ne_one] with q hq
    rw [show 1 + (-1 + (1 - q) * z) = (1 - q) * z by ring,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hq.symm)]
  · have hn : (1 : ℂ) - eigenvalue ≠ 0 := sub_ne_zero.mpr (fun heq => hvalue heq.symm)
    have hc : ContinuousAt (fun q : ℂ =>
        (1 + (-1 + (1 - q) * z) * eigenvalue) / (1 - q * eigenvalue)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hn)
    have hv : (1 + (-1 + (1 - (1 : ℂ)) * z) * eigenvalue) / (1 - (1 : ℂ) * eigenvalue) = 1 := by
      rw [show 1 + (-1 + (1 - (1 : ℂ)) * z) * eigenvalue = 1 - eigenvalue by ring,
        one_mul, div_self hn]
    have ht : Tendsto (fun q : ℂ =>
        (1 + (-1 + (1 - q) * z) * eigenvalue) / (1 - q * eigenvalue)) 𝓝₁
        (𝓝 ((1 + (-1 + (1 - (1 : ℂ)) * z) * eigenvalue) / (1 - (1 : ℂ) * eigenvalue))) :=
      hc.continuousWithinAt
    simpa only [ite_eq_right hvalue, hv] using ht

private theorem molien_degree_limit (z : ℂ) (e : ℕ) :
    Tendsto (fun q : ℂ => (1 + (-1 + (1 - q) * z) * q ^ e) / (1 - q ^ (e + 1)))
      𝓝₁ (𝓝 (((e : ℂ) + z) / ((e : ℂ) + 1))) := by
  let numerator (q : ℂ) := (∑ j ∈ Finset.range e, q ^ j) + z * q ^ e
  let denominator (q : ℂ) := ∑ j ∈ Finset.range (e + 1), q ^ j
  have hden : denominator 1 = (e : ℂ) + 1 := by simp [denominator]
  have hne : denominator 1 ≠ 0 := by
    rw [hden, ← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e)
  have hc : ContinuousAt (fun q => numerator q / denominator q) 1 :=
    ContinuousAt.div (by dsimp [numerator]; fun_prop) (by dsimp [denominator]; fun_prop) hne
  have hv : numerator 1 / denominator 1 = ((e : ℂ) + z) / ((e : ℂ) + 1) := by
    simp [numerator, hden]
  rw [← hv]
  refine Tendsto.congr' ?_ hc.continuousWithinAt
  filter_upwards [eventually_ne_one] with q hq
  have hnum : 1 + (-1 + (1 - q) * z) * q ^ e = numerator q * (1 - q) := by
    calc
      _ = (1 - q ^ e) + (z * q ^ e) * (1 - q) := by ring
      _ = _ := by rw [← geom_sum_mul_neg q e, ← add_mul]
  rw [hnum, ← geom_sum_mul_neg q (e + 1)]
  exact (mul_div_mul_right (numerator q) (denominator q) (sub_ne_zero.mpr hq.symm)).symm

/-- The graded trace equality with `y = -1 + (1-q)z` substituted. -/
private def ShiftedMolienIdentity {G : Type*} [Fintype G] {r : ℕ}
    (eigenvalues : G → Fin r → ℂ) (e : Fin r → ℕ) : Prop :=
  ∀ z : ℂ, ∀ᶠ q : ℂ in 𝓝₁,
    (∑ w : G, ∏ i, (1 + (-1 + (1 - q) * z) * eigenvalues w i) / (1 - q * eigenvalues w i)) =
      (Fintype.card G : ℂ) * ∏ i, (1 + (-1 + (1 - q) * z) * q ^ e i) / (1 - q ^ (e i + 1))

private theorem fixed_space_sum_of_molien {G : Type*} [Fintype G] {r : ℕ}
    (eigenvalues : G → Fin r → ℂ) (e : Fin r → ℕ) (k : G → ℕ)
    (hmultiplicity : ∀ w, (Finset.univ.filter (fun i => eigenvalues w i = 1)).card = k w)
    (h : ShiftedMolienIdentity eigenvalues e) (z : ℂ) :
    (∑ w : G, z ^ k w) = (Fintype.card G : ℂ) * ∏ i, ((e i : ℂ) + z) / ((e i : ℂ) + 1) := by
  classical
  have hleft (w : G) : Tendsto (fun q : ℂ =>
      ∏ i, (1 + (-1 + (1 - q) * z) * eigenvalues w i) / (1 - q * eigenvalues w i))
        𝓝₁ (𝓝 (z ^ k w)) := by
    rw [← hmultiplicity w, ← Finset.prod_const, Finset.prod_filter]
    exact tendsto_finsetProd _ fun i _ => molien_eigenvalue_limit z (eigenvalues w i)
  have hc : Tendsto (fun _ : ℂ => (Fintype.card G : ℂ)) 𝓝₁ (𝓝 (Fintype.card G : ℂ)) :=
    tendsto_const_nhds
  have hr := hc.mul
    (tendsto_finsetProd Finset.univ fun i _ => molien_degree_limit z (e i))
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun w _ => hleft w))
    (Tendsto.congr' (Filter.EventuallyEq.symm (h z)) hr)

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The complex roots of the characteristic polynomial of the geometric action. -/
private noncomputable def reflectionEigenvalues (w : W) : List.Vector ℂ (Fintype.card B) :=
  let p := (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ)
  ⟨p.roots.toList, by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    dsimp [p]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      LinearMap.charpoly_natDegree, Module.finrank_finsupp_self]⟩

omit [DecidableEq B] [DecidableEq W] in
private theorem reflectionEigenvalues_count_one (w : W) :
    (Finset.univ.filter (fun i => (reflectionEigenvalues cs w).get i = 1)).card =
      Module.finrank ℝ (PRINTBR.fixSp cs w) := by
  classical
  rw [Fin.card_filter_univ_eq_vector_get_eq_count]
  let A := HXPRINTBR.sg cs w
  let p := A.charpoly.map (algebraMap ℝ ℂ)
  change p.roots.toList.count 1 = _
  rw [← Multiset.coe_count, Multiset.coe_toList, Polynomial.count_roots]
  have hm : p.rootMultiplicity 1 = A.charpoly.rootMultiplicity 1 := by
    simpa [p] using (Polynomial.eq_rootMultiplicity_map (p := A.charpoly)
      (algebraMap ℝ ℂ).injective (1 : ℝ)).symm
  have hpow : A ^ orderOf w = 1 := by
    change (F16.CoxeterSystem.geometricRepresentation cs w) ^ orderOf w = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hs : Module.End.IsSemisimple A := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : ℝ) (Nat.cast_ne_zero.mpr (orderOf_pos w).ne')
        one_ne_zero).squarefree ?_
    simp [hpow]
  have he := LinearMap.finrank_maxGenEigenspace_eq A (1 : ℝ)
  rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.eigenspace_def, one_smul] at he
  exact hm.trans he.symm

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem basicInvariant_degree_pos (f : BasicInvariants cs) (i : Fin (Fintype.card B)) :
    0 < f.degree i := by
  classical
  by_contra! h
  have hp := f.homogeneous i
  change (f.generators i).IsHomogeneous (f.degree i) at hp
  rw [Nat.eq_zero_of_le_zero h] at hp
  have hc := MvPolynomial.homogeneousComponent_eq_self hp
  rw [MvPolynomial.homogeneousComponent_zero] at hc
  have he : MvPolynomial.X i = MvPolynomial.C ((f.generators i).coeff 0) :=
    f.independent (by
      simpa only [MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] using hc.symm)
  have hk := congrArg (fun p : MvPolynomial (Fin (Fintype.card B)) ℝ => p.coeff (Finsupp.single i 1)) he
  have hne : Finsupp.single i (1 : ℕ) ≠ 0 := by
    intro hh
    simpa using DFunLike.congr_fun hh i
  rw [MvPolynomial.coeff_X_same, MvPolynomial.coeff_C_of_ne_zero hne] at hk
  exact one_ne_zero hk

/-- Specialize the shifted trace equality at `q = 1` and use monicity. -/
private theorem factorization_of_molien
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ)
    (f : BasicInvariants cs)
    (hm : ShiftedMolienIdentity (fun w i => (reflectionEigenvalues cs w).get i)
      (fun i => f.degree i - 1)) :
    P2PF.chiPoly cs μ ⊤ = ∏ i, (X - C (f.degree i : ℂ) + 1) := by
  classical
  let n := Fintype.card B
  let e (i : Fin n) := f.degree i - 1
  let p : ℂ[X] := ∏ i : Fin n, (X - C (e i : ℂ))
  let a : ℂ := (Fintype.card W : ℂ) / ∏ i : Fin n, ((e i : ℂ) + 1)
  have hpoly : P2PF.chiPoly cs μ ⊤ = C a * p := by
    rw [characteristic_eq_fixed_spaces cs μ hμ]
    apply Polynomial.funext
    intro z
    simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_prod,
      Polynomial.eval_sub]
    rw [fixed_space_sum_of_molien _ e _ (reflectionEigenvalues_count_one cs) hm (-z),
      Finset.prod_div_distrib]
    have hneg : (∏ i : Fin n, ((e i : ℂ) + -z)) = (-1 : ℂ) ^ n * ∏ i : Fin n, (z - e i) := by
      calc
        _ = ∏ i : Fin n, (-1 : ℂ) * (z - e i) := Finset.prod_congr rfl (fun i _ => by ring)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hneg]
    calc
      _ = ((-1 : ℂ) ^ n * (-1) ^ n) * (a * ∏ i : Fin n, (z - e i)) := by dsimp [a, n]; ring
      _ = _ := by rw [← mul_pow]; norm_num
  have htop : P2T1.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) := ⟨∅, by simp, by simp⟩
  have hp : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have ha : a = 1 := by
    have hlead : (C a * p).leadingCoeff = 1 := by
      rw [← hpoly]
      exact L93MolAux.chiPoly_monic cs μ ⊤ hμ htop
    simpa only [leadingCoeff_mul, leadingCoeff_C, hp.leadingCoeff, mul_one] using hlead
  rw [hpoly, ha, map_one, one_mul]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hi : e i + 1 = f.degree i := Nat.sub_add_cancel (Nat.succ_le_of_lt (basicInvariant_degree_pos cs f i))
  have he : (e i : ℂ) + 1 = (f.degree i : ℂ) := by exact_mod_cast hi
  change X - C (e i : ℂ) = X - C (f.degree i : ℂ) + 1
  rw [← he, map_add, map_one]
  ring

end MolienSpecialization

section GradedDimensions

private theorem component_of_aeval_weighted {K I J : Type*} [CommSemiring K]
    (g : I → MvPolynomial J K) (d : I → ℕ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (n : ℕ) (p : MvPolynomial I K) :
    MvPolynomial.homogeneousComponent n (MvPolynomial.aeval g p) =
      MvPolynomial.aeval g (MvPolynomial.weightedHomogeneousComponent d n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial a r =>
    have hw : (MvPolynomial.aeval g (MvPolynomial.monomial a r)).IsHomogeneous (Finsupp.weight d a) := by
      simp only [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      have h := MvPolynomial.IsHomogeneous.prod a.support (fun i => g i ^ a i)
        (fun i => a i * d i) (fun i _ => by
          rw [Nat.mul_comm]
          exact (hg i).pow (a i))
      have he : Finsupp.weight d a = ∑ i ∈ a.support, a i * d i := by
        simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
      rw [he]
      exact h.C_mul r
    have ha := MvPolynomial.isWeightedHomogeneous_monomial d a r rfl
    rw [MvPolynomial.homogeneousComponent_of_mem hw, MvPolynomial.weightedHomogeneousComponent_of_mem ha]
    split_ifs <;> simp

private theorem finrank_weighted_monomials {K I : Type*} [Field K] [Fintype I]
    (d : I → ℕ) (hd : ∀ i, d i ≠ 0) (n : ℕ) :
    letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
    Module.finrank K (MvPolynomial.weightedHomogeneousSubmodule K d n) =
      Fintype.card {a : I →₀ ℕ // Finsupp.weight d a = n} := by
  classical
  letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
  let b := MvPolynomial.basisRestrictSupport K {a : I →₀ ℕ | Finsupp.weight d a = n}
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact Module.finrank_eq_card_basis b

private theorem finrank_graded_adjoin {K I J : Type*} [Field K] [Fintype I]
    (g : I → MvPolynomial J K) (d : I → ℕ) (hd : ∀ i, d i ≠ 0)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hInd : AlgebraicIndependent K g) (n : ℕ)
    (A : Subalgebra K (MvPolynomial J K)) (hA : Algebra.adjoin K (Set.range g) = A) :
    letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
    Module.finrank K (A.toSubmodule ⊓ MvPolynomial.homogeneousSubmodule J K n :
      Submodule K (MvPolynomial J K)) = Fintype.card {a : I →₀ ℕ // Finsupp.weight d a = n} := by
  classical
  letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
  let E := MvPolynomial.weightedHomogeneousSubmodule K d n
  let Q := A.toSubmodule ⊓ MvPolynomial.homogeneousSubmodule J K n
  let a : MvPolynomial I K →ₐ[K] MvPolynomial J K := MvPolynomial.aeval g
  have hmem (p : E) : a p.val ∈ Q := by
    constructor
    · change a p.val ∈ A
      rw [← hA, ← MvPolynomial.aeval_range]
      exact ⟨p.val, rfl⟩
    · have he := component_of_aeval_weighted g d hg n p.val
      rw [MvPolynomial.weightedHomogeneousComponent_eq_self (show p.val.IsWeightedHomogeneous d n from p.property)] at he
      exact he ▸ MvPolynomial.homogeneousComponent_isHomogeneous n (a p.val)
  let l : E →ₗ[K] Q := (a.toLinearMap.comp E.subtype).codRestrict Q hmem
  have hl : Function.Bijective l := by
    constructor
    · intro p q he
      exact Subtype.ext (hInd (congrArg Subtype.val he))
    · intro q
      have hq : q.val ∈ a.range := by
        have h := (Submodule.mem_inf.mp q.property).1
        change q.val ∈ A at h
        rw [← hA, ← MvPolynomial.aeval_range] at h
        exact h
      obtain ⟨p, hp⟩ := hq
      refine ⟨⟨MvPolynomial.weightedHomogeneousComponent d n p,
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n p⟩, Subtype.ext ?_⟩
      change a (MvPolynomial.weightedHomogeneousComponent d n p) = q.val
      rw [← component_of_aeval_weighted g d hg, show MvPolynomial.aeval g p = q.val from hp,
        MvPolynomial.homogeneousComponent_eq_self (show q.val.IsHomogeneous n from q.property.2)]
  exact (LinearEquiv.ofBijective l hl).finrank_eq.symm.trans (finrank_weighted_monomials d hd n)

end GradedDimensions

section GeometricSeries

private def allMonomialSeries (I K : Type*) [One K] : MvPowerSeries I K := fun _ => 1

private theorem fullMultivariateSeries {K I : Type*} [CommRing K] [Fintype I] :
    (∏ i : I, ((1 : MvPowerSeries I K) - MvPowerSeries.X i)) * allMonomialSeries I K = 1 := by
  classical
  let U : MvPowerSeries I K := allMonomialSeries I K
  let X' (i : I) : MvPowerSeries I K := MvPowerSeries.X i
  change (∏ i : I, (1 - X' i)) * U = 1
  have h (s : Finset I) (m : I →₀ ℕ) :
      MvPowerSeries.coeff m ((∏ i ∈ s, (1 - X' i)) * U) =
        if ∀ i ∈ s, m i = 0 then 1 else 0 := by
    induction s using Finset.cons_induction generalizing m with
    | empty => simp [show MvPowerSeries.coeff m U = 1 from rfl]
    | cons i s hi ih =>
      rw [Finset.prod_cons, mul_assoc, sub_mul, one_mul, map_sub, ih,
        show X' i = MvPowerSeries.monomial (Finsupp.single i 1) 1 from rfl,
        MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single i (1 : ℕ) ≤ m ↔ m i ≠ 0 := by
        rw [Finsupp.single_le_iff]
        omega
      have he : (∀ j ∈ s, m j - Finsupp.single i (1 : ℕ) j = 0) ↔ ∀ j ∈ s, m j = 0 := by
        have hj (j : I) (hj : j ∈ s) : j ≠ i := fun hji => hi (hji ▸ hj)
        constructor <;> intro h j hj'
        · simpa [Finsupp.single_eq_of_ne (hj j hj')] using h j hj'
        · simpa [Finsupp.single_eq_of_ne (hj j hj')] using h j hj'
      simp only [hle, ih, Finsupp.tsub_apply, he, mul_one, one_mul, Finset.forall_mem_cons]
      by_cases hm : m i = 0 <;> simp [hm]
  apply MvPowerSeries.ext
  intro m
  rw [h Finset.univ m, MvPowerSeries.coeff_one]
  have hm : (∀ i ∈ (Finset.univ : Finset I), m i = 0) ↔ m = 0 := by
    simp only [Finset.mem_univ, forall_const]
    exact ⟨fun h => Finsupp.ext h, fun h _ => by simp [h]⟩
  simp only [hm]

private theorem weightedMonomialSeries {K I : Type*} [CommRing K] [Fintype I]
    (d : I → ℕ) (hd : ∀ i, d i ≠ 0) (c : I → K) :
    let T : PowerSeries K := PowerSeries.mk (fun n =>
      letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
      ∑ a : {a : I →₀ ℕ // Finsupp.weight d a = n}, a.val.prod (fun i k => c i ^ k))
    (∏ i, (1 - PowerSeries.C (c i) * PowerSeries.X ^ d i)) * T = 1 := by
  classical
  let a (i : I) : PowerSeries K := PowerSeries.C (c i) * PowerSeries.X ^ d i
  have ha : MvPowerSeries.HasSubst a := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    change PowerSeries.constantCoeff (a i) = 0
    simp [a, hd]
  let e := MvPowerSeries.substAlgHom (R := K) ha
  let U : MvPowerSeries I K := allMonomialSeries I K
  have hprod (b : I →₀ ℕ) : b.prod (fun i k => a i ^ k) =
      PowerSeries.monomial (Finsupp.weight d b) (b.prod (fun i k => c i ^ k)) := by
    have hp (i : I) (k : ℕ) : a i ^ k = PowerSeries.monomial (k * d i) (c i ^ k) := by
      induction k with
      | zero => simp
      | succ k hk =>
        have hterm : a i = PowerSeries.monomial (d i) (c i) := by
          apply PowerSeries.ext
          intro n
          simp only [a, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_monomial]
        rw [pow_succ, hk, hterm,
          PowerSeries.monomial_mul_monomial, pow_succ, Nat.succ_mul]
    simp only [Finsupp.prod, hp, PowerSeries.monomial, MvPowerSeries.prod_monomial]
    have he : (∑ i ∈ b.support, Finsupp.single () (b i * d i)) =
        Finsupp.single () (Finsupp.weight d b) := by
      apply Finsupp.ext
      rintro ⟨⟩
      simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_eq_same, Finsupp.weight_apply,
        Finsupp.sum, nsmul_eq_mul]
    rw [he]
  have hcoef (n : ℕ) : PowerSeries.coeff n (e U) =
      letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
      ∑ b : {b : I →₀ ℕ // Finsupp.weight d b = n}, b.val.prod (fun i k => c i ^ k) := by
    letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
    change MvPowerSeries.coeff (Finsupp.single () n) (e U) = _
    rw [show e U = MvPowerSeries.subst a U from MvPowerSeries.substAlgHom_apply ha U]
    rw [MvPowerSeries.coeff_subst ha]
    have h1 (b : I →₀ ℕ) : MvPowerSeries.coeff b U = 1 := rfl
    simp_rw [h1, one_smul, hprod, PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_monomial]
    have hset := Finsupp.finite_of_nat_weight_eq d hd n
    rw [finsum_eq_sum_of_support_subset _ (s := hset.toFinset)]
    · rw [← Finset.sum_coe_sort]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight (fun b => hset.mem_toFinset)) _ _ ?_
      intro b
      have hb := hset.mem_toFinset.mp b.property
      simp [show Finsupp.weight d b.val = n from hb]
    · intro b hb
      change b ∈ hset.toFinset
      rw [Set.Finite.mem_toFinset]
      by_contra he
      exact hb (if_neg fun h => he h.symm)
  have hEq : e U = PowerSeries.mk (fun n =>
      letI := (Finsupp.finite_of_nat_weight_eq d hd n).fintype
      ∑ b : {b : I →₀ ℕ // Finsupp.weight d b = n}, b.val.prod (fun i k => c i ^ k)) := by
    ext n
    rw [PowerSeries.coeff_mk]
    exact hcoef n
  rw [← hEq]
  have hf := congrArg e (fullMultivariateSeries (K := K) (I := I))
  simp only [map_mul, map_prod, map_sub, map_one, e, MvPowerSeries.substAlgHom_X] at hf
  exact hf

end GeometricSeries

section PolynomialTrace

private noncomputable def matrixPullback {K I : Type*} [CommSemiring K] [Fintype I]
    (M : Matrix I I K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X j)

private theorem eval_matrixPullback {K I : Type*} [CommSemiring K] [Fintype I]
    (M : Matrix I I K) (p : MvPolynomial I K) (x : I → K) :
    MvPolynomial.eval x (matrixPullback M p) = MvPolynomial.eval (M.mulVec x) p := by
  have he : (MvPolynomial.aeval x).comp (matrixPullback M) = MvPolynomial.aeval (M.mulVec x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [matrixPullback, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun he p

private theorem matrixPullback_mul {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (M N : Matrix I I K) : matrixPullback (M * N) = (matrixPullback N).comp (matrixPullback M) := by
  apply AlgHom.ext
  intro p
  apply MvPolynomial.funext
  intro x
  simp only [AlgHom.comp_apply, eval_matrixPullback, Matrix.mulVec_mulVec]

private theorem matrixPullback_one {K I : Type*} [Field K] [Infinite K] [Fintype I] [DecidableEq I] :
    matrixPullback (1 : Matrix I I K) = AlgHom.id K (MvPolynomial I K) := by
  apply AlgHom.ext
  intro p
  apply MvPolynomial.funext
  intro x
  rw [eval_matrixPullback, Matrix.one_mulVec]
  rfl

private noncomputable def homogeneousPullback {K I : Type*} [CommSemiring K] [Fintype I]
    (M : Matrix I I K) (n : ℕ) : Module.End K (MvPolynomial.homogeneousSubmodule I K n) :=
  (matrixPullback M).toLinearMap.restrict (by
    intro p hp
    have hx (i : I) : (matrixPullback M (MvPolynomial.X i)).IsHomogeneous 1 := by
      rw [matrixPullback, MvPolynomial.aeval_X]
      exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1
        (fun j _ => MvPolynomial.isHomogeneous_C_mul_X (M i j) j)
    have h := component_of_aeval_weighted (fun i => matrixPullback M (MvPolynomial.X i))
      (fun _ => 1) hx n p
    have he : MvPolynomial.aeval (fun i => matrixPullback M (MvPolynomial.X i)) = matrixPullback M :=
      MvPolynomial.algHom_ext (fun i => MvPolynomial.aeval_X _ i)
    rw [he] at h
    change MvPolynomial.homogeneousComponent n (matrixPullback M p) =
      matrixPullback M (MvPolynomial.homogeneousComponent n p) at h
    rw [MvPolynomial.homogeneousComponent_eq_self (show p.IsHomogeneous n from hp)] at h
    exact h ▸ MvPolynomial.homogeneousComponent_isHomogeneous n (matrixPullback M p))

private theorem homogeneousPullback_mul {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (M N : Matrix I I K) (n : ℕ) :
    homogeneousPullback (M * N) n = (homogeneousPullback N n).comp (homogeneousPullback M n) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change matrixPullback (M * N) p.val = matrixPullback N (matrixPullback M p.val)
  rw [matrixPullback_mul]
  rfl

private theorem homogeneousPullback_one {K I : Type*} [Field K] [Infinite K] [Fintype I]
    [DecidableEq I] (n : ℕ) : homogeneousPullback (1 : Matrix I I K) n = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change matrixPullback (1 : Matrix I I K) p.val = p.val
  rw [matrixPullback_one]
  rfl

private theorem trace_homogeneousPullback {K I : Type*} [Field K] [Fintype I]
    (M : Matrix I I K) (n : ℕ) :
    letI := (Finsupp.finite_of_nat_weight_eq (fun _ : I => 1) (fun _ => one_ne_zero) n).fintype
    LinearMap.trace K (MvPolynomial.homogeneousSubmodule I K n) (homogeneousPullback M n) =
      ∑ a : {a : I →₀ ℕ // Finsupp.weight (fun _ : I => 1) a = n},
        (matrixPullback M (MvPolynomial.monomial a.val 1)).coeff a.val := by
  classical
  let S := {a : I →₀ ℕ | Finsupp.weight (fun _ : I => 1) a = n}
  letI : Fintype S := (Finsupp.finite_of_nat_weight_eq (fun _ : I => 1) (fun _ => one_ne_zero) n).fintype
  let b := MvPolynomial.basisRestrictSupport K S
  have he : MvPolynomial.restrictSupport K S = MvPolynomial.homogeneousSubmodule I K n :=
    (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported K (fun _ : I => 1) n).symm
  let b' := b.map (LinearEquiv.ofEq _ _ he)
  have hcoe (i : S) : (b' i).val = MvPolynomial.monomial i.val 1 := by
    change (b i).val = _
    have hi : b.repr.symm (Finsupp.single i (1 : K)) = b i := by
      simpa only [one_smul] using b.repr_symm_single i (1 : K)
    rw [← hi]
    change AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (R := K) S).symm
      (Finsupp.single i (1 : K))).val = _
    rw [Finsupp.supportedEquivFinsupp_symm_single]
    rfl
  have hrepr (p : MvPolynomial.homogeneousSubmodule I K n) (i : S) : b'.repr p i = p.val.coeff i.val := rfl
  rw [LinearMap.trace_eq_matrix_trace K b', Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change LinearMap.toMatrix b' b' (homogeneousPullback M n) i i = _
  rw [LinearMap.toMatrix_apply, hrepr]
  change (matrixPullback M (b' i).val).coeff i.val = _
  rw [hcoe]

private theorem trace_diagonalPullback {K I : Type*} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
    (c : I → K) (n : ℕ) :
    letI := (Finsupp.finite_of_nat_weight_eq (fun _ : I => 1) (fun _ => one_ne_zero) n).fintype
    LinearMap.trace K (MvPolynomial.homogeneousSubmodule I K n) (homogeneousPullback (Matrix.diagonal c) n) =
      ∑ a : {a : I →₀ ℕ // Finsupp.weight (fun _ : I => 1) a = n},
        a.val.prod (fun i k => c i ^ k) := by
  classical
  letI := (Finsupp.finite_of_nat_weight_eq (fun _ : I => 1) (fun _ => one_ne_zero) n).fintype
  have hX (i : I) : matrixPullback (Matrix.diagonal c) (MvPolynomial.X i) =
      MvPolynomial.C (c i) * MvPolynomial.X i := by
    rw [matrixPullback, MvPolynomial.aeval_X, Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro j _ hji
      simp [Matrix.diagonal_apply, hji.symm]
    · exact fun h => (h (Finset.mem_univ i)).elim
  rw [trace_homogeneousPullback]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hm : matrixPullback (Matrix.diagonal c) (MvPolynomial.monomial a.val 1) =
      MvPolynomial.monomial a.val (a.val.prod (fun i k => c i ^ k)) := by
    simp only [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [map_prod]
    simp only [map_pow, hX, mul_pow, Finset.prod_mul_distrib]
    simp_rw [← map_pow]
    rw [← map_prod]
  simp [hm]

private theorem traceSum_eq_fixedFinrank {K G V : Type} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (ρ : Representation K G V) :
    (∑ w : G, LinearMap.trace K V (ρ w)) =
      (Fintype.card G : K) * (Module.finrank K ρ.invariants : K) := by
  classical
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  letI := invertibleOfNonzero (show (Nat.card G : K) ≠ 0 by simpa [Nat.card_eq_fintype_card] using hn)
  have h := FDRep.average_char_eq_finrank_invariants (FDRep.of ρ)
  rw [Nat.card_eq_fintype_card] at h
  change (Fintype.card G : K)⁻¹ * (∑ w : G, LinearMap.trace K V (ρ w)) =
    (Module.finrank K ρ.invariants : K) at h
  calc
    _ = (Fintype.card G : K) * ((Fintype.card G : K)⁻¹ * ∑ w : G, LinearMap.trace K V (ρ w)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    _ = _ := by rw [h]

private theorem trace_homogeneousPullback_map {I : Type} [Fintype I]
    (M : Matrix I I ℝ) (n : ℕ) :
    algebraMap ℝ ℂ (LinearMap.trace ℝ (MvPolynomial.homogeneousSubmodule I ℝ n) (homogeneousPullback M n)) =
      LinearMap.trace ℂ (MvPolynomial.homogeneousSubmodule I ℂ n)
        (homogeneousPullback (M.map (algebraMap ℝ ℂ)) n) := by
  classical
  let R := algebraMap ℝ ℂ
  let M' := M.map R
  have hmap (p : MvPolynomial I ℝ) : MvPolynomial.map R (matrixPullback M p) =
      matrixPullback M' (MvPolynomial.map R p) := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.map_X, hp]
      congr 1
      simp only [matrixPullback, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_X, M', Matrix.map_apply]
  rw [trace_homogeneousPullback, trace_homogeneousPullback, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← MvPolynomial.coeff_map, hmap, MvPolynomial.map_monomial, map_one]

private theorem diagonalize_finite_order_matrix {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (k : ℕ) (hk : k ≠ 0) (hpow : M ^ k = 1) :
    ∃ c : I → ℂ, ∃ P Q : Matrix I I ℂ,
      P * Q = 1 ∧ Q * M * P = Matrix.diagonal c ∧ M.charpoly = ∏ i, (X - C (c i)) := by
  classical
  let V := I → ℂ
  let T : Module.End ℂ V := Matrix.toLinAlgEquiv' M
  have ht : T ^ k = 1 := by
    change (Matrix.toLinAlgEquiv' M) ^ k = _
    rw [← map_pow, hpow, map_one]
  have hs : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hk) one_ne_zero).squarefree (by simp [ht])
  let spaces (x : ℂ) := T.eigenspace x
  have hInternal : DirectSum.IsInternal spaces :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep hs.iSup_eigenspace_eq_top
  let bases (x : ℂ) := Module.Basis.ofVectorSpace ℂ (spaces x)
  let D := Σ x : ℂ, Module.Basis.ofVectorSpaceIndex ℂ (spaces x)
  let b₀ : Module.Basis D ℂ V := hInternal.collectedBasis bases
  letI : Finite D := b₀.linearIndependent.finite
  letI : Fintype D := Fintype.ofFinite D
  let v : Module.Basis I ℂ V := Pi.basisFun ℂ I
  have hd : Fintype.card I = Fintype.card D :=
    (Module.finrank_eq_card_basis v).symm.trans (Module.finrank_eq_card_basis b₀)
  let e : I ≃ D := Fintype.equivOfCardEq hd
  let b : Module.Basis I ℂ V := b₀.reindex e.symm
  let c (i : I) := (e i).1
  have hb (i : I) : T (b i) = c i • b i := by
    apply Module.End.mem_eigenspace_iff.mp
    have h := hInternal.collectedBasis_mem bases (e i)
    simpa only [b, c, b₀, Module.Basis.reindex_apply, Equiv.symm_symm] using h
  let P := LinearMap.toMatrix b v LinearMap.id
  let Q := LinearMap.toMatrix v b LinearMap.id
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp v b v LinearMap.id LinearMap.id, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hMv : LinearMap.toMatrix v v T = M := by
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' M) = M
    exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' M
  have hMt : Q * M * P = LinearMap.toMatrix b b T := by
    rw [← hMv, ← LinearMap.toMatrix_comp v v b LinearMap.id T, LinearMap.id_comp,
      ← LinearMap.toMatrix_comp b v b T LinearMap.id, LinearMap.comp_id]
  have hdiag : LinearMap.toMatrix b b T = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, b.repr_self]
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  refine ⟨c, P, Q, hPQ, hMt.trans hdiag, ?_⟩
  rw [← hMv, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T b, hdiag, Matrix.charpoly_diagonal]

private theorem trace_conjugatePullback {I : Type} [Fintype I] [DecidableEq I]
    (M P Q : Matrix I I ℂ) (hPQ : P * Q = 1) (n : ℕ) :
    LinearMap.trace ℂ (MvPolynomial.homogeneousSubmodule I ℂ n) (homogeneousPullback (Q * M * P) n) =
      LinearMap.trace ℂ (MvPolynomial.homogeneousSubmodule I ℂ n) (homogeneousPullback M n) := by
  let H := MvPolynomial.homogeneousSubmodule I ℂ n
  let S := {a : I →₀ ℕ | Finsupp.weight (fun _ : I => 1) a = n}
  letI : Fintype S := (Finsupp.finite_of_nat_weight_eq (fun _ : I => 1) (fun _ => one_ne_zero) n).fintype
  have he : MvPolynomial.restrictSupport ℂ S = H :=
    (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported ℂ (fun _ : I => 1) n).symm
  let b := (MvPolynomial.basisRestrictSupport ℂ S).map (LinearEquiv.ofEq _ _ he)
  letI : Module.Finite ℂ H := Module.Finite.of_basis b
  let f := homogeneousPullback M n
  let p := homogeneousPullback P n
  let q := homogeneousPullback Q n
  have hqp : q.comp p = LinearMap.id := by
    rw [← homogeneousPullback_mul P Q n, hPQ, homogeneousPullback_one]
  rw [homogeneousPullback_mul, homogeneousPullback_mul]
  change LinearMap.trace ℂ H (p.comp (f.comp q)) = LinearMap.trace ℂ H f
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm' q (p.comp f),
    ← LinearMap.comp_assoc, hqp, LinearMap.id_comp]

end PolynomialTrace

section TwistedTrace

private theorem finitePiece (B : Type) [Fintype B] (n : ℕ) :
    Module.Finite ℝ (MvPolynomial.homogeneousSubmodule B ℝ n) := by
  classical
  let D := {a : B →₀ ℕ | Finsupp.weight (fun _ : B => 1) a = n}
  let : Fintype D := (Finsupp.finite_of_nat_weight_eq (fun _ : B => 1) (fun _ => one_ne_zero) n).fintype
  have he : MvPolynomial.restrictSupport ℝ D = MvPolynomial.homogeneousSubmodule B ℝ n :=
    (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported ℝ (fun _ : B => 1) n).symm
  exact Module.Finite.of_basis ((MvPolynomial.basisRestrictSupport ℝ D).map (LinearEquiv.ofEq _ _ he))

private theorem scaledTrace {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (P : Module.End ℝ V) (a : ℝ) (hP : ∀ v, P (P v) = a • P v) :
    LinearMap.trace ℝ V P = a * (Module.finrank ℝ P.range : ℝ) := by
  have h : P.rangeRestrict.comp P.range.subtype = a • (LinearMap.id : Module.End ℝ P.range) := by
    apply LinearMap.ext
    rintro ⟨x, v, rfl⟩
    exact Subtype.ext (hP v)
  calc
    _ = LinearMap.trace ℝ P.range (P.rangeRestrict.comp P.range.subtype) :=
      LinearMap.trace_comp_comm' P.rangeRestrict P.range.subtype
    _ = _ := by rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]

private theorem traceToRange {V T : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup T] [Module ℝ T] [Module.Finite ℝ T]
    (P : Module.End ℝ V) (Q : Module.End ℝ T) (a : ℝ) (ha : a ≠ 0)
    (hP : ∀ v, P (P v) = a • P v) (hQ : ∀ v, Q (Q v) = a • Q v)
    (l : V →ₗ[ℝ] T) (hl : Function.Injective l) (he : ∀ v, Q (l v) = l (P v))
    (ht : LinearMap.trace ℝ T Q = LinearMap.trace ℝ V P) (v : T) : ∃ u, l u = Q v := by
  rw [scaledTrace P a hP, scaledTrace Q a hQ] at ht
  have hf : Module.finrank ℝ P.range = Module.finrank ℝ Q.range := by
    exact_mod_cast (mul_left_cancel₀ ha ht).symm
  let r := l.comp P.range.subtype
  have hi : Function.Injective r := hl.comp Subtype.val_injective
  have hle : r.range ≤ Q.range := by
    rintro _ ⟨⟨x, u, rfl⟩, rfl⟩
    exact ⟨l u, he u⟩
  have hEq := Submodule.eq_of_le_of_finrank_eq hle ((LinearMap.finrank_range_of_inj hi).trans hf)
  have hq : Q v ∈ r.range := by rw [hEq]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hq
  exact ⟨u.val, hu⟩

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]

private theorem pullbackSquare (g : W →* Matrix B B ℝ) (a : W → ℝ)
    (ha : ∀ v w, a (v * w) = a v * a w) (n : ℕ) :
    let P := ∑ w, a w • homogeneousPullback (g w) n
    ∀ v, P (P v) = (Fintype.card W : ℝ) • P v := by
  classical
  let F (w : W) := a w • homogeneousPullback (g w) n
  change ∀ v, (∑ w, F w) ((∑ w, F w) v) = (Fintype.card W : ℝ) • (∑ w, F w) v
  intro v
  have he (w u : W) : F w (F u v) = F (u * w) v := by
    simp only [F, LinearMap.smul_apply, map_smul, smul_smul, ha, map_mul,
      homogeneousPullback_mul, LinearMap.comp_apply]
  have hf (w : W) : F w ((∑ u, F u) v) = (∑ u, F u) v := by
    simp only [LinearMap.sum_apply, map_sum, he]
    exact Equiv.sum_comp (Equiv.mulRight w) (fun u => F u v)
  rw [LinearMap.sum_apply]
  simp only [hf, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

omit [Fintype W] in
private theorem jacobianWeight (g : W →* Matrix B B ℝ) (e : B → ℕ)
    (J : Matrix B B (MvPolynomial B ℝ))
    (hJ : ∀ i j, (J i j).IsHomogeneous (e i))
    (hc : ∀ w, J.map (matrixPullback (g w)) * (g w).map MvPolynomial.C = J) :
    J.det.IsHomogeneous (∑ i, e i) ∧
      ∀ w, (g w).det • matrixPullback (g w) J.det = J.det := by
  classical
  constructor
  · rw [← Matrix.det_transpose, Matrix.det_apply']
    refine MvPolynomial.IsHomogeneous.sum _ _ _ (fun σ _ => ?_)
    simp only [Matrix.transpose_apply]
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => J i (σ i)) e
      (fun i _ => hJ i (σ i))
    simpa only [map_intCast] using h.C_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  · intro w
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm,
      AlgHom.map_det, RingHom.map_det, ← Matrix.det_mul]
    exact congrArg Matrix.det (hc w)

set_option maxHeartbeats 1600000 in
/-- A determinant-weighted average in degree `n` is divisible by `D`, with quotient of degree
`n - d`. Below degree `d` the average vanishes. -/
private theorem jacobianDivision (g : W →* Matrix B B ℝ) (D : MvPolynomial B ℝ) (d : ℕ)
    (hd : D.IsHomogeneous d) (hne : D ≠ 0)
    (hw : ∀ w, (g w).det • matrixPullback (g w) D = D)
    (ht : ∀ n, (∑ w, (g w).det * LinearMap.trace ℝ _ (homogeneousPullback (g w) n)) =
      if d ≤ n then ∑ w, LinearMap.trace ℝ _ (homogeneousPullback (g w) (n - d)) else 0)
    (n : ℕ) (p : MvPolynomial B ℝ) (hp : p.IsHomogeneous n) :
    ∃ q : MvPolynomial B ℝ, q.IsHomogeneous (n - d) ∧ (n < d → q = 0) ∧
      D * q = ∑ w, (g w).det • matrixPullback (g w) p := by
  classical
  let H := MvPolynomial.homogeneousSubmodule B ℝ
  let : Module.Finite ℝ (H n) := finitePiece B n
  let : Module.Finite ℝ (H (n - d)) := finitePiece B (n - d)
  let P : Module.End ℝ (H (n - d)) := ∑ w, homogeneousPullback (g w) (n - d)
  let Q : Module.End ℝ (H n) := ∑ w, (g w).det • homogeneousPullback (g w) n
  have hP : ∀ v, P (P v) = (Fintype.card W : ℝ) • P v := by
    simpa only [one_smul, P] using pullbackSquare g (fun _ => 1) (by intros; simp) (n - d)
  have hQ : ∀ v, Q (Q v) = (Fintype.card W : ℝ) • Q v :=
    pullbackSquare g (fun w => (g w).det) (by intros; rw [map_mul, Matrix.det_mul]) n
  have htrace : LinearMap.trace ℝ (H n) Q =
      if d ≤ n then LinearMap.trace ℝ (H (n - d)) P else 0 := by
    simpa only [Q, P, map_sum, map_smul, smul_eq_mul] using ht n
  have hqn (x : H n) : (Q x).val = ∑ w, (g w).det • matrixPullback (g w) x.val := by
    change (H n).subtype (Q x) = _
    simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  have ha : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let v : H n := ⟨p, hp⟩
  rw [show (∑ w, (g w).det • matrixPullback (g w) p) = (Q v).val from (hqn v).symm]
  by_cases h : d ≤ n
  · rw [ite_eq_left h] at htrace
    let l : H (n - d) →ₗ[ℝ] H n :=
      { toFun := fun x => ⟨D * x.val, by
          have hh := hd.mul (show x.val.IsHomogeneous (n - d) from x.property)
          rwa [Nat.add_sub_of_le h] at hh⟩
        map_add' := fun x y => Subtype.ext (mul_add D x.val y.val)
        map_smul' := fun r x => Subtype.ext (mul_smul_comm r D x.val) }
    have hi : Function.Injective l := fun x y he => Subtype.ext (mul_left_cancel₀ hne
      (show D * x.val = D * y.val from congrArg Subtype.val he))
    have he (x : H (n - d)) : Q (l x) = l (P x) := by
      apply Subtype.ext
      rw [hqn]
      change (∑ w, (g w).det • matrixPullback (g w) (D * x.val)) =
        D * (H (n - d)).subtype (P x)
      simp only [P, LinearMap.sum_apply, map_sum, Finset.mul_sum, map_mul, ← smul_mul_assoc, hw]
      rfl
    obtain ⟨u, hu⟩ := traceToRange P Q _ ha hP hQ l hi he htrace v
    exact ⟨u.val, u.property, fun hl => (h.not_gt hl).elim, congrArg Subtype.val hu⟩
  · rw [ite_eq_right h, scaledTrace Q _ hQ] at htrace
    have hz : Module.finrank ℝ Q.range = 0 := by
      exact_mod_cast (mul_eq_zero.mp htrace).resolve_left ha
    have hv : Q v ∈ Q.range := ⟨v, rfl⟩
    rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hv
    exact ⟨0, (H (n - d)).zero_mem, fun _ => rfl, by rw [hv, mul_zero]; rfl⟩

end TwistedTrace

section Cyclic

variable {B : Type} [Fintype B] [DecidableEq B]

local notation "PCyc" => MvPolynomial B ℝ
local notation "HCyc" => MvPolynomial.homogeneousSubmodule B ℝ

set_option maxHeartbeats 1200000 in
omit [DecidableEq B] in
/-- Interchanging the two maps in a trace transfers a degree shift from the factors of `D`. -/
private theorem cyclicPair {I : Type} [Fintype I] (a b : I → PCyc) (k l n : ℕ)
    (ha : ∀ i, (a i).IsHomogeneous k) (hb : ∀ i, (b i).IsHomogeneous l)
    (D : PCyc) (hd : D ≠ 0) (hab : ∑ i, a i * b i = D)
    (R : PCyc →ₗ[ℝ] PCyc) (P : ∀ m : ℕ, Module.End ℝ (HCyc m))
    (hR : ∀ m (x : HCyc m), R (D * x.val) = D * (P m x).val)
    (hdiv : ∀ t (x : PCyc), x.IsHomogeneous t →
      ∃ q : PCyc, q.IsHomogeneous (t - (k + l)) ∧ (t < k + l → q = 0) ∧ D * q = R x) :
    ∃ T : Module.End ℝ (HCyc n), (∀ x, D * (T x).val = ∑ i, a i * R (b i * x.val)) ∧
      LinearMap.trace ℝ _ T = if k ≤ n then LinearMap.trace ℝ _ (P (n - k)) else 0 := by
  classical
  by_cases h : k ≤ n
  · let : Module.Finite ℝ (HCyc n) := finitePiece B n
    let : Module.Finite ℝ (HCyc (n - k)) := finitePiece B (n - k)
    have hQ (i : I) (x : HCyc n) : ∃ q : HCyc (n - k), D * q.val = R (b i * x.val) := by
      obtain ⟨q, hq, _, he⟩ := hdiv (l + n) _ ((hb i).mul (show x.val.IsHomogeneous n from x.property))
      rw [show l + n - (k + l) = n - k by omega] at hq
      exact ⟨⟨q, hq⟩, he⟩
    choose Q hQ' using hQ
    let Y (i : I) : (HCyc n) →ₗ[ℝ] (HCyc (n - k)) :=
      { toFun := Q i
        map_add' := by
          intro x z
          apply Subtype.ext
          apply mul_left_cancel₀ hd
          change D * (Q i (x + z)).val = D * ((Q i x).val + (Q i z).val)
          rw [hQ', mul_add D, hQ', hQ']
          change R (b i * (x.val + z.val)) = _
          rw [mul_add, map_add]
        map_smul' := by
          intro r x
          apply Subtype.ext
          apply mul_left_cancel₀ hd
          change D * (Q i (r • x)).val = D * (r • (Q i x).val)
          rw [hQ', mul_smul_comm, hQ']
          change R (b i * (r • x.val)) = _
          rw [mul_smul_comm, map_smul] }
    let X (i : I) : (HCyc (n - k)) →ₗ[ℝ] (HCyc n) :=
      { toFun := fun x => ⟨a i * x.val, by
          have hh := (ha i).mul (show x.val.IsHomogeneous (n - k) from x.property)
          rw [Nat.add_sub_of_le h] at hh
          exact hh⟩
        map_add' := fun x z => Subtype.ext (mul_add (a i) x.val z.val)
        map_smul' := fun r x => Subtype.ext (mul_smul_comm r (a i) x.val) }
    have hYX : (∑ i, (Y i).comp (X i)) = P (n - k) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply mul_left_cancel₀ hd
      have hx : R (D * x.val) = ∑ i, R (a i * b i * x.val) := by
        rw [← hab, Finset.sum_mul, map_sum]
      rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.mul_sum, ← hR, hx]
      apply Finset.sum_congr rfl
      intro i _
      change D * (Q i (X i x)).val = _
      rw [hQ']
      change R (b i * (a i * x.val)) = R (a i * b i * x.val)
      congr 1
      ring
    refine ⟨∑ i, (X i).comp (Y i), ?_, ?_⟩
    · intro x
      rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change D * (a i * (Q i x).val) = _
      rw [mul_left_comm, hQ']
    · rw [ite_eq_left h, ← hYX, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _
  · refine ⟨0, ?_, by rw [ite_eq_right h, map_zero]⟩
    intro x
    change D * 0 = _
    rw [mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨q, _, hq, he⟩ := hdiv (l + n) _ ((hb i).mul (show x.val.IsHomogeneous n from x.property))
    rw [← he, hq (by omega), mul_zero, mul_zero]

private noncomputable def jacRows (J : Matrix B B PCyc) (s : Finset B) (σ : Equiv.Perm B) : PCyc :=
  ∏ i ∈ s, J i (σ i)

private noncomputable def jacSigned (J : Matrix B B PCyc) (s : Finset B) (σ : Equiv.Perm B) : PCyc :=
  ((Equiv.Perm.sign σ : ℤ) : PCyc) * jacRows J s σ

private theorem jacSplit (J : Matrix B B PCyc) (s : Finset B) :
    (∑ σ : Equiv.Perm B, jacSigned J s σ * jacRows J sᶜ σ) = J.det := by
  rw [← Matrix.det_transpose J, Matrix.det_apply']
  exact Finset.sum_congr rfl fun σ _ => by
    simp only [jacSigned, jacRows, Matrix.transpose_apply, mul_assoc, Finset.prod_mul_prod_compl]

private theorem jacExpand (J : Matrix B B PCyc) (F : PCyc →ₐ[ℝ] PCyc) (y : ℝ) :
    ((MvPolynomial.C y : PCyc) • J + J.map F).det =
      ∑ s ∈ (Finset.univ : Finset B).powerset,
        MvPolynomial.C (y ^ s.card) * ∑ σ, jacSigned J s σ * F (jacRows J sᶜ σ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun σ _ => ?_))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, jacSigned, jacRows, map_prod, map_pow]
  change _ * (_ * (∏ i ∈ sᶜ, F (J i (σ i)))) = _
  ring

private theorem jacDetTransform (J : Matrix B B PCyc) (G : Matrix B B ℝ)
    (hc : J.map (matrixPullback G) * G.map MvPolynomial.C = J) :
    matrixPullback G J.det * MvPolynomial.C G.det = J.det := by
  have h := congrArg Matrix.det hc
  rw [Matrix.det_mul] at h
  calc
    _ = (J.map (matrixPullback G)).det * (G.map MvPolynomial.C).det :=
      congrArg₂ (· * ·) ((matrixPullback G).toRingHom.map_det J)
        ((MvPolynomial.C : ℝ →+* PCyc).map_det G)
    _ = _ := h

private theorem jacWeighted (J : Matrix B B PCyc) (G : Matrix B B ℝ)
    (hc : J.map (matrixPullback G) * G.map MvPolynomial.C = J) (y : ℝ) :
    J.det * MvPolynomial.C (1 + y • G).det =
      MvPolynomial.C G.det * ((MvPolynomial.C y : PCyc) • J + J.map (matrixPullback G)).det := by
  have hm : J.map (matrixPullback G) * (1 + y • G).map MvPolynomial.C =
      (MvPolynomial.C y : PCyc) • J + J.map (matrixPullback G) := by
    have hy : (1 + y • G).map (MvPolynomial.C : ℝ →+* PCyc) =
        1 + (MvPolynomial.C y : PCyc) • G.map MvPolynomial.C := by
      rw [Matrix.map_add _ (map_add (MvPolynomial.C : ℝ →+* PCyc)),
        Matrix.map_one _ (map_zero (MvPolynomial.C : ℝ →+* PCyc)) (map_one (MvPolynomial.C : ℝ →+* PCyc))]
      apply congrArg (fun z : Matrix B B PCyc => 1 + z)
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [hy, mul_add, mul_one, Matrix.mul_smul, hc, add_comm]
  have hlift (A : Matrix B B ℝ) : (A.map (MvPolynomial.C : ℝ →+* PCyc)).det = MvPolynomial.C A.det :=
    ((MvPolynomial.C : ℝ →+* PCyc).map_det A).symm
  rw [← hm, Matrix.det_mul, hlift]
  have he : (J.map (matrixPullback G)).det = matrixPullback G J.det :=
    ((matrixPullback G).toRingHom.map_det J).symm
  rw [he, ← mul_assoc, mul_comm (MvPolynomial.C G.det), jacDetTransform J G hc]

private theorem jacAction (J : Matrix B B PCyc) (G : Matrix B B ℝ)
    (hc : J.map (matrixPullback G) * G.map MvPolynomial.C = J) (y : ℝ) (x : PCyc) :
    J.det * ((1 + y • G).det • matrixPullback G x) =
      ∑ s ∈ (Finset.univ : Finset B).powerset, y ^ s.card •
        ∑ σ, jacSigned J s σ * (G.det • matrixPullback G (jacRows J sᶜ σ * x)) := by
  have hsc (r : ℝ) (z : PCyc) : r • z = MvPolynomial.C r * z := Algebra.smul_def r z
  rw [hsc, ← mul_assoc, jacWeighted J G hc, jacExpand]
  simp only [hsc, Finset.mul_sum, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun σ _ => ?_))
  ring

set_option maxHeartbeats 2000000 in
/-- The trace weighted by `det (1 + y g)` is a sum of ordinary traces indexed by subsets
of Jacobian rows. The degrees of the selected rows give the shift of each summand. -/
private theorem cyclicMolien {W : Type} [Group W] [Fintype W] (g : W →* Matrix B B ℝ)
    (e : B → ℕ) (J : Matrix B B PCyc)
    (hJ : ∀ i j, (J i j).IsHomogeneous (e i)) (hdet : J.det ≠ 0)
    (hc : ∀ w, J.map (matrixPullback (g w)) * (g w).map MvPolynomial.C = J)
    (hdiv : ∀ (n : ℕ) (p : PCyc), p.IsHomogeneous n → ∃ q : PCyc,
      q.IsHomogeneous (n - ∑ i, e i) ∧ (n < ∑ i, e i → q = 0) ∧
      J.det * q = ∑ w, (g w).det • matrixPullback (g w) p)
    (y : ℝ) (n : ℕ) :
    (∑ w, (1 + y • g w).det * LinearMap.trace ℝ _ (homogeneousPullback (g w) n)) =
      ∑ s ∈ (Finset.univ : Finset B).powerset, y ^ s.card *
        (if (∑ i ∈ s, e i) ≤ n then
          ∑ w, LinearMap.trace ℝ _ (homogeneousPullback (g w) (n - ∑ i ∈ s, e i)) else 0) := by
  classical
  let R : PCyc →ₗ[ℝ] PCyc := ∑ w, (g w).det • (matrixPullback (g w)).toLinearMap
  let P (m : ℕ) : Module.End ℝ (HCyc m) := ∑ w, homogeneousPullback (g w) m
  have hr (x : PCyc) : R x = ∑ w, (g w).det • matrixPullback (g w) x := by
    simp [R, LinearMap.sum_apply]
  have hR (m : ℕ) (x : HCyc m) : R (J.det * x.val) = J.det * (P m x).val := by
    dsimp only [P]
    rw [hr, LinearMap.sum_apply, Submodule.coe_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change (g w).det • matrixPullback (g w) (J.det * x.val) = J.det * matrixPullback (g w) x.val
    rw [map_mul, Algebra.smul_def]
    change MvPolynomial.C (g w).det * (_ * _) = _
    rw [← mul_assoc, mul_comm (MvPolynomial.C (g w).det), jacDetTransform J (g w) (hc w)]
  let k (s : Finset B) := ∑ i ∈ s, e i
  have hRow (s : Finset B) (σ : Equiv.Perm B) : (jacRows J s σ).IsHomogeneous (k s) :=
    MvPolynomial.IsHomogeneous.prod s (fun i => J i (σ i)) e (fun i _ => hJ i (σ i))
  have hSigned (s : Finset B) (σ : Equiv.Perm B) : (jacSigned J s σ).IsHomogeneous (k s) := by
    have h := (hRow s σ).C_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    rw [map_intCast] at h
    exact h
  have hT (s : Finset B) : ∃ T : Module.End ℝ (HCyc n),
      (∀ x, J.det * (T x).val =
        ∑ σ, jacSigned J s σ * R (jacRows J sᶜ σ * x.val)) ∧
      LinearMap.trace ℝ _ T = if k s ≤ n then LinearMap.trace ℝ _ (P (n - k s)) else 0 := by
    refine cyclicPair (jacSigned J s) (jacRows J sᶜ) (k s) (k sᶜ) n (hSigned s) (hRow sᶜ)
      J.det hdet (jacSplit J s) R P hR ?_
    intro t x hx
    rw [show k s + k sᶜ = ∑ i, e i from Finset.sum_add_sum_compl s e, hr]
    exact hdiv _ _ hx
  choose T hEq hTrace using hT
  have hOp : (∑ w, (1 + y • g w).det • homogeneousPullback (g w) n) =
      ∑ s ∈ (Finset.univ : Finset B).powerset, y ^ s.card • T s := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply mul_left_cancel₀ hdet
    have hcs (r : ℝ) (z : HCyc n) : (r • z).val = r • z.val := rfl
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, hcs,
      Finset.mul_sum]
    have hw (w : W) : J.det * ((1 + y • g w).det • (homogeneousPullback (g w) n x).val) =
        ∑ s ∈ (Finset.univ : Finset B).powerset, y ^ s.card •
          ∑ σ, jacSigned J s σ * ((g w).det • matrixPullback (g w) (jacRows J sᶜ σ * x.val)) :=
      jacAction J (g w) (hc w) y x.val
    simp_rw [hw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_smul_comm, hEq, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => by rw [hr, Finset.mul_sum]
  have ht := congrArg (LinearMap.trace ℝ (HCyc n)) hOp
  simpa only [map_sum, map_smul, smul_eq_mul, hTrace, P, k] using ht

end Cyclic

section Jacobian

private theorem gradientSubstitution {B D : Type} [Fintype D]
    (g : D → MvPolynomial B ℝ) (j : B) (p : MvPolynomial D ℝ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval g p) =
      ∑ i, MvPolynomial.aeval g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, map_add,
      add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    · symm
      calc
        _ = (MvPolynomial.aeval g p *
            MvPolynomial.aeval g (MvPolynomial.pderiv i (MvPolynomial.X i))) *
            MvPolynomial.pderiv j (g i) := by
          apply Finset.sum_eq_single i
          · intro k _ hki
            rw [MvPolynomial.pderiv_X_of_ne hki.symm, map_zero, mul_zero, zero_mul]
          · exact fun h => (h (Finset.mem_univ i)).elim
        _ = _ := by simp

/-- Vanishing moments separate the distinct values of a finite family,
even when values are repeated. -/
private theorem zero_of_orbit_moments {R I : Type} [CommRing R] [IsDomain R]
    [CharZero R] [Fintype I] (u : I → R) (D : R → R)
    (h : ∀ k : ℕ, (∑ i, u i ^ k * D (u i)) = 0) (j : I) : D (u j) = 0 := by
  classical
  let row (s : Finset R) (k : ℕ) (x : R) := x ^ k * (∏ y ∈ s, (x - y)) * D x
  have hs (s : Finset R) (k : ℕ) : (∑ i, row s k (u i)) = 0 := by
    induction s using Finset.induction_on generalizing k with
    | empty => simpa only [row, Finset.prod_empty, mul_one] using h k
    | @insert a s ha ih =>
      have hi (x : R) : row (insert a s) k x = row s (k + 1) x - a * row s k x := by
        simp only [row, Finset.prod_insert ha, pow_succ]
        ring
      simp only [hi, Finset.sum_sub_distrib, ← Finset.mul_sum, ih, mul_zero, sub_zero]
  let s := (Finset.univ.image u).erase (u j)
  let t := Finset.univ.filter (fun i => u i = u j)
  have hz : (∑ _i ∈ t, row s 0 (u j)) = 0 := by
    calc
      _ = ∑ i ∈ t, row s 0 (u i) := Finset.sum_congr rfl (fun i hi => by
        rw [(Finset.mem_filter.mp hi).2])
      _ = ∑ i, row s 0 (u i) := by
        apply Finset.sum_subset (Finset.subset_univ t)
        intro i hi hnot
        have hne : u i ≠ u j := fun he => hnot (Finset.mem_filter.mpr ⟨hi, he⟩)
        have hmem : u i ∈ s := Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
        have he : (∏ y ∈ s, (u i - y)) = 0 := Finset.prod_eq_zero hmem (sub_self _)
        simp only [row, he, mul_zero, zero_mul]
      _ = 0 := hs s 0
  have htpos : 0 < t.card := Finset.card_pos.mpr ⟨j, by simp [t]⟩
  have ht : t.card ≠ 0 := htpos.ne'
  have hp : (∏ y ∈ s, (u j - y)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y hy =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
  simp only [Finset.sum_const, nsmul_eq_mul, row, pow_zero, one_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr ht))).resolve_left hp

set_option maxHeartbeats 1600000 in
/-- Basic gradients form a covariant matrix with nonzero determinant. -/
private theorem makeJacobian {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (f : BasicInvariants cs)
    (a : B ≃ Fin (Fintype.card B)) (g : W →* Matrix B B ℝ)
    (hg : ∀ (w : W) (x : B →₀ ℝ), (g w).mulVec x = fun i => HXPRINTBR.sg cs w x i) :
    ∃ J : Matrix B B (MvPolynomial B ℝ),
      (∀ i j, (J i j).IsHomogeneous (f.degree (a i) - 1)) ∧ J.det ≠ 0 ∧
      ∀ w, J.map (matrixPullback (g w)) * (g w).map MvPolynomial.C = J := by
  classical
  let S := MvPolynomial B ℝ
  let J : Matrix B B S := Matrix.of fun i j => MvPolynomial.pderiv j (f.generators (a i))
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i j
    exact (f.homogeneous (a i)).pderiv (i := j)
  · intro hdet
    obtain ⟨v, hvn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let D (p : S) := ∑ j, MvPolynomial.pderiv j p * v j
    have hkill (p : S) (hp : IsInvariant cs p) : D p = 0 := by
      have hgen := (f.generates p).mpr hp
      rw [← MvPolynomial.aeval_range] at hgen
      obtain ⟨q, hq⟩ := hgen
      change MvPolynomial.aeval f.generators q = p at hq
      rw [← hq]
      simp only [D, gradientSubstitution, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hh := congrFun hv (a.symm i)
      change (∑ j, MvPolynomial.pderiv j (f.generators (a (a.symm i))) * v j) = 0 at hh
      rw [a.apply_symm_apply] at hh
      rw [← Finset.mul_sum, hh, mul_zero]
    apply hvn
    funext i
    let u (w : W) : S := matrixPullback (g w) (MvPolynomial.X i)
    have heval (w : W) (x : B →₀ ℝ) :
        MvPolynomial.eval (fun j => x j) (u w) = HXPRINTBR.sg cs w x i := by
      dsimp only [u]
      rw [eval_matrixPullback, hg, MvPolynomial.eval_X]
    have hinv (k : ℕ) : IsInvariant cs (∑ w, u w ^ (k + 1)) := by
      intro t x
      change MvPolynomial.eval (fun j => HXPRINTBR.sg cs t x j) (∑ w, u w ^ (k + 1)) = _
      simp only [map_sum, map_pow, heval, ← HXPRINTBR.sg_mul]
      exact Equiv.sum_comp (Equiv.mulRight t) (fun w => (HXPRINTBR.sg cs w x i) ^ (k + 1))
    have hm (k : ℕ) : (∑ w, u w ^ k * D (u w)) = 0 := by
      have hs : D (∑ w, u w ^ (k + 1)) = ((k + 1 : ℕ) : S) * (∑ w, u w ^ k * D (u w)) := by
        simp only [D, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun j _ => ?_))
        have hp : MvPolynomial.pderiv j (u w ^ (k + 1)) =
            ((k + 1 : ℕ) : S) * u w ^ k * MvPolynomial.pderiv j (u w) := by
          have h := MvPolynomial.pderiv_pow (i := j) (f := u w) (n := k + 1)
          rw [Nat.add_sub_cancel] at h
          exact h
        rw [hp, mul_assoc, mul_assoc]
      rw [hkill _ (hinv k)] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have hz := zero_of_orbit_moments u D hm 1
    have hu : u 1 = MvPolynomial.X i := by
      dsimp only [u]
      rw [map_one, matrixPullback_one]
      rfl
    rw [hu] at hz
    dsimp only [D] at hz
    rw [Finset.sum_eq_single i] at hz
    · simpa using hz
    · intro j _ hji
      rw [MvPolynomial.pderiv_X_of_ne hji.symm, zero_mul]
    · exact fun h => (h (Finset.mem_univ i)).elim
  · intro w
    apply Matrix.ext
    intro i j
    let y (k : B) : S := ∑ l, MvPolynomial.C (g w k l) * MvPolynomial.X l
    have hy (k : B) : MvPolynomial.pderiv j (y k) = MvPolynomial.C (g w k j) := by
      dsimp only [y]
      rw [map_sum, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [MvPolynomial.pderiv_X_of_ne hlj]
      · exact fun h => (h (Finset.mem_univ j)).elim
    have hp : MvPolynomial.aeval y (f.generators (a i)) = f.generators (a i) := by
      apply MvPolynomial.funext
      intro x
      let v := Finsupp.equivFunOnFinite.symm x
      have hv : (fun j => v j) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
      change MvPolynomial.eval x (matrixPullback (g w) (f.generators (a i))) = _
      rw [← hv, eval_matrixPullback, hg]
      exact (f.generates _).mp (Algebra.subset_adjoin ⟨a i, rfl⟩) w v
    have he := congrArg (MvPolynomial.pderiv j) hp
    rw [gradientSubstitution] at he
    simp_rw [hy] at he
    rw [Matrix.mul_apply]
    exact he

end Jacobian

section MolienReciprocity

private theorem molienClearDenominators {W : Type} [Fintype W] [DecidableEq W]
    (η : ℂ[X] →+* PowerSeries ℂ) (hη : Function.Injective η)
    (D : W → ℂ[X]) (Q P : ℂ[X]) (U : W → PowerSeries ℂ) (S : PowerSeries ℂ)
    (hU : ∀ w, η (D w) * U w = 1) (hS : η Q * S = 1) :
    (∑ w, U w) = η P * S ↔
      Q * (∑ w, ∏ v ∈ Finset.univ.erase w, D v) = P * ∏ v, D v := by
  let H := ∏ w, D w
  let A (w : W) := ∏ v ∈ Finset.univ.erase w, D v
  have hQ : η Q ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hS
    exact zero_ne_one hS
  have hH : η H ≠ 0 := by
    rw [show H = ∏ w, D w from rfl, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun w _ hz => ?_
    have he := hU w
    rw [hz, zero_mul] at he
    exact zero_ne_one he
  have hA (w : W) : η H * U w = η (A w) := by
    have he : H = A w * D w :=
      (Finset.prod_erase_mul Finset.univ D (Finset.mem_univ w)).symm
    rw [he, map_mul, mul_assoc, hU, mul_one]
  have hl : η (Q * ∑ w, A w) = (η Q * η H) * ∑ w, U w := by
    rw [map_mul, map_sum, mul_assoc]
    simp_rw [← hA]
    rw [← Finset.mul_sum]
  have hr : η (P * H) = (η Q * η H) * (η P * S) := by
    rw [map_mul]
    calc
      η P * η H = η P * η H * (η Q * S) := by rw [hS, mul_one]
      _ = _ := by ac_rfl
  change _ ↔ Q * (∑ w, A w) = P * H
  rw [← hη.eq_iff, hl, hr]
  exact ⟨congrArg (fun t => (η Q * η H) * t), mul_left_cancel₀ (mul_ne_zero hQ hH)⟩

private theorem molienReverseDenominators {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (D R : W → ℂ[X]) (Q : ℂ[X]) (N : ℕ) (a : ℂ) (F : ℂ → ℂ)
    (hR : ∀ x : ℂ, x ≠ 0 → ∀ w, (R w).eval x = F x * (D w).eval x⁻¹)
    (hQ : ∀ x : ℂ, x ≠ 0 → Q.eval x = F x * x ^ N * Q.eval x⁻¹)
    (h : Q * (∑ w, ∏ v ∈ Finset.univ.erase w, D v) = C a * ∏ v, D v) :
    Q * (∑ w, ∏ v ∈ Finset.univ.erase w, R v) = X ^ N * C a * ∏ v, R v := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono ?_
  intro x hx'
  have hx : x ≠ 0 := hx'.2
  change Polynomial.eval x _ = Polynomial.eval x _
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_finsetSum]
  have hA (w : W) : (∏ v ∈ Finset.univ.erase w, (R v).eval x) =
      F x ^ (Fintype.card W - 1) * ∏ v ∈ Finset.univ.erase w, (D v).eval x⁻¹ := by
    simp only [hR x hx, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
  have hH : (∏ v, (R v).eval x) = F x ^ Fintype.card W * ∏ v, (D v).eval x⁻¹ := by
    simp only [hR x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hF : F x ^ Fintype.card W = F x * F x ^ (Fintype.card W - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos (α := W))]
  have he := congrArg (Polynomial.eval x⁻¹) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_finsetSum] at he
  simp_rw [hA]
  rw [← Finset.mul_sum, hH, hQ x hx]
  calc
    _ = x ^ N * F x ^ Fintype.card W *
        (Q.eval x⁻¹ * ∑ w, ∏ v ∈ Finset.univ.erase w, (D v).eval x⁻¹) := by
      rw [hF]
      ring
    _ = _ := by rw [he]; ring

set_option maxHeartbeats 1200000 in
/-- Twisting the trace by the determinant shifts the ordinary series by the sum of exponents. -/
private theorem reciprocalMolien {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    [Fintype W] [DecidableEq W] (g : W →* Matrix B B ℝ) (e : B → ℕ)
    (U : W → PowerSeries ℂ) (S : PowerSeries ℂ) (c : W → B → ℂ)
    (hdet : ∀ (w : W) (q : ℂ), (1 + q • (g w).map (algebraMap ℝ ℂ)).det =
      ∏ i, (1 + q * c w i))
    (hU : ∀ w, (∏ i, (1 - PowerSeries.C (c w i) * PowerSeries.X)) * U w = 1)
    (hS : (∏ i, (1 - PowerSeries.X ^ (e i + 1))) * S = 1)
    (hSum : (∑ w, U w) = PowerSeries.C (Fintype.card W : ℂ) * S) :
    (∑ w, PowerSeries.C (algebraMap ℝ ℂ (g w).det) * U w) =
      PowerSeries.X ^ (∑ i, e i) * (∑ w, U w) := by
  let gc : W →* Matrix B B ℂ := ((algebraMap ℝ ℂ).mapMatrix).toMonoidHom.comp g
  have hgc (w : W) : gc w = (g w).map (algebraMap ℝ ℂ) := rfl
  have hdetc (w : W) : algebraMap ℝ ℂ (g w).det = (gc w).det :=
    (algebraMap ℝ ℂ).map_det (g w)
  let η : ℂ[X] →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hηX : η X = PowerSeries.X := Polynomial.coe_X
  have hηC (z : ℂ) : η (C z) = PowerSeries.C z := Polynomial.coe_C z
  have hinj : Function.Injective η := Polynomial.coe_injective ℂ
  let D (w : W) : ℂ[X] := ∏ i, (1 - C (c w i) * X)
  let Q : ℂ[X] := ∏ i, (1 - X ^ (e i + 1))
  let R (w : W) : ℂ[X] := C (gc w).det * D w⁻¹
  let F (x : ℂ) := (-x) ^ Fintype.card B
  let N := ∑ i, e i
  let V (w : W) := PowerSeries.C (gc w⁻¹).det * U w⁻¹
  have hU' (w : W) : η (D w) * U w = 1 := by
    simpa only [D, map_prod, map_sub, map_one, map_mul, hηC, hηX] using hU w
  have hS' : η Q * S = 1 := by
    simpa only [Q, map_prod, map_sub, map_one, map_pow, hηX] using hS
  have hV (w : W) : η (R w) * V w = 1 := by
    have hmul : (gc w).det * (gc w⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    dsimp only [R, V]
    rw [map_mul, hηC]
    calc
      _ = (PowerSeries.C (gc w).det * PowerSeries.C (gc w⁻¹).det) *
          (η (D w⁻¹) * U w⁻¹) := by ac_rfl
      _ = 1 := by rw [← map_mul, hmul, map_one, hU', one_mul]
  have hD (w : W) (q : ℂ) : (D w).eval q = (1 + (-q) • gc w).det := by
    rw [hgc, hdet]
    simp only [D, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  have hR (x : ℂ) (hx : x ≠ 0) (w : W) : (R w).eval x = F x * (D w).eval x⁻¹ := by
    dsimp only [R, F]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hD, hD, ← Matrix.det_mul, ← Matrix.det_smul]
    apply congrArg Matrix.det
    rw [mul_add, mul_one, Matrix.mul_smul, ← map_mul, mul_inv_cancel, map_one,
      smul_add, smul_smul, neg_mul_neg, mul_inv_cancel₀ hx, one_smul, add_comm]
  have hQ (x : ℂ) (hx : x ≠ 0) : Q.eval x = F x * x ^ N * Q.eval x⁻¹ := by
    simp only [Q, N, F, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Finset.card_univ (α := B), ← Finset.prod_const, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [inv_pow, show -x * x ^ e i = -(x ^ (e i + 1)) by ring, neg_mul, mul_sub,
      mul_one, mul_inv_cancel₀ (pow_ne_zero _ hx)]
    ring
  have h := (molienClearDenominators η hinj D Q (C (Fintype.card W : ℂ)) U S hU' hS').mp
    (by rw [hηC]; exact hSum)
  have he := (molienClearDenominators η hinj R Q (X ^ N * C (Fintype.card W : ℂ)) V S hV hS').mpr
    (molienReverseDenominators D R Q N (Fintype.card W : ℂ) F hR hQ h)
  simp_rw [hdetc]
  calc
    _ = ∑ w, V w := (Equiv.sum_comp (Equiv.inv W) (fun w => PowerSeries.C (gc w).det * U w)).symm
    _ = _ := by rw [he, hSum, map_mul, map_pow, hηX, hηC, mul_assoc]

end MolienReciprocity

section SeriesTransfer

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]

private theorem detDiagonalShift (M P Q : Matrix B B ℂ) (c : B → ℂ)
    (hPQ : P * Q = 1) (hdiag : Q * M * P = Matrix.diagonal c) (q : ℂ) :
    (1 + q • M).det = ∏ i, (1 + q * c i) := by
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  calc
    _ = (Q * (1 + q • M) * P).det := by
      rw [Matrix.det_mul_comm _ P, ← Matrix.mul_assoc, hPQ, one_mul]
    _ = (1 + q • Matrix.diagonal c).det := by
      rw [mul_add, mul_one, Matrix.mul_smul, add_mul, hQP, Matrix.smul_mul, hdiag]
    _ = _ := by
      rw [← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal]
      rfl

private theorem castShiftDet (M : Matrix B B ℝ) (y : ℝ) :
    algebraMap ℝ ℂ (1 + y • M).det =
      (1 + algebraMap ℝ ℂ y • M.map (algebraMap ℝ ℂ)).det := by
  rw [RingHom.map_det, map_add, map_one]
  congr 1
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem coeffTwist (g : W →* Matrix B B ℝ) (U : W → PowerSeries ℂ)
    (htr : ∀ w n, PowerSeries.coeff n (U w) =
      algebraMap ℝ ℂ (LinearMap.trace ℝ _ (homogeneousPullback (g w) n)))
    (d : ℕ) (ht : (∑ w, PowerSeries.C (algebraMap ℝ ℂ (g w).det) * U w) =
      PowerSeries.X ^ d * (∑ w, U w)) (n : ℕ) :
    (∑ w, (g w).det * LinearMap.trace ℝ _ (homogeneousPullback (g w) n)) =
      if d ≤ n then ∑ w, LinearMap.trace ℝ _ (homogeneousPullback (g w) (n - d)) else 0 := by
  have he := congrArg (PowerSeries.coeff n) ht
  apply (algebraMap ℝ ℂ).injective
  simpa only [map_sum, map_mul, apply_ite (algebraMap ℝ ℂ), map_zero, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_C_mul, htr] using he

set_option maxHeartbeats 1200000 in
private theorem traceToSeries (g : W →* Matrix B B ℝ) (e : B → ℕ)
    (c : W → B → ℂ) (hdet : ∀ (w : W) (q : ℂ),
      (1 + q • (g w).map (algebraMap ℝ ℂ)).det = ∏ i, (1 + q * c w i))
    (U : W → PowerSeries ℂ)
    (htr : ∀ w n, PowerSeries.coeff n (U w) =
      algebraMap ℝ ℂ (LinearMap.trace ℝ _ (homogeneousPullback (g w) n)))
    (y : ℝ) (hcyc : ∀ n : ℕ,
      (∑ w, (1 + y • g w).det * LinearMap.trace ℝ _ (homogeneousPullback (g w) n)) =
      ∑ s ∈ (Finset.univ : Finset B).powerset, y ^ s.card *
        (if (∑ i ∈ s, e i) ≤ n then
          ∑ w, LinearMap.trace ℝ _ (homogeneousPullback (g w) (n - ∑ i ∈ s, e i)) else 0)) :
    (∑ w, PowerSeries.C (∏ i, (1 + algebraMap ℝ ℂ y * c w i)) * U w) =
      (∏ i, (1 + PowerSeries.C (algebraMap ℝ ℂ y) * PowerSeries.X ^ e i)) * ∑ w, U w := by
  classical
  let a : ℂ := algebraMap ℝ ℂ y
  have hprod : (∏ i, (1 + PowerSeries.C a * PowerSeries.X ^ e i)) =
      ∑ s ∈ (Finset.univ : Finset B).powerset,
        PowerSeries.C (a ^ s.card) * PowerSeries.X ^ (∑ i ∈ s, e i) := by
    simp_rw [add_comm (1 : PowerSeries ℂ)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const_one, mul_one, map_pow]
  rw [hprod, Finset.sum_mul]
  apply PowerSeries.ext
  intro n
  have hh := congrArg (algebraMap ℝ ℂ) (hcyc n)
  simp only [map_sum, map_mul, map_pow, apply_ite (algebraMap ℝ ℂ), map_zero,
    castShiftDet, hdet] at hh
  simp only [map_sum, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_X_pow_mul', htr]
  exact hh

end SeriesTransfer

section OrdinaryMolien

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

set_option maxHeartbeats 2400000 in
omit [DecidableEq W] in
private theorem traceMolienData (f : BasicInvariants cs) :
    ∃ g : W →* Matrix B B ℝ,
      (∀ (w : W) (x : B →₀ ℝ), (g w).mulVec x = fun i => HXPRINTBR.sg cs w x i) ∧
      ∃ c : W → B → ℂ,
      (∀ w, (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (c w i))) ∧
      (∀ (w : W) (q : ℂ), (1 + q • (g w).map (algebraMap ℝ ℂ)).det = ∏ i, (1 + q * c w i)) ∧
      ∃ U : W → PowerSeries ℂ, ∃ S : PowerSeries ℂ,
        (∀ w n, PowerSeries.coeff n (U w) =
          algebraMap ℝ ℂ (LinearMap.trace ℝ _ (homogeneousPullback (g w) n))) ∧
        (∀ w, (∏ i, (1 - PowerSeries.C (c w i) * PowerSeries.X)) * U w = 1) ∧
        (∏ i, (1 - PowerSeries.X ^ f.degree i)) * S = 1 ∧
        (∑ w, U w) = PowerSeries.C (Fintype.card W : ℂ) * S := by
  classical
  let b : Module.Basis B ℝ (B →₀ ℝ) := Finsupp.basisSingleOne
  let g : W →* Matrix B B ℝ :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (F16.CoxeterSystem.geometricRepresentation cs)
  let gc : W →* Matrix B B ℂ := ((algebraMap ℝ ℂ).mapMatrix).toMonoidHom.comp g
  have hgc (w : W) : gc w = (g w).map (algebraMap ℝ ℂ) := rfl
  have hg (w : W) (x : B →₀ ℝ) : (g w).mulVec x = fun i => HXPRINTBR.sg cs w x i := by
    exact LinearMap.toMatrix_mulVec_repr b b (HXPRINTBR.sg cs w) x
  have hChar (w : W) : (gc w).charpoly = (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ) := by
    rw [hgc, Matrix.charpoly_map]
    congr 1
    exact LinearMap.charpoly_toMatrix (HXPRINTBR.sg cs w) b
  have hDiag (w : W) := diagonalize_finite_order_matrix (gc w) (orderOf w) (orderOf_pos w).ne'
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  choose c P Q hPQ hdiag hpoly using hDiag
  let H (n : ℕ) := MvPolynomial.homogeneousSubmodule B ℝ n
  let ρ (n : ℕ) : Representation ℝ W (H n) :=
    { toFun := fun w => homogeneousPullback (g w⁻¹) n
      map_one' := by simp only [inv_one, map_one]; exact homogeneousPullback_one n
      map_mul' := fun u v => by
        rw [mul_inv_rev, map_mul, homogeneousPullback_mul]
        rfl }
  let A := Algebra.adjoin ℝ (Set.range f.generators)
  have hInv (n : ℕ) : (ρ n).invariants = (A.toSubmodule ⊓ H n).comap (H n).subtype := by
    ext p
    change (∀ w : W, ρ n w p = p) ↔ p.val ∈ (A.toSubmodule ⊓ H n : Submodule ℝ _)
    rw [Submodule.mem_inf]
    change (∀ w : W, ρ n w p = p) ↔ p.val ∈ A ∧ p.val ∈ H n
    rw [and_iff_left p.property, f.generates]
    constructor
    · intro hp w v
      have hwp := hp w⁻¹
      change homogeneousPullback (g (w⁻¹)⁻¹) n p = p at hwp
      rw [inv_inv] at hwp
      have he : matrixPullback (g w) p.val = p.val := congrArg (fun q : H n => q.val) hwp
      calc
        _ = MvPolynomial.eval (fun i => v i) (matrixPullback (g w) p.val) := by
          rw [eval_matrixPullback, hg]
        _ = _ := by rw [he]
    · intro hp w
      apply Subtype.ext
      change matrixPullback (g w⁻¹) p.val = p.val
      apply MvPolynomial.funext
      intro x
      rw [eval_matrixPullback]
      let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
      have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
      rw [← hv, hg]
      exact hp w⁻¹ v
  let U (w : W) : PowerSeries ℂ := PowerSeries.mk fun n =>
    LinearMap.trace ℂ (MvPolynomial.homogeneousSubmodule B ℂ n) (homogeneousPullback (gc w) n)
  let S : PowerSeries ℂ := PowerSeries.mk fun n => (Module.finrank ℝ (A.toSubmodule ⊓ H n : Submodule ℝ _) : ℂ)
  have hU (w : W) (n : ℕ) : PowerSeries.coeff n (U w) =
      let := (Finsupp.finite_of_nat_weight_eq (fun _ : B => 1) (fun _ => one_ne_zero) n).fintype
      ∑ a : {a : B →₀ ℕ // Finsupp.weight (fun _ : B => 1) a = n}, a.val.prod (fun i k => c w i ^ k) := by
    dsimp only [U]
    rw [PowerSeries.coeff_mk, ← trace_conjugatePullback (gc w) (P w) (Q w) (hPQ w) n, hdiag w,
      trace_diagonalPullback]
  have hS (n : ℕ) : PowerSeries.coeff n S =
      let := (Finsupp.finite_of_nat_weight_eq f.degree (fun i => (basicInvariant_degree_pos cs f i).ne') n).fintype
      ∑ a : {a : Fin (Fintype.card B) →₀ ℕ // Finsupp.weight f.degree a = n}, a.val.prod (fun _ _ => (1 : ℂ)) := by
    dsimp only [S]
    rw [PowerSeries.coeff_mk,
      finrank_graded_adjoin f.generators f.degree (fun i => (basicInvariant_degree_pos cs f i).ne') f.homogeneous
        f.independent n A rfl]
    simp [Finsupp.prod]
  refine ⟨g, hg, c, fun w => (hChar w).symm.trans (hpoly w), ?_, U, S, ?_, ?_, ?_, ?_⟩
  · exact fun w => detDiagonalShift (gc w) (P w) (Q w) (c w) (hPQ w) (hdiag w)
  · intro w n
    simp only [U, PowerSeries.coeff_mk, hgc, trace_homogeneousPullback_map]
  · intro w
    have he := weightedMonomialSeries (fun _ : B => 1) (fun _ => one_ne_zero) (c w)
    dsimp only at he
    simp only [pow_one] at he
    convert he using 2
    apply PowerSeries.ext
    intro n
    simpa only [U, PowerSeries.coeff_mk] using hU w n
  · have he := weightedMonomialSeries f.degree (fun i => (basicInvariant_degree_pos cs f i).ne')
        (fun _ => (1 : ℂ))
    dsimp only at he
    simp only [map_one, one_mul, one_pow] at he
    convert he using 2
    apply PowerSeries.ext
    intro n
    simpa only [S, PowerSeries.coeff_mk] using hS n
  · apply PowerSeries.ext
    intro n
    rw [map_sum, PowerSeries.coeff_C_mul]
    simp only [S, U, PowerSeries.coeff_mk, hgc, ← trace_homogeneousPullback_map,
      ← map_sum (algebraMap ℝ ℂ)]
    let D := {a : B →₀ ℕ | Finsupp.weight (fun _ : B => 1) a = n}
    let : Fintype D := (Finsupp.finite_of_nat_weight_eq (fun _ : B => 1) (fun _ => one_ne_zero) n).fintype
    have he : MvPolynomial.restrictSupport ℝ D = H n :=
      (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported ℝ (fun _ : B => 1) n).symm
    let : Module.Finite ℝ (H n) := Module.Finite.of_basis
      ((MvPolynomial.basisRestrictSupport ℝ D).map (LinearEquiv.ofEq _ _ he))
    let tr (w : W) := LinearMap.trace ℝ (H n) (homogeneousPullback (g w) n)
    have ht : (∑ w, tr w) = (Fintype.card W : ℝ) * (Module.finrank ℝ (ρ n).invariants : ℝ) :=
      (Equiv.sum_comp (Equiv.inv W) tr).symm.trans (traceSum_eq_fixedFinrank (ρ n))
    change algebraMap ℝ ℂ (∑ w, tr w) = _
    rw [ht, hInv n, (Submodule.comapSubtypeEquivOfLe (inf_le_right : A.toSubmodule ⊓ H n ≤ H n)).finrank_eq,
      map_mul, map_natCast, map_natCast]

private theorem ordinaryMolien (f : BasicInvariants cs) :
    ∃ c : W → B → ℂ,
      (∀ w, (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (c w i))) ∧
      ∃ U : W → PowerSeries ℂ, ∃ S : PowerSeries ℂ,
        (∀ w, (∏ i, (1 - PowerSeries.C (c w i) * PowerSeries.X)) * U w = 1) ∧
        (∏ i, (1 - PowerSeries.X ^ f.degree i)) * S = 1 ∧
        (∑ w, U w) = PowerSeries.C (Fintype.card W : ℂ) * S := by
  obtain ⟨_, _, c, hpoly, _, U, S, _, hU, hS, hSum⟩ := traceMolienData cs f
  exact ⟨c, hpoly, U, S, hU, hS, hSum⟩

end OrdinaryMolien

section EvaluateWeighted

open Filter Topology

private theorem poly_eventually_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ q : ℂ in 𝓝[≠] (1 : ℂ), p.eval q ≠ 0 := by
  let Z := {q : ℂ | p.IsRoot q} \ {1}
  have hf : Z.Finite := (Polynomial.finite_setOfPred_isRoot hp).sdiff
  have hn : Zᶜ ∈ 𝓝 (1 : ℂ) := hf.isClosed.isOpen_compl.mem_nhds (by simp [Z])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq h
  intro he
  exact h ⟨he, hq⟩

set_option maxHeartbeats 1800000 in
private theorem evaluateWeightedSeries {B W : Type} [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] (c : W → B → ℂ) (e : B → ℕ) (U : W → PowerSeries ℂ)
    (S : PowerSeries ℂ)
    (hU : ∀ w, (∏ i, (1 - PowerSeries.C (c w i) * PowerSeries.X)) * U w = 1)
    (hS : (∏ i, (1 - PowerSeries.X ^ (e i + 1))) * S = 1)
    (hSum : (∑ w, U w) = PowerSeries.C (Fintype.card W : ℂ) * S)
    (hY : ∀ y : ℝ, (∑ w, PowerSeries.C (∏ i, (1 + algebraMap ℝ ℂ y * c w i)) * U w) =
      (∏ i, (1 + PowerSeries.C (algebraMap ℝ ℂ y) * PowerSeries.X ^ e i)) * ∑ w, U w) :
    ∀ᶠ q : ℂ in 𝓝[≠] (1 : ℂ), ∀ y : ℂ,
      (∑ w, ∏ i, (1 + y * c w i) / (1 - q * c w i)) =
        (Fintype.card W : ℂ) * ∏ i, (1 + y * q ^ e i) / (1 - q ^ (e i + 1)) := by
  classical
  let F (w : W) : ℂ[X] := ∏ i, (1 - C (c w i) * X)
  let H : ℂ[X] := ∏ w, F w
  let A (w : W) : ℂ[X] := ∏ v ∈ Finset.univ.erase w, F v
  let L : ℂ[X] := ∏ i, (1 - X ^ (e i + 1))
  let G (z : ℂ) : ℂ[X] := ∏ i, (1 + C z * X ^ e i)
  let P (w : W) (z : ℂ) := ∏ i, (1 + z * c w i)
  let η : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hηX : η X = PowerSeries.X := Polynomial.coe_X
  have hηC (z : ℂ) : η (C z) = PowerSeries.C z := Polynomial.coe_C z
  have hA (w : W) : H = A w * F w :=
    (Finset.prod_erase_mul Finset.univ F (Finset.mem_univ w)).symm
  have hU' (w : W) : η (F w) * U w = 1 := by
    simp only [F, map_prod, map_sub, map_one, map_mul, hηC, hηX]
    exact hU w
  have hS' : η L * S = 1 := by
    simp only [L, map_prod, map_sub, map_one, map_pow, hηX]
    exact hS
  have hA' (w : W) : η H * U w = η (A w) := by
    rw [hA w, map_mul, mul_assoc, hU' w, mul_one]
  have hE (y : ℝ) :
      (∑ w, C (P w (algebraMap ℝ ℂ y)) * A w) * L =
        C (Fintype.card W : ℂ) * H * G (algebraMap ℝ ℂ y) := by
    let z := algebraMap ℝ ℂ y
    have hY' : (∑ w, PowerSeries.C (P w z) * U w) =
        η (G z) * (PowerSeries.C (Fintype.card W : ℂ) * S) := by
      have hg : η (G z) = ∏ i, (1 + PowerSeries.C z * PowerSeries.X ^ e i) := by
        simp only [G, map_prod, map_add, map_one, map_mul, map_pow, hηC, hηX]
      rw [hg, ← hSum]
      exact hY y
    apply (show Function.Injective η from Polynomial.coe_injective ℂ)
    simp only [map_mul, map_sum, hηC]
    simp_rw [← hA']
    calc
      _ = (η H * ∑ w, PowerSeries.C (P w z) * U w) * η L := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun w _ => by dsimp only [z]; ac_rfl)
      _ = (PowerSeries.C (Fintype.card W : ℂ) * η H * η (G z)) * (η L * S) := by
        rw [hY']
        ac_rfl
      _ = _ := by rw [hS', mul_one]
  have hnon : H * L ≠ 0 := by
    have he : (H * L).eval 0 = 1 := by simp [H, F, L, Polynomial.eval_prod]
    intro h
    rw [h, Polynomial.eval_zero] at he
    exact zero_ne_one he
  filter_upwards [poly_eventually_ne_zero hnon] with q hq
  rw [Polynomial.eval_mul] at hq
  have hpoly :
      (∑ w, (∏ i, (1 + X * C (c w i))) * C ((A w).eval q)) * C (L.eval q) =
        C (Fintype.card W : ℂ) * C (H.eval q) * ∏ i, (1 + X * C (q ^ e i)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (algebraMap ℝ ℂ).injective).mono ?_
    rintro _ ⟨y, rfl⟩
    have he := congrArg (Polynomial.eval q) (hE y)
    simpa only [Set.mem_ofPred_eq, G, P, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow] using he
  intro y
  have he := congrArg (Polynomial.eval y) hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at he
  have hterm (w : W) :
      (∏ i, (1 + y * c w i) / (1 - q * c w i)) * H.eval q =
        (∏ i, (1 + y * c w i)) * (A w).eval q := by
    have hfac : H.eval q = (A w).eval q * (F w).eval q := by
      rw [hA w, Polynomial.eval_mul]
    have hF : (F w).eval q = ∏ i, (1 - q * c w i) := by
      simp only [F, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm q]
    have hn : (A w).eval q * (F w).eval q ≠ 0 := by
      rw [← hfac]
      exact left_ne_zero_of_mul hq
    rw [Finset.prod_div_distrib, ← hF, hfac, mul_comm ((A w).eval q), ← mul_assoc,
      div_mul_cancel₀ _ (right_ne_zero_of_mul hn)]
  have hL : L.eval q = ∏ i, (1 - q ^ (e i + 1)) := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
  apply mul_right_cancel₀ hq
  rw [← mul_assoc, Finset.sum_mul]
  simp_rw [hterm]
  rw [he, Finset.prod_div_distrib, ← hL]
  symm
  calc
    _ = ((Fintype.card W : ℂ) * H.eval q) *
          (((∏ i, (1 + y * q ^ e i)) / L.eval q) * L.eval q) := by ac_rfl
    _ = _ := by rw [div_mul_cancel₀ _ (right_ne_zero_of_mul hq)]

end EvaluateWeighted

section Factorization

open Filter Topology

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem vectorProduct {r : ℕ} (v : List.Vector ℂ r) (F : ℂ → ℂ) :
    (∏ i, F (v.get i)) = (v.val.map F).prod := by
  rcases v with ⟨l, rfl⟩
  change (∏ i : Fin l.length, F (l.get i)) = (l.map F).prod
  rw [← List.prod_ofFn]
  have he : List.ofFn (fun i : Fin l.length => F (l.get i)) = l.map F := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [he]

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eigenvalueProduct (w : W) (c : B → ℂ)
    (h : (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ) = ∏ i, (X - C (c i)))
    (F : ℂ → ℂ) :
    (∏ i, F ((reflectionEigenvalues cs w).get i)) = ∏ i, F (c i) := by
  classical
  rw [vectorProduct]
  let p := (HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ)
  change (p.roots.toList.map F).prod = _
  have hr : p.roots = Finset.univ.val.map c := by
    rw [show p = ∏ i, (X - C (c i)) from h,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (c i)))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, hr,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

set_option maxHeartbeats 2200000 in
/-- Determinant-weighted Molien identity for the action on the reflection representation. -/
private theorem shiftedMolien (f : BasicInvariants cs) :
    ShiftedMolienIdentity (fun w i => (reflectionEigenvalues cs w).get i)
      (fun i => f.degree i - 1) := by
  classical
  obtain ⟨g, hg, c, hpoly, hdet, U, S, htr, hU, hS, hSum⟩ := traceMolienData cs f
  let a := Fintype.equivFin B
  let e (i : B) := f.degree (a i) - 1
  have hE : (∏ i, (1 - PowerSeries.X ^ (e i + 1))) * S = 1 := by
    have he (i : B) : e i + 1 = f.degree (a i) :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (basicInvariant_degree_pos cs f (a i)))
    simp_rw [he]
    rw [Equiv.prod_comp a (fun j => (1 : PowerSeries ℂ) - PowerSeries.X ^ f.degree j)]
    exact hS
  have htwist := reciprocalMolien g e U S c hdet hU hE hSum
  have ht := coeffTwist g U htr _ htwist
  obtain ⟨J, hJ, hn, hc⟩ := makeJacobian cs f a g hg
  obtain ⟨hd, hw⟩ := jacobianWeight g e J hJ hc
  have hdiv := jacobianDivision g J.det _ hd hn hw ht
  have hY := fun y => traceToSeries g e c hdet U htr y (cyclicMolien g e J hJ hn hc hdiv y)
  have hq := evaluateWeightedSeries c e U S hU hE hSum hY
  intro z
  filter_upwards [hq] with q h
  let y := -1 + (1 - q) * z
  let F (t : ℂ) := (1 + y * t) / (1 - q * t)
  let G (i : Fin (Fintype.card B)) :=
    (1 + y * q ^ (f.degree i - 1)) / (1 - q ^ (f.degree i - 1 + 1))
  change (∑ w, ∏ i, F ((reflectionEigenvalues cs w).get i)) = (Fintype.card W : ℂ) * ∏ i, G i
  calc
    _ = ∑ w, ∏ i, F (c w i) :=
      Finset.sum_congr rfl fun w _ => eigenvalueProduct cs w (c w) (hpoly w) F
    _ = (Fintype.card W : ℂ) * ∏ i, G (a i) := h y
    _ = _ := by rw [Equiv.prod_comp]

end Factorization

section DegreeProduct

private theorem molienPolynomialIdentity {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
    [DecidableEq G] (c : G → I → ℂ) (d : J → ℕ) (hcard : Fintype.card I = Fintype.card J)
    (U : G → PowerSeries ℂ) (S : PowerSeries ℂ)
    (hU : ∀ w, (∏ i, (1 - PowerSeries.C (c w i) * PowerSeries.X)) * U w = 1)
    (hS : (∏ j, (1 - PowerSeries.X ^ d j)) * S = 1)
    (hSum : (∑ w, U w) = PowerSeries.C (Fintype.card G : ℂ) * S) :
    let m (w : G) := ((Finset.univ : Finset I).filter (fun i => c w i = 1)).card
    let E (w : G) : Polynomial ℂ := ∏ i ∈ Finset.univ with c w i ≠ 1, (1 - C (c w i) * X)
    let L : Polynomial ℂ := ∏ j, ∑ k ∈ Finset.range (d j), X ^ k
    L * (∑ w, (1 - X) ^ (Fintype.card I - m w) * ∏ v ∈ Finset.univ.erase w, E v) =
      C (Fintype.card G : ℂ) * ∏ v, E v := by
  classical
  dsimp only
  let m (w : G) := ((Finset.univ : Finset I).filter (fun i => c w i = 1)).card
  let E (w : G) : Polynomial ℂ := ∏ i ∈ Finset.univ with c w i ≠ 1, (1 - C (c w i) * X)
  let L : Polynomial ℂ := ∏ j, ∑ k ∈ Finset.range (d j), X ^ k
  let F : Polynomial ℂ := 1 - X
  let A (w : G) := ∏ v ∈ Finset.univ.erase w, E v
  let H : Polynomial ℂ := ∏ w, E w
  change L * (∑ w, F ^ (Fintype.card I - m w) * A w) = C (Fintype.card G : ℂ) * H
  let η : Polynomial ℂ →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom
  have hηX : η X = PowerSeries.X := Polynomial.coe_X
  have hηC (z : ℂ) : η (C z) = PowerSeries.C z := Polynomial.coe_C z
  have hF : η F = 1 - PowerSeries.X := by rw [show F = 1 - X from rfl, map_sub, map_one, hηX]
  have hD (w : G) : F ^ m w * E w = ∏ i, (1 - C (c w i) * X) := by
    have he : (∏ i ∈ Finset.univ with c w i = 1, (1 - C (c w i) * X)) = F ^ m w := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [F, (Finset.mem_filter.mp hi).2]
    rw [← he]
    exact Finset.prod_filter_mul_prod_filter_not _ (fun i => c w i = 1) _
  have hL : F ^ Fintype.card I * L = ∏ j, (1 - X ^ d j) := by
    rw [hcard, ← Finset.card_univ (α := J), ← Finset.prod_const]
    change (∏ _j : J, F) * (∏ j : J, ∑ k ∈ Finset.range (d j), X ^ k) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [mul_comm]
    exact geom_sum_mul_neg X (d j)
  have hD' (w : G) : η F ^ m w * η (E w) * U w = 1 := by
    rw [← map_pow, ← map_mul, hD, map_prod]
    simp only [map_sub, map_one, map_mul, hηC, hηX]
    exact hU w
  have hL' : η F ^ Fintype.card I * η L * S = 1 := by
    rw [← map_pow, ← map_mul, hL, map_prod]
    simp only [map_sub, map_one, map_pow, hηX]
    exact hS
  have he (w : G) : η H = η (A w) * η (E w) := by
    rw [← map_mul, Finset.prod_erase_mul Finset.univ E (Finset.mem_univ w)]
  have ht (w : G) : η F ^ Fintype.card I * η H * U w =
      η F ^ (Fintype.card I - m w) * η (A w) := by
    have hm : m w ≤ Fintype.card I := (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    nth_rw 1 [← Nat.sub_add_cancel hm, pow_add]
    rw [he w]
    calc
      _ = (η F ^ (Fintype.card I - m w) * η (A w)) * (η F ^ m w * η (E w) * U w) := by ac_rfl
      _ = _ := by rw [hD', mul_one]
  refine (show Function.Injective η from Polynomial.coe_injective ℂ) ?_
  change η (L * ∑ w, F ^ (Fintype.card I - m w) * A w) = η (C (Fintype.card G : ℂ) * H)
  simp only [map_mul, map_sum, map_pow, hηC]
  simp_rw [← ht]
  rw [← Finset.mul_sum, hSum]
  calc
    _ = (PowerSeries.C (Fintype.card G : ℂ) * η H) * (η F ^ Fintype.card I * η L * S) := by ac_rfl
    _ = _ := by rw [hL', mul_one]

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem basicDegreeProduct (f : BasicInvariants cs) : ∏ i, f.degree i = Fintype.card W := by
  classical
  obtain ⟨c, hpoly, U, S, hU, hS, hSum⟩ := ordinaryMolien cs f
  have hId := molienPolynomialIdentity c f.degree (Fintype.card_fin _).symm U S hU hS hSum
  let m (w : W) := ((Finset.univ : Finset B).filter (fun i => c w i = 1)).card
  let E (w : W) : Polynomial ℂ := ∏ i ∈ Finset.univ with c w i ≠ 1, (1 - C (c w i) * X)
  let L : Polynomial ℂ := ∏ j, ∑ k ∈ Finset.range (f.degree j), X ^ k
  let A (w : W) := ∏ v ∈ Finset.univ.erase w, E v
  change L * (∑ w, (1 - X) ^ (Fintype.card B - m w) * A w) = C (Fintype.card W : ℂ) * ∏ w, E w at hId
  have hm (w : W) : m w = Module.finrank ℝ (PRINTBR.fixSp cs w) := by
    rw [← reflectionEigenvalues_count_one cs w, Fin.card_filter_univ_eq_vector_get_eq_count]
    change m w = ((HXPRINTBR.sg cs w).charpoly.map (algebraMap ℝ ℂ)).roots.toList.count 1
    rw [← Multiset.coe_count, Multiset.coe_toList, hpoly,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (c w i))),
      Multiset.count_bind]
    simp only [Polynomial.roots_X_sub_C, Multiset.count_singleton]
    change m w = ∑ i : B, (if (1 : ℂ) = c w i then 1 else 0)
    simp [m, eq_comm]
  have hm1 : m 1 = Fintype.card B := by
    rw [hm]
    have hfix : PRINTBR.fixSp cs (1 : W) = ⊤ := top_unique (fun v _ => HXPRINTBR.fix_one cs v)
    rw [hfix, finrank_top, Module.finrank_finsupp_self]
  have hlt (w : W) (hw : w ≠ 1) : m w < Fintype.card B := by
    rw [hm]
    have hle : Module.finrank ℝ (PRINTBR.fixSp cs w) ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using (PRINTBR.fixSp cs w).finrank_le
    refine lt_of_le_of_ne hle (fun h => hw ?_)
    have hAmbient : Module.finrank ℝ (B →₀ ℝ) = Fintype.card B := by rw [Module.finrank_finsupp_self]
    have ht : PRINTBR.fixSp cs w = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hAmbient.symm)
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    change HXPRINTBR.sg cs w v = HXPRINTBR.sg cs 1 v
    rw [HXPRINTBR.sg_one]
    exact HXPRINTBR.mem_fix.mp (by rw [ht]; exact Submodule.mem_top)
  have hE1 : E 1 = 1 := by
    have hAll : ∀ i : B, c 1 i = 1 := by
      have hCard : m 1 = (Finset.univ : Finset B).card := hm1.trans Finset.card_univ.symm
      exact fun i => (Finset.card_filter_eq_iff.mp hCard) i (Finset.mem_univ i)
    simp [E, hAll]
  have hA : (∏ w, E w) = A 1 := by
    rw [← Finset.prod_erase_mul Finset.univ E (Finset.mem_univ (1 : W)), hE1, mul_one]
  have hEn (w : W) : (E w).eval 1 ≠ 0 := by
    rw [show E w = ∏ i ∈ Finset.univ with c w i ≠ 1, (1 - C (c w i) * X) from rfl, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      simpa using sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)
  have hAn : (A 1).eval 1 ≠ 0 := by
    rw [show A 1 = ∏ v ∈ Finset.univ.erase (1 : W), E v from rfl, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => hEn v)
  have he := congrArg (Polynomial.evalRingHom (1 : ℂ)) hId
  change (L * (∑ w, (1 - X) ^ (Fintype.card B - m w) * A w)).eval 1 =
    (C (Fintype.card W : ℂ) * ∏ w, E w).eval 1 at he
  rw [hA] at he
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_self, Polynomial.eval_C] at he
  have hsum : (∑ w : W, (0 : ℂ) ^ (Fintype.card B - m w) * (A w).eval 1) = (A 1).eval 1 := by
    rw [Finset.sum_eq_single (1 : W)]
    · simp [hm1]
    · exact fun w _ hw => by rw [zero_pow (Nat.sub_pos_of_lt (hlt w hw)).ne', zero_mul]
    · exact fun h => (h (Finset.mem_univ 1)).elim
  rw [hsum] at he
  have hval : L.eval 1 = (Fintype.card W : ℂ) := mul_right_cancel₀ hAn he
  simpa [L, Polynomial.eval_prod, Polynomial.eval_finsetSum, ← Nat.cast_prod] using hval

private theorem factorizationFromHigherCoefficients (hnB : Nonempty B)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ)
    (f : BasicInvariants cs) (hTwo : ∃ i, f.degree i = 2)
    (hCoefficients : ∀ k : ℕ, 2 ≤ k → k < Fintype.card B →
      (∑ w : W, if k = Module.finrank ℝ (PRINTBR.fixSp cs w) then (reflectionSign cs w : ℂ) else 0) =
        (∏ i, (X - C ((f.degree i : ℂ) - 1))).coeff k) :
    P2PF.chiPoly cs μ ⊤ = ∏ i, (X - C (f.degree i : ℂ) + 1) := by
  classical
  let p := P2PF.chiPoly cs μ ⊤
  let q : Polynomial ℂ := ∏ i, (X - C ((f.degree i : ℂ) - 1))
  have htop : P2T1.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) := ⟨∅, by simp, by simp⟩
  have hp : p.Monic := L93MolAux.chiPoly_monic cs μ ⊤ hμ htop
  have hpn : p.natDegree = Fintype.card B := by
    rw [show p = P2PF.chiPoly cs μ ⊤ from rfl, L93MolAux.chiPoly_natDegree cs μ ⊤ hμ htop,
      finrank_top, Module.finrank_finsupp_self]
  have hq : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hqn : q.natDegree = Fintype.card B := by
    unfold q
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C]
    simp
  have hp1 : p.eval 1 = 0 := by
    obtain ⟨i⟩ := hnB
    let sign := reflectionSign cs
    have he (w : W) : sign (cs.simple i * w) = -sign w := by
      dsimp [sign]
      rw [map_mul, reflectionSign_simple, neg_one_mul]
    have hs : (∑ w : W, sign w) = -(∑ w : W, sign w) := by
      calc
        _ = ∑ w : W, sign (cs.simple i * w) := (Equiv.sum_comp (Equiv.mulLeft (cs.simple i)) sign).symm
        _ = _ := by simp only [he, Finset.sum_neg_distrib]
    have hz : (∑ w : W, sign w) = 0 := by omega
    simp only [p, characteristic_eq_signed_fixed_spaces cs μ hμ, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    change (∑ w : W, (sign w : ℂ)) = 0
    rw [← Int.cast_sum, hz, Int.cast_zero]
  have hq1 : q.eval 1 = 0 := by
    obtain ⟨i, hi⟩ := hTwo
    rw [show q = ∏ j, (X - C ((f.degree j : ℂ) - 1)) from rfl, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by norm_num [hi])
  have hpm : p.eval (-1) = (-1 : ℂ) ^ Fintype.card B * (Fintype.card W : ℂ) := by
    simp [p, characteristic_eq_fixed_spaces cs μ hμ, Polynomial.eval_finsetSum]
  have hqm : q.eval (-1) = (-1 : ℂ) ^ Fintype.card B * (Fintype.card W : ℂ) := by
    rw [show q = ∏ j, (X - C ((f.degree j : ℂ) - 1)) from rfl, Polynomial.eval_prod]
    calc
      _ = ∏ i, -(f.degree i : ℂ) := Finset.prod_congr rfl (fun i _ => by simp; ring)
      _ = _ := by
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← Nat.cast_prod, basicDegreeProduct cs f]
  have hdiff : (p - q).natDegree < 2 := by
    have hd : (p - q).natDegree ≤ 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [Polynomial.coeff_sub]
      rcases lt_trichotomy k (Fintype.card B) with hlt | heq | hgt
      · have he : p.coeff k = q.coeff k := by
          simpa only [p, q, characteristic_eq_signed_fixed_spaces cs μ hμ, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow] using hCoefficients k (by omega) hlt
        rw [he, sub_self]
      · have hp₂ : p.coeff k = 1 := (hpn.trans heq.symm) ▸ hp.coeff_natDegree
        have hq₂ : q.coeff k = 1 := (hqn.trans heq.symm) ▸ hq.coeff_natDegree
        rw [hp₂, hq₂, sub_self]
      · have hp_lt : p.natDegree < k := hpn.symm ▸ hgt
        have hq_lt : q.natDegree < k := hqn.symm ▸ hgt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp_lt, Polynomial.coeff_eq_zero_of_natDegree_lt hq_lt, sub_self]
    omega
  have hPlus : (p - q).eval 1 = 0 := by rw [Polynomial.eval_sub, hp1, hq1, sub_self]
  have hMinus : (p - q).eval (-1) = 0 := by rw [Polynomial.eval_sub, hpm, hqm, sub_self]
  rw [Polynomial.eval_eq_sum_range' hdiff] at hPlus hMinus
  norm_num [Finset.sum_range_succ] at hPlus hMinus
  have hzero : p - q = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    rcases k with _ | _ | k
    · rw [Polynomial.coeff_sub]
      linear_combination (hPlus + hMinus) / 2
    · change (p - q).coeff 1 = 0
      rw [Polynomial.coeff_sub]
      linear_combination (hPlus - hMinus) / 2
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  calc
    p = q := sub_eq_zero.mp hzero
    _ = _ := Finset.prod_congr rfl (fun i _ => by rw [map_sub, map_one]; ring)

private theorem factorizationRankTwo (hn : Fintype.card B = 2) (hnB : Nonempty B)
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ) (hμ : P2T1.IsMobius cs μ)
    (f : BasicInvariants cs) (hTwo : ∃ i, f.degree i = 2) :
    P2PF.chiPoly cs μ ⊤ = ∏ i, (X - C (f.degree i : ℂ) + 1) := by
  refine factorizationFromHigherCoefficients cs hnB μ hμ f hTwo (fun k hk hlt => ?_)
  omega

end DegreeProduct

set_option maxHeartbeats 3000000 in
theorem factor : Factor := by
  intro B W _ _ _ _ _ M cs μ hμ
  classical
  exact ⟨basicInvariantsExist cs, fun f => factorization_of_molien cs μ hμ f (shiftedMolien cs f)⟩
where
  basicInvariantsExist {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Nonempty (BasicInvariants cs) := by
    classical
    obtain ⟨action, hEval⟩ := polynomialAction cs
    have hGraded := polynomialAction_graded cs action hEval
    have hDifference := simpleDifference cs action hEval
    obtain ⟨A, hA, hfinite⟩ := finiteInvariantExtension cs
    obtain ⟨generators, degree, hHomogeneous, hGenerates⟩ :=
      homogeneousInvariantGenerators cs action hEval A hA
    have hAdjoin : Algebra.adjoin ℝ (Set.range (fun i : generators => i.val)) = A := by
      have h : Set.range (fun i : generators => i.val) = (generators : Set (MvPolynomial B ℝ)) :=
        Subtype.range_coe
      rw [h]
      ext p
      exact (hGenerates p).trans (hA p).symm
    have hFixed (p : MvPolynomial B ℝ) : p ∈ A ↔ ∀ w, action w p = p := by
      rw [hA]
      constructor
      · intro hp w
        apply MvPolynomial.funext
        intro x
        let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
        have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
        rw [← hv, hEval]
        exact hp w⁻¹ v
      · intro hp w v
        have he := congrArg (MvPolynomial.eval (fun i => v i)) (hp w⁻¹)
        simpa only [hEval, inv_inv] using he
    have hFree := invariantPolynomialFree cs action hEval hGraded hDifference A hFixed
      (fun i : generators => i.val) degree (fun i => (hHomogeneous i).2.1)
      (fun i => (hHomogeneous i).1) hAdjoin hfinite
    exact basicInvariantsFromSmallFamily cs A hA hfinite
      (smallInvariantGenerators action hGraded A hFixed generators degree
        (fun i => (hHomogeneous i).2.1) (fun i => (hHomogeneous i).1) hAdjoin hfinite hFree)

  evenPolynomial (p : ℝ[X]) :
      (∀ x : ℝ, p.eval (-x) = p.eval x) ↔ ∃ q, Polynomial.expand ℝ 2 q = p := by
    constructor
    · intro hp
      have hcomp : p.comp (-X) = p := Polynomial.funext (fun x => by simpa using hp x)
      have hcoeff (q : ℝ[X]) (n : ℕ) :
          (q.comp (-X)).coeff n = (-1 : ℝ) ^ n * q.coeff n := by
        induction q using Polynomial.induction_on' with
        | add q r hq hr => simp only [add_comp, coeff_add, hq, hr, mul_add]
        | monomial j c =>
          have hm : (monomial j c).comp (-X) = monomial j (c * (-1) ^ j) := by
            rw [monomial_comp, neg_eq_neg_one_mul (X : ℝ[X]), mul_pow, ← mul_assoc,
              ← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one]
          rw [hm]
          simp only [coeff_monomial]
          split_ifs with hj
          · subst j; ring
          · simp
      refine ⟨Polynomial.contract 2 p, Polynomial.ext (fun n => ?_)⟩
      rw [Polynomial.coeff_expand (by decide : 0 < (2 : ℕ))]
      by_cases hn : 2 ∣ n
      · rw [ite_eq_left hn, Polynomial.coeff_contract (by decide : (2 : ℕ) ≠ 0), Nat.div_mul_cancel hn]
      · have hm : n = 2 * (n / 2) + 1 := by omega
        have hs : (-1 : ℝ) ^ n = -1 := by
          calc
            (-1 : ℝ) ^ n = (-1 : ℝ) ^ (2 * (n / 2) + 1) := congrArg ((-1 : ℝ) ^ ·) hm
            _ = -1 := by rw [pow_succ, pow_mul]; norm_num
        have he := congrArg (fun q : ℝ[X] => q.coeff n) hcomp
        change (p.comp (-X)).coeff n = p.coeff n at he
        rw [hcoeff, hs] at he
        rw [ite_eq_right hn]
        linarith
    · rintro ⟨q, rfl⟩ x
      rw [Polynomial.expand_eval, Polynomial.expand_eval, neg_sq]

  polynomialAction {B W : Type} [Fintype B] [DecidableEq B] [Group W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
      ∃ action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ),
        ∀ (w : W) (p : MvPolynomial B ℝ) (v : B →₀ ℝ),
          MvPolynomial.eval (fun i => v i) (action w p) =
            MvPolynomial.eval (fun i => HXPRINTBR.sg cs w⁻¹ v i) p := by
    classical
    let S := MvPolynomial B ℝ
    let pull (w : W) : S →ₐ[ℝ] S := MvPolynomial.aeval (fun i =>
      ∑ j : B, MvPolynomial.C (HXPRINTBR.sg cs w (Finsupp.single j 1) i) * MvPolynomial.X j)
    let ev (v : B →₀ ℝ) : S →ₐ[ℝ] ℝ := MvPolynomial.aeval (fun i => v i)
    have hEval (w : W) (p : S) (v : B →₀ ℝ) :
        MvPolynomial.eval (fun i => v i) (pull w p) =
          MvPolynomial.eval (fun i => HXPRINTBR.sg cs w v i) p := by
      have he : (ev v).comp (pull w) = ev (HXPRINTBR.sg cs w v) := by
        apply MvPolynomial.algHom_ext
        intro i
        change MvPolynomial.eval (fun j => v j) (pull w (MvPolynomial.X i)) =
          MvPolynomial.eval (fun j => HXPRINTBR.sg cs w v j) (MvPolynomial.X i)
        rw [show pull w (MvPolynomial.X i) = ∑ j : B,
          MvPolynomial.C (HXPRINTBR.sg cs w (Finsupp.single j 1) i) * MvPolynomial.X j from
          MvPolynomial.aeval_X _ _]
        simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        have hv : (∑ j : B, v j • (Finsupp.single j (1 : ℝ))) = v := by
          simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using Finsupp.univ_sum_single v
        calc
          _ = HXPRINTBR.sg cs w (∑ j : B, v j • (Finsupp.single j (1 : ℝ))) i := by
            simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
              Finsupp.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
          _ = _ := by rw [hv]
      exact DFunLike.congr_fun he p
    have action_one : pull 1 = 1 := by
      apply AlgHom.ext
      intro p
      apply MvPolynomial.funext
      intro x
      let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
      have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
      rw [← hv, hEval, HXPRINTBR.sg_one]
      rfl
    have action_mul (a b : W) : pull (a * b)⁻¹ = pull a⁻¹ * pull b⁻¹ := by
      apply AlgHom.ext
      intro p
      apply MvPolynomial.funext
      intro x
      let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
      have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
      rw [← hv]
      change MvPolynomial.eval (fun i => v i) (pull (a * b)⁻¹ p) =
        MvPolynomial.eval (fun i => v i) (pull a⁻¹ (pull b⁻¹ p))
      rw [hEval, hEval, hEval, mul_inv_rev, HXPRINTBR.sg_mul]
    exact ⟨{ toFun := fun w => pull w⁻¹
             map_one' := by simpa using action_one
             map_mul' := action_mul }, fun w => hEval w⁻¹⟩

  polynomialAction_graded {B W : Type} [Fintype B] [DecidableEq B] [Group W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hEval : ∀ (w : W) (p : MvPolynomial B ℝ) (v : B →₀ ℝ),
        MvPolynomial.eval (fun i => v i) (action w p) =
          MvPolynomial.eval (fun i => HXPRINTBR.sg cs w⁻¹ v i) p)
      (w : W) (n : ℕ) (p : MvPolynomial B ℝ) :
      MvPolynomial.homogeneousComponent n (action w p) =
        action w (MvPolynomial.homogeneousComponent n p) := by
    classical
    have hX (i : B) : (action w (MvPolynomial.X i)).IsHomogeneous 1 := by
      let c (j : B) := HXPRINTBR.sg cs w⁻¹ (Finsupp.single j 1) i
      have he : action w (MvPolynomial.X i) =
          ∑ j : B, MvPolynomial.C (c j) * MvPolynomial.X j := by
        apply MvPolynomial.funext
        intro x
        let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
        have hv : (fun j => v j) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
        rw [← hv, hEval]
        simp only [MvPolynomial.eval_X, map_sum, map_mul, MvPolynomial.eval_C]
        have hsum : (∑ j : B, v j • (Finsupp.single j (1 : ℝ))) = v := by
          simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using Finsupp.univ_sum_single v
        calc
          _ = HXPRINTBR.sg cs w⁻¹ (∑ j : B, v j • (Finsupp.single j (1 : ℝ))) i :=
            (congrArg (fun u => HXPRINTBR.sg cs w⁻¹ u i) hsum).symm
          _ = _ := by
            simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
              Finsupp.smul_apply, smul_eq_mul, c]
            exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [he]
      exact MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 (fun j _ =>
        MvPolynomial.isHomogeneous_C_mul_X (c j) j)
    have hm (d : B →₀ ℕ) (r : ℝ) :
        (action w (MvPolynomial.monomial d r)).IsHomogeneous d.degree := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      simp only [Finsupp.prod, map_prod, map_pow]
      have hp := MvPolynomial.IsHomogeneous.prod d.support
        (fun j => action w (MvPolynomial.X j) ^ d j) d
        (fun j _ => by simpa using (hX j).pow (d j))
      exact (Finsupp.degree_apply d).symm ▸ hp.C_mul r
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial d r =>
      rw [MvPolynomial.homogeneousComponent_of_mem (hm d r),
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial r rfl)]
      split_ifs <;> simp

  simpleDifference {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      [Finite B]
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hEval : ∀ (w : W) (p : MvPolynomial B ℝ) (v : B →₀ ℝ),
        MvPolynomial.eval (fun i => v i) (action w p) =
          MvPolynomial.eval (fun i => HXPRINTBR.sg cs w⁻¹ v i) p)
      (i : B) (p : MvPolynomial B ℝ) :
      (MvPolynomial.X i - action (cs.simple i) (MvPolynomial.X i)) ∣
        (p - action (cs.simple i) p) := by
    classical
    letI : Fintype B := Fintype.ofFinite B
    let s := action (cs.simple i)
    let l := MvPolynomial.X i - s (MvPolynomial.X i)
    have hvars (j : B) : l ∣ MvPolynomial.X j - s (MvPolynomial.X j) := by
      by_cases hj : j = i
      · subst j; exact dvd_refl l
      · have he : s (MvPolynomial.X j) = MvPolynomial.X j := by
          apply MvPolynomial.funext
          intro x
          let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
          have hv : (fun k => v k) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
          rw [← hv]
          change MvPolynomial.eval (fun k => v k) (action (cs.simple i) (MvPolynomial.X j)) = _
          rw [hEval, cs.inv_simple]
          simp only [MvPolynomial.eval_X, HXPRINTBR.sg, F16.Glue.geometricRepresentation_simple_apply,
            Finsupp.sub_apply, Finsupp.smul_apply]
          simp [F16.simpleRoot, Finsupp.single_eq_of_ne hj]
        simp [he]
    change l ∣ p - s p
    induction p using MvPolynomial.induction_on with
    | C r => simp [s, MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      rw [map_add]
      convert dvd_add hp hq using 1 <;> ring
    | mul_X p j hp =>
      rw [map_mul]
      have hh := dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X j))
        (dvd_mul_of_dvd_right (hvars j) (s p))
      convert hh using 1 <;> ring

  finiteInvariantExtension {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
      ∃ A : Subalgebra ℝ (MvPolynomial B ℝ),
        (∀ p : MvPolynomial B ℝ, p ∈ A ↔ IsInvariant cs p) ∧ Module.Finite A (MvPolynomial B ℝ) := by
    classical
    let S := MvPolynomial B ℝ
    obtain ⟨action, hEval⟩ := polynomialAction cs
    let A : Subalgebra ℝ S :=
      { carrier := {p : S | ∀ w, action w p = p}
        add_mem' := by intro p q hp hq w; rw [map_add, hp w, hq w]
        mul_mem' := by intro p q hp hq w; rw [map_mul, hp w, hq w]
        algebraMap_mem' := fun a w => (action w).commutes a
        zero_mem' := fun w => map_zero _
        one_mem' := fun w => map_one _ }
    have hA (p : S) : p ∈ A ↔ IsInvariant cs p := by
      change (∀ w, action w p = p) ↔ _
      constructor
      · intro hp w v
        have he := congrArg (MvPolynomial.eval (fun i => v i)) (hp w⁻¹)
        simpa only [hEval, inv_inv] using he
      · intro hp w
        apply MvPolynomial.funext
        intro x
        let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
        have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
        rw [← hv, hEval]
        exact hp w⁻¹ v
    let actionRing : W →* (S →+* S) :=
      { toFun := fun w => (action w).toRingHom
        map_one' := congrArg AlgHom.toRingHom (map_one action)
        map_mul' := by intro a b; change (action (a * b)).toRingHom = _; rw [map_mul]; rfl }
    letI : MulSemiringAction W S := MulSemiringAction.compHom S actionRing
    letI : Algebra.IsInvariant A S W := ⟨fun p hp => ⟨⟨p, hp⟩, rfl⟩⟩
    letI : Algebra.IsIntegral A S := Algebra.IsInvariant.isIntegral A S W
    letI : Algebra.FiniteType A S := Algebra.FiniteType.of_restrictScalars_finiteType ℝ A S
    exact ⟨A, hA, Algebra.IsIntegral.finite⟩

  homogeneousInvariantGenerators {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hEval : ∀ (w : W) (p : MvPolynomial B ℝ) (v : B →₀ ℝ),
        MvPolynomial.eval (fun i => v i) (action w p) =
          MvPolynomial.eval (fun i => HXPRINTBR.sg cs w⁻¹ v i) p)
      (A : Subalgebra ℝ (MvPolynomial B ℝ))
      (hA : ∀ p, p ∈ A ↔ IsInvariant cs p) :
      ∃ (F : Finset (MvPolynomial B ℝ)) (d : F → ℕ),
        (∀ i : F, 0 < d i ∧ (i.val).IsHomogeneous (d i) ∧ IsInvariant cs i.val) ∧
        ∀ p, p ∈ Algebra.adjoin ℝ (↑F : Set (MvPolynomial B ℝ)) ↔ IsInvariant cs p := by
    classical
    let S := MvPolynomial B ℝ
    let H (n : ℕ) : S →ₗ[ℝ] S := MvPolynomial.homogeneousComponent n
    have hgrade (w : W) (n : ℕ) (p : S) : H n (action w p) = action w (H n p) :=
      polynomialAction_graded cs action hEval w n p
    have hfixed (p : S) : IsInvariant cs p ↔ ∀ w, action w p = p := by
      constructor
      · intro hp w
        apply MvPolynomial.funext
        intro x
        let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm x
        have hv : (fun i => v i) = x := Finsupp.equivFunOnFinite.apply_symm_apply x
        rw [← hv, hEval]
        exact hp w⁻¹ v
      · intro hp w v
        have he := congrArg (MvPolynomial.eval (fun i => v i)) (hp w⁻¹)
        simpa only [hEval, inv_inv] using he
    let R : S →ₗ[ℝ] S := ((Fintype.card W : ℝ)⁻¹) • ∑ w : W, (action w).toLinearMap
    have hR (p : S) : R p = ((Fintype.card W : ℝ)⁻¹) • ∑ w : W, action w p := by
      simp [R, LinearMap.sum_apply]
    have hRinv (p : S) : IsInvariant cs (R p) := by
      apply (hfixed _).mpr
      intro w
      rw [hR, map_smul, map_sum]
      have hm (v : W) : action w (action v p) = action (w * v) p := by
        rw [map_mul]
        rfl
      simp_rw [hm]
      exact congrArg (fun t : S => ((Fintype.card W : ℝ)⁻¹) • t)
        (Equiv.sum_comp (Equiv.mulLeft w) (fun v => action v p))
    have hRid (p : S) (hp : IsInvariant cs p) : R p = p := by
      simp only [hR, (hfixed p).mp hp, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    have hRmul (p q : S) (hp : IsInvariant cs p) : R (p * q) = p * R q := by
      simp only [hR, map_mul, (hfixed p).mp hp, ← Finset.mul_sum]
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    have hRH (n : ℕ) (p : S) : H n (R p) = R (H n p) := by
      rw [hR, hR, map_smul, map_sum]
      simp only [hgrade]
    have hHmul (n j : ℕ) (p q : S) (hp : p.IsHomogeneous j) :
        H n (p * q) = if j ≤ n then p * H (n - j) q else 0 := by
      induction q using MvPolynomial.induction_on' with
      | add q r hq hr =>
        simp only [mul_add, map_add, hq, hr]
        split_ifs <;> simp
      | monomial d r =>
        let q := MvPolynomial.monomial d r
        change H n (p * q) = if j ≤ n then p * H (n - j) q else 0
        have hq : q.IsHomogeneous d.degree := MvPolynomial.isHomogeneous_monomial r rfl
        simp only [H, MvPolynomial.homogeneousComponent_of_mem (hp.mul hq),
          MvPolynomial.homogeneousComponent_of_mem hq]
        by_cases hj : j ≤ n
        · have he : n = j + d.degree ↔ n - j = d.degree := by omega
          simp [hj, he, mul_ite]
        · have he : n ≠ j + d.degree := by omega
          simp [hj, he]
    let U : Set S := {p | ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d ∧ IsInvariant cs p}
    have hfg : (Submodule.span S U).FG := IsNoetherian.noetherian _
    obtain ⟨F, hFU, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).mp hfg
    let g : F → S := Subtype.val
    have hg : Set.range g = (↑F : Set S) := Subtype.range_val
    have hmem (i : F) : ∃ d : ℕ, 0 < d ∧ (g i).IsHomogeneous d ∧ IsInvariant cs (g i) := hFU i.2
    choose d hpos hhom hinv using hmem
    refine ⟨F, d, fun i => ⟨hpos i, hhom i, hinv i⟩, ?_⟩
    let A₀ := Algebra.adjoin ℝ (↑F : Set S)
    have hg_mem (i) : g i ∈ A₀ := Algebra.subset_adjoin i.2
    have hle : A₀ ≤ A := Algebra.adjoin_le (fun p hp =>
      (hA p).mpr (hinv ⟨p, hp⟩))
    have hhomogeneous (n : ℕ) (p : S) (hp : p.IsHomogeneous n) (hpInv : IsInvariant cs p) :
        p ∈ A₀ := by
      induction n using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        by_cases hn : n = 0
        · subst n
          rw [← MvPolynomial.homogeneousComponent_eq_self hp, MvPolynomial.homogeneousComponent_zero]
          exact A₀.algebraMap_mem _
        · have hm : p ∈ Ideal.span (Set.range g) := by
            rw [hg]
            change p ∈ Submodule.span S (↑F : Set S)
            rw [← hspan]
            exact Submodule.subset_span ⟨n, Nat.pos_of_ne_zero hn, hp, hpInv⟩
          obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
          have hsum : (∑ i : F, if d i ≤ n then g i * H (n - d i) (a i) else 0) = p := by
            have hh := congrArg (H n) ha
            change H n (∑ i : F, a i * g i) = H n p at hh
            rw [map_sum, show H n p = p from MvPolynomial.homogeneousComponent_eq_self hp] at hh
            simp_rw [mul_comm (a _) (g _), hHmul n _ (g _) (a _) (hhom _)] at hh
            exact hh
          rw [← hRid p hpInv, ← hsum, map_sum]
          refine A₀.sum_mem (fun i _ => ?_)
          by_cases hd : d i ≤ n
          · rw [ite_eq_left hd, hRmul _ _ (hinv i)]
            have hRh : (R (H (n - d i) (a i))).IsHomogeneous (n - d i) := by
              rw [← hRH]
              exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
            exact A₀.mul_mem (hg_mem i) (ih (n - d i) (by have := hpos i; omega) _ hRh (hRinv _))
          · rw [ite_eq_right hd, map_zero]
            exact A₀.zero_mem
    intro p
    constructor
    · exact fun hp => (hA p).mp (hle hp)
    · intro hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      refine A₀.sum_mem (fun n _ => hhomogeneous n _
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _) ?_)
      apply (hfixed _).mpr
      intro w
      rw [← hgrade, (hfixed p).mp hp w]

  linearInvariant_eq_zero {B W : Type} [Fintype B] [Group W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (p : MvPolynomial B ℝ)
      (hp : p.IsHomogeneous 1) (hi : IsInvariant cs p) : p = 0 := by
    classical
    have hspan : p ∈ Submodule.span ℝ (Set.range (MvPolynomial.X : B → MvPolynomial B ℝ)) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    have heval (v : B →₀ ℝ) :
        MvPolynomial.eval (fun j => v j) p = ∑ j : B, a j * v j := by
      rw [← ha]
      simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hzero (i : B) : a i = 0 := by
      have he := hi (cs.simple i) (F16.simpleRoot i)
      rw [F16.Glue.geometricRepresentation_simple_simpleRoot, heval, heval] at he
      have hroot (j : B) : F16.simpleRoot i j = if j = i then 1 else 0 := by
        simp [F16.simpleRoot, Finsupp.single_apply, eq_comm]
      simp [Finsupp.neg_apply, hroot, mul_ite, neg_ite, Finset.sum_ite_eq'] at he
      linarith
    rw [← ha]
    simp [hzero]

  basicDegreeTwo {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hn : Nonempty B) (f : BasicInvariants cs) :
      ∃ i, f.degree i = 2 := by
    classical
    obtain ⟨i⟩ := hn
    obtain ⟨action, hEval⟩ := polynomialAction cs
    let S := MvPolynomial B ℝ
    let x : S := MvPolynomial.X i ^ 2
    let q : S := ∑ w : W, action w x
    have hx : x.IsHomogeneous 2 := by
      simpa [x] using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
    have hq : q.IsHomogeneous 2 := MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 (fun w _ => by
      have he := polynomialAction_graded cs action hEval w 2 x
      rw [MvPolynomial.homogeneousComponent_eq_self hx] at he
      exact he ▸ MvPolynomial.homogeneousComponent_isHomogeneous 2 (action w x))
    have hqInv : IsInvariant cs q := by
      have hfixed (w : W) : action w q = q := by
        unfold q
        rw [map_sum]
        have hm (v : W) : action w (action v x) = action (w * v) x := by
          rw [map_mul]
          rfl
        simp_rw [hm]
        exact Equiv.sum_comp (Equiv.mulLeft w) (fun v => action v x)
      intro w v
      have he := congrArg (MvPolynomial.eval (fun j => v j)) (hfixed w⁻¹)
      simpa only [hEval, inv_inv] using he
    have hqne : q ≠ 0 := by
      intro h
      have he := congrArg (MvPolynomial.eval (fun j => F16.simpleRoot i j)) h
      change (MvPolynomial.eval (fun j => F16.simpleRoot i j)) q = _ at he
      simp only [q, map_sum, map_zero, hEval, x, map_pow, MvPolynomial.eval_X] at he
      have hle := Finset.single_le_sum
        (f := fun w : W => (HXPRINTBR.sg cs w⁻¹ (F16.simpleRoot i) i) ^ 2)
        (fun w _ => sq_nonneg _) (Finset.mem_univ (1 : W))
      rw [he] at hle
      norm_num [HXPRINTBR.sg_one, F16.Glue.simpleRoot_apply_self] at hle
    by_contra! hno
    have hdegree (j : Fin (Fintype.card B)) : 3 ≤ f.degree j := by
      have h1 : f.degree j ≠ 1 := by
        intro hj
        have hf := f.homogeneous j
        change (f.generators j).IsHomogeneous (f.degree j) at hf
        rw [hj] at hf
        have hI := (f.generates _).mp (Algebra.subset_adjoin ⟨j, rfl⟩)
        have hzero := linearInvariant_eq_zero cs (f.generators j) hf hI
        have hxZero : MvPolynomial.X j = 0 := f.independent (by simp [hzero])
        exact MvPolynomial.X_ne_zero j hxZero
      have hp := basicInvariant_degree_pos cs f j
      have h2 := hno j
      omega
    have hgen := (f.generates q).mpr hqInv
    rw [← MvPolynomial.aeval_range] at hgen
    obtain ⟨P, hP⟩ := hgen
    change MvPolynomial.aeval f.generators P = q at hP
    have hz (Q : MvPolynomial (Fin (Fintype.card B)) ℝ) :
        MvPolynomial.homogeneousComponent 2 (MvPolynomial.aeval f.generators Q) = 0 := by
      induction Q using MvPolynomial.induction_on' with
      | add P Q hP hQ => simp only [map_add, hP, hQ, add_zero]
      | monomial a r =>
        have hh := MvPolynomial.IsHomogeneous.prod a.support (fun j => f.generators j ^ a j)
          (fun j => a j * f.degree j) (fun j _ => by
            rw [Nat.mul_comm (a j) (f.degree j)]
            exact (f.homogeneous j).pow (a j))
        have hm : (MvPolynomial.aeval f.generators (MvPolynomial.monomial a r)).IsHomogeneous
            (∑ j ∈ a.support, a j * f.degree j) := by
          simpa only [MvPolynomial.aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq] using hh.C_mul r
        rw [MvPolynomial.homogeneousComponent_of_mem hm]
        have hne : 2 ≠ ∑ j ∈ a.support, a j * f.degree j := by
          rcases a.support.eq_empty_or_nonempty with he | ⟨j, hj⟩
          · simp [he]
          · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
            have hle : a j * f.degree j ≤ ∑ k ∈ a.support, a k * f.degree k :=
              Finset.single_le_sum (f := fun k => a k * f.degree k) (fun _ _ => Nat.zero_le _) hj
            have hthree := (hdegree j).trans ((Nat.le_mul_of_pos_left (f.degree j) hpos).trans hle)
            omega
        rw [ite_eq_right hne]
    have he := hz P
    rw [hP, MvPolynomial.homogeneousComponent_eq_self hq] at he
    exact hqne he

  basicInvariantsFromSmallFamily {B W : Type} [Fintype B] [Group W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (A : Subalgebra ℝ (MvPolynomial B ℝ))
      (hA : ∀ p, p ∈ A ↔ IsInvariant cs p) (hfinite : Module.Finite A (MvPolynomial B ℝ))
      (hsmall : ∃ s : Finset (MvPolynomial B ℝ), s.card ≤ Fintype.card B ∧
        (∀ p : s, ∃ d : ℕ, (p : MvPolynomial B ℝ).IsHomogeneous d) ∧
        Algebra.adjoin ℝ (s : Set (MvPolynomial B ℝ)) = A) : Nonempty (BasicInvariants cs) := by
    classical
    obtain ⟨s, hcard, hh, hgen⟩ := hsmall
    let g : s → MvPolynomial B ℝ := Subtype.val
    have hrange : Set.range g = (s : Set (MvPolynomial B ℝ)) := Subtype.range_coe
    have hadjoin : Algebra.adjoin ℝ (Set.range g) = A := by rw [hrange, hgen]
    letI : Module.Finite (Algebra.adjoin ℝ (Set.range g)) (MvPolynomial B ℝ) := by
      rw [hadjoin]
      exact hfinite
    have hle : Cardinal.mk (↥s) ≤ Algebra.trdeg ℝ (MvPolynomial B ℝ) := by
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
      have hc : Fintype.card (↥s) ≤ Fintype.card B := by simpa using hcard
      exact ((Fintype.equivFin (↥s)).toEmbedding.trans
        ((Fin.castLEEmb hc).trans (Fintype.equivFin B).symm.toEmbedding)).cardinal_le
    have hb : IsTranscendenceBasis ℝ g := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℝ g hle
    have hcardeq : Fintype.card B = Fintype.card (↥s) := by
      have he := (IsTranscendenceBasis.mvPolynomial B ℝ).cardinalMk_eq hb
      simp only [Cardinal.mk_fintype] at he
      exact_mod_cast he
    let e : Fin (Fintype.card B) ≃ ↥s := Fintype.equivOfCardEq (by simpa using hcardeq)
    refine ⟨⟨g ∘ e, ?_, hb.1.comp e e.injective, ?_⟩⟩
    · intro i
      obtain ⟨d, hd⟩ := hh (e i)
      change (g (e i)).IsHomogeneous (g (e i)).totalDegree
      rw [hd.totalDegree (hb.1.ne_zero (e i))]
      exact hd
    · intro p
      rw [e.surjective.range_comp g, hadjoin, hA]

  substitutionPartialDerivative {B D : Type} [Fintype D]
      (g : D → MvPolynomial B ℝ) (j : B) (p : MvPolynomial D ℝ) :
      MvPolynomial.pderiv j (MvPolynomial.aeval g p) =
        ∑ i, MvPolynomial.aeval g (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i) := by
    classical
    induction p using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, map_add,
        add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      · symm
        calc
          _ = (MvPolynomial.aeval g p *
              MvPolynomial.aeval g (MvPolynomial.pderiv i (MvPolynomial.X i))) *
              MvPolynomial.pderiv j (g i) := by
            apply Finset.sum_eq_single i
            · intro k _ hki
              rw [MvPolynomial.pderiv_X_of_ne hki.symm, map_zero, mul_zero, zero_mul]
            · exact fun h => (h (Finset.mem_univ i)).elim
          _ = _ := by simp

  algebraicIndependentOfGradients {B D : Type} [Fintype D]
      (A : Subalgebra ℝ (MvPolynomial B ℝ)) (g : D → MvPolynomial B ℝ)
      (hA : ∀ i, g i ∈ A)
      (hgrad : LinearIndependent A (fun i => fun j : B => MvPolynomial.pderiv j (g i))) :
      AlgebraicIndependent ℝ g := by
    classical
    let S := MvPolynomial B ℝ
    let a := MvPolynomial.aeval (R := ℝ) g
    have ha (p : MvPolynomial D ℝ) : a p ∈ A := by
      have hle : Algebra.adjoin ℝ (Set.range g) ≤ A :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hA i)
      apply hle
      rw [← MvPolynomial.aeval_range]
      exact ⟨p, rfl⟩
    have hd (p : MvPolynomial D ℝ) (i : D) :
        (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
      unfold MvPolynomial.totalDegree at ⊢
      apply Finset.sup_le
      intro s hs
      have hn := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv] at hn
      have hp : s + Finsupp.single i 1 ∈ p.support := by
        apply MvPolynomial.mem_support_iff.mpr
        intro h
        exact hn (by simp [h])
      have ht := MvPolynomial.le_totalDegree hp
      change s.degree ≤ p.totalDegree - 1
      change (s + Finsupp.single i 1).degree ≤ p.totalDegree at ht
      rw [map_add, Finsupp.degree_single] at ht
      omega
    have hz (n : ℕ) (p : MvPolynomial D ℝ) (hp : p.totalDegree ≤ n) (h : a p = 0) : p = 0 := by
      induction n using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        by_cases hn : n = 0
        · have hdeg : p.totalDegree = 0 := by omega
          rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
          rw [hdeg] at h ⊢
          have hc : MvPolynomial.C (p.coeff 0) = (0 : S) := by
            simpa only [a, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] using h
          rw [← map_zero (MvPolynomial.C : ℝ →+* S)] at hc
          rw [MvPolynomial.C_injective B ℝ hc, map_zero]
        · let c (i : D) : A := ⟨a (MvPolynomial.pderiv i p), ha _⟩
          have hrel : (∑ i, c i • (fun j : B => MvPolynomial.pderiv j (g i))) = 0 := by
            funext j
            simp only [Finset.sum_apply, Pi.zero_apply, Algebra.smul_def]
            change (∑ i, a (MvPolynomial.pderiv i p) * MvPolynomial.pderiv j (g i)) = 0
            rw [← substitutionPartialDerivative g j p, show MvPolynomial.aeval g p = 0 from h, map_zero]
          have hc := Fintype.linearIndependent_iff.mp hgrad c hrel
          have hd0 (i : D) : MvPolynomial.pderiv i p = 0 := by
            apply ih (n - 1) (by omega)
            · exact (hd p i).trans (Nat.sub_le_sub_right hp 1)
            · exact congrArg Subtype.val (hc i)
          have hconst : p = MvPolynomial.C (p.coeff 0) := by
            apply MvPolynomial.ext
            intro s
            by_cases hs : s = 0
            · simp [hs]
            · have hne : s.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hs)
              obtain ⟨i, hi⟩ := hne
              have hpos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
              let t := s - Finsupp.single i 1
              have ht : t + Finsupp.single i 1 = s := by
                apply tsub_add_cancel_of_le
                intro j
                by_cases hj : j = i
                · subst j; simpa using (Nat.succ_le_of_lt hpos)
                · simp [Finsupp.single_eq_of_ne hj]
              have he := MvPolynomial.coeff_pderiv (i := i) p t
              rw [hd0 i, MvPolynomial.coeff_zero, ht] at he
              have hscalar : (t i : ℝ) + 1 ≠ 0 := by positivity
              rw [MvPolynomial.coeff_C_of_ne_zero hs]
              exact (mul_eq_zero.mp he.symm).resolve_right hscalar
          exact ih 0 (Nat.pos_of_ne_zero hn) p (by rw [hconst, MvPolynomial.totalDegree_C]) h
    exact algebraicIndependent_iff.mpr (fun p => hz p.totalDegree p le_rfl)

  gradientsModuloHilbertIdeal {B D : Type} [Fintype B] [Fintype D]
      (I J : Ideal (MvPolynomial B ℝ)) (hX : ∀ j, MvPolynomial.X j ∈ J)
      (g : D → MvPolynomial B ℝ) (d : D → ℕ) (hhom : ∀ i, (g i).IsHomogeneous (d i))
      (hd : ∀ i, 0 < d i)
      (hminimal : ∀ c : D → ℝ, (∑ i, c i • g i) ∈ J * I → ∀ i, c i = 0)
      (c : D → ℝ) (hc : ∀ j, (∑ i, c i • MvPolynomial.pderiv j (g i)) ∈ I) :
      ∀ i, c i = 0 := by
    have he : (∑ j, MvPolynomial.X j * ∑ i, c i • MvPolynomial.pderiv j (g i)) ∈ J * I :=
      (J * I).sum_mem (fun j _ => Ideal.mul_mem_mul (hX j) (hc j))
    have hsum : (∑ j, MvPolynomial.X j * ∑ i, c i • MvPolynomial.pderiv j (g i)) =
        ∑ i, (c i * (d i : ℝ)) • g i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp_rw [mul_smul_comm, ← Finset.smul_sum, (hhom i).sum_X_mul_pderiv,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [hsum] at he
    intro i
    exact (mul_eq_zero.mp (hminimal _ he i)).resolve_right (Nat.cast_ne_zero.mpr (hd i).ne')

  gradedStableComplements {B W : Type} [Group W] [Fintype W]
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hGraded : ∀ w n p, MvPolynomial.homogeneousComponent n (action w p) =
        action w (MvPolynomial.homogeneousComponent n p))
      (I : Ideal (MvPolynomial B ℝ)) (hI : ∀ w p, p ∈ I → action w p ∈ I) :
      ∃ E : ℕ → Submodule ℝ (MvPolynomial B ℝ),
        (∀ n p, p ∈ E n → p.IsHomogeneous n) ∧
        (∀ n w p, p ∈ E n → action w p ∈ E n) ∧
        (∀ n p, p.IsHomogeneous n →
          ∃ u ∈ I, ∃ v ∈ E n, u.IsHomogeneous n ∧ u + v = p) ∧
        ∀ n p, p ∈ I → p ∈ E n → p = 0 := by
    classical
    let S := MvPolynomial B ℝ
    let H (n : ℕ) := MvPolynomial.homogeneousSubmodule B ℝ n
    have hH (n : ℕ) (w : W) (p : S) (hp : p ∈ H n) : action w p ∈ H n := by
      have hh := hGraded w n p
      rw [MvPolynomial.homogeneousComponent_eq_self (show p.IsHomogeneous n from hp)] at hh
      exact hh ▸ MvPolynomial.homogeneousComponent_isHomogeneous n (action w p)
    let ρ (n : ℕ) : Representation ℝ W (H n) :=
      { toFun := fun w => (action w).toLinearMap.restrict (hH n w)
        map_one' := by
          apply LinearMap.ext
          intro p
          apply Subtype.ext
          change action 1 p.val = p.val
          rw [map_one]
          rfl
        map_mul' := by
          intro v w
          apply LinearMap.ext
          intro p
          apply Subtype.ext
          change action (v * w) p.val = action v (action w p.val)
          rw [map_mul]
          rfl }
    let U (n : ℕ) : Subrepresentation (ρ n) :=
      ⟨(I.restrictScalars ℝ).comap (H n).subtype, fun w p hp => hI w p.val hp⟩
    letI : NeZero (Nat.card W : ℝ) :=
      ⟨Nat.cast_ne_zero.mpr (by rw [Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero)⟩
    have hQ (n : ℕ) : ∃ Q : Subrepresentation (ρ n), IsCompl (U n) Q := exists_isCompl (U n)
    choose Q hQ using hQ
    have hc (n : ℕ) : IsCompl (U n).toSubmodule (Q n).toSubmodule := by
      constructor
      · rw [disjoint_iff_inf_le]
        have h : (U n) ⊓ (Q n) ≤ ⊥ := disjoint_iff_inf_le.mp (hQ n).disjoint
        exact h
      · rw [codisjoint_iff_le_sup]
        have h : ⊤ ≤ (U n) ⊔ (Q n) := codisjoint_iff_le_sup.mp (hQ n).codisjoint
        exact h
    let E (n : ℕ) := (Q n).toSubmodule.map (H n).subtype
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro n p hp
      rcases Submodule.mem_map.mp hp with ⟨v, _, rfl⟩
      exact v.property
    · intro n w p hp
      rcases Submodule.mem_map.mp hp with ⟨v, hv, rfl⟩
      exact Submodule.mem_map.mpr ⟨ρ n w v, (Q n).apply_mem_toSubmodule w hv, rfl⟩
    · intro n p hp
      let t : H n := ⟨p, hp⟩
      have ht : t ∈ (U n).toSubmodule ⊔ (Q n).toSubmodule := by
        rw [(hc n).sup_eq_top]
        trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ht
      exact ⟨u.val, hu, v.val, Submodule.mem_map.mpr ⟨v, hv, rfl⟩, u.property,
        congrArg Subtype.val huv⟩
    · intro n p hpI hpE
      rcases Submodule.mem_map.mp hpE with ⟨v, hv, rfl⟩
      have hvU : v ∈ (U n).toSubmodule := hpI
      have hz := Submodule.disjoint_def.mp (hc n).disjoint v hvU hv
      exact congrArg Subtype.val hz

  reflectionModuleIndependence {B D W : Type} [Fintype D] [Group W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (A : Subalgebra ℝ (MvPolynomial B ℝ)) (u : D → MvPolynomial B ℝ) (d : D → ℕ)
      (hu : ∀ i, (u i).IsHomogeneous (d i))
      (hGraded : ∀ w n p, MvPolynomial.homogeneousComponent n (action w p) =
        action w (MvPolynomial.homogeneousComponent n p))
      (hFixA : ∀ (w : W) (r : A), action w r.val = r.val)
      (hSpan : ∀ p : MvPolynomial B ℝ, ∃ a : D → A,
        (∑ i, (a i).val * u i) = p ∧
        ∀ i, a i ≠ 0 → d i + (a i).val.totalDegree ≤ p.totalDegree)
      (hKernel : ∀ a : D → A, (∑ i, (a i).val * u i) = 0 → ∀ i, (a i).val.coeff 0 = 0)
      (hMirror : ∀ b : B, ∃ l : MvPolynomial B ℝ, l ≠ 0 ∧ l.totalDegree = 1 ∧
        ∀ p, l ∣ p - action (cs.simple b) p)
      (hStable : ∀ (b : B) (i : D), ∃ c : D → ℝ,
        (∑ j, c j • u j) = u i - action (cs.simple b) (u i) ∧
        ∀ j, c j ≠ 0 → d j ≤ d i)
      (hFixed : ∀ c : D → ℝ,
        (∀ w, action w (∑ i, c i • u i) = ∑ i, c i • u i) → (∑ i, c i • u i).totalDegree = 0)
      (hIndependent : LinearIndependent ℝ u) : LinearIndependent A u := by
    classical
    let S := MvPolynomial B ℝ
    let φ (a : D → A) : S := ∑ i, (algebraMap A S (a i)) * u i
    let degreeBound (a : D → A) (n : ℕ) := ∀ i, a i ≠ 0 → d i + (a i).val.totalDegree ≤ n
    let columns (a : D → A) (m : D → D → A) (j : D) : A := ∑ i, a i * m i j
    let const (c : D → ℝ) : D → A := fun j => algebraMap ℝ A (c j)
    have hcoe (a : A) : algebraMap A S a = a.val := rfl
    have hcol (a : D → A) (m : D → D → A) :
        φ (columns a m) = ∑ i, (a i).val * φ (m i) := by
      change (∑ j, (algebraMap A S (∑ i, a i * m i j)) * u j) =
        ∑ i, (algebraMap A S (a i)) * (∑ j, (algebraMap A S (m i j)) * u j)
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hcon (c : D → ℝ) : φ (const c) = ∑ i, c i • u i := by
      simp only [φ, const, ← IsScalarTower.algebraMap_apply, Algebra.smul_def] <;> rfl
    have hsumBound (j : D) (a : D → A) (n : ℕ) (h : ∀ i, a i ≠ 0 → d j + (a i).val.totalDegree ≤ n)
        (hne : ∑ i, a i ≠ 0) : d j + ((∑ i, a i) : A).val.totalDegree ≤ n := by
      have hj : d j ≤ n := by
        by_contra! hh
        have hzero (i : D) : a i = 0 := by
          by_contra hi
          have := h i hi
          omega
        exact hne (by simp [hzero])
      have hdeg (i : D) : (a i).val.totalDegree ≤ n - d j := by
        by_cases hi : a i = 0
        · simp [hi]
        · have := h i hi
          omega
      have heq : ((∑ i, a i) : A).val = ∑ i, (a i).val := map_sum (algebraMap A S) _ _
      rw [heq]
      have := MvPolynomial.totalDegree_finsetSum_le (s := Finset.univ) (fun i _ => hdeg i)
      omega
    have hsub (a t : D → A) (n : ℕ) (ha : degreeBound a n) (ht : degreeBound t n) :
        degreeBound (a - t) n := by
      intro i hi
      have hi' : d i ≤ n := by
        by_cases hz : a i = 0
        · have htne : t i ≠ 0 := fun hz' => hi (by simp [hz, hz'])
          exact (Nat.le_add_right _ _).trans (ht i htne)
        · exact (Nat.le_add_right _ _).trans (ha i hz)
      have hda : (a i).val.totalDegree ≤ n - d i := by
        by_cases hz : a i = 0
        · simp [hz]
        · have := ha i hz
          omega
      have hdt : (t i).val.totalDegree ≤ n - d i := by
        by_cases hz : t i = 0
        · simp [hz]
        · have := ht i hz
          omega
      change d i + ((a i).val - (t i).val).totalDegree ≤ n
      have hd := (MvPolynomial.totalDegree_sub (a i).val (t i).val).trans (max_le hda hdt)
      omega
    have hφsub (a t : D → A) : φ (a - t) = φ a - φ t := by
      simp only [φ, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    have hinj (n : ℕ) (a : D → A) (ha : degreeBound a n) (hz : φ a = 0) : a = 0 := by
      induction n using Nat.strong_induction_on generalizing a with
      | _ n ih =>
        have hlt (i : D) (hi : a i ≠ 0) : d i < n := by
          have hp : (a i).val.totalDegree ≠ 0 := by
            intro hh
            have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hh
            rw [hKernel a hz i, map_zero] at he
            exact hi (Subtype.ext he)
          have := ha i hi
          omega
        by_cases hn : n = 0
        · funext i
          by_contra hi
          have := hlt i hi
          omega
        · let z (x : B → ℝ) : S := ∑ i, MvPolynomial.eval x (a i).val • u i
          have hzSimple (x : B → ℝ) (b : B) : action (cs.simple b) (z x) = z x := by
            let s := action (cs.simple b)
            obtain ⟨l, hl, hld, hdiv⟩ := hMirror b
            choose v hv using fun i => hdiv (u i)
            have hvD (i : D) (hvi : v i ≠ 0) : (v i).totalDegree < d i := by
              have he := MvPolynomial.totalDegree_mul_of_isDomain hl hvi
              rw [← hv i, hld] at he
              have huu : (s (u i)).IsHomogeneous (d i) := by
                have hh := hGraded (cs.simple b) (d i) (u i)
                rw [MvPolynomial.homogeneousComponent_eq_self (hu i)] at hh
                exact hh ▸ MvPolynomial.homogeneousComponent_isHomogeneous (d i) (s (u i))
              have h := ((hu i).sub huu).totalDegree_le
              change (u i - s (u i)).totalDegree = _ at he
              omega
            have hV (i : D) : ∃ a' : D → A, φ a' = v i ∧
                ∀ j, a' j ≠ 0 → d j + (a' j).val.totalDegree < d i := by
              by_cases hv0 : v i = 0
              · exact ⟨0, by simp [φ, hv0], by simp⟩
              · obtain ⟨a', hEa, hDa⟩ := hSpan (v i)
                exact ⟨a', hEa, fun j hj => (hDa j hj).trans_lt (hvD i hv0)⟩
            choose V hVφ hVD using hV
            have hL (j : D) : ∃ a' : D → A, φ a' = l * u j ∧ degreeBound a' (d j + 1) := by
              obtain ⟨a', hEa, hDa⟩ := hSpan (l * u j)
              have hdeg := (MvPolynomial.totalDegree_mul l (u j)).trans
                (add_le_add (le_of_eq hld) (hu j).totalDegree_le)
              exact ⟨a', hEa, fun k hk => (hDa k hk).trans (by simpa [Nat.add_comm] using hdeg)⟩
            choose L hLφ hLD using hL
            choose c hc hcD using hStable b
            let y := columns a V
            have hyB : degreeBound y (n - 1) := by
              intro j hj
              apply hsumBound j (fun i => a i * V i j) _ _ hj
              intro i hi
              have ha0 := ha i (left_ne_zero_of_mul hi)
              have hV0 := hVD i j (right_ne_zero_of_mul hi)
              have h := MvPolynomial.totalDegree_mul (a i).val (V i j).val
              change d j + ((a i).val * (V i j).val).totalDegree ≤ n - 1
              omega
            have hyZ : φ y = 0 := by
              apply (fun h : l * φ y = 0 => (mul_eq_zero.mp h).resolve_left hl)
              rw [show y = columns a V from rfl, hcol, Finset.mul_sum]
              calc
                _ = ∑ i, (a i).val * (u i - s (u i)) := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [hVφ i, hv i]
                  ring
                _ = φ a - s (φ a) := by
                  have hs (r : A) : s (algebraMap A S r) = algebraMap A S r := hFixA _ r
                  simp only [φ, map_sum, map_mul, hs, Finset.sum_sub_distrib, mul_sub] <;> rfl
                _ = 0 := by simp [hz]
            have hy : y = 0 := ih (n - 1) (by omega) y hyB hyZ
            have hcEq (i : D) (hi : a i ≠ 0) : columns (V i) L = const (c i) := by
              have hBound : degreeBound (columns (V i) L) (d i) := by
                intro j hj
                apply hsumBound j (fun k => V i k * L k j) _ _ hj
                intro k hk
                have hV0 := hVD i k (left_ne_zero_of_mul hk)
                have hL0 := hLD k j (right_ne_zero_of_mul hk)
                have h := MvPolynomial.totalDegree_mul (V i k).val (L k j).val
                change d j + ((V i k).val * (L k j).val).totalDegree ≤ d i
                omega
              have hcB : degreeBound (const (c i)) (d i) := by
                intro j hj
                have hj' : c i j ≠ 0 := by
                  intro he
                  exact hj (by simp [const, he])
                change d j + (MvPolynomial.C (c i j) : S).totalDegree ≤ d i
                rw [MvPolynomial.totalDegree_C, add_zero]
                exact hcD i j hj'
              apply sub_eq_zero.mp
              apply ih (d i) (hlt i hi) _ (hsub _ _ _ hBound hcB)
              have hsum : (∑ k, (V i k).val * φ (L k)) = l * φ (V i) := by
                change (∑ k, (V i k).val * φ (L k)) = l * ∑ k, (V i k).val * u k
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun k _ => by rw [hLφ k]; ring)
              rw [hφsub, hcol, hcon, hc i, hv i, hsum, hVφ i, sub_self]
            have hcancel (j : D) : ∑ i, a i * const (c i) j = 0 := by
              calc
                _ = ∑ i, a i * columns (V i) L j := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  by_cases hi : a i = 0
                  · simp [hi]
                  · rw [hcEq i hi]
                _ = ∑ k, y k * L k j := by
                  simp only [columns, y, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  exact Finset.sum_comm
                _ = 0 := by simp [hy]
            have hcancelReal (j : D) : ∑ i, MvPolynomial.eval x (a i).val * c i j = 0 := by
              let e : A →+* ℝ := (MvPolynomial.eval x).comp A.val.toRingHom
              have he := congrArg e (hcancel j)
              rw [map_sum, map_zero] at he
              have hscalar (r : ℝ) : e (algebraMap ℝ A r) = r := by
                change MvPolynomial.eval x (algebraMap A S (algebraMap ℝ A r)) = r
                rw [← IsScalarTower.algebraMap_apply]
                exact MvPolynomial.eval_C r
              have hE (r : A) : e r = MvPolynomial.eval x r.val := rfl
              simp only [map_mul, const, hscalar] at he
              simpa only [hE] using he
            symm
            apply sub_eq_zero.mp
            calc
              z x - s (z x) = ∑ i, MvPolynomial.eval x (a i).val • (u i - s (u i)) := by
                simp only [z, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
              _ = ∑ j, (∑ i, MvPolynomial.eval x (a i).val * c i j) • u j := by
                have hc' (i : D) : u i - s (u i) = ∑ k, c i k • u k := (hc i).symm
                simp_rw [hc', Finset.smul_sum, smul_smul, Finset.sum_smul]
                exact Finset.sum_comm
              _ = 0 := by simp [hcancelReal]
          have hzAll (x : B → ℝ) (w : W) : action w (z x) = z x := by
            have hw : w ∈ Submonoid.closure (Set.range cs.simple) := by
              rw [cs.submonoid_closure_range_simple]
              trivial
            refine Submonoid.closure_induction (motive := fun w _ => action w (z x) = z x)
              ?_ (by simp) ?_ hw
            · rintro _ ⟨b, rfl⟩
              exact hzSimple x b
            · intro t v _ _ ht hv
              change action (t * v) (z x) = _
              rw [map_mul, show (action t * action v) (z x) = action t (action v (z x)) from rfl, hv, ht]
          funext i
          apply Subtype.ext
          apply MvPolynomial.funext
          intro x
          have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            (hFixed (fun j => MvPolynomial.eval x (a j).val) (hzAll x))
          have hval : MvPolynomial.eval x (z x) = 0 := by
            have hs (r : ℝ) (p : S) : MvPolynomial.eval x (r • p) = r * MvPolynomial.eval x p := by
              rw [Algebra.smul_def, map_mul, show MvPolynomial.eval x (algebraMap ℝ S r) = r from
                MvPolynomial.eval_C r]
            simpa only [z, φ, map_sum, map_mul, map_zero, hs, hcoe] using
              congrArg (MvPolynomial.eval x) hz
          change z x = MvPolynomial.C ((z x).coeff 0) at hconst
          rw [hconst, MvPolynomial.eval_C] at hval
          have hz0 : z x = 0 := by rw [hconst, hval, map_zero]
          exact (Fintype.linearIndependent_iff.mp hIndependent _ hz0 i).trans (map_zero _).symm
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have hφ : φ a = 0 := ha
    let n := Finset.univ.sup (fun i : D => d i + (a i).val.totalDegree)
    have hb : degreeBound a n := fun i _ =>
      Finset.le_sup (f := fun j : D => d j + (a j).val.totalDegree) (Finset.mem_univ i)
    have he := hinj n a hb hφ
    exact fun i => congrFun he i

  degreeComponent_mul_left {B : Type} (n j : ℕ) (p q : MvPolynomial B ℝ)
      (hp : p.IsHomogeneous j) : MvPolynomial.homogeneousComponent n (p * q) =
        if j ≤ n then p * MvPolynomial.homogeneousComponent (n - j) q else 0 := by
    classical
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr =>
      simp only [mul_add, map_add, hq, hr]
      split_ifs <;> simp
    | monomial d r =>
      have hq : (MvPolynomial.monomial d r).IsHomogeneous d.degree :=
        MvPolynomial.isHomogeneous_monomial r rfl
      rw [MvPolynomial.homogeneousComponent_of_mem (hp.mul hq), MvPolynomial.homogeneousComponent_of_mem hq]
      by_cases hj : j ≤ n
      · have he : n = j + d.degree ↔ n - j = d.degree := by omega
        simp [hj, he, mul_ite]
      · have he : n ≠ j + d.degree := by omega
        simp [hj, he]

  hilbertIdealQuotient {B D : Type} (A : Subalgebra ℝ (MvPolynomial B ℝ)) (g : D → MvPolynomial B ℝ)
      (hg : Algebra.adjoin ℝ (Set.range g) = A) (hzero : ∀ i, (g i).coeff 0 = 0)
      (hfinite : Module.Finite A (MvPolynomial B ℝ)) :
      let I := Ideal.span (Set.range g)
      Module.Finite ℝ (MvPolynomial B ℝ ⧸ I) ∧
        (∀ a : A, a.val - MvPolynomial.C (a.val.coeff 0) ∈ I) ∧
        ∀ p : MvPolynomial B ℝ, p ∈ I → p.coeff 0 = 0 := by
    classical
    let S := MvPolynomial B ℝ
    let I : Ideal S := Ideal.span (Set.range g)
    let Q := S ⧸ I
    let q : S →ₐ[ℝ] Q := Ideal.Quotient.mkₐ ℝ I
    let ε : S →ₐ[ℝ] ℝ := MvPolynomial.aeval (fun _ => 0)
    have hε (p : S) : ε p = p.coeff 0 := by
      change MvPolynomial.aeval (fun _ : B => (0 : ℝ)) p = _
      rw [MvPolynomial.aeval_zero', Algebra.algebraMap_self]
      rfl
    have hq (a : A) : q a.val = algebraMap ℝ Q (a.val.coeff 0) := by
      have he : Set.EqOn q ((Algebra.ofId ℝ Q).comp ε) (Set.range g) := by
        rintro _ ⟨i, rfl⟩
        have hi : q (g i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [hi, AlgHom.comp_apply, hε, hzero]
        exact (map_zero _).symm
      have hak : a.val ∈ Algebra.adjoin ℝ (Set.range g) := hg.symm ▸ a.property
      have ha := AlgHom.eqOn_adjoin_iff.mpr he hak
      change q a.val = (Algebra.ofId ℝ Q) (a.val.coeff 0)
      simpa only [AlgHom.comp_apply, hε] using ha
    have hdiff (a : A) : a.val - MvPolynomial.C (a.val.coeff 0) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q _ = 0
      rw [map_sub, hq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, sub_self]
    have hconst (p : S) (hp : p ∈ I) : p.coeff 0 = 0 := by
      have hl : I ≤ RingHom.ker (MvPolynomial.constantCoeff : S →+* ℝ) :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hzero i)
      exact hl hp
    refine ⟨?_, hdiff, hconst⟩
    obtain ⟨F, hF⟩ := hfinite.1
    let P : Submodule ℝ Q := Submodule.span ℝ (↑(F.image q) : Set Q)
    have hP (p : S) : q p ∈ P := by
      have hp : p ∈ Submodule.span A (↑F : Set S) := hF.symm ▸ Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      | zero => rw [map_zero]; exact P.zero_mem
      | add p r _ _ hp hr => rw [map_add]; exact P.add_mem hp hr
      | smul a p _ hp =>
        change q (a.val * p) ∈ P
        rw [map_mul, hq, ← Algebra.smul_def]
        exact P.smul_mem _ hp
    have htop : P = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ I y
      exact hP p
    exact ⟨⟨F.image q, htop⟩⟩

  independentQuotientPieces {B : Type} (I : Ideal (MvPolynomial B ℝ))
      (hI : ∀ n p, p ∈ I → MvPolynomial.homogeneousComponent n p ∈ I)
      (E : ℕ → Submodule ℝ (MvPolynomial B ℝ))
      (hE : ∀ n p, p ∈ E n → p.IsHomogeneous n)
      (hSpan : ∀ n p, p.IsHomogeneous n →
        ∃ u ∈ I, ∃ v ∈ E n, u.IsHomogeneous n ∧ u + v = p) :
      DirectSum.IsInternal (fun n => (E n).map (Ideal.Quotient.mkₐ ℝ I).toLinearMap) := by
    classical
    let S := MvPolynomial B ℝ
    let Q := S ⧸ I
    let q : S →ₐ[ℝ] Q := Ideal.Quotient.mkₐ ℝ I
    let pieces (n : ℕ) := (E n).map q.toLinearMap
    have hind : iSupIndep pieces := by
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s v hv hsum i hi
      have hLift (j : s) : ∃ p ∈ E j.val, q p = v j.val := Submodule.mem_map.mp (hv j.val j.property)
      choose p hp hq using hLift
      let lift (j : ℕ) : S := if hj : j ∈ s then p ⟨j, hj⟩ else 0
      have hl (j : ℕ) (hj : j ∈ s) : lift j ∈ E j := by simpa [lift, hj] using hp ⟨j, hj⟩
      have hm (j : ℕ) (hj : j ∈ s) : q (lift j) = v j := by simpa [lift, hj] using hq ⟨j, hj⟩
      have hs : (∑ j ∈ s, lift j) ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change q _ = 0
        rw [map_sum, ← hsum]
        exact Finset.sum_congr rfl hm
      have hpart := hI i _ hs
      rw [map_sum, Finset.sum_eq_single i] at hpart
      · rw [MvPolynomial.homogeneousComponent_eq_self (hE i _ (hl i hi))] at hpart
        rw [← hm i hi]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hpart
      · intro j hj hne
        rw [MvPolynomial.homogeneousComponent_of_mem (hE j _ (hl j hj)), if_neg hne.symm]
      · exact fun h => (h hi).elim
    have htop : (⨆ n, pieces n) = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ I y
      rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
      apply Submodule.sum_mem
      intro n _
      obtain ⟨u, hu, v, hv, _, heq⟩ := hSpan n _ (MvPolynomial.homogeneousComponent_isHomogeneous n p)
      rw [← heq, map_add, show q u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
      exact le_iSup pieces n (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop

  invariantPolynomialFree {B W G : Type} [Fintype B] [Group W] [Fintype W] [Fintype G]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hEval : ∀ (w : W) (p : MvPolynomial B ℝ) (v : B →₀ ℝ),
        MvPolynomial.eval (fun i => v i) (action w p) = MvPolynomial.eval (fun i => HXPRINTBR.sg cs w⁻¹ v i) p)
      (hGraded : ∀ w n p, MvPolynomial.homogeneousComponent n (action w p) =
        action w (MvPolynomial.homogeneousComponent n p))
      (hDifference : ∀ (b : B) (p : MvPolynomial B ℝ),
        (MvPolynomial.X b - action (cs.simple b) (MvPolynomial.X b)) ∣ p - action (cs.simple b) p)
      (A : Subalgebra ℝ (MvPolynomial B ℝ)) (hFixed : ∀ p, p ∈ A ↔ ∀ w, action w p = p)
      (g : G → MvPolynomial B ℝ) (dG : G → ℕ)
      (hG : ∀ i, (g i).IsHomogeneous (dG i)) (hPos : ∀ i, 0 < dG i)
      (hA : Algebra.adjoin ℝ (Set.range g) = A) (hfinite : Module.Finite A (MvPolynomial B ℝ)) :
      Module.Free A (MvPolynomial B ℝ) := by
    classical
    let S := MvPolynomial B ℝ
    let I : Ideal S := Ideal.span (Set.range g)
    let Q := S ⧸ I
    let q : S →ₐ[ℝ] Q := Ideal.Quotient.mkₐ ℝ I
    let H (n : ℕ) := MvPolynomial.homogeneousComponent (σ := B) (R := ℝ) n
    have hgA (i : G) : g i ∈ A := hA ▸ Algebra.subset_adjoin ⟨i, rfl⟩
    have hGzero (i : G) : (g i).coeff 0 = 0 := by
      apply MvPolynomial.C_injective B ℝ
      rw [← MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_of_mem (hG i),
        ite_eq_right (hPos i).ne, map_zero]
    obtain ⟨hQfinite, hAmod, hIzero⟩ := hilbertIdealQuotient A g hA hGzero hfinite
    letI : Module.Finite ℝ Q := hQfinite
    have hAq (a : A) : q a.val = algebraMap ℝ Q (a.val.coeff 0) := by
      have hh := Ideal.Quotient.eq_zero_iff_mem.mpr (hAmod a)
      change q (a.val - MvPolynomial.C (a.val.coeff 0)) = 0 at hh
      rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] at hh
      exact sub_eq_zero.mp hh
    have hIdeal (w : W) (p : S) (hp : p ∈ I) : action w p ∈ I := by
      have hl : I ≤ I.comap (action w).toRingHom := Ideal.span_le.mpr (by
        rintro _ ⟨i, rfl⟩
        change action w (g i) ∈ I
        rw [(hFixed (g i)).mp (hgA i) w]
        exact Ideal.subset_span ⟨i, rfl⟩)
      exact hl hp
    have hIdealGraded (n : ℕ) (p : S) (hp : p ∈ I) : H n p ∈ I := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
      rw [← ha, map_sum]
      apply I.sum_mem
      intro i _
      change MvPolynomial.homogeneousComponent n (a i * g i) ∈ I
      rw [mul_comm, degreeComponent_mul_left n (dG i) (g i) (a i) (hG i)]
      split_ifs
      · exact I.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
      · exact I.zero_mem
    obtain ⟨E, hE, hEStable, hESpan, hEInt⟩ := gradedStableComplements action hGraded I hIdeal
    let P (n : ℕ) := (E n).map q.toLinearMap
    have hP : DirectSum.IsInternal P := independentQuotientPieces I hIdealGraded E hE hESpan
    let v (n : ℕ) : E n →ₗ[ℝ] P n := (q.toLinearMap.comp (E n).subtype).codRestrict (P n)
      (fun x => Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩)
    have hv (n : ℕ) : Function.Bijective (v n) := by
      constructor
      · intro x y h
        apply sub_eq_zero.mp
        apply Subtype.ext
        have hh : q (x.val - y.val) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (congrArg Subtype.val h)
        exact hEInt n _ (Ideal.Quotient.eq_zero_iff_mem.mp hh) ((E n).sub_mem x.property y.property)
      · intro y
        obtain ⟨p, hp, hq⟩ := Submodule.mem_map.mp y.property
        exact ⟨⟨p, hp⟩, Subtype.ext hq⟩
    let b (n : ℕ) := Module.Basis.ofVectorSpace ℝ (E n)
    let bQ (n : ℕ) := (b n).map (LinearEquiv.ofBijective (v n) (hv n))
    let D := Σ n : ℕ, Module.Basis.ofVectorSpaceIndex ℝ (E n)
    let β : Module.Basis D ℝ Q := hP.collectedBasis bQ
    letI : Finite D := β.linearIndependent.finite
    letI : Fintype D := Fintype.ofFinite D
    let u (i : D) : S := (b i.1 i.2).val
    let d (i : D) := i.1
    have huE (i : D) : u i ∈ E (d i) := (b i.1 i.2).property
    have hu (i : D) : (u i).IsHomogeneous (d i) := hE _ _ (huE i)
    have hβ (i : D) : β i = q (u i) := by
      change hP.collectedBasis bQ i = _
      rw [hP.collectedBasis_coe]
      rfl
    have hqInd : LinearIndependent ℝ (fun i : D => q (u i)) := by
      simp only [← hβ]
      exact β.linearIndependent
    have hInd : LinearIndependent ℝ u :=
      LinearIndependent.of_comp q.toLinearMap hqInd
    have hLift (n : ℕ) (p : S) (hp : p ∈ E n) :
        ∃ c : D → ℝ, (∑ i, c i • u i) = p ∧ ∀ i, c i ≠ 0 → d i = n := by
      let c := β.equivFun (q p)
      have hc (i : D) (hi : c i ≠ 0) : d i = n := by
        rcases i with ⟨k, a⟩
        by_contra hk
        apply hi
        change β.equivFun (q p) ⟨k, a⟩ = 0
        rw [Module.Basis.equivFun_apply]
        exact hP.collectedBasis_repr_of_mem_ne bQ (Ne.symm (show k ≠ n from hk))
          (Submodule.mem_map.mpr ⟨p, hp, rfl⟩)
      refine ⟨c, ?_, hc⟩
      have hsumE : (∑ i, c i • u i) ∈ E n := by
        apply Submodule.sum_mem
        intro i _
        by_cases hi : c i = 0
        · simpa [hi] using (E n).zero_mem
        · exact (E n).smul_mem _ (hc i hi ▸ huE i)
      have hhq : q (∑ i, c i • u i) = q p := by
        calc
          _ = ∑ i, c i • β i := by
            change q.toLinearMap _ = _
            simp only [map_sum, map_smul, hβ] <;> rfl
          _ = _ := β.sum_equivFun (q p)
      apply sub_eq_zero.mp
      refine hEInt n _ (Ideal.Quotient.eq_zero_iff_mem.mp ?_) ((E n).sub_mem hsumE hp)
      change q _ = 0
      rw [map_sub, hhq, sub_self]
    let U := Submodule.span A (Set.range u)
    have hUS (n : ℕ) (p : S) (hp : p.IsHomogeneous n) : p ∈ U := by
      induction n using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        obtain ⟨r, hr, v', hv', hrH, he⟩ := hESpan n p hp
        have hvU : v' ∈ U := by
          obtain ⟨c, hc, _⟩ := hLift n v' hv'
          rw [← hc]
          exact U.sum_mem (fun i _ => by
            rw [← IsScalarTower.algebraMap_smul A]
            exact U.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
        obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
        have hrU : r ∈ U := by
          have hproj := congrArg (H n) ha
          change H n (∑ i, a i * g i) = H n r at hproj
          rw [map_sum, show H n r = r from MvPolynomial.homogeneousComponent_eq_self hrH] at hproj
          rw [← hproj]
          apply U.sum_mem
          intro i _
          change MvPolynomial.homogeneousComponent n (a i * g i) ∈ U
          rw [mul_comm, degreeComponent_mul_left n (dG i) (g i) (a i) (hG i)]
          split_ifs with hi
          · have hU := ih (n - dG i) (by have := hPos i; omega) _
              (MvPolynomial.homogeneousComponent_isHomogeneous (n - dG i) (a i))
            exact U.smul_mem (⟨g i, hgA i⟩ : A) hU
          · exact U.zero_mem
        exact he ▸ U.add_mem hrU hvU
    have hU (p : S) : p ∈ U := by
      rw [← MvPolynomial.sum_homogeneousComponent p]
      exact U.sum_mem (fun n _ => hUS n _ (MvPolynomial.homogeneousComponent_isHomogeneous n p))
    have hFixCoeffs (p : S) (hp : p ∈ A) (n : ℕ) : H n p ∈ A := by
      apply (hFixed _).mpr
      intro w
      rw [← hGraded, (hFixed p).mp hp w]
    have hFiltered (p : S) : ∃ a : D → A, (∑ i, (a i).val * u i) = p ∧
        ∀ i, a i ≠ 0 → d i + (a i).val.totalDegree ≤ p.totalDegree := by
      let n := p.totalDegree
      have hph (n : ℕ) (p : S) (hp : p.IsHomogeneous n) : ∃ a : D → A,
          (∑ i, (a i).val * u i) = p ∧ ∀ i, a i ≠ 0 → d i + (a i).val.totalDegree ≤ n := by
        obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hU p)
        let a' (i : D) : A := if hi : d i ≤ n then ⟨H (n - d i) (a i).val, hFixCoeffs _ (a i).property _⟩ else 0
        refine ⟨a', ?_, ?_⟩
        · have h := congrArg (H n) he
          rw [map_sum, show H n p = p from MvPolynomial.homogeneousComponent_eq_self hp] at h
          refine (Finset.sum_congr rfl fun i _ => ?_).trans h
          change (a' i).val * u i = MvPolynomial.homogeneousComponent n ((a i).val * u i)
          rw [mul_comm (a i).val (u i), degreeComponent_mul_left n (d i) (u i) (a i).val (hu i)]
          by_cases hi : d i ≤ n <;> simp [H, a', hi, mul_comm]
        · intro i hi
          have hh : d i ≤ n := by by_contra h; exact hi (dif_neg h)
          change d i + (a' i).val.totalDegree ≤ n
          rw [show a' i = ⟨H (n - d i) (a i).val, hFixCoeffs _ (a i).property _⟩ from dif_pos hh]
          have hd := (MvPolynomial.homogeneousComponent_isHomogeneous (n - d i) (a i).val).totalDegree_le
          exact (Nat.add_le_add_left hd _).trans (by omega)
      choose c hc hcd using fun m => hph m (H m p) (MvPolynomial.homogeneousComponent_isHomogeneous m p)
      refine ⟨fun i => ∑ m ∈ Finset.range (n + 1), c m i, ?_, ?_⟩
      · change (∑ i, (algebraMap A S (∑ m ∈ Finset.range (n + 1), c m i)) * u i) = p
        simp only [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [show ∀ m, (∑ i, algebraMap A S (c m i) * u i) = H m p from hc]
        exact MvPolynomial.sum_homogeneousComponent p
      · intro i hi
        have hdi : d i ≤ n := by
          by_contra! hh
          apply hi
          refine Finset.sum_eq_zero (fun m hm => ?_)
          by_contra hc0
          have hd := hcd m i hc0
          have hm' := Finset.mem_range.mp hm
          omega
        have hdeg (m) (hm : m ∈ Finset.range (n + 1)) : (c m i).val.totalDegree ≤ n - d i := by
          by_cases h : c m i = 0
          · simp [h]
          · have hd := hcd m i h
            have hm' := Finset.mem_range.mp hm
            omega
        have hh := MvPolynomial.totalDegree_finsetSum_le hdeg
        have hmap : ((∑ m ∈ Finset.range (n + 1), c m i) : A).val =
            ∑ m ∈ Finset.range (n + 1), (c m i).val := map_sum (algebraMap A S) _ _
        rw [hmap]
        omega
    have hK (a : D → A) (ha : (∑ i, (a i).val * u i) = 0) (i : D) : (a i).val.coeff 0 = 0 := by
      have he := congrArg q ha
      simp only [map_sum, map_mul, hAq, map_zero, ← Algebra.smul_def] at he
      exact Fintype.linearIndependent_iff.mp hqInd _ he i
    have hStable (b' : B) (i : D) : ∃ c : D → ℝ,
        (∑ j, c j • u j) = u i - action (cs.simple b') (u i) ∧ ∀ j, c j ≠ 0 → d j ≤ d i := by
      obtain ⟨c, hc, hd⟩ := hLift (d i) _ ((E (d i)).sub_mem (huE i) (hEStable _ _ _ (huE i)))
      exact ⟨c, hc, fun j hj => (hd j hj).le⟩
    have hFixLin (c : D → ℝ) (hc : ∀ w, action w (∑ i, c i • u i) = ∑ i, c i • u i) :
        (∑ i, c i • u i).totalDegree = 0 := by
      let p : S := ∑ i, c i • u i
      let a : A := ⟨p, (hFixed p).mpr hc⟩
      let t : S := MvPolynomial.C (p.coeff 0)
      have htE : t ∈ E 0 := by
        obtain ⟨r, hr, v', hv', hrh, ht⟩ := hESpan 0 t (MvPolynomial.isHomogeneous_C B _)
        have hr0 : r = 0 := by
          rw [← MvPolynomial.homogeneousComponent_eq_self hrh, MvPolynomial.homogeneousComponent_zero, hIzero r hr, map_zero]
        rw [hr0, zero_add] at ht
        exact ht ▸ hv'
      obtain ⟨c', hc', _⟩ := hLift 0 t htE
      have hqeq : q p = q t := by
        rw [show p = a.val from rfl, hAq]
        exact (q.commutes (p.coeff 0)).symm
      have hrel : (∑ i, (c i - c' i) • q (u i)) = 0 := by
        rw [show ∑ i, (c i - c' i) • q (u i) = q p - q (∑ i, c' i • u i) from by
          change _ = q.toLinearMap p - q.toLinearMap _
          simp only [sub_smul, Finset.sum_sub_distrib, p, map_sum, map_smul, AlgHom.toLinearMap_apply]]
        rw [hc', hqeq, sub_self]
      have hce : c = c' := funext (fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hqInd _ hrel i))
      rw [hce, hc', MvPolynomial.totalDegree_C]
    have hM (b' : B) : ∃ l : S, l ≠ 0 ∧ l.totalDegree = 1 ∧ ∀ p, l ∣ p - action (cs.simple b') p := by
      let l : S := MvPolynomial.X b' - action (cs.simple b') (MvPolynomial.X b')
      have hl : l ≠ 0 := by
        intro he
        have hh := congrArg (MvPolynomial.eval (fun j => F16.simpleRoot b' j)) he
        change MvPolynomial.eval _ l = 0 at hh
        simp only [l, map_sub, MvPolynomial.eval_X, hEval, cs.inv_simple, HXPRINTBR.sg,
          F16.Glue.geometricRepresentation_simple_simpleRoot, Finsupp.neg_apply,
          F16.Glue.simpleRoot_apply_self] at hh
        norm_num at hh
      have hX := MvPolynomial.isHomogeneous_X ℝ b'
      have hXs : (action (cs.simple b') (MvPolynomial.X b')).IsHomogeneous 1 := by
        have he := hGraded (cs.simple b') 1 (MvPolynomial.X b')
        rw [MvPolynomial.homogeneousComponent_eq_self hX] at he
        exact he ▸ MvPolynomial.homogeneousComponent_isHomogeneous 1 _
      exact ⟨l, hl, (hX.sub hXs).totalDegree hl, hDifference b'⟩
    have hLI := reflectionModuleIndependence cs action A u d hu hGraded
      (fun w a => (hFixed _).mp a.property w) hFiltered hK hM hStable hFixLin hInd
    exact Module.Free.of_basis (Module.Basis.mk hLI (by intro p _; exact hU p))

  independenceFromFreeResidues {B D : Type} [Fintype B] [Fintype D]
      (A : Subalgebra ℝ (MvPolynomial B ℝ)) (I : Ideal (MvPolynomial B ℝ))
      (hfree : Module.Free A (MvPolynomial B ℝ)) (hfinite : Module.Finite A (MvPolynomial B ℝ))
      (hAmod : ∀ a : A, a.val - MvPolynomial.C (a.val.coeff 0) ∈ I)
      (v : D → B → MvPolynomial B ℝ)
      (hResid : ∀ c : D → ℝ, (∀ j, (∑ i, c i • v i j) ∈ I) → ∀ i, c i = 0) :
      LinearIndependent A v := by
    classical
    let S := MvPolynomial B ℝ
    let V := B → S
    letI : Module.Free A S := hfree
    letI : Module.Finite A S := hfinite
    let K := Module.Free.ChooseBasisIndex A V
    let b : Module.Basis K A V := Module.Free.chooseBasis A V
    letI : Finite K := b.linearIndependent.finite
    letI : Fintype K := Fintype.ofFinite K
    let ε : A →+* ℝ := MvPolynomial.constantCoeff.comp A.val.toRingHom
    have hε (r : ℝ) : ε (algebraMap ℝ A r) = r := by
      change (MvPolynomial.C r : S).coeff 0 = r
      simp
    let f (i : D) (k : K) := ε (b.repr (v i) k)
    have hf : LinearIndependent ℝ f := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      let w : V := ∑ i, c i • v i
      have hw (k : K) : ε (b.repr w k) = 0 := by
        have hh : b.repr w = ∑ i, (algebraMap ℝ A (c i)) • b.repr (v i) := by
          simp only [w, map_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [← IsScalarTower.algebraMap_smul A, map_smul])
        rw [hh]
        have h : ∑ i, c i * f i k = 0 := by
          change (∑ i, ((c i • f i) : K → ℝ) k) = 0
          rw [← Finset.sum_apply]
          exact congrFun hc k
        simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_sum, map_mul,
          hε, f] using h
      apply hResid c
      intro j
      have hmem : w j ∈ I := by
        have heq : w j = ∑ k, (b.repr w k : A) • b k j := by
          calc
            _ = ((∑ k, b.equivFun w k • b k) : B → S) j := congrFun (b.sum_equivFun w).symm j
            _ = _ := by rw [Finset.sum_apply] <;> rfl
        rw [heq]
        apply Ideal.sum_mem
        intro k _
        have h := hAmod (b.repr w k)
        have hk : (b.repr w k).val.coeff 0 = 0 := hw k
        rw [hk, map_zero, sub_zero] at h
        exact I.mul_mem_right _ h
      change (∑ i, ((c i • v i) : B → S) j) ∈ I
      rw [← Finset.sum_apply]
      exact hmem
    have hspan : Submodule.span ℝ (Set.range (flip f)) = ⊤ :=
      span_flip_eq_top_iff_linearIndependent.mpr hf
    have hδ (i : D) : ∃ c : K → ℝ, (∑ k, c k • flip f k) = Pi.single i 1 := by
      have h : Pi.single (M := fun _ : D => ℝ) i 1 ∈ Submodule.span ℝ (Set.range (flip f)) := by
        rw [hspan]
        trivial
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
    choose c hc using hδ
    let T : Matrix D D A := fun i j => ∑ k, algebraMap ℝ A (c i k) * b.repr (v j) k
    have hT : ε.mapMatrix T = 1 := by
      ext i j
      change ε (∑ k, algebraMap ℝ A (c i k) * b.repr (v j) k) = (1 : Matrix D D ℝ) i j
      simp only [map_sum, map_mul, hε]
      change (∑ k, c i k * f j k) = (1 : Matrix D D ℝ) i j
      have h : (∑ k, c i k * f j k) = Pi.single (M := fun _ : D => ℝ) i 1 j := by
        change (∑ k, ((c i k • flip f k) : D → ℝ) j) = _
        rw [← Finset.sum_apply]
        exact congrFun (hc i) j
      rw [h, Matrix.one_apply]
      by_cases hij : i = j
      · subst j; simp
      · simp [Pi.single_apply, hij]
    have hdet : T.det ≠ 0 := by
      intro h
      have ht : ε T.det = 1 := by rw [ε.map_det, hT, Matrix.det_one]
      rw [h, map_zero] at ht
      exact zero_ne_one ht
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra hi
    apply hdet
    apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := a) _
      (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
    have hk (k : K) : ∑ j, a j * b.repr (v j) k = 0 := by
      have h := congrArg (fun x => b.repr x k) ha
      simpa only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        map_zero, Finsupp.zero_apply] using h
    funext j
    change (∑ i, T j i * a i) = 0
    have hsum : (∑ i, T j i * a i) = ∑ k, algebraMap ℝ A (c j k) * ∑ i, a i * b.repr (v i) k := by
      simp only [T, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp only [hsum, hk, mul_zero, Finset.sum_const_zero]

  positiveHomogeneousConstantCoeff {B : Type} (p : MvPolynomial B ℝ) {n : ℕ}
      (hn : 0 < n) (hp : p.IsHomogeneous n) : p.coeff 0 = 0 := by
    apply MvPolynomial.C_injective B ℝ
    rw [← MvPolynomial.homogeneousComponent_zero, MvPolynomial.homogeneousComponent_of_mem hp,
      ite_eq_right hn.ne, map_zero]

  smallInvariantGenerators {B W : Type} [Fintype B] [Group W] [Fintype W]
      (action : W →* (MvPolynomial B ℝ →ₐ[ℝ] MvPolynomial B ℝ))
      (hGraded : ∀ w n p, MvPolynomial.homogeneousComponent n (action w p) =
        action w (MvPolynomial.homogeneousComponent n p))
      (A : Subalgebra ℝ (MvPolynomial B ℝ)) (hFixed : ∀ p, p ∈ A ↔ ∀ w, action w p = p)
      (F : Finset (MvPolynomial B ℝ)) (dF : F → ℕ)
      (hF : ∀ i : F, (i.val).IsHomogeneous (dF i)) (hPosF : ∀ i, 0 < dF i)
      (hA : Algebra.adjoin ℝ (Set.range (fun i : F => i.val)) = A)
      (hfinite : Module.Finite A (MvPolynomial B ℝ)) (hfree : Module.Free A (MvPolynomial B ℝ)) :
      ∃ s : Finset (MvPolynomial B ℝ), s.card ≤ Fintype.card B ∧
        (∀ p : s, ∃ d : ℕ, (p : MvPolynomial B ℝ).IsHomogeneous d) ∧
        Algebra.adjoin ℝ (s : Set (MvPolynomial B ℝ)) = A := by
    classical
    let S := MvPolynomial B ℝ
    let I : Ideal S := Ideal.span (↑F : Set S)
    let J : Ideal S := RingHom.ker (MvPolynomial.constantCoeff : S →+* ℝ)
    have hExists : ∃ n : ℕ, ∃ s : Finset S, s ⊆ F ∧ s.card = n ∧ Ideal.span (s : Set S) = I :=
      ⟨F.card, F, Finset.Subset.refl _, rfl, rfl⟩
    obtain ⟨s, hsF, hsSize, hsSpan⟩ := Nat.find_spec hExists
    let g : s → S := Subtype.val
    let d (i : s) := dF ⟨i.val, hsF i.property⟩
    let H (n : ℕ) := MvPolynomial.homogeneousComponent (σ := B) (R := ℝ) n
    have hPos (i : s) : 0 < d i := hPosF _
    have hg (i : s) : (g i).IsHomogeneous (d i) := hF ⟨i.val, hsF i.property⟩
    have hFRange : Set.range (fun i : F => i.val) = (F : Set S) := Subtype.range_coe
    have hsRange : Set.range g = (s : Set S) := Subtype.range_coe
    have hgA (i : s) : g i ∈ A := hA ▸ Algebra.subset_adjoin ⟨⟨i.val, hsF i.property⟩, rfl⟩
    obtain ⟨_, hmod, _⟩ := hilbertIdealQuotient A (fun i : F => i.val) hA
      (fun i => positiveHomogeneousConstantCoeff i.val (hPosF i) (hF i)) hfinite
    have hAmod (a : A) : a.val - MvPolynomial.C (a.val.coeff 0) ∈ I := by
      have h := hmod a
      rwa [hFRange] at h
    have hminimal (i : s) : g i ∉ Ideal.span (↑(s.erase i.val) : Set S) := by
      intro hi
      have heq : Ideal.span (↑(s.erase i.val) : Set S) = I := by
        rw [← hsSpan]
        apply le_antisymm (Ideal.span_mono (Finset.erase_subset _ _))
        apply Ideal.span_le.mpr
        intro p hp
        by_cases hpi : p = i.val
        · exact hpi.symm ▸ hi
        · exact Ideal.subset_span (Finset.mem_erase.mpr ⟨hpi, hp⟩)
      have hlt := Finset.card_erase_lt_of_mem i.property
      have hle := Nat.find_min' hExists ⟨s.erase i.val, (Finset.erase_subset _ _).trans hsF, rfl, heq⟩
      omega
    let K : Ideal S :=
      { carrier := {p | ∃ a : s → S, (∀ i, a i ∈ J) ∧ (∑ i, a i * g i) = p}
        zero_mem' := ⟨0, fun _ => J.zero_mem, by simp⟩
        add_mem' := by
          rintro p q ⟨a, ha, hap⟩ ⟨b, hb, hbq⟩
          exact ⟨fun i => a i + b i, fun i => J.add_mem (ha i) (hb i),
            by simp only [add_mul, Finset.sum_add_distrib, hap, hbq]⟩
        smul_mem' := by
          rintro r p ⟨a, ha, hap⟩
          refine ⟨fun i => r * a i, fun i => J.mul_mem_left _ (ha i), ?_⟩
          change _ = r * p
          simp only [mul_assoc, ← Finset.mul_sum, hap] }
    have hprod : J * I ≤ K := by
      apply Ideal.mul_le.mpr
      intro r hr p hp
      have hp' : p ∈ Ideal.span (Set.range g) := by rwa [hsRange, hsSpan]
      obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp'
      exact ⟨fun i => r * a i, fun i => J.mul_mem_right _ hr, by simp only [mul_assoc, ← Finset.mul_sum, ha]⟩
    have hIndependentMod (c : s → ℝ) (hc : (∑ i, c i • g i) ∈ J * I) (i : s) : c i = 0 := by
      obtain ⟨a, ha, hsum⟩ := hprod hc
      let J' : Ideal S := Ideal.span (↑(s.erase i.val) : Set S)
      have hgJ (j : s) (hj : j ≠ i) : g j ∈ J' :=
        Ideal.subset_span (Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩)
      have hproj : H (d i) (∑ j, a j * g j) ∈ J' := by
        rw [map_sum]
        apply J'.sum_mem
        intro j _
        change MvPolynomial.homogeneousComponent (d i) (a j * g j) ∈ J'
        rw [mul_comm, degreeComponent_mul_left (d i) (d j) (g j) (a j) (hg j)]
        by_cases hj : j = i
        · subst j
          have hz : (a i).coeff 0 = 0 := ha i
          simp [MvPolynomial.homogeneousComponent_zero, hz]
        · split_ifs
          · exact J'.mul_mem_right _ (hgJ j hj)
          · exact J'.zero_mem
      let t (j : s) : S := if d i = d j then c j • g j else 0
      have ht : (∑ j, t j) ∈ J' := by
        rw [hsum, map_sum] at hproj
        simpa only [H, t, map_smul, MvPolynomial.homogeneousComponent_of_mem (hg _), smul_ite, smul_zero] using hproj
      have hOthers : (∑ j ∈ Finset.univ.erase i, t j) ∈ J' := by
        refine J'.sum_mem fun j hj => ?_
        by_cases hh : d i = d j
        · rw [show t j = c j • g j from ite_eq_left hh]
          exact (J'.restrictScalars ℝ).smul_mem _ (hgJ j (Finset.mem_erase.mp hj).1)
        · simp [t, hh]
      have hTerm := J'.sub_mem ht hOthers
      rw [← Finset.sum_erase_add Finset.univ t (Finset.mem_univ i), add_sub_cancel_left] at hTerm
      have hi : c i • g i ∈ J' := by simpa [t] using hTerm
      by_contra hn
      have hh := (J'.restrictScalars ℝ).smul_mem (c i)⁻¹ hi
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hh
      exact hminimal i hh
    let R : S →ₗ[ℝ] S := (Fintype.card W : ℝ)⁻¹ • ∑ w : W, (action w).toLinearMap
    have hR (p : S) : R p = (Fintype.card W : ℝ)⁻¹ • ∑ w : W, action w p := by
      simp [R, LinearMap.sum_apply]
    have hRA (p : S) : R p ∈ A := by
      apply (hFixed _).mpr
      intro w
      rw [hR, map_smul, map_sum]
      have hm (v : W) : action w (action v p) = action (w * v) p := by rw [map_mul]; rfl
      simp_rw [hm]
      exact congrArg (fun q : S => (Fintype.card W : ℝ)⁻¹ • q)
        (Equiv.sum_comp (Equiv.mulLeft w) (fun v => action v p))
    have hRId (p : S) (hp : p ∈ A) : R p = p := by
      simp only [hR, (hFixed p).mp hp, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    have hRmul (p q : S) (hp : p ∈ A) : R (p * q) = p * R q := by
      simp only [hR, map_mul, (hFixed p).mp hp, ← Finset.mul_sum]
      rw [Algebra.smul_def, Algebra.smul_def]
      ring
    have hRgrade (n : ℕ) (p : S) : H n (R p) = R (H n p) := by
      rw [hR, hR, map_smul, map_sum]
      simp only [H, hGraded]
    let A' := Algebra.adjoin ℝ (s : Set S)
    have hgenHom (n : ℕ) (p : S) (hp : p.IsHomogeneous n) (hpA : p ∈ A) : p ∈ A' := by
      induction n using Nat.strong_induction_on generalizing p with
      | _ n ih =>
        by_cases hn : n = 0
        · subst n
          rw [← MvPolynomial.homogeneousComponent_eq_self hp, MvPolynomial.homogeneousComponent_zero]
          exact A'.algebraMap_mem _
        · have hpI : p ∈ I := by
            have h := hAmod ⟨p, hpA⟩
            rwa [positiveHomogeneousConstantCoeff p (Nat.pos_of_ne_zero hn) hp, map_zero, sub_zero] at h
          have hp' : p ∈ Ideal.span (Set.range g) := by rwa [hsRange, hsSpan]
          obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp'
          have hsum := congrArg (H n) ha
          rw [map_sum, show H n p = p from MvPolynomial.homogeneousComponent_eq_self hp] at hsum
          rw [← hRId p hpA, ← hsum, map_sum]
          apply A'.sum_mem
          intro i _
          change R (MvPolynomial.homogeneousComponent n (a i * g i)) ∈ A'
          rw [mul_comm, degreeComponent_mul_left n (d i) (g i) (a i) (hg i)]
          split_ifs with hi
          · rw [hRmul _ _ (hgA i), show MvPolynomial.homogeneousComponent (n - d i) (a i) = H (n - d i) (a i) from rfl,
              ← hRgrade]
            have hAcomponent : H (n - d i) (R (a i)) ∈ A := by
              rw [hRgrade]
              exact hRA _
            have h := ih (n - d i) (by have := hPos i; omega) _
              (MvPolynomial.homogeneousComponent_isHomogeneous _ _) hAcomponent
            exact A'.mul_mem (Algebra.subset_adjoin i.property) h
          · rw [map_zero]
            exact A'.zero_mem
    have hgen : A' = A := by
      apply le_antisymm (Algebra.adjoin_le (fun p hp => hgA ⟨p, hp⟩))
      intro p hp
      rw [← MvPolynomial.sum_homogeneousComponent p]
      refine A'.sum_mem (fun n _ => hgenHom n _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _) ?_)
      apply (hFixed _).mpr
      intro w
      rw [← hGraded, (hFixed p).mp hp w]
    have hGrad : LinearIndependent A (fun i => fun j : B => MvPolynomial.pderiv j (g i)) :=
      independenceFromFreeResidues A I hfree hfinite hAmod _
        (gradientsModuloHilbertIdeal I J (fun j => by change (MvPolynomial.X j : S).coeff 0 = 0; simp)
          g d hg hPos hIndependentMod)
    have hb := (algebraicIndependentOfGradients A g hgA hGrad).cardinalMk_le_trdeg
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype,
      Fintype.card_coe] at hb
    exact ⟨s, by exact_mod_cast hb, fun i => ⟨d i, hg i⟩, hgen⟩

  factorizationFromIntermediateCoefficients {B W : Type} [Fintype B] [DecidableEq B]
      [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
      (hn : Nonempty B) (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
      (hμ : P2T1.IsMobius cs μ) (f : BasicInvariants cs) (hTwo : ∃ i, f.degree i = 2)
      (hcoeff : ∀ k : ℕ, 0 < k → k < Fintype.card B →
        (∑ w : W, if k = Module.finrank ℝ (PRINTBR.fixSp cs w) then (reflectionSign cs w : ℂ) else 0) =
          (∏ i, (X - C ((f.degree i : ℂ) - 1))).coeff k) :
      P2PF.chiPoly cs μ ⊤ = ∏ i, (X - C (f.degree i : ℂ) + 1) := by
    classical
    let p := P2PF.chiPoly cs μ ⊤
    let q : ℂ[X] := ∏ i, (X - C ((f.degree i : ℂ) - 1))
    have htop : P2T1.IsFlat cs (⊤ : Submodule ℝ (B →₀ ℝ)) := ⟨∅, by simp, by simp⟩
    have hp : p.Monic := L93MolAux.chiPoly_monic cs μ ⊤ hμ htop
    have hpn : p.natDegree = Fintype.card B := by
      rw [show p = P2PF.chiPoly cs μ ⊤ from rfl, L93MolAux.chiPoly_natDegree cs μ ⊤ hμ htop,
        finrank_top, Module.finrank_finsupp_self]
    have hq : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
    have hqn : q.natDegree = Fintype.card B := by
      unfold q
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C]
      simp
    have hp1 : p.eval 1 = 0 := by
      obtain ⟨i⟩ := hn
      let sign : W → ℤ := reflectionSign cs
      have hsign (w : W) : sign (cs.simple i * w) = -sign w := by
        dsimp [sign]
        rw [map_mul, reflectionSign_simple, neg_one_mul]
      have hs : (∑ w : W, sign w) = -(∑ w : W, sign w) := by
        calc
          _ = ∑ w : W, sign (cs.simple i * w) := (Equiv.sum_comp (Equiv.mulLeft (cs.simple i)) sign).symm
          _ = _ := by simp only [hsign, Finset.sum_neg_distrib]
      have hz : (∑ w : W, sign w) = 0 := by omega
      simp only [p, characteristic_eq_signed_fixed_spaces cs μ hμ, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
      change (∑ w : W, (sign w : ℂ)) = 0
      rw [← Int.cast_sum, hz, Int.cast_zero]
    have hq1 : q.eval 1 = 0 := by
      obtain ⟨i, hi⟩ := hTwo
      unfold q
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      norm_num [hi]
    have hpos (k : ℕ) (hk : k ≠ 0) : p.coeff k = q.coeff k := by
      rcases lt_trichotomy k (Fintype.card B) with hlt | heq | hgt
      · simpa only [p, q, characteristic_eq_signed_fixed_spaces cs μ hμ, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow] using hcoeff k (Nat.pos_of_ne_zero hk) hlt
      · calc
          p.coeff k = 1 := by
            rw [heq, ← hpn]
            exact hp.coeff_natDegree
          _ = q.coeff k := by
            rw [heq, ← hqn]
            exact hq.coeff_natDegree.symm
      · have hl : p.natDegree < k := by rwa [hpn]
        have hr : q.natDegree < k := by rwa [hqn]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl, Polynomial.coeff_eq_zero_of_natDegree_lt hr]
    have hdiff : p - q = C (p.coeff 0 - q.coeff 0) := by
      apply Polynomial.ext
      intro k
      by_cases hk : k = 0
      · subst k
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
      · rw [Polynomial.coeff_sub, hpos k hk, sub_self, Polynomial.coeff_C_of_ne_zero hk]
    have hconstant : 0 = p.coeff 0 - q.coeff 0 := by
      simpa only [Polynomial.eval_sub, hp1, hq1, sub_self, Polynomial.eval_C] using
        congrArg (Polynomial.eval (1 : ℂ)) hdiff
    have heq : p = q := sub_eq_zero.mp (by rw [hdiff, ← hconstant, map_zero])
    calc
      p = q := heq
      _ = _ := Finset.prod_congr rfl (fun i _ => by
        rw [map_sub, map_one]
        ring)

end L93Mol

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- The product form. -/
def PF (cs : CoxeterSystem M W) (μ : 𝒮 → 𝒮 → ℤ) (X : 𝒮) : Prop :=
  ∃ e : Fin (Module.finrank ℝ X) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i, (t - (e i : ℤ))

theorem chiPoly_eval (μ : 𝒮 → 𝒮 → ℤ) (X : 𝒮) (t : ℤ) :
    (P2PF.chiPoly cs μ X).eval (t : ℂ) = ((P2T1.chiX cs μ X t : ℤ) : ℂ) := by
  exact_mod_cast HXP2C2PFAux.chiPoly_eval cs μ X t

theorem top_flat : P2T1.IsFlat cs ⊤ := ⟨∅, by simp, by simp⟩

/-- The full space, by the degrees of the basic invariants. -/
theorem pf_top {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) :
    ∃ e : Fin (Fintype.card B) → ℕ, ∀ t : ℤ, P2T1.chiX cs μ ⊤ t = ∏ i, (t - (e i : ℤ)) := by
  obtain ⟨⟨f⟩, h⟩ := L93Mol.factor B W M cs μ hμ
  have h1 := h f
  have h2 : ∀ t : ℤ, P2T1.chiX cs μ ⊤ t = ∏ i, (t - ((f.degree i : ℤ) - 1)) := by
    intro t
    have h3 := congrArg (Polynomial.eval (t : ℂ)) h1
    rw [chiPoly_eval, Polynomial.eval_prod] at h3
    have h4 : ((P2T1.chiX cs μ ⊤ t : ℤ) : ℂ) = ((∏ i, (t - ((f.degree i : ℤ) - 1)) : ℤ) : ℂ) := by
      rw [h3]; push_cast
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp; ring
    exact_mod_cast h4
  have h5 : ∀ i, 1 ≤ f.degree i := by
    intro i
    by_contra hc
    have h6 : f.degree i = 0 := by omega
    refine HXP53AAux.chiX_ne_zero_of_neg cs hμ top_flat (show (-1 : ℤ) < 0 by norm_num) ?_
    rw [h2]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h6]; norm_num)
  refine ⟨fun i => f.degree i - 1, fun t => ?_⟩
  rw [h2]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Nat.cast_sub (h5 i)]; norm_num

/-- The full space and the mirrors. -/
theorem pf_big (hirr : F16.IsIrreducible M) (hn : 3 ≤ Fintype.card B) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮}
    (hX : P2T1.IsFlat cs X) (hd : Fintype.card B ≤ Module.finrank ℝ X + 1) : PF cs μ X := by
  obtain ⟨e, he⟩ := pf_top hμ
  have htop : Module.finrank ℝ (⊤ : 𝒮) = Fintype.card B := by rw [finrank_top, Module.finrank_finsupp_self]
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by rw [← htop]; exact Submodule.finrank_mono le_top
  rcases hle.lt_or_eq with h1 | h1
  · have h2 : Module.finrank ℝ X + 1 = Fintype.card B := by omega
    have hw : X ∈ HXP53AAux.wallsOf cs ⊤ := (HXP53AAux.mem_wallsOf cs).mpr ⟨hX, le_top, by rw [htop]; exact h2⟩
    have h3 := P53A.space_step B W M cs hirr μ hμ hn X hw
    have hne : X ≠ ⊥ := by rintro rfl; simp at h2; omega
    obtain ⟨q, _, _, h4⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hne
    let p : Polynomial ℤ := (Polynomial.X - Polynomial.C 1) * q
    have hp : ∀ t : ℤ, p.eval t = P2T1.chiX cs μ X t := fun t => by rw [h4]; simp [p]
    let e' : Fin (Module.finrank ℝ X + 1) → ℕ := fun i => e (Fin.cast h2 i)
    obtain ⟨f, hf⟩ := P53D.cancel_one _ p e' (fun t => by
      rw [hp, ← h3, he]
      exact Fintype.prod_equiv (finCongr h2) _ _ (fun i => rfl))
    exact ⟨f, fun t => by rw [← hp, hf]⟩
  · have h2 : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h1, Module.finrank_finsupp_self])
    subst h2
    exact ⟨fun i => e (Fin.cast htop i), fun t => by
      rw [he]; exact (Fintype.prod_equiv (finCongr htop) _ _ (fun i => rfl)).symm⟩

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
include m

/-- The common setting: one root length, a root datum with highest root `mk`, some coefficient at least three. -/
theorem good_excl (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {d t : ℕ} (hg : Std.Good (ext m I h h2 hm hmp hmax) d t) :
    Excl mk d t := by
  obtain ⟨h1, h3, h4⟩ := hg
  refine ⟨h1, fun i => Nat.isCoprime_iff_coprime.mp (h3 (some i)), fun S hS => ?_, fun S hS => ?_⟩
  · have h5 := h4 (Finset.insertNone S) (by rw [Finset.card_insertNone]; omega)
    rw [Finset.sum_insertNone] at h5
    change (t : ℤ) < 1 + ∑ i ∈ S, (mk i : ℤ) at h5
    exact_mod_cast h5
  · have h5 := h4 (S.map Function.Embedding.some) (by rw [Finset.card_map]; omega)
    rw [Finset.sum_map] at h5
    change (t : ℤ) < ∑ i ∈ S, (mk i : ℤ) at h5
    exact_mod_cast h5

theorem pf_out (hirr : F16.IsIrreducible M) (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B)
    (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    (A : Std (ext m I h h2 hm hmp hmax)) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    PF cs μ X ∨ (A.s = 0 ∧ A.b = 0 ∧ Module.finrank ℝ X = 3) ∨
      (Module.finrank ℝ X + A.s = 4 + A.b ∧ (∀ i, Nat.Coprime (7 + 4 * A.b) (mk i)) ∧
        ∃ T : Finset ℕ, Module.finrank ℝ X = T.card + 2 ∧ (∀ t ∈ T, P2T1.chiX cs μ X t = 0) ∧ ∀ x : ℤ, ∏ t ∈ T, (x - (t : ℤ)) =
          (x - 1) * (x - (5 + 2 * A.s)) * (if A.b = A.s then 1 else x - 7)) := by
  have hc := A.card
  rw [Fintype.card_option] at hc
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact Or.inl (HXP53AAux.factor_low cs hμ hX hd)
  by_cases hb : Fintype.card B ≤ Module.finrank ℝ X + 1
  · exact Or.inl (pf_big hirr (by omega) hμ hX hb)
  have zero : ∀ t : ℕ, Std.Good (ext m I h h2 hm hmp hmax) (Module.finrank ℝ X) t → P2T1.chiX cs μ X t = 0 := fun t ht =>
    zero_of_excl m hm hmp hmax hμ hX (good_excl m I h h2 hm hmp hmax ht)
  rcases A.enough (d := Module.finrank ℝ X) (by omega) (by omega) (by have := A.hsb; omega) with ⟨T, h3, h4⟩ | ⟨h3, h4, h5, _⟩ | ⟨h3, h4, T, h5, h6, h7⟩
  · exact Or.inl (factor_of_zeros hμ hX T h3 (fun t ht => zero t (h4 t ht)))
  · exact Or.inr (Or.inl ⟨h3, h4, h5⟩)
  · exact Or.inr (Or.inr ⟨h3, fun i => Nat.isCoprime_iff_coprime.mp (h4 (some i)), T, h5, fun t ht => zero t (h6 t ht), h7⟩)

end
end L93Glue

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

/-- From the end of an arm the values are linear. -/
theorem Arms.lin (A : Arms E) (t : ℤ) (v : I → ℤ) (a : Fin 3) (e : ℤ) (k₀ : ℕ) (hk₀ : k₀ < A.p a)
    (h0 : t ∣ v (A.y a (A.p a - 1)) - k₀ * e) (h1 : t ∣ v (A.y a (A.p a - 2)) - (k₀ + 1) * e)
    (hv : ∀ k, 1 ≤ k → k + 1 < A.p a → t ∣ ∑ j, E.C (A.y a k) j * v j) :
    ∀ j, j < A.p a → t ∣ v (A.y a (A.p a - 1 - j)) - (k₀ + j) * e := by
  have key : ∀ j, (j < A.p a → t ∣ v (A.y a (A.p a - 1 - j)) - (k₀ + j) * e) ∧
      (j + 1 < A.p a → t ∣ v (A.y a (A.p a - 1 - (j + 1))) - (k₀ + (j + 1 : ℕ)) * e) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => by simpa using h0, fun _ => by
        have : A.p a - 1 - (0 + 1) = A.p a - 2 := by omega
        rw [this]; simpa using h1⟩
    | succ j ih =>
      refine ⟨ih.2, fun hj => ?_⟩
      have h2 := ih.1 (by omega)
      have h3 := ih.2 (by omega)
      have h4 := hv (A.p a - 1 - (j + 1)) (by omega) (by omega)
      rw [A.row_y a _ (by omega) (by omega)] at h4
      have e1 : A.p a - 1 - (j + 1) - 1 = A.p a - 1 - (j + 1 + 1) := by omega
      have e2 : A.p a - 1 - (j + 1) + 1 = A.p a - 1 - j := by omega
      rw [e1, e2] at h4
      have h5 := dvd_sub (dvd_sub (h3.mul_left 2) h2) h4
      have h6 : 2 * (v (A.y a (A.p a - 1 - (j + 1))) - (k₀ + (j + 1 : ℕ)) * e) - (v (A.y a (A.p a - 1 - j)) - (k₀ + j) * e) -
          (2 * v (A.y a (A.p a - 1 - (j + 1))) - (v (A.y a (A.p a - 1 - (j + 1 + 1))) + v (A.y a (A.p a - 1 - j)))) =
          v (A.y a (A.p a - 1 - (j + 1 + 1))) - (k₀ + (j + 1 + 1 : ℕ)) * e := by push_cast; ring
      rwa [h6] at h5
  exact fun j => (key j).1

/-- **The form is invertible modulo `t`** (`t = 7, 11, 13`; seven only for `b = 0`). -/
theorem Std.ker (A : Std E) (t : ℤ) (ht : (t = 7 ∧ A.b = 0) ∨ t = 11 ∨ t = 13) (v : I → ℤ) (ho : t ∣ v E.o)
    (hv : ∀ i, i ≠ E.o → t ∣ ∑ j, E.C i j * v j) : ∀ i, t ∣ v i := by
  have hp0 := A.p0; have hp1 := A.p1; have hp2 := A.p2; have hsb := A.hsb; have hb := A.hb
  have hP := A.hp
  have yo : ∀ a k, k < A.p a → (a ≠ 0 ∨ k + 1 < A.p a) → A.y a k ≠ E.o := by
    intro a k hk h he
    rw [A.ho] at he
    by_cases h1 : 1 ≤ k
    · obtain ⟨h2, h3⟩ := A.inj a k 0 (A.p 0 - 1) h1 hk (by omega) (by omega) he
      subst h2; rcases h with h | h
      · exact h rfl
      · omega
    · have : k = 0 := by omega
      rw [this, A.y0] at he
      exact A.ne 0 (A.p 0 - 1) (by omega) (by omega) he.symm
  have hc : A.c ≠ E.o := by
    have := yo 1 0 (by have := hP 1; omega) (Or.inl (by decide)); rwa [A.y0] at this
  have free : ∀ a, a ≠ 0 → ∀ j, j < A.p a → t ∣ v (A.y a (A.p a - 1 - j)) - (1 + j) * v (A.y a (A.p a - 1)) := by
    intro a ha
    have h2 := hP a
    have h := A.lin t v a (v (A.y a (A.p a - 1))) 1 (by omega) (by simp) (by
      have h3 := hv (A.y a (A.p a - 1)) (yo a _ (by omega) (Or.inl ha))
      rw [A.row_end a _ (by omega) (by omega)] at h3
      have e1 : A.p a - 1 - 1 = A.p a - 2 := by omega
      rw [e1] at h3
      have h4 := (dvd_neg).mpr h3
      have h5 : -(2 * v (A.y a (A.p a - 1)) - v (A.y a (A.p a - 2))) = v (A.y a (A.p a - 2)) - ((1 : ℕ) + 1) * v (A.y a (A.p a - 1)) := by push_cast; ring
      rwa [h5] at h4) (fun k h3 h4 => hv _ (yo a k (by omega) (Or.inl ha)))
    simpa using h
  have zero : ∀ j, j < A.p 0 → t ∣ v (A.y 0 (A.p 0 - 1 - j)) - j * v (A.y 0 (A.p 0 - 2)) := by
    have h2 := hP 0
    have h := A.lin t v 0 (v (A.y 0 (A.p 0 - 2))) 0 (by omega) (by simpa [← A.ho] using ho) (by simp)
      (fun k h3 h4 => hv _ (yo 0 k (by omega) (Or.inr h4)))
    simpa using h
  have hcc := hv A.c hc
  rw [A.row_c] at hcc
  have c0 := zero (A.p 0 - 1) (by omega)
  have c0' := zero (A.p 0 - 2) (by omega)
  have c1 := free 1 (by decide) (A.p 1 - 1) (by omega)
  have c1' := free 1 (by decide) (A.p 1 - 2) (by omega)
  have c2 := free 2 (by decide) (A.p 2 - 1) (by omega)
  have c2' := free 2 (by decide) (A.p 2 - 2) (by omega)
  have ee : ∀ a, A.p a - 1 - (A.p a - 1) = 0 ∧ A.p a - 1 - (A.p a - 2) = 1 := fun a => by have := hP a; omega
  rw [(ee _).1, A.y0] at c0 c1 c2
  rw [(ee _).2] at c0' c1' c2'
  have key : t ∣ v (A.y 0 (A.p 0 - 2)) ∧ t ∣ v (A.y 1 (A.p 1 - 1)) ∧ t ∣ v (A.y 2 (A.p 2 - 1)) ∧ t ∣ v A.c := by
    generalize v (A.y 0 (A.p 0 - 2)) = e0 at *
    generalize v (A.y 1 (A.p 1 - 1)) = e1 at *
    generalize v (A.y 2 (A.p 2 - 1)) = e2 at *
    generalize v A.c = x at *
    generalize v (A.y 0 1) = x0 at *
    generalize v (A.y 1 1) = x1 at *
    generalize v (A.y 2 1) = x2 at *
    have fin : ∀ (x e0 e1 e2 a b c : ℤ), t ∣ x → a ∈ ({2, 3, 5} : Finset ℤ) → b ∈ ({3, 4} : Finset ℤ) → c ∈ ({2, 3} : Finset ℤ) →
        t ∣ x - a * e0 → t ∣ x - b * e1 → t ∣ x - c * e2 → t ∣ e0 ∧ t ∣ e1 ∧ t ∣ e2 ∧ t ∣ x := by
      intro x e0 e1 e2 a b c hx ha hb hc h0 h1 h2
      have k : ∀ e a : ℤ, a ∈ ({2, 3, 4, 5} : Finset ℤ) → t ∣ x - a * e → t ∣ e := by
        intro e a ha h
        have h3 := (dvd_sub_right hx).mp h
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        clear h h0 h1 h2 hx
        rcases ht with ⟨rfl, _⟩ | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;> omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      exact ⟨k e0 a (by simp; tauto) h0, k e1 b (by simp; tauto) h1, k e2 c (by simp; tauto) h2, hx⟩
    rcases A.sb with ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
    · have r0 : A.p 0 = 3 := by omega
      have r1 : A.p 1 = 3 := by omega
      have r2 : A.p 2 = 3 := by omega
      rw [r0] at c0 c0'; rw [r1] at c1 c1'; rw [r2] at c2 c2'
      push_cast at c0 c0' c1 c1' c2 c2'
      have hx : t ∣ x := by
        have h := dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (hcc.mul_left 6) (c0'.mul_left 6)) (c1'.mul_left 6)) (c2'.mul_left 6)) (c0.mul_left 3)) (c1.mul_left 4)) (c2.mul_left 4)
        ring_nf at h
        exact h
      clear hcc c0' c1' c2'
      norm_num at c0 c1 c2
      exact fin _ _ _ _ _ _ _ hx (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
    · have r0 : A.p 0 = 4 := by omega
      have r1 : A.p 1 = 4 := by omega
      have r2 : A.p 2 = 2 := by omega
      rw [r0] at c0 c0'; rw [r1] at c1 c1'; rw [r2] at c2 c2'
      push_cast at c0 c0' c1 c1' c2 c2'
      have hx : t ∣ x := by
        have h := dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (hcc.mul_left 12) (c0'.mul_left 12)) (c1'.mul_left 12)) (c2'.mul_left 12)) (c0.mul_left 8)) (c1.mul_left 9)) (c2.mul_left 6)
        ring_nf at h
        exact h
      clear hcc c0' c1' c2'
      norm_num at c0 c1 c2
      exact fin _ _ _ _ _ _ _ hx (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
    · have r0 : A.p 0 = 6 := by omega
      have r1 : A.p 1 = 3 := by omega
      have r2 : A.p 2 = 2 := by omega
      rw [r0] at c0 c0'; rw [r1] at c1 c1'; rw [r2] at c2 c2'
      push_cast at c0 c0' c1 c1' c2 c2'
      have hx : t ∣ x := by
        have h := dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (hcc.mul_left 30) (c0'.mul_left 30)) (c1'.mul_left 30)) (c2'.mul_left 30)) (c0.mul_left 24)) (c1.mul_left 20)) (c2.mul_left 15)
        ring_nf at h
        exact h
      clear hcc c0' c1' c2'
      norm_num at c0 c1 c2
      exact fin _ _ _ _ _ _ _ hx (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
  obtain ⟨k0, k1, k2, kc⟩ := key
  intro i
  by_cases h : i = A.c
  · rw [h]; exact kc
  obtain ⟨a, k, h1, h2, rfl⟩ := A.cover i h
  have e3 : A.p a - 1 - (A.p a - 1 - k) = k := by omega
  have fin3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases fin3 with rfl | rfl | rfl
  · have := zero (A.p 0 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k0.mul_left _)).mp this
  · have := free 1 (by decide) (A.p 1 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k1.mul_left _)).mp this
  · have := free 2 (by decide) (A.p 2 - 1 - k) (by omega)
    rw [e3] at this
    exact (dvd_sub_left (k2.mul_left _)).mp this

end L93Arms

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

/-- **A small functional of the coroot lattice is zero.** -/
theorem small_zero (h : SL M s Φ) {Y : B → ℤ} (hY : QV Φ Y) (hle : ∀ β ∈ Φ.R, val Y β ≤ 1) : Y = 0 := by
  -- the functional as a sum of coroots
  let P : ℕ → Prop := fun r => ∃ f : Fin r → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ Y = ∑ i, Φ.cor (f i)
  have hneg : ∀ β ∈ Φ.R, Φ.cor (-β) = - Φ.cor β := by
    intro β hβ
    rw [cor_expand m h (neg_mem Φ hβ), cor_expand m h hβ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp)
  have hadd : ∀ r r' (Z Z' : B → ℤ), (∃ f : Fin r → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ Z = ∑ i, Φ.cor (f i)) →
      (∃ f : Fin r' → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ Z' = ∑ i, Φ.cor (f i)) →
      ∃ f : Fin (r + r') → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ Z + Z' = ∑ i, Φ.cor (f i) := by
    rintro r r' Z Z' ⟨f, h1, rfl⟩ ⟨g, h2, rfl⟩
    refine ⟨Fin.append f g, fun i => ?_, by rw [Fin.sum_univ_add]; simp⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact h1 i
    · rw [Fin.append_right]; exact h2 i
  have hmul : ∀ β ∈ Φ.R, ∀ k : ℕ, ∃ r, ∃ f : Fin r → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ (k : ℤ) • Φ.cor β = ∑ i, Φ.cor (f i) := by
    intro β hβ k
    exact ⟨k, fun _ => β, fun _ => hβ, by simp⟩
  have hex : ∃ r, P r := by
    obtain ⟨n, hn⟩ := hY
    have h1 : ∀ S : Finset B, ∃ r, ∃ f : Fin r → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ ∑ i ∈ S, n i • Φ.cor (Pi.single i 1) = ∑ i, Φ.cor (f i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩
      | insert a S ha ih =>
        obtain ⟨r, hr⟩ := ih
        have h2 : ∃ r', ∃ f : Fin r' → B → ℤ, (∀ i, f i ∈ Φ.R) ∧ n a • Φ.cor (Pi.single a 1) = ∑ i, Φ.cor (f i) := by
          rcases le_total 0 (n a) with h3 | h3
          · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h3
            rw [hk]; exact hmul _ (Φ.simple_mem a) k
          · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr h3)
            have h4 : n a • Φ.cor (Pi.single a 1) = (k : ℤ) • Φ.cor (-(Pi.single a 1)) := by
              rw [hneg _ (Φ.simple_mem a), smul_neg, ← neg_smul, ← hk, neg_neg]
            rw [h4]; exact hmul _ (neg_mem Φ (Φ.simple_mem a)) k
        obtain ⟨r', hr'⟩ := h2
        exact ⟨r' + r, by rw [Finset.sum_insert ha]; exact hadd _ _ _ _ hr' hr⟩
    obtain ⟨r, f, h2, h3⟩ := h1 Finset.univ
    exact ⟨r, f, h2, by rw [hn, h3]⟩
  obtain ⟨f, hf, hs⟩ := Nat.find_spec hex
  have hmin : ∀ r, r < Nat.find hex → ¬ P r := fun r hr => Nat.find_min hex hr
  generalize Nat.find hex = r at f hf hs hmin
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hs]; simp
  exfalso
  let i₀ : Fin r := ⟨0, hr⟩
  have hpair : ∀ j, j ≠ i₀ → 0 ≤ val (Φ.cor (f j)) (f i₀) := by
    intro j hj
    by_contra hc
    push Not at hc
    have hcard : 2 ≤ r := by
      have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      omega
    have hsplit : Y = Φ.cor (f i₀) + (Φ.cor (f j) + ∑ i ∈ (Finset.univ.erase i₀).erase j, Φ.cor (f i)) := by
      rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
    set T := (Finset.univ.erase i₀).erase j with hT
    have hTc : T.card + 2 = r := by
      rw [hT, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    have hrest : ∃ g : Fin T.card → B → ℤ, (∀ i, g i ∈ Φ.R) ∧ ∑ i ∈ T, Φ.cor (f i) = ∑ i, Φ.cor (g i) := by
      refine ⟨fun i => f (T.equivFin.symm i).1, fun i => hf _, ?_⟩
      rw [← Finset.sum_coe_sort T (fun i => Φ.cor (f i))]
      exact (Equiv.sum_comp T.equivFin.symm (fun i : T => Φ.cor (f i.1))).symm
    by_cases h0 : f j + f i₀ = 0
    · refine hmin T.card (by omega) ?_
      obtain ⟨g, h1, h2⟩ := hrest
      refine ⟨g, h1, ?_⟩
      have h3 : f j = -(f i₀) := eq_neg_of_add_eq_zero_left h0
      rw [hsplit, h2, h3, hneg _ (hf i₀)]; simp
    · have h1 := pr_ge m h (hf j) (hf i₀) h0
      have h2 : val (Φ.cor (f j)) (f i₀) = -1 := by omega
      have h3 := Φ.refl_mem _ (hf j) _ (hf i₀)
      rw [h2, neg_one_smul, sub_neg_eq_add] at h3
      have h4 : Φ.cor (f i₀ + f j) = Φ.cor (f i₀) + Φ.cor (f j) := by
        rw [cor_expand m h h3, cor_expand m h (hf i₀), cor_expand m h (hf j), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, add_smul])
      refine hmin (1 + T.card) (by omega) ?_
      have h5 := hadd 1 T.card (Φ.cor (f i₀ + f j)) _ ⟨fun _ => f i₀ + f j, fun _ => h3, by simp⟩ hrest
      rw [h4, add_assoc, ← hsplit] at h5
      exact h5
  have h1 := hle _ (hf i₀)
  have h2 : val Y (f i₀) = ∑ i, val (Φ.cor (f i)) (f i₀) := by
    rw [hs]
    simp only [val, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Φ.cor_self _ (hf i₀)] at h2
  have h3 : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, val (Φ.cor (f i)) (f i₀) :=
    Finset.sum_nonneg (fun i hi => hpair i (Finset.ne_of_mem_erase hi))
  omega

variable {mk : B → ℕ}

/-- The coroot lattice and the extended diagram. -/
theorem qv_ext (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (n : B → ℤ) (j : B) :
    ∑ k, (ext m I h h2 hm hmp hmax).C (some j) k * (Option.elim k 0 n) = (∑ i, n i • Φ.cor (Pi.single i 1)) j := by
  rw [Fintype.sum_option]
  simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(ext m I h h2 hm hmp hmax).symm]
  change val (Φ.cor (Pi.single i 1)) (Pi.single j 1) * n i = _
  rw [val_single, mul_comm]

/-- Divide by `t` inside the coroot lattice. -/
theorem qv_div (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℤ)
    (ht : (t = 7 ∧ A.b = 0) ∨ t = 11 ∨ t = 13) (n : B → ℤ) (hn : ∀ j, t ∣ (∑ i, n i • Φ.cor (Pi.single i 1)) j) : ∀ i, t ∣ n i := by
  have h1 := A.ker t ht (fun k => Option.elim k 0 n) (dvd_zero _) (by
    rintro (_ | j) hj
    · exact absurd rfl hj
    · have := hn j
      rwa [← qv_ext m I h h2 hm hmp hmax n j] at this)
  exact fun i => h1 (some i)

theorem qv_sat (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℤ)
    (ht : (t = 7 ∧ A.b = 0) ∨ t = 11 ∨ t = 13) {Y : B → ℤ} (hY : QV Φ (t • Y)) : QV Φ Y := by
  obtain ⟨n, hn⟩ := hY
  have h1 := qv_div m I h h2 hm hmp hmax A t ht n (fun j => by rw [← hn]; exact Dvd.intro _ rfl)
  choose k hk using h1
  refine ⟨k, ?_⟩
  have h3 : t • Y = t • ∑ i, k i • Φ.cor (Pi.single i 1) := by
    rw [hn, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hk i, mul_smul])
  have ht0 : t ≠ 0 := by omega
  exact smul_right_injective _ ht0 h3

/-- Each point modulo `t` comes from the coroot lattice. -/
theorem qv_lift (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax)) (t : ℕ) [NeZero t]
    (ht : ((t : ℤ) = 7 ∧ A.b = 0) ∨ (t : ℤ) = 11 ∨ (t : ℤ) = 13) (y : B → ZMod t) : ∃ Y, QV Φ Y ∧ red t Y = y := by
  let F : (B → ZMod t) →+ (B → ZMod t) :=
    { toFun := fun n j => ∑ i, n i * ((Φ.cor (Pi.single i 1) j : ℤ) : ZMod t)
      map_zero' := by funext j; simp
      map_add' := fun a b => by funext j; simp [add_mul, Finset.sum_add_distrib] }
  have hF : ∀ n : B → ℤ, F (fun i => (n i : ZMod t)) = red t (∑ i, n i • Φ.cor (Pi.single i 1)) := by
    intro n; funext j
    simp only [F, red, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; rfl
  have hlift : ∀ n : B → ZMod t, (fun i => (((n i).val : ℤ) : ZMod t)) = n := by
    intro n; funext i; push_cast; rw [ZMod.natCast_val, ZMod.cast_id]
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    rw [← hlift n, hF] at hn
    have h1 := qv_div m I h h2 hm hmp hmax A t ht (fun i => ((n i).val : ℤ)) (fun j => by
      have := congrFun hn j
      simp only [red, Pi.zero_apply] at this
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at this)
    rw [← hlift n]; funext i
    rw [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact h1 i
  obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.mp hinj) y
  exact ⟨_, ⟨fun i => ((n i).val : ℤ), rfl⟩, by rw [← hF, hlift, hn]⟩

end
end L93Glue

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

/-- The zero set of the point: for `s = 1` the marks at least four; for `s = 0` the branch node and a first node of an arm with `q = 1`. -/
def Std.Shape (A : Std E) (R : I → Prop) : Prop :=
  (A.s = 1 ∧ ∀ i, R i ↔ 4 ≤ E.mu i) ∨ (A.s = 0 ∧ ∃ a, A.q a = 1 ∧ ∀ i, R i ↔ i = A.c ∨ i = A.y a 1)

theorem Std.mu_le (A : Std E) (i : I) : E.mu i ≤ E.mu A.c ∧ (E.mu i = E.mu A.c → i = A.c) ∧
    (E.mu A.c ≤ E.mu i + 1 → i ≠ A.c → ∃ a, A.q a = 1 ∧ i = A.y a 1) := by
  by_cases h : i = A.c
  · subst h; exact ⟨le_rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
  · obtain ⟨a, k, h1, h2, rfl⟩ := A.cover i h
    have h3 := A.mark a k h2
    have h4 := A.hq a
    have h5 : (1 : ℤ) ≤ k := by exact_mod_cast h1
    have h6 : A.q a ≤ k * A.q a := by nlinarith
    have h7 : (k : ℤ) ≤ k * A.q a := by nlinarith
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨a, by omega, ?_⟩⟩
    have : k = 1 := by omega
    rw [this]

/-- **One point only.** -/
theorem Std.pick (A : Std E) (Z : I → ℤ) (h0 : ∀ i, 0 ≤ Z i) (hs : ∑ i, E.mu i * Z i = 7 + 4 * A.b)
    (hc : 5 + A.b ≤ (Finset.univ.filter (fun i => Z i ≠ 0)).card + A.s) :
    A.Shape (fun i => Z i = 0) ∧ ∀ i, Z i = 0 ∨ Z i = 1 := by
  set S := Finset.univ.filter (fun i => Z i ≠ 0) with hS
  set R := Finset.univ.filter (fun i => Z i = 0) with hR
  have hcard : S.card + R.card = 7 + A.s + A.b := by
    rw [← A.card, ← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => Z i = 0)
  have hsum : ∑ i ∈ R, E.mu i + ∑ i ∈ S, E.mu i = ∑ i, E.mu i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i = 0) _
  have hS1 : ∑ i ∈ S, E.mu i * Z i = 7 + 4 * A.b := by
    rw [← hs, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · rfl
    · rw [not_not.mp h, mul_zero]
  have hge : ∀ i ∈ S, E.mu i ≤ E.mu i * Z i := by
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := h0 i
    have h3 := E.pos i
    nlinarith [show (1 : ℤ) ≤ Z i by omega]
  have hSle : ∑ i ∈ S, E.mu i ≤ 7 + 4 * A.b := by rw [← hS1]; exact Finset.sum_le_sum hge
  obtain ⟨_, _, _, htot⟩ := A.deficits
  have hsb := A.hsb; have hb := A.hb; have hM := A.M
  have fin : ∑ i ∈ R, E.mu i ≤ ∑ i, E.mu i - (7 + 4 * A.b) → ∀ i, Z i = 0 ∨ Z i = 1 := by
    intro h i
    by_cases hz : Z i = 0
    · exact Or.inl hz
    · right
      have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
      have h1 : ∑ i ∈ S, E.mu i = ∑ i ∈ S, E.mu i * Z i := by rw [hS1]; omega
      have h2 := (Finset.sum_eq_sum_iff_of_le hge).mp h1 i hi
      have h3 := E.pos i
      have h4 : E.mu i * (Z i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5 <;> omega
  have mR : ∀ i, i ∈ R ↔ Z i = 0 := fun i => by simp [hR]
  have hs01 : A.s = 0 ∨ A.s = 1 := by omega
  rcases hs01 with h | h
  · have hRc : R.card ≤ 2 := by omega
    have htot' : 2 * E.mu A.c - 1 ≤ ∑ i ∈ R, E.mu i := by
      rcases A.sb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at htot hM <;> rw [h2] at hSle <;> norm_num at htot hM hSle <;> omega
    have hcR : A.c ∈ R := by
      by_contra hc
      have h1 : ∑ i ∈ R, E.mu i ≤ ∑ _i ∈ R, (E.mu A.c - 1) := Finset.sum_le_sum (fun i hi => by
        have h2 := (A.mu_le i).1
        have h3 := (A.mu_le i).2.1
        have h4 : E.mu i ≠ E.mu A.c := fun he => hc (by rw [← h3 he]; exact hi)
        omega)
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (R.card : ℤ) ≤ 2 := by exact_mod_cast hRc
      have h3 : (0 : ℤ) ≤ E.mu A.c - 1 := by have := E.pos A.c; omega
      nlinarith
    rw [← Finset.add_sum_erase _ _ hcR] at htot'
    have h1 : (R.erase A.c).card ≤ 1 := by rw [Finset.card_erase_of_mem hcR]; omega
    have h2 : (R.erase A.c).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      rw [hn, Finset.sum_empty] at htot'; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm h1 h2.card_pos)
    rw [hx, Finset.sum_singleton] at htot'
    have hxc : x ≠ A.c := Finset.ne_of_mem_erase (by rw [hx]; exact Finset.mem_singleton_self x : x ∈ R.erase A.c)
    obtain ⟨a, ha, hxa⟩ := (A.mu_le x).2.2 (by omega) hxc
    refine ⟨Or.inr ⟨h, a, ha, fun i => ?_⟩, fin ?_⟩
    · change Z i = 0 ↔ _
      rw [← mR, ← Finset.insert_erase hcR, hx, Finset.mem_insert, Finset.mem_singleton, hxa]
    · rw [← Finset.add_sum_erase _ _ hcR, hx, Finset.sum_singleton]
      have h3 := (A.mu_le x).1
      have h4 : E.mu x ≠ E.mu A.c := fun he => hxc ((A.mu_le x).2.1 he)
      rcases A.sb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at htot hM <;> rw [h2] <;> norm_num at htot hM ⊢ <;> omega
  · have hb1 : A.b = 1 := by omega
    rw [h, hb1] at htot hcard; rw [hb1] at hSle hc; rw [h] at hc
    norm_num at htot hSle
    have h3 := A.sum_mu (fun x => max (x - 3) 0)
    have e0 : A.p 0 = 6 := by have := A.p0; omega
    have e1 : A.p 1 = 3 := by have := A.p1; omega
    have e2 : A.p 2 = 2 := by have := A.p2; omega
    rw [A.M, A.q0, A.q1, A.q2, e0, e1, e2, h, hb1] at h3
    have h3' : ∑ i, max (E.mu i - 3) 0 = 7 := by rw [h3]; decide
    have h4 : ∑ i ∈ R, (E.mu i - 3) ≤ ∑ i ∈ R, max (E.mu i - 3) 0 := Finset.sum_le_sum (fun i _ => le_max_left _ _)
    have h5 : ∑ i ∈ R, max (E.mu i - 3) 0 + ∑ i ∈ S, max (E.mu i - 3) 0 = 7 := by
      rw [← h3']; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i = 0) _
    have h6 : 0 ≤ ∑ i ∈ S, max (E.mu i - 3) 0 := Finset.sum_nonneg (fun i _ => le_max_right _ _)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h4
    have h7 : (R.card : ℤ) ≤ 4 := by exact_mod_cast (show R.card ≤ 4 by omega)
    have h8 : ∑ i ∈ S, max (E.mu i - 3) 0 = 0 := by omega
    have h9 : ∑ i ∈ R, max (E.mu i - 3) 0 = ∑ i ∈ R, (E.mu i - 3) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; omega
    refine ⟨Or.inl ⟨h, fun i => ?_⟩, fin (by rw [hb1]; push_cast; omega)⟩
    constructor
    · intro hi
      have hi' := (mR i).mpr hi
      have h10 := (Finset.sum_eq_sum_iff_of_le (fun i _ => le_max_left (E.mu i - 3) 0)).mp h9.symm i hi'
      -- a mark equal to three in the set would leave too few
      by_contra hc'
      have h11 : 0 ≤ E.mu i - 3 := by rw [h10]; exact le_max_right _ _
      have h12 : E.mu i - 3 = 0 := by omega
      have h13 : ∑ j ∈ R.erase i, max (E.mu j - 3) 0 = 7 := by
        have := Finset.add_sum_erase R (fun j => max (E.mu j - 3) 0) hi'
        beta_reduce at this
        rw [h12, max_self, zero_add] at this
        omega
      have h14 := A.sum_mu (fun x => if 4 ≤ x then 1 else 0)
      rw [A.M, A.q0, A.q1, A.q2, e0, e1, e2, h, hb1] at h14
      have h15 : ∑ i, (if 4 ≤ E.mu i then (1 : ℤ) else 0) = 4 := by rw [h14]; decide
      have h16 : ∑ j ∈ S, (if 4 ≤ E.mu j then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have h17 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (E.mu j - 3) 0)).mp h8 j hj
        have : E.mu j - 3 ≤ 0 := by rw [← h17]; exact le_max_left _ _
        rw [ite_eq_right (by omega)]
      have h18 : ∑ j ∈ R, (if 4 ≤ E.mu j then (1 : ℤ) else 0) + ∑ j ∈ S, (if 4 ≤ E.mu j then (1 : ℤ) else 0) = 4 :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i = 0) (fun j => if 4 ≤ E.mu j then (1 : ℤ) else 0)).trans h15
      rw [h16, add_zero, ← Finset.add_sum_erase _ _ hi', ite_eq_right hc', zero_add] at h18
      have h19 : ∑ j ∈ R.erase i, (if 4 ≤ E.mu j then (1 : ℤ) else 0) ≤ ∑ _j ∈ R.erase i, (1 : ℤ) :=
        Finset.sum_le_sum (fun j _ => by split_ifs <;> norm_num)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, h18, Finset.card_erase_of_mem hi'] at h19
      omega
    · intro hi
      by_contra hz
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩
      have h17 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (E.mu j - 3) 0)).mp h8 i hiS
      have : E.mu i - 3 ≤ 0 := by rw [← h17]; exact le_max_left _ _
      omega

/-- The class function of the coroot lattice for `s = 0`. -/
noncomputable def Std.u (A : Std E) (i : I) : ℤ := by
  classical
  exact if ∃ k, k < A.p 0 ∧ A.y 0 k = i then E.mu A.c - E.mu i else if ∃ k, k < A.p 1 ∧ A.y 1 k = i then E.mu i - E.mu A.c else 0

theorem Std.u_val (A : Std E) (h : A.s = 0) : (∀ k, k < A.p 0 → A.u (A.y 0 k) = k) ∧ (∀ k, k < A.p 1 → A.u (A.y 1 k) = -k) ∧
    ∀ k, k < A.p 2 → A.u (A.y 2 k) = 0 := by
  have hq1 : A.q 1 = 1 := by rw [A.q1, h]; norm_num
  have dis : ∀ a b k l, a ≠ b → k < A.p a → l < A.p b → A.y a k = A.y b l → k = 0 ∧ l = 0 := by
    intro a b k l hab hk hl he
    by_cases h1 : 1 ≤ k
    · by_cases h2 : 1 ≤ l
      · exact absurd (A.inj a k b l h1 hk h2 hl he).1 hab
      · have : l = 0 := by omega
        rw [this, A.y0] at he; exact absurd he (A.ne a k h1 hk)
    · have h3 : k = 0 := by omega
      by_cases h2 : 1 ≤ l
      · rw [h3, A.y0] at he; exact absurd he.symm (A.ne b l h2 hl)
      · omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Std.u, ite_eq_left ⟨k, hk, rfl⟩, A.mark 0 k hk, A.q0]; ring
  · by_cases h1 : ∃ l, l < A.p 0 ∧ A.y 0 l = A.y 1 k
    · rw [Std.u, ite_eq_left h1]
      obtain ⟨l, h2, h3⟩ := h1
      obtain ⟨h4, h5⟩ := dis 0 1 l k (by decide) h2 hk h3
      rw [h5, A.y0]; simp
    · rw [Std.u, ite_eq_right h1, ite_eq_left ⟨k, hk, rfl⟩, A.mark 1 k hk, hq1]; ring
  · by_cases h1 : ∃ l, l < A.p 0 ∧ A.y 0 l = A.y 2 k
    · rw [Std.u, ite_eq_left h1]
      obtain ⟨l, h2, h3⟩ := h1
      obtain ⟨h4, h5⟩ := dis 0 2 l k (by decide) h2 hk h3
      rw [h5, A.y0]; simp
    · rw [Std.u, ite_eq_right h1]
      by_cases h6 : ∃ l, l < A.p 1 ∧ A.y 1 l = A.y 2 k
      · rw [ite_eq_left h6]
        obtain ⟨l, h2, h3⟩ := h6
        obtain ⟨h4, h5⟩ := dis 1 2 l k (by decide) h2 hk h3
        rw [h5, A.y0]; simp
      · rw [ite_eq_right h6]

theorem Std.u_harm (A : Std E) (h : A.s = 0) (i : I) : E.mu A.c ∣ ∑ j, E.C i j * A.u j := by
  obtain ⟨u0, u1, u2⟩ := A.u_val h
  have hP := A.hp
  have hq1 : A.q 1 = 1 := by rw [A.q1, h]; norm_num
  have e0 : (A.p 0 : ℤ) = E.mu A.c := by have := A.end_ 0; rwa [A.q0, mul_one] at this
  have e1 : (A.p 1 : ℤ) = E.mu A.c := by have := A.end_ 1; rwa [hq1, mul_one] at this
  have uc : A.u A.c = 0 := by have := u0 0 (by have := hP 0; omega); rw [A.y0] at this; simpa using this
  by_cases hi : i = A.c
  · rw [hi, A.row_c, uc, u0 1 (by have := hP 0; omega), u1 1 (by have := hP 1; omega), u2 1 (by have := hP 2; omega)]; norm_num
  obtain ⟨a, k, h1, h2, rfl⟩ := A.cover i hi
  have fin3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  by_cases h3 : k + 1 < A.p a
  · rw [A.row_y a k h1 h3]
    rcases fin3 with rfl | rfl | rfl
    · rw [u0 _ h2, u0 _ (by omega), u0 _ h3, Nat.cast_sub h1]; push_cast; ring_nf; exact dvd_zero _
    · rw [u1 _ h2, u1 _ (by omega), u1 _ h3, Nat.cast_sub h1]; push_cast; ring_nf; exact dvd_zero _
    · rw [u2 _ h2, u2 _ (by omega), u2 _ h3]; norm_num
  · have h4 : k + 1 = A.p a := by omega
    rw [A.row_end a k h1 h4]
    rcases fin3 with rfl | rfl | rfl
    · rw [u0 _ h2, u0 _ (by omega), Nat.cast_sub h1, ← e0, ← h4]; push_cast; ring_nf; exact dvd_rfl
    · rw [u1 _ h2, u1 _ (by omega), Nat.cast_sub h1, ← e1, ← h4]; push_cast
      exact ⟨-1, by ring⟩
    · rw [u2 _ h2, u2 _ (by omega)]; norm_num

/-- Two shapes with the same class are equal. -/
theorem Std.shape_eq (A : Std E) {Z Z' : I → ℤ} (h : A.Shape (fun i => Z i = 0)) (h' : A.Shape (fun i => Z' i = 0))
    (hz : ∀ i, Z i = 0 ∨ Z i = 1) (hz' : ∀ i, Z' i = 0 ∨ Z' i = 1)
    (hd : A.s = 0 → E.mu A.c ∣ ∑ i, Z i * A.u i - ∑ i, Z' i * A.u i) : Z = Z' := by
  have fin : (∀ i, Z i = 0 ↔ Z' i = 0) → Z = Z' := by
    intro hi; funext i
    rcases hz i with h1 | h1 <;> rcases hz' i with h2 | h2
    · rw [h1, h2]
    · have := (hi i).mp h1; omega
    · have := (hi i).mpr h2; omega
    · rw [h1, h2]
  rcases h with ⟨h1, h2⟩ | ⟨h1, a, h2, h3⟩
  · rcases h' with ⟨_, h4⟩ | ⟨h4, _⟩
    · exact fin (fun i => (h2 i).trans (h4 i).symm)
    · omega
  · rcases h' with ⟨h4, _⟩ | ⟨_, a', h4, h5⟩
    · omega
    have hP := A.hp
    have ev : ∀ (Z : I → ℤ) a, (∀ i, Z i = 0 ∨ Z i = 1) → (∀ i, Z i = 0 ↔ i = A.c ∨ i = A.y a 1) →
        ∑ i, Z i * A.u i = ∑ i, A.u i - A.u A.c - A.u (A.y a 1) := by
      intro Z a hz h3
      have hne : A.y a 1 ≠ A.c := A.ne a 1 le_rfl (by have := hP a; omega)
      have e1 : ∀ i, Z i * A.u i = A.u i - (if i = A.c then A.u A.c else 0) - (if i = A.y a 1 then A.u (A.y a 1) else 0) := by
        intro i
        by_cases h6 : i = A.c
        · subst h6; rw [(h3 A.c).mpr (Or.inl rfl)]; simp [hne.symm]
        · by_cases h7 : i = A.y a 1
          · subst h7; rw [(h3 (A.y a 1)).mpr (Or.inr rfl)]; simp [h6]
          · have : Z i = 1 := (hz i).resolve_left (fun h8 => by rcases (h3 i).mp h8 with h9 | h9; exacts [h6 h9, h7 h9])
            rw [this]; simp [h6, h7]
      simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h6 := hd h1
    rw [ev Z a hz h3, ev Z' a' hz' h5] at h6
    have h7 : E.mu A.c ∣ A.u (A.y a' 1) - A.u (A.y a 1) := by
      have e : ∑ i, A.u i - A.u A.c - A.u (A.y a 1) - (∑ i, A.u i - A.u A.c - A.u (A.y a' 1)) = A.u (A.y a' 1) - A.u (A.y a 1) := by ring
      rwa [e] at h6
    obtain ⟨u0, u1, u2⟩ := A.u_val h1
    have v0 := u0 1 (by have := hP 0; omega)
    have v1 := u1 1 (by have := hP 1; omega)
    have v2 := u2 1 (by have := hP 2; omega)
    have hM : 3 ≤ E.mu A.c := by have := A.M; omega
    have haa : a = a' := by
      have f3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
      have small : ∀ x : ℤ, E.mu A.c ∣ x → -3 < x → x < 3 → x = 0 := fun x h1 h2 h3 =>
        Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      rcases f3 a with rfl | rfl | rfl <;> rcases f3 a' with rfl | rfl | rfl <;> first
        | rfl
        | (exfalso; simp only [v0, v1, v2] at h7; have := small _ h7 (by norm_num) (by norm_num); norm_num at this)
    subst haa
    exact fin (fun i => (h3 i).trans (h5 i).symm)

/-- The extra node is not in the zero set. -/
theorem Std.shape_o (A : Std E) {R : I → Prop} (h : A.Shape R) : ¬ R E.o := by
  rcases h with ⟨_, h2⟩ | ⟨h1, a, h2, h3⟩
  · rw [h2, E.mu_o]; norm_num
  · rw [h3]
    have hM : 3 ≤ E.mu A.c := by have := A.M; omega
    have h4 := A.end_ a
    have h5 := A.mark a 1 (by have := A.hp a; omega)
    rintro (h6 | h6)
    · have := E.mu_o; rw [h6] at this; omega
    · have := E.mu_o; rw [h6, h5, h2] at this; push_cast at this; omega

end L93Arms

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

variable (cs) in
/-- The stabilizer of a flat as a set. -/
def Stab (X : 𝒮) : Subgroup W where
  carrier := {w | X.map (σ w) = X}
  one_mem' := by
    change X.map _ = X
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [F16.Glue.geometricRepresentation_one_apply]; exact hy
    · intro hx; exact ⟨x, hx, F16.Glue.geometricRepresentation_one_apply cs x⟩
  mul_mem' := by
    intro a b (ha : X.map _ = X) (hb : X.map _ = X)
    change X.map _ = X
    conv_rhs => rw [← ha, ← hb]
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨σ b y, ⟨y, hy, rfl⟩, (F16.Glue.geometricRepresentation_mul_apply cs a b y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, F16.Glue.geometricRepresentation_mul_apply cs a b y⟩
  inv_mem' := by
    intro a (ha : X.map _ = X)
    change X.map _ = X
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ha] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [F16.Glue.geometricRepresentation_inv_apply_apply]; exact hz
    · intro hx
      exact ⟨σ a x, by rw [← ha]; exact ⟨x, hx, rfl⟩, F16.Glue.geometricRepresentation_inv_apply_apply cs a x⟩

theorem mem_Stab {X : 𝒮} {w : W} : w ∈ Stab cs X ↔ X.map (σ w) = X := Iff.rfl

theorem map_inj (w : W) {X Y : 𝒮} (h : X.map (σ w) = Y.map (σ w)) : X = Y := by
  have hi : Function.Injective (σ w) := fun x y hxy => by
    have := congrArg (σ w⁻¹) hxy
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
  exact Submodule.map_injective_of_injective hi h

theorem eq_of_simple (cs : CoxeterSystem M W) {x y : B →₀ ℝ} (h : ∀ i, Bf (α i) x = Bf (α i) y) : x = y := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (x - y) (sub_ne_zero.mpr hne)
  have h2 : ∀ v : B →₀ ℝ, Bf v (x - y) = 0 := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single i a =>
      have h3 : (Finsupp.single i a : B →₀ ℝ) = a • α i := by simp [F16.simpleRoot]
      rw [h3, map_smul, LinearMap.smul_apply, map_sub, h, sub_self, smul_zero]
  exact h1.ne' (h2 _)

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)

/-- The points with flat `X`. -/
def Pt (cs : CoxeterSystem M W) (s : B → ℝ) (Φ : Datum B) (t : ℕ) (X : 𝒮) : Type := {y : B → ZMod t // mf cs s Φ t y = X}

noncomputable def ptAct (t : ℕ) (X : 𝒮) : MulAction (Stab cs X) (Pt cs s Φ t X) where
  smul w y := ⟨tw m t (w : W)⁻¹ y.1, by
    have h1 := mf_tw m t (w : W)⁻¹ y.1
    rw [y.2] at h1
    have h2 : X.map (σ (w : W)⁻¹) = X := (Stab cs X).inv_mem w.2
    exact map_inj _ (h1.trans h2.symm)⟩
  one_smul y := by
    apply Subtype.ext
    change tw m t ((1 : W))⁻¹ y.1 = y.1
    rw [inv_one, tw_one]
  mul_smul a b y := by
    apply Subtype.ext
    change tw m t ((a : W) * (b : W))⁻¹ y.1 = tw m t (a : W)⁻¹ (tw m t (b : W)⁻¹ y.1)
    rw [mul_inv_rev, tw_mul]

/-- **Orbit count.** If each point has `k` stabilizing elements, then `k` times the number of points is the number of orbits times the
order of the stabilizer of the flat. -/
theorem orbit_count (t : ℕ) [NeZero t] (X : 𝒮) (k : ℕ)
    (hk : ∀ y : B → ZMod t, mf cs s Φ t y = X → Nat.card {w : W // tw m t w y = y} = k) :
    ∃ r : ℕ, (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card * k = r * Nat.card (Stab cs X) ∧
      ((∀ y y' : B → ZMod t, mf cs s Φ t y = X → mf cs s Φ t y' = X → ∃ w : W, tw m t w y = y') →
        (∃ y : B → ZMod t, mf cs s Φ t y = X) → r = 1) := by
  letI := ptAct m t X
  letI : Fintype (Pt cs s Φ t X) := by unfold Pt; infer_instance
  letI : Fintype (Stab cs X) := Fintype.ofFinite _
  have hst : ∀ y : Pt cs s Φ t X, Fintype.card (MulAction.stabilizer (Stab cs X) y) = k := by
    intro y
    rw [← hk y.1 y.2, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun w => ⟨((w.1 : Stab cs X) : W)⁻¹, congrArg Subtype.val w.2⟩, fun w => ⟨⟨(w.1)⁻¹, ?_⟩, ?_⟩, fun w => ?_, fun w => ?_⟩
    · apply (Stab cs X).inv_mem
      have h1 := mf_tw m t w.1 y.1
      rw [w.2, y.2] at h1; exact h1
    · apply Subtype.ext
      change tw m t ((w.1)⁻¹)⁻¹ y.1 = y.1
      rw [inv_inv]; exact w.2
    · apply Subtype.ext; apply Subtype.ext
      change (((w.1 : Stab cs X) : W)⁻¹)⁻¹ = _
      rw [inv_inv]
    · apply Subtype.ext
      change ((w.1)⁻¹)⁻¹ = _
      rw [inv_inv]
  have hc : (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card = Fintype.card (Pt cs s Φ t X) := by
    rw [← Nat.card_eq_fintype_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; rfl
  letI : Fintype (Quotient (MulAction.orbitRel (Stab cs X) (Pt cs s Φ t X))) := Fintype.ofFinite _
  refine ⟨Fintype.card (Quotient (MulAction.orbitRel (Stab cs X) (Pt cs s Φ t X))), ?_, ?_⟩
  · have h1 := Nat.card_congr (MulAction.selfEquivSigmaOrbits (Stab cs X) (Pt cs s Φ t X))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma] at h1
    rw [hc, h1, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun ω _ => ?_)]
    · rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    · have h2 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Stab cs X) (Quotient.out ω)
      rw [hst] at h2
      rw [Nat.card_eq_fintype_card, ← h2]
  · rintro htr ⟨y₀, hy₀⟩
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ ⟨y₀, hy₀⟩, fun q => ?_⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    obtain ⟨w, hw⟩ := htr y₀ y.1 hy₀ y.2
    have h1 := mf_tw m t w y₀
    rw [hw, y.2, hy₀] at h1
    refine ⟨⟨w⁻¹, (Stab cs X).inv_mem h1⟩, ?_⟩
    apply Subtype.ext
    change tw m t ((w)⁻¹)⁻¹ y₀ = y.1
    rw [inv_inv]; exact hw

/-- The elements that fix a dominant functional fix its standard flat, and conversely. -/
theorem fix_dom {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i) (w : W) :
    fw m w Y = Y ↔ ∀ x ∈ Λ (Finset.univ.filter (fun i => Y i ≠ 0)), σ w x = x := by
  obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun i => (Y i : ℝ) / s i)
  have hval : ∀ d : B → ℤ, Bf (sv s d) p = (val Y d : ℝ) := by
    intro d
    rw [sv, map_sum, LinearMap.sum_apply, val_lin]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, LinearMap.smul_apply, hp, smul_eq_mul]
    have := (m.pos i).ne'
    field_simp
  have h0 : {i | Bf (α i) p = 0} = {i | i ∉ Finset.univ.filter (fun i => Y i ≠ 0)} := by
    ext i
    have := (m.pos i).ne'
    simp [hp, this]
  have hpos : ∀ i, 0 ≤ Bf (α i) p := fun i => by
    rw [hp]; exact div_nonneg (by exact_mod_cast hY i) (m.pos i).le
  have hst := (HXP2CFACEAux.stab cs p hpos).2
  have key : fw m w Y = Y ↔ σ w⁻¹ p = p := by
    constructor
    · intro h
      apply eq_of_simple cs
      intro i
      have h1 : Bf (sv s (Pi.single i 1)) (σ w⁻¹ p) = Bf (sv s (Pi.single i 1)) p := by
        rw [← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply, ← sv_ac m, hval, hval,
          ← val_fw, h]
      rw [sv_single, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at h1
      exact smul_right_injective ℝ (m.pos i).ne' h1
    · intro h
      funext i
      have h1 : (val Y (ac m w (Pi.single i 1)) : ℝ) = val Y (Pi.single i 1) := by
        rw [← hval, ← hval, sv_ac, ← F16.Glue.geometricForm_geometricRepresentation cs w⁻¹, F16.Glue.geometricRepresentation_inv_apply_apply, h]
      have h2 : val Y (ac m w (Pi.single i 1)) = val Y (Pi.single i 1) := by exact_mod_cast h1
      rw [val_single] at h2; exact h2
  rw [key, hst, h0]
  have hstd : ∀ v : W, v ∈ F16.parabolic cs {i | i ∉ Finset.univ.filter (fun i => Y i ≠ 0)} →
      ∀ x ∈ Λ (Finset.univ.filter (fun i => Y i ≠ 0)), σ v x = x := by
    intro v hv
    have hle : F16.parabolic cs {i | i ∉ Finset.univ.filter (fun i => Y i ≠ 0)} ≤
        HXP2CFACEAux.fixer cs (Λ (Finset.univ.filter (fun i => Y i ≠ 0)) : Set (B →₀ ℝ)) := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi x hx
      rw [F16.Glue.geometricRepresentation_simple_apply, (HXP2CFACEAux.mem_YU cs _ x).mp hx i hi]
      simp
    exact hle hv
  constructor
  · intro h x hx
    have h1 := hstd _ h x hx
    conv_lhs => rw [← h1]
    exact F16.Glue.geometricRepresentation_apply_inv_apply cs w x
  · intro h
    rw [← h0, ← hst]
    have hpm : p ∈ Λ (Finset.univ.filter (fun i => Y i ≠ 0)) := by
      rw [HXP2CFACEAux.mem_YU]
      intro i hi
      have : i ∈ {i | Bf (α i) p = 0} := by rw [h0]; exact hi
      exact this
    have h1 := h p hpm
    conv_lhs => rw [← h1]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs w p

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- The affine coordinates: the extra node carries `t - sum of marks times values`. -/
def aff (mk : B → ℕ) (t : ℤ) (Y : B → ℤ) : Option B → ℤ
  | none => t - ∑ i, (mk i : ℤ) * Y i
  | some i => Y i

/-- The support. -/
def supp (Y : B → ℤ) : Finset B := Finset.univ.filter (fun i => Y i ≠ 0)

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

omit [DecidableEq B] in
theorem red_eq {t : ℕ} {Y Z : B → ℤ} (h : red t Y = red t Z) (d : B → ℤ) : (t : ℤ) ∣ val Y d - val Z d := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← zv_red, ← zv_red, h, sub_self]

include m in
theorem tw_red (t : ℕ) (w : W) (Y : B → ℤ) : tw m t w (red t Y) = red t (fw m w Y) := by
  funext i
  change zv t (red t Y) _ = _
  rw [zv_red]; rfl

include I h h2 hmp hmax A in
/-- The stabilizer of a point below the wall is the stabilizer of the functional. -/
theorem free_std {t : ℕ} (ht0 : 0 < t) (ht : ((t : ℤ) = 7 ∧ A.b = 0) ∨ (t : ℤ) = 11 ∨ (t : ℤ) = 13) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i)
    (hlt : ∑ i, (mk i : ℤ) * Y i < t) (w : W) : tw m t w (red t Y) = red t Y ↔ fw m w Y = Y := by
  constructor
  · intro hw
    rw [tw_red] at hw
    have h1 : ∀ i, (t : ℤ) ∣ (fw m w Y - Y) i := by
      intro i
      have := red_eq hw (Pi.single i 1)
      rwa [val_single, val_single] at this
    choose l hl using h1
    have hle : fw m w Y - Y = (t : ℤ) • l := by funext i; rw [hl i]; rfl
    have hq : QV Φ l := qv_sat m I h h2 hm hmp hmax A t ht (by rw [← hle]; exact fw_sub m w Y)
    have habs : ∀ β ∈ Φ.R, -(t : ℤ) < val Y β ∧ val Y β < t := by
      have key : ∀ β ∈ Φ.R, (∀ i, 0 ≤ β i) → 0 ≤ val Y β ∧ val Y β < t := by
        intro β hβ hp
        refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i)), lt_of_le_of_lt ?_ hlt⟩
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax β hβ i) (hY i))
      intro β hβ
      rcases Φ.sign β hβ with hp | hn
      · have := key β hβ hp; omega
      · have := key (-β) (neg_mem Φ hβ) (fun i => by simp only [Pi.neg_apply]; linarith [hn i])
        rw [val_neg] at this; omega
    have hz := small_zero m h hq (fun β hβ => by
      have h3 : val (fw m w Y - Y) β = t * val l β := by
        rw [hle]; simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have h4 : val (fw m w Y - Y) β = val (fw m w Y) β - val Y β := by
        simp only [val, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [h4, val_fw] at h3
      have h5 := habs _ (ac_root m w hβ)
      have h6 := habs β hβ
      by_contra hc
      have h7 : (2 : ℤ) ≤ val l β := by omega
      nlinarith)
    rw [hz, smul_zero, sub_eq_zero] at hle
    exact hle
  · intro hw; rw [tw_red, hw]

omit [DecidableEq B] in
theorem aff_sum (t : ℤ) (Y : B → ℤ) (g : Option B → ℤ) : ∑ k, aff mk t Y k * g k = (t - ∑ i, (mk i : ℤ) * Y i) * g none + ∑ i, Y i * g (some i) := by
  rw [Fintype.sum_option]; rfl

/-- The class of a coroot lattice point. -/
theorem qv_class (hs : A.s = 0) (t : ℤ) {Y : B → ℤ} (hY : QV Φ Y) :
    (ext m I h h2 hm hmp hmax).mu A.c ∣ ∑ k, aff mk t Y k * A.u k - t * A.u none := by
  obtain ⟨n, hn⟩ := hY
  let E := ext m I h h2 hm hmp hmax
  let nh : Option B → ℤ := fun k => Option.elim k 0 n
  have h1 : ∀ j, Y j = ∑ k, E.C (some j) k * nh k := fun j => by rw [hn]; exact (qv_ext m I h h2 hm hmp hmax n j).symm
  let g : Option B → ℤ := fun k => A.u k - E.mu k * A.u none
  have hmuo : E.mu none = 1 := E.mu_o
  have hg0 : g none = 0 := by simp only [g]; rw [hmuo]; ring
  have h3 : ∑ k, aff mk t Y k * A.u k - t * A.u none = ∑ j, Y j * g (some j) := by
    rw [aff_sum]
    have : ∀ j, Y j * g (some j) = Y j * A.u (some j) - (mk j * Y j) * A.u none := by
      intro j; change Y j * (A.u (some j) - (mk j : ℤ) * A.u none) = _; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have h4 : ∑ j, Y j * g (some j) = ∑ k, nh k * ∑ i, E.C k i * g i := by
    have h5 : ∀ k, ∑ i, E.C k i * g i = ∑ j : B, E.C (some j) k * g (some j) := by
      intro k
      rw [Fintype.sum_option, hg0, mul_zero, zero_add]
      exact Finset.sum_congr rfl (fun j _ => by rw [E.symm])
    simp only [h5, h1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [h3, h4]
  change E.mu A.c ∣ _
  refine Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left ?_ _)
  have h6 : ∑ i, E.C k i * g i = ∑ i, E.C k i * A.u i - (∑ i, E.C k i * E.mu i) * A.u none := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by simp only [g]; ring)
  rw [h6, E.harm, zero_mul, sub_zero]
  exact A.u_harm hs k

/-- **The form of a point with a flat of the short dimension.** -/
theorem point_form {t : ℕ} (ht : (t : ℤ) = 7 + 4 * A.b) {X : 𝒮} (hd : Module.finrank ℝ X + A.s = 4 + A.b)
    {y : B → ZMod t} (hy : mf cs s Φ t y = X) :
    ∃ (w : W) (Y : B → ℤ), tw m t w y = red t Y ∧ QV Φ Y ∧ (∀ i, 0 ≤ Y i) ∧ ∑ i, (mk i : ℤ) * Y i < t ∧
      A.Shape (fun k => aff mk t Y k = 0) ∧ (∀ k, aff mk t Y k = 0 ∨ aff mk t Y k = 1) ∧ (Λ (supp Y)).map (σ w) = X := by
  have hb := A.hb
  have ht0 : 0 < t := by omega
  have : NeZero t := ⟨by omega⟩
  have ht' : ((t : ℤ) = 7 ∧ A.b = 0) ∨ (t : ℤ) = 11 ∨ (t : ℤ) = 13 := by omega
  obtain ⟨Y₀, hq, hr⟩ := qv_lift m I h h2 hm hmp hmax A t ht' y
  obtain ⟨Y, w, h1, h3, h4, h5⟩ := normal m h (t := (t : ℤ)) (by exact_mod_cast ht0) Y₀
  have hw : tw m t w y = red t Y := by
    funext i
    have h6 := h1 (Pi.single i 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← zv_red, ← zv_red, hr, sub_eq_zero] at h6
    change zv t y _ = _
    rw [h6, zv_single]
  have hf := mf_tw m t w y
  rw [hw, hy] at hf
  have hfd : Module.finrank ℝ (mf cs s Φ t (red t Y)) = Module.finrank ℝ X := by
    have hi : Function.Injective (σ w) := fun x y hxy => by
      have := congrArg (σ w⁻¹) hxy
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
    rw [← hf]; exact (Submodule.equivMapOfInjective _ hi _).finrank_eq
  have hsum : ∑ k, (ext m I h h2 hm hmp hmax).mu k * aff mk t Y k = 7 + 4 * A.b := by
    rw [← ht]
    simp only [mul_comm]
    rw [aff_sum]
    change (t - ∑ i, (mk i : ℤ) * Y i) * 1 + ∑ i, Y i * (mk i : ℤ) = t
    simp only [mul_comm (Y _)]; ring
  have hle : ∑ i, (mk i : ℤ) * Y i ≤ t := h5 _ hm
  have hnn : ∀ k, 0 ≤ aff mk t Y k := by
    rintro (_ | i)
    · change 0 ≤ (t : ℤ) - _; omega
    · exact h4 i
  have hcase := mf_normal m ht0 hm hmp hmax h4 h5
  have hcard : 5 + A.b ≤ (Finset.univ.filter (fun k => aff mk t Y k ≠ 0)).card + A.s := by
    rcases hcase with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h7] at hfd
      have h8 : Module.finrank ℝ (Λ (supp Y)) = (supp Y).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
      have h9 : Finset.insertNone (supp Y) ⊆ Finset.univ.filter (fun k => aff mk t Y k ≠ 0) := by
        intro k hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rcases k with _ | i
        · change (t : ℤ) - _ ≠ 0; omega
        · have : i ∈ supp Y := by simpa using hk
          exact (Finset.mem_filter.mp this).2
      have h10 := Finset.card_le_card h9
      rw [Finset.card_insertNone] at h10
      change Module.finrank ℝ (Λ (supp Y)) = _ at hfd
      omega
    · have h9 : (supp Y).map Function.Embedding.some ⊆ Finset.univ.filter (fun k => aff mk t Y k ≠ 0) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have h10 := Finset.card_le_card h9
      rw [Finset.card_map] at h10
      change _ ≤ (supp Y).card at h7
      omega
  obtain ⟨h6, h7⟩ := A.pick (aff mk t Y) hnn hsum hcard
  have ho := A.shape_o h6
  have ho' : (t : ℤ) - ∑ i, (mk i : ℤ) * Y i ≠ 0 := ho
  have hlt : ∑ i, (mk i : ℤ) * Y i < t := by omega
  refine ⟨w, Y, hw, h3 hq, h4, hlt, h6, h7, ?_⟩
  rcases hcase with ⟨_, h9⟩ | ⟨h9, _⟩
  · change mf cs s Φ t (red t Y) = Λ (supp Y) at h9
    rw [← h9]; exact hf
  · omega

/-- **The count at `m`.** -/
theorem count_m {t : ℕ} [NeZero t] (ht : (t : ℤ) = 7 + 4 * A.b) {X : 𝒮} (hd : Module.finrank ℝ X + A.s = 4 + A.b)
    (hne : ∃ y : B → ZMod t, mf cs s Φ t y = X) :
    (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card * Nat.card {w : W // ∀ x ∈ X, σ w x = x} = Nat.card (Stab cs X) := by
  have hb := A.hb
  have ht0 : 0 < t := by omega
  have ht' : ((t : ℤ) = 7 ∧ A.b = 0) ∨ (t : ℤ) = 11 ∨ (t : ℤ) = 13 := by omega
  have hfree : ∀ y : B → ZMod t, mf cs s Φ t y = X → ∀ v : W, tw m t v y = y ↔ ∀ x ∈ X, σ v x = x := by
    intro y hy v
    obtain ⟨w, Y, h1, _, h3, h4, _, _, h5⟩ := point_form m I h h2 hm hmp hmax A ht hd hy
    have e1 : tw m t v y = y ↔ tw m t (w⁻¹ * v * w) (red t Y) = red t Y := by
      rw [← h1, ← tw_mul]
      have e2 : w * (w⁻¹ * v * w) = v * w := by group
      rw [e2, tw_mul]
      constructor
      · intro h; rw [h]
      · intro h
        have := congrArg (tw m t w⁻¹) h
        have hi : ∀ z, tw m t w⁻¹ (tw m t w z) = z := fun z => by rw [← tw_mul, mul_inv_cancel, tw_one]
        rwa [hi, hi] at this
    rw [e1, free_std m I h h2 hm hmp hmax A ht0 ht' h3 h4, fix_dom m h3, ← h5]
    change (∀ x ∈ Λ (supp Y), _) ↔ _
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      have := congrArg (σ w) (h x hx)
      rw [← F16.Glue.geometricRepresentation_mul_apply] at this
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      have e2 : w * (w⁻¹ * v * w) = v * w := by group
      rwa [e2] at this
    · intro h x hx
      have := congrArg (σ w⁻¹) (h _ ⟨x, hx, rfl⟩)
      rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply,
        F16.Glue.geometricRepresentation_inv_apply_apply] at this
      exact this
  obtain ⟨r, h1, h3⟩ := orbit_count m t X (Nat.card {w : W // ∀ x ∈ X, σ w x = x}) (fun y hy =>
    Nat.card_congr (Equiv.subtypeEquivRight (hfree y hy)))
  rw [h1, h3 _ hne, one_mul]
  intro y y' hy hy'
  obtain ⟨w, Y, k1, k2, _, _, k5, k6, _⟩ := point_form m I h h2 hm hmp hmax A ht hd hy
  obtain ⟨w', Y', l1, l2, _, _, l5, l6, _⟩ := point_form m I h h2 hm hmp hmax A ht hd hy'
  have he := A.shape_eq k5 l5 k6 l6 (fun hs => by
    have e1 := dvd_sub (qv_class m I h h2 hm hmp hmax A hs t k2) (qv_class m I h h2 hm hmp hmax A hs t l2)
    rwa [sub_sub_sub_cancel_right] at e1)
  have hYY : Y = Y' := by funext i; exact congrFun he (some i)
  refine ⟨w * w'⁻¹, ?_⟩
  rw [tw_mul, k1, hYY, ← l1, ← tw_mul, mul_inv_cancel, tw_one]

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

variable (cs) in
/-- The standard flats in the class of `X`. -/
noncomputable def Cls (X : 𝒮) : Finset (Finset B) := Finset.univ.filter (fun U => ∃ u : W, (Λ U).map (σ u) = X)

theorem fixer_le {X Y : 𝒮} (hY : P2T1.IsFlat cs Y)
    (h : HXP2CFACEAux.fixer cs (Y : Set (B →₀ ℝ)) ≤ HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ))) : X ≤ Y := by
  intro x hx
  obtain ⟨T, ht, he⟩ := hY
  rw [he]
  simp only [Submodule.mem_iInf]
  intro t hmem
  have hw : t ∈ HXP2CFACEAux.fixer cs (Y : Set (B →₀ ℝ)) := by
    intro y hy
    have hl : Y ≤ PRINTBR.fixSp cs t := by rw [he]; exact iInf₂_le t hmem
    exact HXPRINTBR.mem_fix.mp (hl hy)
  exact HXPRINTBR.mem_fix.mpr (h hw x hx)

theorem fixer_eq {X Y : 𝒮} (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y)
    (h : HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) = HXP2CFACEAux.fixer cs (Y : Set (B →₀ ℝ))) : X = Y :=
  le_antisymm (fixer_le hY h.ge) (fixer_le hX h.le)

theorem fixer_map (X : 𝒮) (w : W) : HXP2CFACEAux.fixer cs ((X.map (σ w) : 𝒮) : Set (B →₀ ℝ)) =
    (HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ))).map (MulAut.conj w).toMonoidHom := by
  ext v
  constructor
  · intro hv
    refine ⟨w⁻¹ * v * w, fun x hx => ?_, ?_⟩
    · have he : σ v (σ w x) = σ w x := hv _ ⟨x, hx, rfl⟩
      rw [mul_assoc, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, he,
        F16.Glue.geometricRepresentation_inv_apply_apply]
    · change w * (w⁻¹ * v * w) * w⁻¹ = v
      group
  · rintro ⟨u, hu, rfl⟩ x hx
    obtain ⟨z, hz, rfl⟩ := hx
    change σ (w * u * w⁻¹) (σ w z) = σ w z
    have : σ u z = z := hu z hz
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_mul_apply, this]

theorem map_flat {X : 𝒮} (hX : P2T1.IsFlat cs X) (w : W) : P2T1.IsFlat cs (X.map (σ w)) := HXP2L6AAux.tr_flat cs w hX

theorem std_flat (U : Finset B) : P2T1.IsFlat cs (Λ U) := HXP2L6BSAux.YU_flat cs U

theorem normalizer_eq {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    Subgroup.normalizer (HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) : Set W) = Stab cs X := by
  ext w
  rw [mem_Stab, Subgroup.mem_normalizer_iff]
  have key : (∀ v, v ∈ HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) ↔ w * v * w⁻¹ ∈ HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ))) ↔
      HXP2CFACEAux.fixer cs ((X.map (σ w) : 𝒮) : Set (B →₀ ℝ)) = HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) := by
    rw [fixer_map]
    constructor
    · intro h; ext v; constructor
      · rintro ⟨u, hu, rfl⟩; exact (h u).mp hu
      · intro hv
        refine ⟨w⁻¹ * v * w, (h _).mpr (by have : w * (w⁻¹ * v * w) * w⁻¹ = v := by group
                                           rw [this]; exact hv), ?_⟩
        change w * (w⁻¹ * v * w) * w⁻¹ = v
        group
    · intro h v
      constructor
      · intro hv; rw [← h]; exact ⟨v, hv, rfl⟩
      · intro hv; rw [← h] at hv
        obtain ⟨u, hu, he⟩ := hv
        change w * u * w⁻¹ = w * v * w⁻¹ at he
        have : u = v := by simpa using he
        rw [← this]; exact hu
  exact key.trans ⟨fun h => fixer_eq (map_flat hX w) hX h, fun h => by rw [h]⟩

/-- **The value at `-1`.** -/
theorem at_neg {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) * Nat.card {w : W // ∀ x ∈ X, σ w x = x} =
      (Cls cs X).card * Nat.card (Stab cs X) := by
  have hbot : HXP2L6AAux.tr cs 1 (Λ (∅ : Finset B)) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    have h0 : x = 0 := eq_of_simple cs (fun i => by
      rw [(HXP2CFACEAux.mem_YU cs ∅ x).mp hx i (by simp), map_zero])
    rw [h0]; simp
  have h1 := HXP53AAux.region_normalizer_formula cs hX bot_le hbot
  have hfin : {U : 𝒮 | P2T1.IsFlat cs U ∧ U ≤ X}.Finite := (HXP1FLMAux.flats_finite cs).subset (fun _ h => h.1)
  have h2 := HXP53AAux.regions_on_interval cs hμ hX bot_le hfin.toFinset (fun {U} => by rw [Set.Finite.mem_toFinset]; rfl)
  have h3 : (P1FLM.rXY cs ⊥ X : ℤ) = (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) := by
    rw [h2]; congr 1
    unfold P2T1.chiX
    rw [Finset.filter_true_of_mem (fun _ _ => bot_le)]
    exact (finsum_mem_eq_finite_toFinset_sum _ hfin).symm
  have hall : ∀ w : W, w ∈ F16.parabolic cs {i | i ∉ (∅ : Finset B)} := by
    intro w
    have h4 : (⊤ : Subgroup W) ≤ F16.parabolic cs {i | i ∉ (∅ : Finset B)} := by
      rw [← cs.subgroup_closure_range_simple, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨i, by simp, rfl⟩
    exact h4 trivial
  have h5 : (Finset.univ.filter (fun U : Finset B => ∃ u : W, (F16.parabolic cs {i | i ∉ U}).map (MulAut.conj u).toMonoidHom =
      HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) ∧ (1 : W)⁻¹ * u ∈ F16.parabolic cs {i | i ∉ (∅ : Finset B)})) = Cls cs X := by
    apply Finset.filter_congr
    intro U _
    constructor
    · rintro ⟨u, h6, _⟩
      refine ⟨u, fixer_eq (map_flat (std_flat U) u) hX ?_⟩
      rw [← h6]; exact HXP53AAux.translated_pointwise cs U u
    · rintro ⟨u, h6⟩
      refine ⟨u, ?_, hall _⟩
      rw [← h6]; exact (HXP53AAux.translated_pointwise cs U u).symm
  have h7 : ((F16.parabolic cs {i | i ∉ (∅ : Finset B)}).map (MulAut.conj (1 : W)).toMonoidHom ⊓
      Subgroup.normalizer (HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ)) : Set W) : Subgroup W) = Stab cs X := by
    rw [normalizer_eq hX]
    apply inf_eq_right.mpr
    intro w _
    exact ⟨w, hall w, by simp⟩
  rw [h3] at h1
  have h8 : Nat.card (HXP2CFACEAux.fixer cs (X : Set (B →₀ ℝ))) = Nat.card {w : W // ∀ x ∈ X, σ w x = x} := rfl
  rw [h5, h7, h8] at h1
  rw [h1]; push_cast; rfl

/-- The characteristic polynomial does not change under the group. -/
theorem chi_map {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (w : W) (t : ℤ) :
    P2T1.chiX cs μ (X.map (σ w)) t = P2T1.chiX cs μ X t :=
  HXP2L6AAux.sum_below_tr cs hμ w hX (fun z k => z * t ^ k)

end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- Connected node sets. -/
def Conn {I : Type} [Fintype I] [DecidableEq I] (E : Ext I) (T : Finset I) : Prop :=
  ∀ T₁ ⊆ T, T₁.Nonempty → T₁ ≠ T → ∃ i ∈ T₁, ∃ j ∈ T, j ∉ T₁ ∧ E.C i j ≠ 0

/-- The nodes outside `U`. -/
def hat (U : Finset B) : Finset (Option B) := Uᶜ.map Function.Embedding.some

theorem mem_hat {U : Finset B} {k : Option B} : k ∈ hat U ↔ ∃ j, j ∉ U ∧ k = some j := by
  simp [hat, eq_comm]

/-- The standard set with given zero nodes. -/
def un (T : Finset (Option B)) : Finset B := Finset.univ.filter (fun j => some j ∉ T)

theorem hat_un {T : Finset (Option B)} (h : none ∉ T) : hat (un T) = T := by
  ext k; rw [mem_hat]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa [un] using hj
  · intro hk
    rcases k with _ | j
    · exact absurd hk h
    · exact ⟨j, by simpa [un] using hk, rfl⟩

theorem un_hat (U : Finset B) : un (hat U) = U := by
  ext j; simp only [un, Finset.mem_filter, Finset.mem_univ, true_and, mem_hat]
  constructor
  · intro h; by_contra hc; exact h ⟨j, hc, rfl⟩
  · rintro h ⟨i, hi, he⟩; rw [Option.some_inj] at he; subst he; exact hi h

theorem none_hat (U : Finset B) : none ∉ hat U := by rw [mem_hat]; rintro ⟨j, _, h⟩; exact absurd h (by simp)

theorem card_hat (U : Finset B) : (hat U).card + U.card = Fintype.card B := by
  rw [hat, Finset.card_map, Finset.card_compl]; have := Finset.card_le_univ U; omega

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)

include m in
theorem mem_std (U : Finset B) (x : B →₀ ℝ) : x ∈ Λ U ↔ ∀ k ∈ hat U, Bf (sv s (nd mk k)) x = 0 := by
  rw [HXP2CFACEAux.mem_YU]
  constructor
  · intro hx k hk
    obtain ⟨j, hj, rfl⟩ := mem_hat.mp hk
    change Bf (sv s (Pi.single j 1)) x = 0
    rw [sv_single, map_smul, LinearMap.smul_apply, hx j hj, smul_zero]
  · intro hx j hj
    have h1 : Bf (sv s (Pi.single j 1)) x = 0 := hx (some j) (mem_hat.mpr ⟨j, hj, rfl⟩)
    rw [sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (m.pos j).ne'

include m in
theorem kz_std (U : Finset B) {β : B → ℤ} (hβ : ∀ x ∈ Λ U, Bf (sv s β) x = 0) : ∀ i ∈ U, β i = 0 := by
  intro i hi
  obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun k => if k = i then 1 else 0)
  have h1 := hβ p (by
    rw [HXP2CFACEAux.mem_YU]
    intro k hk
    rw [hp, ite_eq_right (fun hc => hk (by rw [hc]; exact hi))])
  rw [sv, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h1
  · rw [map_smul, LinearMap.smul_apply, hp, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
    have := (mul_eq_zero.mp h1).resolve_right (m.pos i).ne'
    exact_mod_cast this
  · intro k _ hk
    rw [map_smul, LinearMap.smul_apply, hp, ite_eq_right hk, smul_zero]
  · simp

include m in
theorem qf_int {L : ℝ} (hL : 0 < L) (hL' : ∀ β ∈ Φ.R, qf M s β β = 2 * L) (v w : B → ℤ) : ∃ z : ℤ, qf M s v w = L * z := by
  refine ⟨∑ i, v i * val (Φ.cor (Pi.single i 1)) w, ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : B → ℤ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, qf_sum_left]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [qf_smul_left, ← pr_qf m hL hL' (Φ.simple_mem i)]; ring

include m in
theorem qf_even {L : ℝ} (hL : 0 < L) (hL' : ∀ β ∈ Φ.R, qf M s β β = 2 * L) (v : B → ℤ) : ∃ z : ℤ, qf M s v v = 2 * L * z := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : B → ℤ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  generalize (Finset.univ : Finset B) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [qf, sv]⟩
  | insert a S ha ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := qf_int m hL hL' (v a • (Pi.single a 1 : B → ℤ)) (∑ i ∈ S, v i • (Pi.single i 1 : B → ℤ))
    refine ⟨v a * v a + z + y, ?_⟩
    rw [Finset.sum_insert ha, qf_add_left, qf_add_right, qf_add_right, hz, qf_comm s (∑ i ∈ S, _), hy, qf_smul_left, qf_smul_right, hL' _ (Φ.simple_mem a)]
    push_cast; ring

/-- The part of a vector on a node set. -/
def part (T : Finset (Option B)) (v : B → ℤ) : B → ℤ := fun i => if some i ∈ T then v i else 0

omit [Fintype B] [DecidableEq B] in
theorem qf_zero_left [Fintype B] [DecidableEq B] (s : B → ℝ) (v : B → ℤ) : qf M s 0 v = 0 := by simp [qf, sv]

include m h in
/-- A root on two node sets without a joining edge lies on one of them. -/
theorem root_split {T₁ T₂ : Finset (Option B)} (hdis : ∀ i ∈ T₁, i ∉ T₂)
    (hno : ∀ i ∈ T₁, ∀ j ∈ T₂, val (Φ.cor (nd mk i)) (nd mk j) = 0) {β : B → ℤ} (hβ : β ∈ Φ.R)
    (hs : ∀ i, β i ≠ 0 → some i ∈ T₁ ∨ some i ∈ T₂) : (∀ i, β i ≠ 0 → some i ∈ T₁) ∨ ∀ i, β i ≠ 0 → some i ∈ T₂ := by
  obtain ⟨L, hL, hL'⟩ := h
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi, hi1⟩, ⟨j, hj, hj2⟩⟩ := hc
  have hadd : β = part T₁ β + part T₂ β := by
    funext k
    simp only [part, Pi.add_apply]
    by_cases hk : β k = 0
    · simp [hk]
    · rcases hs k hk with h1 | h1
      · rw [ite_eq_left h1, ite_eq_right (hdis _ h1), add_zero]
      · rw [ite_eq_right (fun h3 => hdis _ h3 h1), ite_eq_left h1, zero_add]
  have horth : qf M s (part T₁ β) (part T₂ β) = 0 := by
    have hv : ∀ v : B → ℤ, v = ∑ i, v i • (Pi.single i 1 : B → ℤ) := by
      intro v; funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv (part T₁ β), hv (part T₂ β), qf_sum_left]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [qf_sum_right]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [qf_smul_left, qf_smul_right]
    by_cases ha : some a ∈ T₁
    · by_cases hb : some b ∈ T₂
      · have := hno _ ha _ hb
        change val (Φ.cor (Pi.single a 1)) (Pi.single b 1) = 0 at this
        rw [← pr_qf m hL hL' (Φ.simple_mem a), this]; simp
      · simp [part, hb]
    · simp [part, ha]
  have n1 : part T₁ β ≠ 0 := by
    intro h0
    have h3 := congrFun h0 j
    have : some j ∈ T₁ := (hs j hj).resolve_right hj2
    simp only [part, this, if_true, Pi.zero_apply] at h3
    exact hj h3
  have n2 : part T₂ β ≠ 0 := by
    intro h0
    have h3 := congrFun h0 i
    have : some i ∈ T₂ := (hs i hi).resolve_left hi1
    simp only [part, this, if_true, Pi.zero_apply] at h3
    exact hi h3
  obtain ⟨z1, hz1⟩ := qf_even m hL hL' (part T₁ β)
  obtain ⟨z2, hz2⟩ := qf_even m hL hL' (part T₂ β)
  have p1 := qf_nonneg cs m.pos n1
  have p2 := qf_nonneg cs m.pos n2
  have hq := hL' β hβ
  rw [hadd, qf_add_left, qf_add_right, qf_add_right, horth, qf_comm s (part T₂ β) (part T₁ β), horth, hz1, hz2] at hq
  rw [hz1] at p1; rw [hz2] at p2
  have q1 : (0 : ℝ) < z1 := by by_contra hc; nlinarith
  have q2 : (0 : ℝ) < z2 := by by_contra hc; nlinarith
  have r1 : 0 < z1 := by exact_mod_cast q1
  have r2 : 0 < z2 := by exact_mod_cast q2
  have q3 : (z1 : ℝ) + z2 = 1 := by
    have : 2 * L * ((z1 : ℝ) + z2) = 2 * L * 1 := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have q4 : z1 + z2 = 1 := by exact_mod_cast q3
  omega

omit m I h h2 hm hmp hmax in
theorem finrank_map (w : W) (X : 𝒮) : Module.finrank ℝ (X.map (σ w)) = Module.finrank ℝ X := by
  have hi : Function.Injective (σ w) := fun x y hxy => by
    have := congrArg (σ w⁻¹) hxy
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

omit m I h h2 hm hmp hmax in
theorem finrank_std (U : Finset B) : Module.finrank ℝ (Λ U) = U.card := P2DIMYU.unitProof_P2DIMYU B W M cs U

set_option maxHeartbeats 1600000 in
/-- **The zero set of a conjugate standard flat is connected.** -/
theorem conn_cls {U N : Finset B} {w : W} (hw : (Λ U).map (σ w) = Λ N) (hN : Conn (ext m I h h2 hm hmp hmax) (hat N)) :
    Conn (ext m I h h2 hm hmp hmax) (hat U) := by
  intro T₁ hT hne hneq
  by_contra hc
  push Not at hc
  set T₂ := hat U \ T₁ with hT2
  have hno : ∀ i ∈ T₁, ∀ j ∈ T₂, val (Φ.cor (nd mk i)) (nd mk j) = 0 := fun i hi j hj =>
    hc i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have hdis : ∀ i ∈ T₁, i ∉ T₂ := fun i hi hj => (Finset.mem_sdiff.mp hj).2 hi
  have hT2ne : T₂.Nonempty := by
    rw [hT2, Finset.sdiff_nonempty]
    intro hs; exact hneq (Finset.Subset.antisymm hT hs)
  -- the image of a node of `N`
  have hf : ∀ k ∈ hat N, ac m w⁻¹ (nd mk k) ∈ Φ.R ∧ ∀ i, ac m w⁻¹ (nd mk k) i ≠ 0 → some i ∈ T₁ ∨ some i ∈ T₂ := by
    intro k hk
    have hkR : nd mk k ∈ Φ.R := by
      obtain ⟨j, _, rfl⟩ := mem_hat.mp hk; exact Φ.simple_mem j
    refine ⟨ac_root m _ hkR, fun i hi => ?_⟩
    have h1 := kz_std m U (β := ac m w⁻¹ (nd mk k)) (fun x hx => by
      rw [sv_ac, ← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply]
      have h3 : σ w x ∈ Λ N := by rw [← hw]; exact ⟨x, hx, rfl⟩
      exact (mem_std m (mk := mk) N _).mp h3 k hk)
    have h3 : some i ∈ hat U := mem_hat.mpr ⟨i, fun hiU => hi (h1 i hiU), rfl⟩
    by_cases h4 : some i ∈ T₁
    · exact Or.inl h4
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨h3, h4⟩)
  have hsp : ∀ k ∈ hat N, (∀ i, ac m w⁻¹ (nd mk k) i ≠ 0 → some i ∈ T₁) ∨ (∀ i, ac m w⁻¹ (nd mk k) i ≠ 0 → some i ∈ T₂) :=
    fun k hk => root_split m h hdis hno (hf k hk).1 (hf k hk).2
  -- not all on one side
  have hone : ∀ T T' : Finset (Option B), (∀ i ∈ T, i ∉ T') → T ⊆ hat U → T.Nonempty →
      ¬ ∀ k ∈ hat N, ∀ i, ac m w⁻¹ (nd mk k) i ≠ 0 → some i ∈ T' := by
    intro T T' hd hTU hTne hall
    obtain ⟨t, ht⟩ := hTne
    obtain ⟨j, hj, rfl⟩ := mem_hat.mp (hTU ht)
    have h1 := kz_std m N (β := ac m w (Pi.single j 1)) (fun x hx => by
      rw [← hw] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have h9 : Bf (sv s (Pi.single j 1)) z = 0 := (mem_std m (mk := mk) U z).mp hz (some j) (hTU ht)
      rw [sv_ac, F16.Glue.geometricForm_geometricRepresentation]
      exact h9)
    have h3 : (Pi.single j 1 : B → ℤ) = ∑ i, ac m w (Pi.single j 1) i • ac m w⁻¹ (Pi.single i 1) := by
      rw [← ac_expand, ac_inv']
    have h4 := congrFun h3 j
    rw [Pi.single_eq_same, Finset.sum_apply, Finset.sum_eq_zero] at h4
    · exact one_ne_zero h4
    · intro i _
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ N
      · rw [h1 i hi, zero_mul]
      · by_contra hn
        exact hd _ ht (hall (some i) (mem_hat.mpr ⟨i, hi, rfl⟩) j (fun h0 => hn (by
          change ac m w⁻¹ (Pi.single i 1) j = 0 at h0
          rw [h0, mul_zero])))
  set R₁ := (hat N).filter (fun k => ∀ i, ac m w⁻¹ (nd mk k) i ≠ 0 → some i ∈ T₁) with hR1
  have hR1ne : R₁.Nonempty := by
    by_contra he
    refine hone T₁ T₂ hdis hT hne (fun k hk => (hsp k hk).resolve_left (fun h3 => he ⟨k, Finset.mem_filter.mpr ⟨hk, h3⟩⟩))
  have hR1eq : R₁ ≠ hat N := by
    intro he
    refine hone T₂ T₁ (fun i hi hj => hdis i hj hi) Finset.sdiff_subset hT2ne (fun k hk => ?_)
    rw [← he] at hk; exact (Finset.mem_filter.mp hk).2
  obtain ⟨i, hi, j, hj, hj1, hC⟩ := hN R₁ (Finset.filter_subset _ _) hR1ne hR1eq
  apply hC
  have hi' := Finset.mem_filter.mp hi
  have hj' := (hsp j hj).resolve_left (fun h3 => hj1 (Finset.mem_filter.mpr ⟨hj, h3⟩))
  obtain ⟨L, hL, hL'⟩ := h
  have hq : qf M s (nd mk i) (nd mk j) = 0 := by
    rw [← qf_ac m w⁻¹]
    have hv : ∀ v : B → ℤ, v = ∑ i, v i • (Pi.single i 1 : B → ℤ) := by
      intro v; funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv (ac m w⁻¹ (nd mk i)), hv (ac m w⁻¹ (nd mk j)), qf_sum_left]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [qf_sum_right]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [qf_smul_left, qf_smul_right]
    by_cases ha : ac m w⁻¹ (nd mk i) a = 0
    · rw [ha]; simp
    · by_cases hb : ac m w⁻¹ (nd mk j) b = 0
      · rw [hb]; simp
      · have := hno _ (hi'.2 a ha) _ (hj' b hb)
        change val (Φ.cor (Pi.single a 1)) (Pi.single b 1) = 0 at this
        rw [← pr_qf m hL hL' (Φ.simple_mem a), this]; simp
  have hiR : nd mk i ∈ Φ.R := by obtain ⟨k, _, rfl⟩ := mem_hat.mp hi'.1; exact Φ.simple_mem k
  have h5 := pr_qf m hL hL' hiR (nd mk j)
  rw [hq] at h5
  have h6 := (mul_eq_zero.mp h5).resolve_right hL.ne'
  exact_mod_cast h6

/-- Two zero sets of one class. -/
def Eqv (cs : CoxeterSystem M W) (T T' : Finset (Option B)) : Prop :=
  ∃ w : W, (P2FCS.YU cs (un T)).map (F16.CoxeterSystem.geometricRepresentation cs w) = P2FCS.YU cs (un T')

omit [DecidableEq W] in
theorem map_map (X : 𝒮) (v w : W) : (X.map (σ w)).map (σ v) = X.map (σ (v * w)) := by
  ext x; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, F16.Glue.geometricRepresentation_mul_apply cs v w y⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨σ w y, ⟨y, hy, rfl⟩, (F16.Glue.geometricRepresentation_mul_apply cs v w y).symm⟩

theorem map_one (X : 𝒮) : X.map (σ 1) = X := (Stab cs X).one_mem

theorem Eqv.trans {T T' T'' : Finset (Option B)} (a : Eqv cs T T') (b : Eqv cs T' T'') : Eqv cs T T'' := by
  obtain ⟨v, hv⟩ := a; obtain ⟨w, hw⟩ := b
  exact ⟨w * v, by rw [← map_map, hv, hw]⟩

theorem Eqv.symm {T T' : Finset (Option B)} (a : Eqv cs T T') : Eqv cs T' T := by
  obtain ⟨v, hv⟩ := a
  exact ⟨v⁻¹, by rw [← hv, map_map, inv_mul_cancel, map_one]⟩

theorem Eqv.refl (T : Finset (Option B)) : Eqv cs T T := ⟨1, map_one _⟩

include m in
theorem move {T T' : Finset (Option B)} (hT : none ∉ T) (hT' : none ∉ T') (hc : T.card = T'.card) (w : W)
    (hw : ∀ k' ∈ T', ∃ k ∈ T, ac m w (nd mk k) = nd mk k') : Eqv cs T T' := by
  refine ⟨w, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine (mem_std m (mk := mk) (un T') _).mpr (fun k' hk' => ?_)
    rw [hat_un hT'] at hk'
    obtain ⟨k, hk, he⟩ := hw k' hk'
    rw [← he, sv_ac, F16.Glue.geometricForm_geometricRepresentation]
    exact (mem_std m (mk := mk) (un T) x).mp hx k (by rw [hat_un hT]; exact hk)
  · rw [finrank_map, finrank_std, finrank_std]
    have h1 := card_hat (un T); have h3 := card_hat (un T')
    rw [hat_un hT] at h1; rw [hat_un hT'] at h3; omega

/-- The reflection of a node. -/
def rn (cs : CoxeterSystem M W) : Option B → W
  | none => 1
  | some i => cs.simple i

theorem ac_rn {k : Option B} (hk : k ≠ none) (l : Option B) :
    ac m (rn cs k) (nd mk l) = nd mk l - (ext m I h h2 hm hmp hmax).C k l • nd mk k := by
  rcases k with _ | i
  · exact absurd rfl hk
  · change ac m (cs.simple i) _ = _
    rw [ac_simple]; rfl

/-- **Slide**: along a path of three nodes. -/
theorem slide2 {i j k : Option B} (hi : i ≠ none) (hj : j ≠ none) (hk : k ≠ none) (hij : (ext m I h h2 hm hmp hmax).C i j = -1)
    (hjk : (ext m I h h2 hm hmp hmax).C j k = -1) (hik : (ext m I h h2 hm hmp hmax).C i k = 0) : Eqv cs {i, j} {j, k} := by
  set E := ext m I h h2 hm hmp hmax with hE
  have act := fun {k : Option B} (hk : k ≠ none) (l : Option B) => ac_rn m I h h2 hm hmp hmax hk l
  have sub : ∀ (w : W) (u v : B → ℤ) (z : ℤ), ac m w (u - z • v) = ac m w u - z • ac m w v := by
    intro w u v z
    rw [sub_eq_add_neg, ac_add, ← neg_smul, ac_smul, neg_smul, ← sub_eq_add_neg]
  have hne : i ≠ j := by rintro rfl; rw [E.diag] at hij; omega
  have hne' : j ≠ k := by rintro rfl; rw [E.diag] at hjk; omega
  refine move m (mk := mk) (by simp [hi.symm, hj.symm]) (by simp [hj.symm, hk.symm]) (by rw [Finset.card_pair hne, Finset.card_pair hne']) (rn cs i * rn cs j * rn cs k) ?_
  have cki : E.C k i = 0 := by rw [E.symm, hik]
  have cji : E.C j i = -1 := by rw [E.symm, hij]
  have ckj : E.C k j = -1 := by rw [E.symm, hjk]
  intro k' hk'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rcases hk' with rfl | rfl
  · refine ⟨i, by simp, ?_⟩
    rw [ac_mul, ac_mul, act hk, ← hE, cki, zero_smul, sub_zero, act hj, ← hE, cji, sub, act hi, ← hE, act hi, ← hE, E.diag, hij]
    module
  · refine ⟨j, by simp, ?_⟩
    rw [ac_mul, ac_mul, act hk, ← hE, ckj, sub, act hj, ← hE, act hj, ← hE, E.diag, hjk]
    have e : nd mk j - (2 : ℤ) • nd mk j - (-1 : ℤ) • (nd mk k' - (-1 : ℤ) • nd mk j) = nd mk k' := by module
    rw [e, act hi, ← hE, hik]; module

end
end L93Glue

namespace L93Arms
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {E : Ext I}

theorem Arms.adj (A : Arms E) (a : Fin 3) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < A.p a) : E.C (A.y a j) (A.y a (j - 1)) = -1 := by
  rw [← E.mem_N, A.Ny a j h1 h2]; exact Or.inl rfl

theorem Arms.nadj (A : Arms E) (a : Fin 3) (j : ℕ) (h1 : 2 ≤ j) (h2 : j < A.p a) : E.C (A.y a j) (A.y a (j - 2)) = 0 := by
  have hne : A.y a j ≠ A.y a (j - 2) := by
    have := A.yy a (j - 1) (by omega)
    have e1 : j - 1 - 1 = j - 2 := by omega
    have e2 : j - 1 + 1 = j := by omega
    rw [e1, e2] at this; exact this.symm
  refine (E.off _ _ hne).resolve_right (fun h => ?_)
  rw [← E.mem_N, A.Ny a j (by omega) h2] at h
  rcases h with h | ⟨h3, h⟩
  · by_cases h4 : j = 2
    · subst h4; rw [A.y0] at h; exact A.ne a 1 le_rfl (by omega) h.symm
    · have := (A.inj a (j - 2) a (j - 1) (by omega) (by omega) (by omega) (by omega) h).2; omega
  · by_cases h4 : j = 2
    · subst h4; rw [A.y0] at h; exact A.ne a 3 (by omega) h3 h.symm
    · have := (A.inj a (j - 2) a (j + 1) (by omega) (by omega) (by omega) h3 h).2; omega

theorem Arms.adjc (A : Arms E) (a : Fin 3) : E.C (A.y a 1) A.c = -1 := by
  have := A.adj a 1 le_rfl (by have := A.hp a; omega); rwa [Nat.sub_self, A.y0] at this

/-- Nodes on two arms are not joined. -/
theorem Arms.nadj' (A : Arms E) {a b : Fin 3} (hab : a ≠ b) (j l : ℕ) (h1 : 1 ≤ j) (h2 : j < A.p a) (h3 : 1 ≤ l) (h4 : l < A.p b) :
    E.C (A.y a j) (A.y b l) = 0 := by
  have hne : A.y a j ≠ A.y b l := fun h => hab (A.inj a j b l h1 h2 h3 h4 h).1
  refine (E.off _ _ hne).resolve_right (fun h => ?_)
  rw [← E.mem_N, A.Ny a j h1 h2] at h
  rcases h with h | ⟨h5, h⟩
  · by_cases h6 : j = 1
    · subst h6; rw [Nat.sub_self, A.y0] at h; exact A.ne b l h3 h4 h
    · exact hab (A.inj b l a (j - 1) h3 h4 (by omega) (by omega) h).1.symm
  · exact hab (A.inj b l a (j + 1) h3 h4 (by omega) h5 h).1.symm

theorem Arms.nadjc (A : Arms E) (a : Fin 3) (j : ℕ) (h1 : 2 ≤ j) (h2 : j < A.p a) : E.C (A.y a j) A.c = 0 := by
  refine (E.off _ _ (A.ne a j (by omega) h2)).resolve_right (fun h => ?_)
  rw [← E.mem_N, A.Ny a j (by omega) h2] at h
  rcases h with h | ⟨h5, h⟩
  · exact A.ne a (j - 1) (by omega) (by omega) h.symm
  · exact A.ne a (j + 1) (by omega) h5 h.symm

end L93Arms

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Λ" => P2FCS.YU cs

theorem conn_of {I : Type} [Fintype I] [DecidableEq I] (E : Ext I) (T : Finset I)
    (h : ∀ P : I → Prop, (∀ i ∈ T, ∀ j ∈ T, E.C i j ≠ 0 → P i → P j) → (∃ i ∈ T, P i) → ∀ i ∈ T, P i) : Conn E T := by
  intro T₁ hT hne hneq
  by_contra hc
  push Not at hc
  apply hneq
  refine Finset.Subset.antisymm hT (h (fun i => i ∈ T₁) (fun i _ j hj hC hi => ?_) ?_)
  · by_contra hj1; exact hC (hc i hi j hj hj1)
  · obtain ⟨i, hi⟩ := hne; exact ⟨i, hT hi, hi⟩

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

theorem mem_Cls {N U : Finset B} : U ∈ Cls cs (Λ N) ↔ Eqv cs (hat U) (hat N) := by
  simp only [Cls, Finset.mem_filter, Finset.mem_univ, true_and, Eqv, un_hat]

include A in
theorem y_none (a : Fin 3) (j : ℕ) (hj : j < A.p a) (h : a ≠ 0 ∨ j + 1 < A.p 0) : A.y a j ≠ none := by
  intro he
  have ho : none = A.y 0 (A.p 0 - 1) := A.ho
  have := A.hp 0
  rw [ho] at he
  by_cases h1 : 1 ≤ j
  · obtain ⟨h3, h4⟩ := A.inj a j 0 (A.p 0 - 1) h1 hj (by omega) (by omega) he
    rcases h with h | h
    · exact h h3
    · omega
  · have h3 : j = 0 := by omega
    rw [h3, A.y0] at he
    exact A.ne 0 (A.p 0 - 1) (by omega) (by omega) he.symm

/-- The edges, each with its outer node. -/
def edges (A : Std (ext m I h h2 hm hmp hmax)) : Finset (Σ _ : Fin 3, ℕ) :=
  Finset.univ.sigma (fun a => Finset.Ico 1 (if a = 0 then A.p 0 - 1 else A.p a))

theorem mem_edges (x : Σ _ : Fin 3, ℕ) : x ∈ edges m I h h2 hm hmp hmax A ↔ 1 ≤ x.2 ∧ x.2 < A.p x.1 ∧ (x.1 ≠ 0 ∨ x.2 + 1 < A.p 0) := by
  obtain ⟨a, j⟩ := x
  simp only [edges, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico]
  by_cases ha : a = 0
  · subst ha; simp; omega
  · simp [ha]

theorem card_edges : (edges m I h h2 hm hmp hmax A).card = 5 + A.s + A.b := by
  rw [edges, Finset.card_sigma, Fin.sum_univ_three]
  simp only [Nat.card_Ico]
  have := A.p0; have := A.p1; have := A.p2; have := A.hsb; have := A.hb
  simp; omega

/-- All edges are in one class. -/
theorem edge_eqv (a : Fin 3) : ∀ j, 1 ≤ j → j < A.p a → (a ≠ 0 ∨ j + 1 < A.p 0) →
    Eqv cs {A.y a j, A.y a (j - 1)} {A.c, A.y a 1} := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ h3 h4
    by_cases h5 : j = 0
    · subst h5
      have : ({A.y a (0 + 1), A.y a (0 + 1 - 1)} : Finset (Option B)) = {A.c, A.y a 1} := by
        rw [Finset.pair_comm]; simp [A.y0]
      rw [this]; exact Eqv.refl _
    · have h6 := slide2 m I h h2 hm hmp hmax (i := A.y a (j + 1)) (j := A.y a j) (k := A.y a (j - 1))
        (y_none m I h h2 hm hmp hmax A a _ h3 h4) (y_none m I h h2 hm hmp hmax A a _ (by omega) (by omega)) (y_none m I h h2 hm hmp hmax A a _ (by omega) (by omega))
        (A.adj a (j + 1) (by omega) h3) (A.adj a j (by omega) (by omega)) (by
          have := A.nadj a (j + 1) (by omega) h3
          have e : j + 1 - 2 = j - 1 := by omega
          rwa [e] at this)
      have h7 := ih (by omega) (by omega) (by omega)
      have e : j + 1 - 1 = j := by omega
      rw [e]; exact h6.trans h7

theorem edge_eqv' (a a' : Fin 3) : Eqv cs {A.c, A.y a 1} {A.c, A.y a' 1} := by
  by_cases haa : a = a'
  · subst haa; exact Eqv.refl _
  have hp0 := A.p0; have hP := A.hp
  have hy : ∀ a, A.y a 1 ≠ none := fun a => y_none m I h h2 hm hmp hmax A a 1 (by have := hP a; omega) (Or.inr (by omega))
  have hc : A.c ≠ none := by
    have := y_none m I h h2 hm hmp hmax A 0 0 (by omega) (Or.inr (by omega)); rwa [A.y0] at this
  have h6 := slide2 m I h h2 hm hmp hmax (hy a) hc (hy a') (A.adjc a) (by rw [(ext m I h h2 hm hmp hmax).symm]; exact A.adjc a')
    (A.nadj' haa 1 1 le_rfl (by have := hP a; omega) le_rfl (by have := hP a'; omega))
  rwa [Finset.pair_comm] at h6

/-- **`s = 0`: as many standard flats in the class as edges.** -/
theorem cnt_zero {N : Finset B} {a : Fin 3} (hN : hat N = {A.c, A.y a 1}) : (Cls cs (Λ N)).card = 5 + A.s + A.b := by
  rw [← card_edges m I h h2 hm hmp hmax A]
  symm
  have hP := A.hp
  have nn : ∀ x ∈ edges m I h h2 hm hmp hmax A, none ∉ ({A.y x.1 x.2, A.y x.1 (x.2 - 1)} : Finset (Option B)) := by
    intro x hx
    obtain ⟨h1, h3, h4⟩ := (mem_edges m I h h2 hm hmp hmax A x).mp hx
    have e1 := y_none m I h h2 hm hmp hmax A x.1 x.2 h3 h4
    have e2 := y_none m I h h2 hm hmp hmax A x.1 (x.2 - 1) (by omega) (by omega)
    simp [e1.symm, e2.symm]
  have hconn : Conn (ext m I h h2 hm hmp hmax) (hat N) := by
    rw [hN]
    refine conn_of _ _ (fun P hP1 hP2 => ?_)
    have e1 := hP1 A.c (by simp) (A.y a 1) (by simp) (by rw [(ext m I h h2 hm hmp hmax).symm, A.adjc]; norm_num)
    have e2 := hP1 (A.y a 1) (by simp) A.c (by simp) (by rw [A.adjc]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] at hP2 ⊢
    tauto
  refine Finset.card_nbij (fun x => un {A.y x.1 x.2, A.y x.1 (x.2 - 1)}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h3, h4⟩ := (mem_edges m I h h2 hm hmp hmax A x).mp hx
    refine mem_Cls.mpr ?_
    rw [hat_un (nn x hx), hN]
    exact (edge_eqv m I h h2 hm hmp hmax A x.1 x.2 h1 h3 h4).trans (edge_eqv' m I h h2 hm hmp hmax A x.1 a)
  · intro x hx y hy he
    have he' := congrArg hat he
    simp only at he'
    rw [hat_un (nn x hx), hat_un (nn y hy)] at he'
    obtain ⟨h1, h3, h4⟩ := (mem_edges m I h h2 hm hmp hmax A x).mp hx
    obtain ⟨k1, k3, k4⟩ := (mem_edges m I h h2 hm hmp hmax A y).mp hy
    obtain ⟨a, j⟩ := x
    obtain ⟨b, l⟩ := y
    simp only at h1 h3 h4 k1 k3 k4 he'
    have e1 : A.y a j ∈ ({A.y b l, A.y b (l - 1)} : Finset (Option B)) := by rw [← he']; simp
    have e2 : A.y b l ∈ ({A.y a j, A.y a (j - 1)} : Finset (Option B)) := by rw [he']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2
    rcases e1 with e1 | e1
    · obtain ⟨g1, g2⟩ := A.inj a j b l h1 h3 k1 k3 e1
      subst g1; subst g2; rfl
    · rcases e2 with e2 | e2
      · obtain ⟨g1, g2⟩ := A.inj b l a j k1 k3 h1 h3 e2
        subst g1; subst g2; rfl
      · exfalso
        by_cases hl : l = 1
        · subst hl; rw [Nat.sub_self, A.y0] at e1; exact A.ne a j h1 h3 e1
        by_cases hj : j = 1
        · subst hj; rw [Nat.sub_self, A.y0] at e2; exact A.ne b l k1 k3 e2
        have g1 := (A.inj a j b (l - 1) h1 h3 (by omega) (by omega) e1).2
        have g2 := (A.inj b l a (j - 1) k1 k3 (by omega) (by omega) e2).2
        omega
  · intro U hU
    have hU' := mem_Cls.mp hU
    obtain ⟨w, hw⟩ := hU'
    rw [un_hat, un_hat] at hw
    have hc1 := conn_cls m I h h2 hm hmp hmax hw hconn
    have hcard : (hat U).card = 2 := by
      have g1 := congrArg (fun X : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ X) hw
      skip
      rw [finrank_map, finrank_std, finrank_std] at g1
      have g2 := card_hat U; have g3 := card_hat N
      have g4 : (hat N).card = 2 := by rw [hN, Finset.card_pair (A.ne a 1 le_rfl (by have := hP a; omega)).symm]
      omega
    obtain ⟨k, l, hkl, hT⟩ := Finset.card_eq_two.mp hcard
    have hC : (ext m I h h2 hm hmp hmax).C k l ≠ 0 := by
      obtain ⟨i, hi, j, hj, hj1, hC⟩ := hc1 {k} (by rw [hT]; simp) (by simp) (by
        rw [hT]; intro he
        have : l ∈ ({k} : Finset (Option B)) := by rw [he]; simp
        exact hkl (Finset.mem_singleton.mp this).symm)
      rw [Finset.mem_singleton] at hi hj1
      rw [hT, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [hi, hj.resolve_left hj1] at hC; exact hC
    have hk0 : k ≠ none := fun hc => none_hat U (by rw [hT, ← hc]; simp)
    have hl0 : l ≠ none := fun hc => none_hat U (by rw [hT, ← hc]; simp)
    -- an outer node and its inner neighbour
    have key : ∀ k l : Option B, k ≠ none → l ≠ none → (ext m I h h2 hm hmp hmax).C k l ≠ 0 → k ≠ l →
        (∃ x ∈ edges m I h h2 hm hmp hmax A, ({A.y x.1 x.2, A.y x.1 (x.2 - 1)} : Finset (Option B)) = {k, l}) := by
      have inE : ∀ a j, 1 ≤ j → j < A.p a → A.y a j ≠ none → (⟨a, j⟩ : Σ _ : Fin 3, ℕ) ∈ edges m I h h2 hm hmp hmax A := by
        intro a j h1 h3 h4
        rw [mem_edges]
        refine ⟨h1, h3, ?_⟩
        by_cases ha : a = 0
        · right
          by_contra hc
          apply h4
          have ho : none = A.y 0 (A.p 0 - 1) := A.ho
          subst ha
          first | (simp only at h3 hc) | skip
          rw [ho, show j = A.p 0 - 1 by omega]
        · exact Or.inl ha
      intro k l hk hl hC hkl
      have hC' : l ∈ (ext m I h h2 hm hmp hmax).N k := by
        rw [Ext.mem_N]; exact ((ext m I h h2 hm hmp hmax).off k l hkl).resolve_left hC
      by_cases hkc : k = A.c
      · subst hkc
        obtain ⟨a, rfl⟩ := (A.Nc l).mp hC'
        exact ⟨⟨a, 1⟩, inE a 1 le_rfl (by have := hP a; omega) hl, by simp only [Nat.sub_self]; rw [A.y0, Finset.pair_comm]⟩
      · obtain ⟨a, j, h1, h3, rfl⟩ := A.cover k hkc
        rcases (A.Ny a j h1 h3 l).mp hC' with rfl | ⟨h4, rfl⟩
        · exact ⟨⟨a, j⟩, inE a j h1 h3 hk, rfl⟩
        · refine ⟨⟨a, j + 1⟩, inE a (j + 1) (by omega) h4 hl, ?_⟩
          simp only [Nat.add_sub_cancel]; rw [Finset.pair_comm]
    obtain ⟨x, hx, he⟩ := key k l hk0 hl0 hC hkl
    refine ⟨x, hx, ?_⟩
    simp only
    rw [he, ← hT, un_hat]

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- **Slide**: along a path of five nodes. -/
theorem slide4 {v0 v1 v2 v3 v4 : Option B} (n0 : v0 ≠ none) (n1 : v1 ≠ none) (n2 : v2 ≠ none) (n3 : v3 ≠ none) (n4 : v4 ≠ none)
    (c01 : (ext m I h h2 hm hmp hmax).C v0 v1 = -1) (c12 : (ext m I h h2 hm hmp hmax).C v1 v2 = -1)
    (c23 : (ext m I h h2 hm hmp hmax).C v2 v3 = -1) (c34 : (ext m I h h2 hm hmp hmax).C v3 v4 = -1)
    (c02 : (ext m I h h2 hm hmp hmax).C v0 v2 = 0) (c03 : (ext m I h h2 hm hmp hmax).C v0 v3 = 0) (c04 : (ext m I h h2 hm hmp hmax).C v0 v4 = 0)
    (c13 : (ext m I h h2 hm hmp hmax).C v1 v3 = 0) (c14 : (ext m I h h2 hm hmp hmax).C v1 v4 = 0) (c24 : (ext m I h h2 hm hmp hmax).C v2 v4 = 0)
    (hc : ({v0, v1, v2, v3} : Finset (Option B)).card = ({v1, v2, v3, v4} : Finset (Option B)).card) :
    Eqv cs {v0, v1, v2, v3} {v1, v2, v3, v4} := by
  have sy := (ext m I h h2 hm hmp hmax).symm
  have dg := (ext m I h h2 hm hmp hmax).diag
  have c10 := (sy v1 v0).trans c01; have c21 := (sy v2 v1).trans c12; have c32 := (sy v3 v2).trans c23; have c43 := (sy v4 v3).trans c34
  have c20 := (sy v2 v0).trans c02; have c30 := (sy v3 v0).trans c03; have c40 := (sy v4 v0).trans c04
  have c31 := (sy v3 v1).trans c13; have c41 := (sy v4 v1).trans c14; have c42 := (sy v4 v2).trans c24
  have sub : ∀ (w : W) (u v : B → ℤ) (z : ℤ), ac m w (u - z • v) = ac m w u - z • ac m w v := by
    intro w u v z
    rw [sub_eq_add_neg, ac_add, ← neg_smul, ac_smul, neg_smul, ← sub_eq_add_neg]
  have a0 := ac_rn m I h h2 hm hmp hmax n0
  have a1 := ac_rn m I h h2 hm hmp hmax n1
  have a2 := ac_rn m I h h2 hm hmp hmax n2
  have a3 := ac_rn m I h h2 hm hmp hmax n3
  have a4 := ac_rn m I h h2 hm hmp hmax n4
  refine move m (mk := mk) (by simp [n0.symm, n1.symm, n2.symm, n3.symm]) (by simp [n1.symm, n2.symm, n3.symm, n4.symm]) hc
    (rn cs v0 * rn cs v1 * rn cs v2 * rn cs v3 * rn cs v4) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨v0, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨v1, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨v2, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module
  · refine ⟨v3, by simp, ?_⟩
    simp only [ac_mul, a0, a1, a2, a3, a4, sub, c01, c02, c03, c04, c10, c12, c13, c14, c20, c21, c23, c24, c30, c31, c32, c34, c40, c41, c42, c43, dg]
    module

set_option maxHeartbeats 3000000 in
/-- **`s = 1`: between three and seven.** -/
theorem cnt_one (hs : A.s = 1) {N : Finset B} (hN : ∀ i, i ∈ hat N ↔ 4 ≤ (ext m I h h2 hm hmp hmax).mu i) :
    3 ≤ (Cls cs (Λ N)).card ∧ (Cls cs (Λ N)).card ≤ 7 := by
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  have p0 : A.p 0 = 6 := by have := A.p0; omega
  have p1 : A.p 1 = 3 := by have := A.p1; omega
  have p2 : A.p 2 = 2 := by have := A.p2; omega
  have hM : (ext m I h h2 hm hmp hmax).mu A.c = 6 := by rw [A.M, hs, hb]; norm_num
  have q0 := A.q0
  have q1 : A.q 1 = 2 := by rw [A.q1, hs]; norm_num
  have q2 : A.q 2 = 3 := by rw [A.q2, hs, hb]; norm_num
  have k0 : ∀ k, k < 6 → (ext m I h h2 hm hmp hmax).mu (A.y 0 k) = 6 - k := fun k hk => by rw [A.mark 0 k (by omega), hM, q0, mul_one]
  have k1 : ∀ k, k < 3 → (ext m I h h2 hm hmp hmax).mu (A.y 1 k) = 6 - 2 * k := fun k hk => by rw [A.mark 1 k (by omega), hM, q1]; ring
  have k2 : ∀ k, k < 2 → (ext m I h h2 hm hmp hmax).mu (A.y 2 k) = 6 - 3 * k := fun k hk => by rw [A.mark 2 k (by omega), hM, q2]; ring
  have f3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a => by fin_cases a <;> simp
  have hatN : hat N = {A.y 0 2, A.y 0 1, A.c, A.y 1 1} := by
    ext i
    rw [hN]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      by_cases hic : i = A.c
      · simp [hic]
      obtain ⟨a, k, h1, h3, rfl⟩ := A.cover i hic
      rcases f3 a with rfl | rfl | rfl
      · rw [k0 k (by omega)] at hi
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl <;> simp
      · rw [k1 k (by omega)] at hi
        have : k = 1 := by omega
        subst this; simp
      · rw [k2 k (by omega)] at hi; omega
    · rintro (rfl | rfl | rfl | rfl)
      · rw [k0 2 (by norm_num)]; norm_num
      · rw [k0 1 (by norm_num)]; norm_num
      · rw [hM]; norm_num
      · rw [k1 1 (by norm_num)]; norm_num
  have yn := fun (a : Fin 3) (j : ℕ) (hj : j < A.p a) (h' : a ≠ 0 ∨ j + 1 < A.p 0) => y_none m I h h2 hm hmp hmax A a j hj h'
  have cn : A.c ≠ none := by have := yn 0 0 (by omega) (Or.inr (by omega)); rwa [A.y0] at this
  have n1 := yn 0 1 (by omega) (Or.inr (by omega))
  have n2 := yn 0 2 (by omega) (Or.inr (by omega))
  have n3 := yn 0 3 (by omega) (Or.inr (by omega))
  have n4 := yn 0 4 (by omega) (Or.inr (by omega))
  have m1 := yn 1 1 (by omega) (Or.inl (by decide))
  have l1 := yn 2 1 (by omega) (Or.inl (by decide))
  have sy := (ext m I h h2 hm hmp hmax).symm
  have d1 := A.ne 0 1 le_rfl (by omega)
  have d2 := A.ne 0 2 (by norm_num) (by omega)
  have d3 := A.ne 0 3 (by norm_num) (by omega)
  have e1 := A.ne 1 1 le_rfl (by omega)
  have g1 := A.ne 2 1 le_rfl (by omega)
  have dd : ∀ a k b l, 1 ≤ k → k < A.p a → 1 ≤ l → l < A.p b → (a ≠ b ∨ k ≠ l) → A.y a k ≠ A.y b l := by
    intro a k b l h1 h3 h4 h5 h6 he
    obtain ⟨h7, h8⟩ := A.inj a k b l h1 h3 h4 h5 he
    rcases h6 with h6 | h6
    · exact h6 h7
    · exact h6 h8
  have d12 := dd 0 1 0 2 (by omega) (by omega) (by omega) (by omega) (by right; decide)
  have d13 := dd 0 1 0 3 (by omega) (by omega) (by omega) (by omega) (by right; decide)
  have d23 := dd 0 2 0 3 (by omega) (by omega) (by omega) (by omega) (by right; decide)
  have r (a : Fin 3) (ha : a ≠ 0) : Eqv cs {A.y 0 3, A.y 0 2, A.y 0 1, A.c} {A.y 0 2, A.y 0 1, A.c, A.y a 1} := by
    have hpa : 1 < A.p a := by have := A.hp a; omega
    have na := yn a 1 hpa (Or.inl ha)
    have da := A.ne a 1 le_rfl hpa
    have x1 := dd 0 1 a 1 (by omega) (by omega) (by omega) hpa (Or.inl ha.symm)
    have x2 := dd 0 2 a 1 (by omega) (by omega) (by omega) hpa (Or.inl ha.symm)
    have x3 := dd 0 3 a 1 (by omega) (by omega) (by omega) hpa (Or.inl ha.symm)
    refine slide4 m I h h2 hm hmp hmax n3 n2 n1 cn na (A.adj 0 3 (by omega) (by omega)) (A.adj 0 2 (by omega) (by omega)) (A.adjc 0)
      (by rw [sy]; exact A.adjc a) (A.nadj 0 3 (by omega) (by omega)) (A.nadjc 0 3 (by omega) (by omega)) (A.nadj' ha.symm 3 1 (by omega) (by omega) le_rfl hpa)
      (A.nadjc 0 2 (by omega) (by omega)) (A.nadj' ha.symm 2 1 (by omega) (by omega) le_rfl hpa) (A.nadj' ha.symm 1 1 (by omega) (by omega) le_rfl hpa) ?_
    rw [Finset.card_insert_of_notMem (by simp [d23.symm, d13.symm, d3]), Finset.card_insert_of_notMem (by simp [d12.symm, d2]), Finset.card_pair d1,
      Finset.card_insert_of_notMem (by simp [d12.symm, d2, x2]), Finset.card_insert_of_notMem (by simp [d1, x1]), Finset.card_pair da.symm]
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  constructor
  · have hsub : ({un {A.y 0 3, A.y 0 2, A.y 0 1, A.c}, un {A.y 0 2, A.y 0 1, A.c, A.y 1 1}, un {A.y 0 2, A.y 0 1, A.c, A.y 2 1}} : Finset (Finset B)) ⊆ Cls cs (Λ N) := by
      intro U hU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rw [mem_Cls, hatN]
      rcases hU with rfl | rfl | rfl
      · rw [hat_un (by simp [n3.symm, n2.symm, n1.symm, cn.symm])]; exact r1
      · rw [hat_un (by simp [m1.symm, n2.symm, n1.symm, cn.symm])]; exact Eqv.refl _
      · rw [hat_un (by simp [l1.symm, n2.symm, n1.symm, cn.symm])]; exact r2.symm.trans r1
    have x31 := dd 0 3 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))
    have x32 := dd 0 3 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))
    have x12 := dd 1 1 2 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))
    have x21 := dd 0 2 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))
    have x11 := dd 0 1 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))
    have ne : ∀ T T' : Finset (Option B), none ∉ T → none ∉ T' → (∃ x ∈ T, x ∉ T') → un T ≠ un T' := by
      rintro T T' hT hT' ⟨x, hx, hx'⟩ he
      have := congrArg hat he
      rw [hat_un hT, hat_un hT'] at this
      rw [this] at hx; exact hx' hx
    have u12 := ne {A.y 0 3, A.y 0 2, A.y 0 1, A.c} {A.y 0 2, A.y 0 1, A.c, A.y 1 1} (by simp [n3.symm, n2.symm, n1.symm, cn.symm]) (by simp [m1.symm, n2.symm, n1.symm, cn.symm])
      ⟨A.y 0 3, by simp, by simp [d23.symm, d13.symm, d3, x31]⟩
    have u13 := ne {A.y 0 3, A.y 0 2, A.y 0 1, A.c} {A.y 0 2, A.y 0 1, A.c, A.y 2 1} (by simp [n3.symm, n2.symm, n1.symm, cn.symm]) (by simp [l1.symm, n2.symm, n1.symm, cn.symm])
      ⟨A.y 0 3, by simp, by simp [d23.symm, d13.symm, d3, x32]⟩
    have u23 := ne {A.y 0 2, A.y 0 1, A.c, A.y 1 1} {A.y 0 2, A.y 0 1, A.c, A.y 2 1} (by simp [m1.symm, n2.symm, n1.symm, cn.symm]) (by simp [l1.symm, n2.symm, n1.symm, cn.symm])
      ⟨A.y 1 1, by simp, by simp [x21.symm, x11.symm, e1, x12]⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [u12, u13]), Finset.card_pair u23] at this
    exact this
  · -- the code of a connected set of four nodes
    have hconn : Conn (ext m I h h2 hm hmp hmax) (hat N) := by
      rw [hatN]
      refine conn_of _ _ (fun P hP1 hP2 => ?_)
      have a21 := A.adj 0 2 (by omega) (by omega)
      have a1c := A.adjc 0
      have b1c := A.adjc 1
      have w1 := hP1 (A.y 0 2) (by simp) (A.y 0 1) (by simp) (by rw [a21]; norm_num)
      have w2 := hP1 (A.y 0 1) (by simp) (A.y 0 2) (by simp) (by rw [sy, a21]; norm_num)
      have w3 := hP1 (A.y 0 1) (by simp) A.c (by simp) (by rw [a1c]; norm_num)
      have w4 := hP1 A.c (by simp) (A.y 0 1) (by simp) (by rw [sy, a1c]; norm_num)
      have w5 := hP1 (A.y 1 1) (by simp) A.c (by simp) (by rw [b1c]; norm_num)
      have w6 := hP1 A.c (by simp) (A.y 1 1) (by simp) (by rw [sy, b1c]; norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, forall_eq_or_imp, forall_eq] at hP2 ⊢
      tauto
    have hprop : ∀ U ∈ Cls cs (Λ N), Conn (ext m I h h2 hm hmp hmax) (hat U) ∧ (hat U).card = 4 := by
      intro U hU
      obtain ⟨w, hw⟩ := mem_Cls.mp hU
      rw [un_hat, un_hat] at hw
      refine ⟨conn_cls m I h h2 hm hmp hmax hw hconn, ?_⟩
      have g1 := congrArg (fun X : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ X) hw
      beta_reduce at g1
      rw [finrank_map, finrank_std, finrank_std] at g1
      have g2 := card_hat U; have g3 := card_hat N
      have g4 : (hat N).card = 4 := by
        rw [hatN, Finset.card_insert_of_notMem (by simp [d12.symm, d2, dd 0 2 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))]),
          Finset.card_insert_of_notMem (by simp [d1, dd 0 1 1 1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide))]), Finset.card_pair e1.symm]
      omega
    let code : Finset B → Bool × Bool × Bool × Bool := fun U =>
      (decide (A.c ∈ hat U), decide (A.y 1 1 ∈ hat U), decide (A.y 1 2 ∈ hat U), decide (A.y 2 1 ∈ hat U))
    -- down along an arm to the branch node
    have down : ∀ T : Finset (Option B), Conn (ext m I h h2 hm hmp hmax) T → ∀ a j, 1 ≤ j → j < A.p a → A.y a j ∈ T → A.y a (j - 1) ∈ T ∨
        ∀ x ∈ T, ∃ l, j ≤ l ∧ l < A.p a ∧ x = A.y a l := by
      intro T hT a j h1 h3 h4
      by_contra hc
      push Not at hc
      obtain ⟨h5, x, hx, h6⟩ := hc
      obtain ⟨i, hi, k, hk, hk1, hC⟩ := hT (T.filter (fun x => ∃ l, j ≤ l ∧ l < A.p a ∧ x = A.y a l)) (Finset.filter_subset _ _)
        ⟨A.y a j, Finset.mem_filter.mpr ⟨h4, j, le_rfl, h3, rfl⟩⟩ (fun he => by
          rw [← he] at hx
          obtain ⟨_, l, h7, h8, h9⟩ := Finset.mem_filter.mp hx
          exact h6 l h7 h8 h9)
      obtain ⟨_, l, h7, h8, rfl⟩ := Finset.mem_filter.mp hi
      have hne : A.y a l ≠ k := by rintro rfl; exact hk1 hi
      have h9 : k ∈ (ext m I h h2 hm hmp hmax).N (A.y a l) := by
        rw [Ext.mem_N]; exact ((ext m I h h2 hm hmp hmax).off _ _ hne).resolve_left hC
      rcases (A.Ny a l (by omega) h8 k).mp h9 with rfl | ⟨h10, rfl⟩
      · by_cases h11 : l = j
        · subst h11; exact h5 hk
        · exact hk1 (Finset.mem_filter.mpr ⟨hk, l - 1, by omega, by omega, rfl⟩)
      · exact hk1 (Finset.mem_filter.mpr ⟨hk, l + 1, by omega, h10, rfl⟩)
    -- without the branch node: the four nodes of arm 0
    have noc : ∀ U ∈ Cls cs (Λ N), A.c ∉ hat U → hat U = {A.y 0 1, A.y 0 2, A.y 0 3, A.y 0 4} := by
      intro U hU hc
      obtain ⟨hT, h4⟩ := hprop U hU
      have hne : (hat U).Nonempty := by rw [← Finset.card_pos]; omega
      obtain ⟨x, hx⟩ := hne
      have hxc : x ≠ A.c := fun he => hc (by rw [← he]; exact hx)
      obtain ⟨a, k, h1, h3, rfl⟩ := A.cover x hxc
      have hall : ∃ j, 1 ≤ j ∧ j < A.p a ∧ ∀ x ∈ hat U, ∃ l, j ≤ l ∧ l < A.p a ∧ x = A.y a l := by
        have : ∀ k, 1 ≤ k → k < A.p a → A.y a k ∈ hat U → ∃ j, 1 ≤ j ∧ j < A.p a ∧ ∀ x ∈ hat U, ∃ l, j ≤ l ∧ l < A.p a ∧ x = A.y a l := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ k ih =>
            intro h1 h3 h5
            rcases down _ hT a (k + 1) h1 h3 h5 with h6 | h6
            · rw [Nat.add_sub_cancel] at h6
              by_cases h7 : k = 0
              · subst h7; rw [A.y0] at h6; exact absurd h6 hc
              · exact ih (by omega) (by omega) h6
            · exact ⟨k + 1, h1, h3, h6⟩
        exact this k h1 h3 hx
      obtain ⟨j, hj1, _, hall⟩ := hall
      have hsub : hat U ⊆ (Finset.Ico 1 (if a = 0 then 5 else A.p a)).image (fun l => A.y a l) := by
        intro x hx
        obtain ⟨l, h5, h6, rfl⟩ := hall x hx
        refine Finset.mem_image.mpr ⟨l, Finset.mem_Ico.mpr ⟨by omega, ?_⟩, rfl⟩
        by_cases ha : a = 0
        · subst ha
          rw [ite_eq_left rfl]
          by_contra h7
          have h8 : l = 5 := by omega
          have h9 : none = A.y 0 (A.p 0 - 1) := A.ho
          rw [p0] at h9
          rw [h8, ← h9] at hx
          exact none_hat U hx
        · rw [ite_eq_right ha]; exact h6
      have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
      rw [h4, Nat.card_Ico] at hcard
      rcases f3 a with rfl | rfl | rfl
      · rw [ite_eq_left rfl] at hsub hcard
        have hsub' : hat U ⊆ {A.y 0 1, A.y 0 2, A.y 0 3, A.y 0 4} := by
          intro x hx
          obtain ⟨l, h5, rfl⟩ := Finset.mem_image.mp (hsub hx)
          rw [Finset.mem_Ico] at h5
          have : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
        exact Finset.eq_of_subset_of_card_le hsub' (by rw [h4]; exact Finset.card_le_four)
      · rw [ite_eq_right (by decide)] at hcard; omega
      · rw [ite_eq_right (by decide)] at hcard; omega
    -- with the branch node: an initial part of each arm
    have ini : ∀ U ∈ Cls cs (Λ N), A.c ∈ hat U → ∀ a j, 1 ≤ j → j < A.p a → A.y a j ∈ hat U → A.y a (j - 1) ∈ hat U := by
      intro U hU hc a j h1 h3 h4
      refine (down _ (hprop U hU).1 a j h1 h3 h4).resolve_right (fun h5 => ?_)
      obtain ⟨l, h6, h7, h8⟩ := h5 _ hc
      exact A.ne a l (by omega) h7 h8.symm
    have low : ∀ U ∈ Cls cs (Λ N), A.c ∈ hat U → ∀ j l, 1 ≤ j → j ≤ l → l < 6 → A.y 0 l ∈ hat U → A.y 0 j ∈ hat U := by
      intro U hU hc j l h1 h3 h4 h5
      induction l with
      | zero => omega
      | succ l ih =>
        by_cases h6 : j = l + 1
        · rw [h6]; exact h5
        · exact ih (by omega) (by omega) (ini U hU hc 0 (l + 1) (by omega) (by omega) h5)
    have hinj : ∀ U ∈ Cls cs (Λ N), ∀ V ∈ Cls cs (Λ N), code U = code V → U = V := by
      intro U hU V hV he
      simp only [code, Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨hc, h11, h12, h21⟩ := he
      have hhat : hat U = hat V := by
        by_cases hcU : A.c ∈ hat U
        · have hcV := hc.mp hcU
          -- one of the two contains the other
          have main : ∀ U ∈ Cls cs (Λ N), ∀ V ∈ Cls cs (Λ N), A.c ∈ hat U → A.c ∈ hat V → (A.y 1 1 ∈ hat U → A.y 1 1 ∈ hat V) →
              (A.y 1 2 ∈ hat U → A.y 1 2 ∈ hat V) → (A.y 2 1 ∈ hat U → A.y 2 1 ∈ hat V) →
              (∀ l, 1 ≤ l → l < 6 → A.y 0 l ∈ hat U → A.y 0 l ∈ hat V) → hat U = hat V := by
            intro U hU V hV hcU hcV a11 a12 a21 a0
            refine Finset.eq_of_subset_of_card_le ?_ (by rw [(hprop U hU).2, (hprop V hV).2])
            intro x hx
            by_cases hxc : x = A.c
            · rw [hxc]; exact hcV
            obtain ⟨a, k, h1, h3, rfl⟩ := A.cover x hxc
            rcases f3 a with rfl | rfl | rfl
            · exact a0 k h1 (by omega) hx
            · have : k = 1 ∨ k = 2 := by omega
              rcases this with rfl | rfl
              · exact a11 hx
              · exact a12 hx
            · have : k = 1 := by omega
              subst this; exact a21 hx
          by_cases hall : ∀ l, 1 ≤ l → l < 6 → A.y 0 l ∈ hat U → A.y 0 l ∈ hat V
          · exact main U hU V hV hcU hcV h11.mp h12.mp h21.mp hall
          · push Not at hall
            obtain ⟨l, h1, h3, h4, h5⟩ := hall
            refine (main V hV U hU hcV hcU h11.mpr h12.mpr h21.mpr (fun j h6 h7 h8 => ?_)).symm
            by_cases h9 : j ≤ l
            · exact low U hU hcU j l h6 h9 h3 h4
            · exact absurd (low V hV hcV l j h1 (by omega) h7 h8) h5
        · rw [noc U hU hcU, noc V hV (fun h => hcU (hc.mpr h))]
      rw [← un_hat U, ← un_hat V, hhat]
    have himg : (Cls cs (Λ N)).image code ⊆ Finset.univ.filter (fun x : Bool × Bool × Bool × Bool =>
        (x.1 = true ∧ (x.2.2.1 = true → x.2.1 = true)) ∨ x = (false, false, false, false)) := by
      intro x hx
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hc : A.c ∈ hat U
      · left
        simp only [code, decide_eq_true_eq]
        exact ⟨hc, fun h5 => ini U hU hc 1 2 (by omega) (by omega) h5⟩
      · right
        have h5 := noc U hU hc
        have o1 : A.y 1 1 ∉ hat U := by
          rw [h5]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h) <;> exact dd 1 1 0 _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide)) h
        have o2 : A.y 1 2 ∉ hat U := by
          rw [h5]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h) <;> exact dd 1 2 0 _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide)) h
        have o3 : A.y 2 1 ∉ hat U := by
          rw [h5]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h) <;> exact dd 2 1 0 _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by decide)) h
        simp [code, hc, o1, o2, o3]
    calc (Cls cs (Λ N)).card = ((Cls cs (Λ N)).image code).card := (Finset.card_image_of_injOn (fun U hU V hV he => hinj U hU V hV he)).symm
      _ ≤ _ := Finset.card_le_card himg
      _ = 7 := by decide

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

theorem faithful (cs : CoxeterSystem M W) {w : W} (h : ∀ x : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w x = x) : w = 1 := by
  obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun _ => (1 : ℝ))
  have h1 := ((HXP2CFACEAux.stab cs p (fun i => by rw [hp]; norm_num)).2 w).mp (h p)
  have h2 : {i | Bf (α i) p = 0} = ∅ := by ext i; simp [hp]
  rw [h2] at h1
  have h3 : F16.parabolic cs (∅ : Set B) = ⊥ := by
    rw [eq_bot_iff, F16.Glue.parabolic_le_iff]
    intro i hi; exact absurd hi (Set.notMem_empty i)
  rw [h3] at h1; exact Subgroup.mem_bot.mp h1

/-- The order of the group from the value at `-1`. -/
theorem order_eq {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) :
    (-1) ^ Fintype.card B * P2T1.chiX cs μ ⊤ (-1) = (Fintype.card W : ℤ) := by
  have h1 := at_neg hμ (top_flat (cs := cs))
  have h2 : Nat.card {w : W // ∀ x ∈ (⊤ : 𝒮), σ w x = x} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨1, fun x _ => F16.Glue.geometricRepresentation_one_apply cs x⟩⟩
    apply Subtype.ext
    rw [faithful cs (fun x => a.2 x trivial), faithful cs (fun x => b.2 x trivial)]
  have h3 : Cls cs (⊤ : 𝒮) = {Finset.univ} := by
    ext U
    simp only [Cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu⟩
      have h4 := congrArg (fun X : 𝒮 => Module.finrank ℝ X) hu
      beta_reduce at h4
      rw [finrank_map, finrank_std, finrank_top, Module.finrank_finsupp_self] at h4
      exact Finset.card_eq_iff_eq_univ U |>.mp h4
    · rintro rfl
      refine ⟨1, ?_⟩
      rw [map_one]
      rw [eq_top_iff]; intro x _
      rw [HXP2CFACEAux.mem_YU]; intro i hi; exact absurd (Finset.mem_univ i) hi
  have h5 : Nat.card (Stab cs (⊤ : 𝒮)) = Fintype.card W := by
    have : Stab cs (⊤ : 𝒮) = ⊤ := by
      rw [eq_top_iff]; intro w _
      rw [mem_Stab, eq_top_iff]; intro x _
      exact ⟨σ w⁻¹ x, trivial, F16.Glue.geometricRepresentation_apply_inv_apply cs w x⟩
    rw [this, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  rw [h2, h3, h5, finrank_top, Module.finrank_finsupp_self] at h1
  simpa using h1

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- **Thirteen does not divide the order of the group** when `s = 1`. -/
theorem not_dvd (hs : A.s = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) : ¬ 13 ∣ Fintype.card W := by
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  have hn : Fintype.card B = 8 := by have := A.card; rw [Fintype.card_option] at this; omega
  have h30 : ∑ i, (ext m I h h2 hm hmp hmax).mu i = 30 := by
    have htot := A.deficits.2.2.2
    rw [hs, hb] at htot; push_cast at htot; linarith
  have htop : Module.finrank ℝ (⊤ : 𝒮) = 8 := by rw [finrank_top, Module.finrank_finsupp_self, hn]
  let T : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have hz : ∀ t ∈ T, P2T1.chiX cs μ ⊤ t = 0 := by
    intro t ht
    have g : Std.Good (ext m I h h2 hm hmp hmax) 8 t := by
      have h1 : 1 ≤ t ∧ t < 30 ∧ ¬ 2 ∣ t ∧ ¬ 3 ∣ t ∧ ¬ 5 ∣ t := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      refine ⟨h1.1, fun i => A.coprime h1.2.2.1 h1.2.2.2.1 (fun _ => h1.2.2.2.2) i, fun S hS => ?_⟩
      have h3 : S = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Fintype.card_option, hn]
        have := Finset.card_le_univ S
        rw [Fintype.card_option, hn] at this; omega
      rw [h3, h30]; have := h1.2.1; omega
    exact zero_of_excl m hm hmp hmax hμ top_flat (by rw [htop]; exact good_excl m I h h2 hm hmp hmax g)
  obtain ⟨e, he⟩ := pf_top (cs := cs) hμ
  have hTsub : T ⊆ Finset.univ.image e := by
    intro t ht
    have h1 := hz t ht
    rw [he] at h1
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h1
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by have : (t : ℤ) = e i := by linarith
                                                         exact_mod_cast this.symm⟩
  have hTc : T.card = 8 := by decide
  have hic : (Finset.univ.image e).card ≤ 8 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin, hn]
  have hTeq : T = Finset.univ.image e := Finset.eq_of_subset_of_card_le hTsub (by rw [hTc]; exact hic)
  have hinj : Set.InjOn e (Finset.univ : Finset (Fin (Fintype.card B))) := by
    apply Finset.injOn_of_card_image_eq
    rw [← hTeq, hTc, Finset.card_univ, Fintype.card_fin, hn]
  have h1 := order_eq (cs := cs) hμ
  have hpow : (-1 : ℤ) ^ Fintype.card B = 1 := by rw [hn]; norm_num
  rw [he, hpow, one_mul] at h1
  have h3 : ∏ i, ((-1 : ℤ) - (e i : ℤ)) = ∏ t ∈ T, ((-1 : ℤ) - (t : ℤ)) := by
    rw [hTeq, Finset.prod_image hinj]
  rw [h3] at h1
  have h4 : ∏ t ∈ T, ((-1 : ℤ) - (t : ℤ)) = 696729600 := by decide
  rw [h4] at h1
  have h5 : Fintype.card W = 696729600 := by exact_mod_cast h1.symm
  rw [h5]; norm_num

include m in
theorem fw_mul (v w : W) (Y : B → ℤ) : fw m (v * w) Y = fw m w (fw m v Y) := by
  funext i
  change val Y _ = val (fw m v Y) _
  rw [val_fw, ac_mul]

include m in
/-- Each functional goes to a dominant one. -/
theorem to_dom (Y : B → ℤ) : ∃ w : W, ∀ i, 0 ≤ fw m w Y i := by
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image (Finset.univ : Finset W) (fun w => Ht Φ (fw m w Y)) ⟨1, Finset.mem_univ 1⟩
  refine ⟨w, fun i => ?_⟩
  have h1 := hw (w * cs.simple i) (Finset.mem_univ _)
  rw [fw_mul, fw_sr, Ht_sr] at h1
  omega

include I h h2 hm hmp hmax in
/-- The stabilizer of a point is the stabilizer of its flat when `t` is prime to the order of the group. -/
theorem free_prime {t : ℕ} [NeZero t] (hco : Nat.Coprime (Fintype.card W) t) (hcm : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X) (y : B → ZMod t)
    (hy : mf cs s Φ t y = X) (v : W) : tw m t v y = y ↔ ∀ x ∈ X, σ v x = x := by
  constructor
  · intro hv x hx
    set o := orderOf v with ho
    have ho0 : 0 < o := orderOf_pos v
    let S : B → ℤ := ∑ k ∈ Finset.range o, fw m (v ^ k) (lift t y)
    have hfwadd : ∀ (w : W) (f : ℕ → B → ℤ) (R : Finset ℕ), fw m w (∑ k ∈ R, f k) = ∑ k ∈ R, fw m w (f k) := by
      intro w f R; funext i
      simp only [fw, val, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hS : fw m v S = S := by
      simp only [S]
      rw [hfwadd]
      have h3 : ∀ k, fw m v (fw m (v ^ k) (lift t y)) = fw m (v ^ (k + 1)) (lift t y) := fun k => by rw [← fw_mul, pow_succ]
      simp only [h3]
      have h4 := Finset.sum_range_succ (fun k => fw m (v ^ k) (lift t y)) o
      have h5 := Finset.sum_range_succ' (fun k => fw m (v ^ k) (lift t y)) o
      rw [h5] at h4
      beta_reduce at h4
      rw [ho, pow_orderOf_eq_one, pow_zero, ← ho] at h4
      exact add_right_cancel h4
    have hpow : ∀ k, tw m t (v ^ k) y = y := by
      intro k
      induction k with
      | zero => rw [pow_zero, tw_one]
      | succ k ih => rw [pow_succ, tw_mul, ih, hv]
    have hlift : red t (lift t y) = y := by
      funext i; simp only [red, lift]; push_cast; rw [ZMod.natCast_val, ZMod.cast_id]
    have hSy : ∀ d, ((val S d : ℤ) : ZMod t) = o * zv t y d := by
      intro d
      have h3 : val S d = ∑ k ∈ Finset.range o, val (fw m (v ^ k) (lift t y)) d := by
        simp only [S, val, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h3, Int.cast_sum]
      have h4 : ∀ k ∈ Finset.range o, ((val (fw m (v ^ k) (lift t y)) d : ℤ) : ZMod t) = zv t y d := by
        intro k _
        rw [← zv_red, ← tw_red, hlift, hpow]
      rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hunit : IsUnit ((o : ℕ) : ZMod t) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_card) hco
    obtain ⟨w, hw⟩ := to_dom m S
    have h6 : fw m (w⁻¹ * v * w) (fw m w S) = fw m w S := by
      rw [← fw_mul]
      have e : w * (w⁻¹ * v * w) = v * w := by group
      rw [e, fw_mul, hS]
    have h7 := (fix_dom m hw (w⁻¹ * v * w)).mp h6 (σ w⁻¹ x) (by
      rw [HXP2CFACEAux.mem_YU]
      intro i hi
      have h8 : fw m w S i = 0 := by
        by_contra hc; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
      have h9 : ((val S (ac m w (Pi.single i 1)) : ℤ) : ZMod t) = 0 := by
        have : val S (ac m w (Pi.single i 1)) = 0 := h8
        rw [this]; simp
      rw [hSy] at h9
      have h10 := (hunit.mul_right_eq_zero).mp h9
      rw [← hy] at hx
      have h11 := (mem_mf m t y x).mp hx _ (ac_root m w (Φ.simple_mem i)) h10
      rw [sv_ac, sv_single, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h11
      have h12 := (mul_eq_zero.mp h11).resolve_left (m.pos i).ne'
      rw [← F16.Glue.geometricForm_geometricRepresentation cs w, F16.Glue.geometricRepresentation_apply_inv_apply]
      exact h12)
    have h8 := congrArg (σ w) h7
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h8
    have e' : v = w * (w⁻¹ * v * w) * w⁻¹ := by group
    calc σ v x = σ (w * (w⁻¹ * v * w) * w⁻¹) x := by rw [← e']
      _ = σ w (σ (w⁻¹ * v * w) (σ w⁻¹ x)) := by rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply]
      _ = x := h8
  · intro hv
    obtain ⟨U, u, hu⟩ := HXP53AAux.flat_is_translated_face cs hX
    have h3 : v ∈ (F16.parabolic cs {i | i ∉ U}).map (MulAut.conj u).toMonoidHom := by
      have e1 := HXP53AAux.translated_pointwise cs U u
      beta_reduce at e1
      rw [← e1]
      change v ∈ HXP2CFACEAux.fixer cs (((Λ U).map (σ u) : 𝒮) : Set (B →₀ ℝ))
      rw [hu]; exact hv
    obtain ⟨v', hv', rfl⟩ := h3
    have hkill := (mf_le m t hm hmp hmax hcm y hX).mp hy.le
    let P : Subgroup W :=
      { carrier := {w | tw m t (u * w * u⁻¹) y = y}
        one_mem' := by
          change tw m t (u * 1 * u⁻¹) y = y
          rw [mul_one, mul_inv_cancel, tw_one]
        mul_mem' := by
          intro a b (ha : tw m t _ y = y) (hb : tw m t _ y = y)
          change tw m t (u * (a * b) * u⁻¹) y = y
          have : u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by group
          rw [this, tw_mul, ha, hb]
        inv_mem' := by
          intro a (ha : tw m t _ y = y)
          change tw m t (u * a⁻¹ * u⁻¹) y = y
          conv_lhs => rw [← ha]
          rw [← tw_mul]
          have : (u * a * u⁻¹) * (u * a⁻¹ * u⁻¹) = 1 := by group
          rw [this, tw_one] }
    have hle : F16.parabolic cs {i | i ∉ U} ≤ P := by
      rw [F16.Glue.parabolic_le_iff]
      intro i hi
      change tw m t (u * cs.simple i * u⁻¹) y = y
      funext j
      change zv t y (ac m _ _) = _
      rw [ac_mul, ac_mul, ac_simple, rf]
      have hz : zv t y (ac m u (Pi.single i 1)) = 0 := by
        apply hkill
        refine ⟨ac_root m u (Φ.simple_mem i), fun x hx => ?_⟩
        rw [← hu] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        rw [sv_ac, F16.Glue.geometricForm_geometricRepresentation, sv_single, map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs U z).mp hz i hi, smul_zero]
      have hlin : ∀ (a b : B → ℤ) (k : ℤ), zv t y (a - k • b) = zv t y a - k * zv t y b := by
        intro a b k
        simp only [zv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hsub : ∀ (a b : B → ℤ) (k : ℤ), ac m u (a - k • b) = ac m u a - k • ac m u b := by
        intro a b k
        rw [sub_eq_add_neg, ac_add, ← neg_smul, ac_smul, neg_smul, ← sub_eq_add_neg]
      rw [hsub, hlin, hz, mul_zero, sub_zero, ac_inv, zv_single]
    exact hle hv'

/-- **Divisibility at thirteen.** -/
theorem div_13 (hs : A.s = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (hd : Module.finrank ℝ X = 4)
    (hne : P2T1.chiX cs μ X 11 ≠ 0) : ∃ r : ℕ, P2T1.chiX cs μ X 13 = r * P2T1.chiX cs μ X 11 := by
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  have c11 : ∀ i, Nat.Coprime 11 (mk i) := fun i => Nat.isCoprime_iff_coprime.mp (A.coprime (t := 11) (by norm_num) (by norm_num) (by norm_num) (some i))
  have c13 : ∀ i, Nat.Coprime 13 (mk i) := fun i => Nat.isCoprime_iff_coprime.mp (A.coprime (t := 13) (by norm_num) (by norm_num) (by norm_num) (some i))
  have e11 := chi_eq_card m 11 hm hmp hmax c11 hμ hX
  have e13 := chi_eq_card m 13 hm hmp hmax c13 hμ hX
  push_cast at e11 e13
  have hne' : ∃ y : B → ZMod 11, mf cs s Φ 11 y = X := by
    rw [e11] at hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod 11 => mf cs s Φ 11 y = X)).card ≠ 0))
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have k1 := count_m m I h h2 hm hmp hmax A (t := 11) (by rw [hb]; norm_num) (X := X) (by omega) hne'
  have hcop : Nat.Coprime (Fintype.card W) 13 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (not_dvd m I h h2 hm hmp hmax A hs hμ)).symm
  obtain ⟨r, h1, _⟩ := orbit_count m 13 X (Nat.card {w : W // ∀ x ∈ X, σ w x = x}) (fun y hy =>
    Nat.card_congr (Equiv.subtypeEquivRight (free_prime m I h h2 hm hmp hmax hcop c13 hX y hy)))
  refine ⟨r, ?_⟩
  rw [← k1, ← mul_assoc] at h1
  have hk : 0 < Nat.card {w : W // ∀ x ∈ X, σ w x = x} := by
    haveI : Nonempty {w : W // ∀ x ∈ X, σ w x = x} := ⟨⟨1, fun x _ => F16.Glue.geometricRepresentation_one_apply cs x⟩⟩
    exact Nat.card_pos
  have h3 := Nat.eq_of_mul_eq_mul_right hk h1
  rw [e11, e13, h3]; push_cast; rfl

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Λ" => P2FCS.YU cs

/-- The second coefficient is the number of walls. -/
theorem walls_coeff {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) {d : ℕ}
    (hd : Module.finrank ℝ X = d + 1) (u : Polynomial ℤ) (h : ∀ t : ℤ, P2T1.chiX cs μ X t = u.eval t) :
    u.coeff d = -((HXP53AAux.wallsOf cs X).card : ℤ) := by
  have hfin : {Y : 𝒮 | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := (HXP1FLMAux.flats_finite cs).subset (fun _ hY => hY.1)
  let p : Polynomial ℤ := ∑ Y ∈ hfin.toFinset, Polynomial.C (μ X Y) * Polynomial.X ^ Module.finrank ℝ Y
  have hpu : p = u := by
    apply Polynomial.funext
    intro t
    have hsum : P2T1.chiX cs μ X t = ∑ Y ∈ hfin.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
      apply finsum_cond_eq_sum_of_cond_iff
      intro Y _
      exact hfin.mem_toFinset.symm
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [← hsum, h]
  rw [← hpu]
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have : HXP53AAux.wallsOf cs X = hfin.toFinset.filter (fun Y : 𝒮 => d = Module.finrank ℝ Y) := by
    ext Y
    rw [HXP53AAux.mem_wallsOf, Finset.mem_filter, hfin.mem_toFinset]
    constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, h4⟩, by omega⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩; exact ⟨h3, h4, by omega⟩
  rw [Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_neg_distrib]
  conv_rhs => rw [this]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun Y hY => ?_)
  split_ifs with h3
  · rw [mu_wall hμ hX (by rw [this]; exact Finset.mem_filter.mpr ⟨hY, h3⟩)]; simp
  · simp

/-- **The last quadratic factor.** -/
theorem quad_of_zeros {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (T : Finset ℕ) (hT : Module.finrank ℝ X = T.card + 2) (h0 : ∀ t ∈ T, P2T1.chiX cs μ X t = 0) :
    ∃ p c : ℤ, (∀ t : ℤ, P2T1.chiX cs μ X t = (∏ x ∈ T, (t - (x : ℤ))) * (t ^ 2 - p * t + c)) ∧
      ((HXP53AAux.wallsOf cs X).card : ℤ) = p + ∑ x ∈ T, (x : ℤ) := by
  have hne : X ≠ ⊥ := by rintro rfl; simp at hT
  obtain ⟨q, hq, hdeg, he⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hne
  let p : Polynomial ℤ := (Polynomial.X - Polynomial.C 1) * q
  have hp : p.Monic := (Polynomial.monic_X_sub_C 1).mul hq
  have hpd : p.natDegree = Module.finrank ℝ X := by
    rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  have hpe : ∀ t : ℤ, P2T1.chiX cs μ X t = p.eval t := fun t => by rw [he]; simp [p]
  let u : Polynomial ℤ := ∏ t ∈ T, (Polynomial.X - Polynomial.C (t : ℤ))
  have hu : u.Monic := Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)
  have hud : u.natDegree = T.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C _)]
    exact (Finset.sum_congr rfl (fun t _ => Polynomial.natDegree_X_sub_C _)).trans (by simp)
  have hdvd : u ∣ p := by
    have h1 : (T.val.map (fun t : ℕ => (t : ℤ))) ≤ p.roots := by
      rw [Multiset.le_iff_subset (Multiset.Nodup.map (fun a b h => by exact_mod_cast h) T.nodup)]
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
      rw [Polynomial.mem_roots hp.ne_zero]
      exact (hpe t).symm.trans (h0 t ht)
    have h2 := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp.ne_zero _).mpr h1
    rw [Multiset.map_map] at h2
    exact h2
  obtain ⟨r, hr⟩ := hdvd
  have hrm : r.Monic := hu.of_mul_monic_left (hr ▸ hp)
  have hrd : r.natDegree = 2 := by
    have := hu.natDegree_mul hrm
    rw [← hr, hpd, hud] at this; omega
  have hre : ∀ t : ℤ, r.eval t = t ^ 2 - (-(r.coeff 1)) * t + r.coeff 0 := by
    intro t
    rw [Polynomial.eval_eq_sum_range, hrd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have : r.coeff 2 = 1 := by rw [← hrd]; exact hrm
    rw [this]; ring
  refine ⟨-(r.coeff 1), r.coeff 0, fun t => ?_, ?_⟩
  · rw [hpe, hr, Polynomial.eval_mul, hre]
    congr 1
    simp only [u, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  · have h1 := walls_coeff hμ hX (d := T.card + 1) (by omega) p hpe
    have h2 := hu.nextCoeff_mul hrm
    have h3 : u.nextCoeff = -∑ x ∈ T, (x : ℤ) := Polynomial.prod_X_sub_C_nextCoeff (s := T) (fun x : ℕ => (x : ℤ))
    rw [← hr, h3, Polynomial.nextCoeff_of_natDegree_pos (by omega), Polynomial.nextCoeff_of_natDegree_pos (by omega), hpd, hrd, hT] at h2
    have e : T.card + 2 - 1 = T.card + 1 := by omega
    rw [e, h1] at h2
    norm_num at h2 ⊢
    linarith

/-- The arithmetic for `s = 1`. -/
theorem arith_one (p c k r : ℤ) (hk : 3 ≤ k) (hk' : k ≤ 7) (hr : 0 ≤ r) (h1 : 16 * (1 + p + c) = k * (40 * (121 - 11 * p + c)))
    (h2 : 72 * (169 - 13 * p + c) = r * (40 * (121 - 11 * p + c))) (h3 : 0 < 121 - 11 * p + c) (h4 : 0 ≤ 289 - 17 * p + c) :
    64 - 8 * p + c = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 121 - 11 * p + c := ⟨_, rfl⟩
  rw [← hu] at h1 h2 h3
  have hc : c = u - 121 + 11 * p := by linarith
  subst hc
  have h5 : u * (20 * r + 15 * k - 42) = 1008 := by linarith
  have hdvd : u ∣ 1008 := Dvd.intro _ h5
  have hu1 : u ≤ 336 := by
    have : 3 ≤ 20 * r + 15 * k - 42 := by omega
    nlinarith
  have hk5 : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have hun : u.toNat ∈ Nat.divisors 1008 := by
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num⟩
    have : ((u.toNat : ℕ) : ℤ) ∣ ((1008 : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg h3.le]; exact_mod_cast hdvd
    exact_mod_cast this
  have hlist : Nat.divisors 1008 = {1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 18, 21, 24, 28, 36, 42, 48, 56, 63, 72, 84, 112, 126, 144, 168, 252, 336, 504, 1008} := by decide +kernel
  rw [hlist] at hun
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h3.le
  subst hn
  rw [show ((n : ℤ)).toNat = n from Int.toNat_natCast n] at hun
  simp only [Finset.mem_insert, Finset.mem_singleton] at hun
  rcases hun with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> push_cast at * <;> omega

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- From the values at `m` and `-1`: the count of standard flats is the ratio. -/
theorem ratio {t : ℕ} [NeZero t] (ht : (t : ℤ) = 7 + 4 * A.b) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X + A.s = 4 + A.b) (hne : P2T1.chiX cs μ X t ≠ 0) :
    0 < P2T1.chiX cs μ X t ∧ (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-1) = (Cls cs X).card * P2T1.chiX cs μ X t ∧
    ∃ N : Finset B, A.Shape (fun k => k ∈ hat N) ∧ (Cls cs X).card = (Cls cs (Λ N)).card ∧ ∀ x : ℤ, P2T1.chiX cs μ (Λ N) x = P2T1.chiX cs μ X x := by
  have hb := A.hb
  have hco : ∀ i, Nat.Coprime t (mk i) := by
    have ht2 : t = 7 ∧ A.b = 0 ∨ t = 11 := by omega
    intro i
    apply Nat.isCoprime_iff_coprime.mp
    have hsb := A.hsb
    rcases ht2 with ⟨rfl, hb0⟩ | rfl
    · exact A.coprime (by norm_num) (by norm_num) (by norm_num) (some i)
    · exact A.coprime (by norm_num) (by norm_num) (by norm_num) (some i)
  have e1 := chi_eq_card m t hm hmp hmax hco hμ hX
  have hne' : ∃ y : B → ZMod t, mf cs s Φ t y = X := by
    rw [e1] at hne
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X)).card ≠ 0))
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have k1 := count_m m I h h2 hm hmp hmax A ht hd hne'
  have k2 := at_neg hμ hX
  have hk : 0 < Nat.card {w : W // ∀ x ∈ X, σ w x = x} := by
    haveI : Nonempty {w : W // ∀ x ∈ X, σ w x = x} := ⟨⟨1, fun x _ => F16.Glue.geometricRepresentation_one_apply cs x⟩⟩
    exact Nat.card_pos
  refine ⟨lt_of_le_of_ne (by rw [e1]; positivity) hne.symm, ?_, ?_⟩
  · rw [← k1] at k2
    push_cast at k2
    rw [← e1, ← mul_assoc] at k2
    exact mul_right_cancel₀ (by exact_mod_cast hk.ne') k2
  · obtain ⟨y, hy⟩ := hne'
    obtain ⟨w, Y, _, _, _, hlt, h5, _, h7⟩ := point_form m I h h2 hm hmp hmax A ht hd hy
    refine ⟨supp Y, ?_, ?_, fun x => ?_⟩
    · have he : (fun k => aff mk t Y k = 0) = fun k => k ∈ hat (supp Y) := by
        funext k
        rcases k with _ | i
        · apply propext
          constructor
          · intro h0; change (t : ℤ) - _ = 0 at h0; omega
          · intro h0; exact absurd h0 (none_hat _)
        · apply propext
          rw [mem_hat]
          change Y i = 0 ↔ _
          constructor
          · intro h0; exact ⟨i, by simp [supp, h0], rfl⟩
          · rintro ⟨j, hj, he⟩
            rw [Option.some_inj] at he; subst he
            simpa [supp] using hj
      rw [← he]; exact h5
    · congr 1
      ext U
      simp only [Cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu⟩; exact ⟨w⁻¹ * u, by rw [← map_map, hu, ← h7, map_map, inv_mul_cancel, map_one]⟩
      · rintro ⟨u, hu⟩; exact ⟨w * u, by rw [← map_map, hu, h7]⟩
    · rw [← h7, chi_map hμ (std_flat _)]

/-- **The short dimension for `s = 1`.** -/
theorem pf_one (hs : A.s = 1) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 4) (h1 : P2T1.chiX cs μ X 1 = 0) (h7 : P2T1.chiX cs μ X 7 = 0) : PF cs μ X := by
  have hb : A.b = 1 := by have := A.hsb; have := A.hb; omega
  by_cases hne : P2T1.chiX cs μ X 11 = 0
  · refine factor_of_zeros hμ hX {1, 7, 11} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h1
    · exact h7
    · exact hne
  · obtain ⟨p, c, hq, _⟩ := quad_of_zeros hμ hX {1, 7} (by rw [hd]; decide) (fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact h1
      · exact h7)
    have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 7) * (t ^ 2 - p * t + c) := by
      intro t; rw [hq, Finset.prod_pair (by norm_num)]; norm_num
    obtain ⟨k1, k2, N, k3, k4, _⟩ := ratio m I h h2 hm hmp hmax A (t := 11) (by rw [hb]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
    have hN : ∀ i, i ∈ hat N ↔ 4 ≤ (ext m I h h2 hm hmp hmax).mu i := by
      rcases k3 with ⟨_, k5⟩ | ⟨k5, _⟩
      · exact k5
      · omega
    obtain ⟨k6, k7⟩ := cnt_one m I h h2 hm hmp hmax A hs hN
    rw [← k4] at k6 k7
    obtain ⟨r, k8⟩ := div_13 m I h h2 hm hmp hmax A hs hμ hX hd hne
    have c17 : ∀ i, Nat.Coprime 17 (mk i) := fun i => Nat.isCoprime_iff_coprime.mp (A.coprime (t := 17) (by norm_num) (by norm_num) (by norm_num) (some i))
    have k9 : 0 ≤ P2T1.chiX cs μ X 17 := by
      have := chi_eq_card m 17 hm hmp hmax c17 hμ hX
      push_cast at this; rw [this]; positivity
    rw [hd] at k2
    push_cast at k1 k2
    rw [hq'] at k1 k9
    rw [hq', hq'] at k2 k8
    have hz : 64 - 8 * p + c = 0 := arith_one p c (Cls cs X).card r (by exact_mod_cast k6) (by exact_mod_cast k7) (by positivity)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine factor_of_zeros hμ hX {1, 7, 8} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h1
    · exact h7
    · rw [hq']; push_cast; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

omit [DecidableEq B] in
theorem val_cor_sum (Y : B → B → ℤ) (β γ : B → ℤ) : val (∑ i, β i • Y i) γ = ∑ i, β i * val (Y i) γ := by
  simp only [val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

theorem pr_expand (h : SL M s Φ) {β : B → ℤ} (hβ : β ∈ Φ.R) (γ : B → ℤ) :
    val (Φ.cor β) γ = ∑ i, β i * val (Φ.cor (Pi.single i 1)) γ := by
  rw [cor_expand m h hβ]; exact val_cor_sum (fun i => Φ.cor (Pi.single i 1)) β γ

theorem pr_le (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hne : β ≠ γ) : val (Φ.cor β) γ ≤ 1 := by
  have h1 := pr_ge m h hβ (neg_mem Φ hγ) (by rw [← sub_eq_add_neg, sub_ne_zero]; exact hne)
  rw [val_neg] at h1; omega

/-- One value of the energy of the coroots. -/
theorem en_const (I : Irr Φ) (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : En Φ (Φ.cor β) = En Φ (Φ.cor γ) := by
  have step : ∀ β ∈ Φ.R, ∀ γ ∈ Φ.R, val (Φ.cor β) γ ≠ 0 → En Φ (Φ.cor β) = En Φ (Φ.cor γ) := by
    intro β hβ γ hγ hne
    have h1 := pair_sum Φ hβ (Φ.cor γ)
    have h2 := pair_sum Φ hγ (Φ.cor β)
    have h3 : ∑ δ ∈ Φ.R, val (Φ.cor γ) δ * val (Φ.cor β) δ = ∑ δ ∈ Φ.R, val (Φ.cor β) δ * val (Φ.cor γ) δ :=
      Finset.sum_congr rfl (fun δ _ => mul_comm _ _)
    rw [h3, h2, pr_symm m h hγ hβ] at h1
    exact (mul_left_cancel₀ hne h1).symm
  obtain ⟨r⟩ := I.ne
  have hsimple : ∀ i, En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1)) := by
    by_contra! hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨i, hi, j, hj, h1⟩ := I.conn (Finset.univ.filter (fun i => En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1))))
      ⟨r, by simp⟩ (fun he => hb (by have : b ∈ Finset.univ.filter (fun i => En Φ (Φ.cor (Pi.single i 1)) = En Φ (Φ.cor (Pi.single r 1))) := by
                                        rw [he]; exact Finset.mem_univ b
                                     exact (Finset.mem_filter.mp this).2))
    apply hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [← (Finset.mem_filter.mp hj).2]
    exact step _ (Φ.simple_mem i) _ (Φ.simple_mem j) (by rw [val_single]; omega)
  have hroot : ∀ β ∈ Φ.R, En Φ (Φ.cor β) = En Φ (Φ.cor (Pi.single r 1)) := by
    intro β hβ
    have h1 := Φ.cor_self β hβ
    rw [val_lin] at h1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun i => β i * Φ.cor β i) (by rw [h1]; norm_num)
    rw [← hsimple i]
    exact step β hβ _ (Φ.simple_mem i) (by rw [val_single]; exact right_ne_zero_of_mul hi)
  rw [hroot β hβ, hroot γ hγ]

theorem sum_R_pos (f : (B → ℤ) → ℤ) (hf : ∀ γ, f (-γ) = f γ) : ∑ γ ∈ Φ.R, f γ = 2 * ∑ γ ∈ pos Φ, f γ := by
  rw [← Finset.sum_filter_add_sum_filter_not Φ.R (fun β => ∀ i, 0 ≤ β i), two_mul]
  congr 1
  refine Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun γ _ => (hf γ).symm)
  · intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨neg_mem Φ h1, fun i => ?_⟩
    have := ((Φ.sign γ h1).resolve_left h2) i
    simp only [Pi.neg_apply]; linarith
  · intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    refine Finset.mem_filter.mpr ⟨neg_mem Φ h1, fun h3 => pos_ne_neg Φ h1 h2 (fun i => ?_)⟩
    have := h3 i
    simp only [Pi.neg_apply] at this; linarith

variable {mk : B → ℕ}

/-- **The energy is four times the sum of all marks.** -/
theorem en_marks (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    {β : B → ℤ} (hβ : β ∈ Φ.R) : En Φ (Φ.cor β) = 4 * (1 + ∑ i, (mk i : ℤ)) := by
  rw [en_const m I h hβ hm]
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  have hHt : ∀ i, Ht Φ (Φ.cor (Pi.single i 1)) = 2 := by
    intro i
    have h1 := Ht_sr Φ i (Φ.cor (Pi.single i 1))
    have h2 : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
    have h3 : sr Φ i (Φ.cor (Pi.single i 1)) = -Φ.cor (Pi.single i 1) := by
      rw [sr, h2, two_smul]; abel
    have h4 : Ht Φ (-Φ.cor (Pi.single i 1)) = - Ht Φ (Φ.cor (Pi.single i 1)) := by
      simp only [Ht, val, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [h3, h4, h2] at h1; omega
  have h1 : ∑ γ ∈ pos Φ, val (Φ.cor θ) γ = 2 * ∑ i, (mk i : ℤ) := by
    have : ∀ γ ∈ pos Φ, val (Φ.cor θ) γ = ∑ i, θ i * val (Φ.cor (Pi.single i 1)) γ := fun γ _ => pr_expand m h hm γ
    rw [Finset.sum_congr rfl this, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have := hHt i; unfold Ht at this
    rw [this, mul_comm]
  have hdom : ∀ i, 0 ≤ val (Φ.cor (Pi.single i 1)) θ := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) _ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    have : θ i = mk i := rfl
    omega
  have hθp : θ ∈ pos Φ := Finset.mem_filter.mpr ⟨hm, fun i => by simp [hθ]⟩
  have h2 : ∀ γ ∈ pos Φ, val (Φ.cor θ) γ ^ 2 = val (Φ.cor θ) γ + if γ = θ then 2 else 0 := by
    intro γ hγ
    obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
    by_cases hc : γ = θ
    · rw [hc, Φ.cor_self _ hm, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hc, add_zero]
      have k1 := pr_le m h hm g1 (Ne.symm hc)
      have k2 : 0 ≤ val (Φ.cor θ) γ := by
        rw [pr_symm m h hm g1, pr_expand m h g1]
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (g2 i) (hdom i))
      have : val (Φ.cor θ) γ = 0 ∨ val (Φ.cor θ) γ = 1 := by omega
      rcases this with h | h <;> rw [h] <;> norm_num
  unfold En
  rw [sum_R_pos m (fun γ => val (Φ.cor θ) γ ^ 2) (fun γ => by rw [val_neg]; ring), Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1,
    Finset.sum_ite_eq' , ite_eq_left hθp]
  ring

/-- **The number of roots.** -/
theorem card_R (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) :
    (Φ.R.card : ℤ) = Fintype.card B * (1 + ∑ i, (mk i : ℤ)) := by
  have h1 : ∀ i : B, 2 * ∑ γ ∈ Φ.R, γ i * val (Φ.cor (Pi.single i 1)) γ = 4 * (1 + ∑ i, (mk i : ℤ)) := by
    intro i
    have h2 := pair_sum Φ (Φ.simple_mem i) (Pi.single i 1)
    rw [en_marks m I h hm hmp hmax (Φ.simple_mem i), val_single, Pi.single_eq_same, one_mul] at h2
    rw [← h2]; congr 1
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    congr 1
    simp [val, Pi.single_apply]
  have h2 : ∑ i : B, 2 * ∑ γ ∈ Φ.R, γ i * val (Φ.cor (Pi.single i 1)) γ = 4 * Φ.R.card := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ γ ∈ Φ.R, ∑ i, γ i * val (Φ.cor (Pi.single i 1)) γ = 2 := fun γ hγ => by rw [← pr_expand m h hγ, Φ.cor_self γ hγ]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem pr_two (h : SL M s Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (h2 : val (Φ.cor β) γ = 2) : β = γ := by
  by_contra hne
  have := pr_le m h hβ hγ hne; omega

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {i j : B}

/-- The roots with a coordinate off the edge. -/
def Rout (Φ : Datum B) (i j : B) : Finset (B → ℤ) := Φ.R.filter (fun γ => ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0)

/-- A class of roots off the edge. -/
def Rc (Φ : Datum B) (i j : B) (x : ℤ × ℤ) : Finset (B → ℤ) :=
  (Rout Φ i j).filter (fun γ => (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) = x)

theorem mem_Rc {x y : ℤ} {γ : B → ℤ} : γ ∈ Rc Φ i j (x, y) ↔ (γ ∈ Φ.R ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧
    val (Φ.cor (Pi.single i 1)) γ = x ∧ val (Φ.cor (Pi.single j 1)) γ = y := by
  simp only [Rc, Rout, Finset.mem_filter, Prod.mk.injEq]

include m in
theorem edge_root (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) : (Pi.single i 1 + Pi.single j 1 : B → ℤ) ∈ Φ.R := by
  have h1 := Φ.refl_mem _ (Φ.simple_mem i) _ (Φ.simple_mem j)
  rw [val_single, hC, neg_one_smul, sub_neg_eq_add, add_comm] at h1; exact h1

include m in
theorem cji (h : SL M s Φ) (hC : Φ.cor (Pi.single i 1) j = -1) : Φ.cor (Pi.single j 1) i = -1 := by
  have h1 := pr_symm m h (Φ.simple_mem i) (Φ.simple_mem j)
  rw [val_single, val_single, hC] at h1; exact h1.symm

include m in
/-- The possible classes. -/
theorem classes (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {γ : B → ℤ} (hγ : γ ∈ Rout Φ i j) :
    (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) ∈
      ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  obtain ⟨hR, k, hki, hkj, hk⟩ := Finset.mem_filter.mp hγ
  have ne : ∀ β : B → ℤ, β k = 0 → β ≠ γ ∧ β + γ ≠ 0 := by
    intro β h0
    refine ⟨fun he => hk (by rw [← he, h0]), fun he => hk (by have := congrFun he k; simpa [h0] using this)⟩
  have e1 := ne (Pi.single i 1) (by simp [hki])
  have e2 := ne (Pi.single j 1) (by simp [hkj])
  have e3 := ne (Pi.single i 1 + Pi.single j 1) (by simp [hki, hkj])
  have a1 := pr_le m h (Φ.simple_mem i) hR e1.1
  have a2 := pr_ge m h (Φ.simple_mem i) hR e1.2
  have b1 := pr_le m h (Φ.simple_mem j) hR e2.1
  have b2 := pr_ge m h (Φ.simple_mem j) hR e2.2
  have hed := edge_root m h hij hC
  have c1 := pr_le m h hed hR e3.1
  have c2 := pr_ge m h hed hR e3.2
  have hs : val (Φ.cor (Pi.single i 1 + Pi.single j 1)) γ = val (Φ.cor (Pi.single i 1)) γ + val (Φ.cor (Pi.single j 1)) γ := by
    rw [pr_symm m h hed hR, val_add, pr_symm m h (Φ.simple_mem i) hR, pr_symm m h (Φ.simple_mem j) hR]
  rw [hs] at c1 c2
  generalize val (Φ.cor (Pi.single i 1)) γ = x at *
  generalize val (Φ.cor (Pi.single j 1)) γ = y at *
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | (exfalso; omega) | decide

include m in
theorem Rc_neg (x y : ℤ) : (Rc Φ i j (x, y)).card = (Rc Φ i j (-x, -y)).card := by
  refine Finset.card_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  · intro γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    exact mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5], by rw [val_neg, h6]⟩
  · intro γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    exact mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_neg], by rw [val_neg, h6, neg_neg]⟩

include m in
theorem Rc_si (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) (x y : ℤ) :
    (Rc Φ i j (x, y)).card = (Rc Φ i j (-x, y + x)).card := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have key : ∀ x y γ, γ ∈ Rc Φ i j (x, y) → rf Φ (Pi.single i 1) γ ∈ Rc Φ i j (-x, y + x) := by
    intro x y γ hγ
    obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp hγ
    refine mem_Rc.mpr ⟨⟨Φ.refl_mem _ (Φ.simple_mem i) _ h1, k, h2, h3, ?_⟩, ?_, ?_⟩
    · simpa [rf, h2] using h4
    · rw [rf, val_sub, val_smul, val_single, h5, hii]; ring
    · rw [rf, val_sub, val_smul, val_single, h5, h6, hC']; ring
  refine Finset.card_nbij' (rf Φ (Pi.single i 1)) (rf Φ (Pi.single i 1)) (fun γ hγ => key x y γ hγ) (fun γ hγ => ?_)
    (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ) (fun γ _ => rf_rf Φ (Φ.simple_mem i) γ)
  have := key _ _ γ hγ
  rwa [neg_neg, add_neg_cancel_right] at this

omit m in
theorem Rc_swap (x y : ℤ) : Rc Φ i j (x, y) = Rc Φ j i (y, x) := by
  ext γ; rw [mem_Rc, mem_Rc]
  constructor
  · rintro ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, k, h3, h2, h4⟩, h6, h5⟩
  · rintro ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩; exact ⟨⟨h1, k, h3, h2, h4⟩, h6, h5⟩

include m in
/-- All six other classes have the same size. -/
theorem Rc_six (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    (Rc Φ i j (0, 1)).card = (Rc Φ i j (1, 0)).card ∧ (Rc Φ i j (-1, 0)).card = (Rc Φ i j (1, 0)).card ∧
    (Rc Φ i j (0, -1)).card = (Rc Φ i j (1, 0)).card ∧ (Rc Φ i j (1, -1)).card = (Rc Φ i j (1, 0)).card ∧
    (Rc Φ i j (-1, 1)).card = (Rc Φ i j (1, 0)).card := by
  have a1 := Rc_si m h hij hC 1 0
  have a2 := Rc_neg m (i := i) (j := j) 1 0
  have a3 := Rc_neg m (i := i) (j := j) 0 1
  have a4 := Rc_neg m (i := i) (j := j) 1 (-1)
  have a5 := Rc_si m h hij.symm (cji m h hC) 1 0
  have a6 : (Rc Φ i j (0, 1)).card = (Rc Φ i j (1, -1)).card := by
    rw [Rc_swap 0 1, Rc_swap 1 (-1)]; simpa using a5
  norm_num at a1 a2 a3 a4
  omega

include m in
/-- The six roots of the edge. -/
theorem R_in (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    Φ.R.filter (fun γ => ¬ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) =
      {Pi.single i 1, -Pi.single i 1, Pi.single j 1, -Pi.single j 1, Pi.single i 1 + Pi.single j 1, -(Pi.single i 1 + Pi.single j 1)} := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  have hed := edge_root m h hij hC
  ext γ
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    have h3 : γ = γ i • Pi.single i 1 + γ j • Pi.single j 1 := by
      funext k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]
        · rw [h2 k hki hkj]; simp [hki, hkj]
    have h4 := Φ.cor_self γ h1
    rw [pr_expand m h h1, Finset.sum_eq_add i j hij (fun k _ hk => by rw [h2 k hk.1 hk.2, zero_mul]) (by simp) (by simp)] at h4
    have e1 : val (Φ.cor (Pi.single i 1)) γ = 2 * γ i - γ j := by
      conv_lhs => rw [h3]
      rw [val_add, val_smul, val_smul, val_single, val_single, hii, hC]; ring
    have e2 : val (Φ.cor (Pi.single j 1)) γ = 2 * γ j - γ i := by
      conv_lhs => rw [h3]
      rw [val_add, val_smul, val_smul, val_single, val_single, hjj, hC']; ring
    rw [e1, e2] at h4
    generalize γ i = x at *
    generalize γ j = y at *
    have h5 : x * x + y * y - x * y = 1 := by linarith
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 2 * y)]
    have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (x - 2 * y)]
    have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (2 * x - y)]
    have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (2 * x - y)]
    have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
      | (exfalso; norm_num at h5; done)
      | (rw [h3]; simp; done)
      | (rw [h3]; right; right; right; right; right; rw [neg_one_smul, neg_one_smul, neg_add])
  · have z : ∀ k, k ≠ i → k ≠ j → (Pi.single i 1 : B → ℤ) k = 0 ∧ (Pi.single j 1 : B → ℤ) k = 0 := fun k h1 h2 => by simp [h1, h2]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Φ.simple_mem i, fun ⟨k, h1, h2, h3⟩ => h3 (z k h1 h2).1⟩
    · exact ⟨neg_mem Φ (Φ.simple_mem i), fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, (z k h1 h2).1, neg_zero])⟩
    · exact ⟨Φ.simple_mem j, fun ⟨k, h1, h2, h3⟩ => h3 (z k h1 h2).2⟩
    · exact ⟨neg_mem Φ (Φ.simple_mem j), fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, (z k h1 h2).2, neg_zero])⟩
    · exact ⟨hed, fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.add_apply, (z k h1 h2).1, (z k h1 h2).2, add_zero])⟩
    · exact ⟨neg_mem Φ hed, fun ⟨k, h1, h2, h3⟩ => h3 (by rw [Pi.neg_apply, Pi.add_apply, (z k h1 h2).1, (z k h1 h2).2, add_zero, neg_zero])⟩

omit m in
/-- A sum over the six roots of the edge. -/
theorem sum_in (hij : i ≠ j) (f : (B → ℤ) → ℤ) : ∑ γ ∈ ({Pi.single i 1, -Pi.single i 1, Pi.single j 1, -Pi.single j 1, Pi.single i 1 + Pi.single j 1,
    -(Pi.single i 1 + Pi.single j 1)} : Finset (B → ℤ)), f γ = f (Pi.single i 1) + (f (-Pi.single i 1) + (f (Pi.single j 1) + (f (-Pi.single j 1) +
      (f (Pi.single i 1 + Pi.single j 1) + f (-(Pi.single i 1 + Pi.single j 1)))))) := by
  have ne : ∀ β γ : B → ℤ, (β i ≠ γ i ∨ β j ≠ γ j) → β ≠ γ := by rintro β γ h rfl; rcases h with h | h <;> exact h rfl
  have a : (Pi.single i 1 : B → ℤ) i = 1 ∧ (Pi.single i 1 : B → ℤ) j = 0 ∧ (Pi.single j 1 : B → ℤ) i = 0 ∧ (Pi.single j 1 : B → ℤ) j = 1 := by
    simp [hij, Ne.symm hij]
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]

    first
    | (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (refine ⟨?_, ?_⟩ <;> apply ne <;> simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4] <;> norm_num; done)
    | (apply ne; simp only [Pi.neg_apply, Pi.add_apply, a1, a2, a3, a4]; norm_num; done)

variable {mk : B → ℕ}

include m in
/-- **The class sizes.** With `h` the sum of all marks: the six classes have `h - 3` roots each, and `n h = 6 + n00 + 6 (h - 3)`. -/
theorem class_sizes (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    ((Rc Φ i j (1, 0)).card : ℤ) = (1 + ∑ i, (mk i : ℤ)) - 3 ∧
    (Fintype.card B : ℤ) * (1 + ∑ i, (mk i : ℤ)) = 6 + (Rc Φ i j (0, 0)).card + 6 * (Rc Φ i j (1, 0)).card := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  obtain ⟨s1, s2, s3, s4, s5⟩ := Rc_six m h hij hC
  have split : ∀ f : (B → ℤ) → ℤ, ∑ γ ∈ Φ.R, f γ = ∑ γ ∈ Rout Φ i j, f γ + ∑ γ ∈ Φ.R.filter (fun γ => ¬ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0), f γ :=
    fun f => (Finset.sum_filter_add_sum_filter_not Φ.R _ f).symm
  have fib : ∀ g : ℤ × ℤ → ℤ, ∑ γ ∈ Rout Φ i j, g (val (Φ.cor (Pi.single i 1)) γ, val (Φ.cor (Pi.single j 1)) γ) =
      ∑ x ∈ ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)), (Rc Φ i j x).card * g x := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun γ hγ => classes m h hij hC hγ)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_congr rfl (fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2] : ∀ γ ∈ (Rout Φ i j).filter _, _ = g x), Finset.sum_const, nsmul_eq_mul]
    rfl
  constructor
  · have h1 := en_marks m I h hm hmp hmax (Φ.simple_mem i)
    unfold En at h1
    rw [split, R_in m h hij hC, sum_in hij, fib (fun x => x.1 ^ 2)] at h1
    simp only [val_neg, val_add, val_single, hii, hC] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, s1, s2, s3, s4, s5] at h1
    norm_num at h1
    linarith
  · have h1 := card_R m I h hm hmp hmax
    rw [Finset.card_eq_sum_ones] at h1
    push_cast at h1
    rw [split, R_in m h hij hC, sum_in hij, fib (fun _ => 1)] at h1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, s1, s2, s3, s4, s5] at h1
    linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {i j : B}

/-- One representative root for each wall. -/
def Rep (Φ : Datum B) (i j : B) : Finset (B → ℤ) := Rc Φ i j (1, 0) ∪ (Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)

include m in
theorem card_Rep : 2 * (Rep Φ i j).card = 2 * (Rc Φ i j (1, 0)).card + (Rc Φ i j (0, 0)).card := by
  have hd : Disjoint (Rc Φ i j (1, 0)) ((Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    have e1 := (mem_Rc.mp h1).2.1
    have e2 := (mem_Rc.mp (Finset.mem_filter.mp h2).1).2.1
    omega
  rw [Rep, Finset.card_union_of_disjoint hd]
  have h1 := Finset.card_filter_add_card_filter_not (s := Rc Φ i j (0, 0)) (fun γ => ∀ k, 0 ≤ γ k)
  have h2 : ((Rc Φ i j (0, 0)).filter (fun γ => ¬ ∀ k, 0 ≤ γ k)).card = ((Rc Φ i j (0, 0)).filter (fun γ => ∀ k, 0 ≤ γ k)).card := by
    refine Finset.card_nbij' (fun γ => -γ) (fun γ => -γ) ?_ ?_ (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    · intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp g1
      refine Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_zero], by rw [val_neg, h6, neg_zero]⟩, fun l => ?_⟩
      have := ((Φ.sign γ h1).resolve_left g2) l
      simp only [Pi.neg_apply]; linarith
    · intro γ hγ
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp hγ
      obtain ⟨⟨h1, k, h2, h3, h4⟩, h5, h6⟩ := mem_Rc.mp g1
      refine Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨neg_mem Φ h1, k, h2, h3, by simpa using h4⟩, by rw [val_neg, h5, neg_zero], by rw [val_neg, h6, neg_zero]⟩, fun h7 => ?_⟩
      refine pos_ne_neg Φ h1 g2 (fun l => ?_)
      have := h7 l
      simp only [Pi.neg_apply] at this; linarith
  omega

/-- The kernel of a root. -/
noncomputable def ker (cs : CoxeterSystem M W) (s : B → ℝ) (γ : B → ℤ) : 𝒮 := LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s γ))

omit m in
theorem mem_ker {γ : B → ℤ} {x : B →₀ ℝ} : x ∈ ker cs s γ ↔ Bf (sv s γ) x = 0 := LinearMap.mem_ker

variable {N : Finset B} (hN : ∀ k, k ∉ N ↔ k = i ∨ k = j)

include m hN in
theorem root_off {γ : B → ℤ} (hle : ¬ Λ N ≤ ker cs s γ) : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0 := by
  by_contra! hc
  apply hle
  intro x hx
  rw [mem_ker, sv, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k = i ∨ k = j
  · rw [map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs N x).mp hx k ((hN k).mpr hk), smul_zero]
  · push Not at hk
    rw [hc k hk.1 hk.2]; simp

include m hN in
theorem root_off' {γ : B → ℤ} (h : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) : ¬ Λ N ≤ ker cs s γ := by
  obtain ⟨k, h1, h2, h3⟩ := h
  intro hle
  have hk : k ∈ N := by by_contra hc; rcases (hN k).mp hc with h | h; exacts [h1 h, h2 h]
  exact h3 (kz_std m N (fun x hx => mem_ker.mp (hle hx)) k hk)

include m hN in
/-- A root off the edge gives a wall. -/
theorem root_wall {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h : ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) : Λ N ⊓ ker cs s γ ∈ HXP53AAux.wallsOf cs (Λ N) := by
  rw [HXP53AAux.mem_wallsOf]
  have hnle := root_off' m hN h
  refine ⟨?_, inf_le_left, ?_⟩
  · obtain ⟨r, h1, h2⟩ := root_mirror m hγ
    obtain ⟨T, hT, he⟩ := std_flat (cs := cs) N
    refine ⟨insert r T, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h1
      · exact hT t ht
    · have e : ker cs s γ = PRINTBR.fixSp cs r := by ext x; rw [mem_ker, h2]
      rw [e, he, Finset.iInf_insert, inf_comm]
  · let f : (Λ N) →ₗ[ℝ] ℝ := (F16.CoxeterMatrix.geometricForm M (sv s γ)).domRestrict (Λ N)
    have hf : f ≠ 0 := by
      intro h0
      apply hnle
      intro x hx
      exact mem_ker.mpr (DFunLike.congr_fun h0 ⟨x, hx⟩)
    have hr : Module.finrank ℝ (LinearMap.range f) = 1 := by
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top, Module.finrank_self]
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := Λ N) (V₂ := ℝ) f
    have h2 : Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ (Λ N ⊓ ker cs s γ : 𝒮) := by
      have e : (LinearMap.ker f).map (Λ N).subtype = Λ N ⊓ ker cs s γ := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, mem_ker.mpr hy⟩
        · rintro ⟨hx, hx'⟩; exact ⟨⟨x, hx⟩, mem_ker.mp hx', rfl⟩
      rw [← e]
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
    omega

include m hN in
/-- Two roots with the same wall are proportional off the edge. -/
theorem wall_prop {γ γ' : B → ℤ} (he : Λ N ⊓ ker cs s γ = Λ N ⊓ ker cs s γ') {k l : B} (hk : k ≠ i ∧ k ≠ j) (hl : l ≠ i ∧ l ≠ j) :
    γ' l * γ k = γ' k * γ l := by
  have mk' : ∀ k, k ≠ i ∧ k ≠ j → k ∈ N := fun k hk => by
    by_contra hc; rcases (hN k).mp hc with h | h; exacts [hk.1 h, hk.2 h]
  by_cases hkl : k = l
  · subst hkl; ring
  obtain ⟨x, hx⟩ := HXP2CFACEAux.exists_dual cs (fun a => if a = l then (γ k : ℝ) * s k else if a = k then -((γ l : ℝ) * s l) else 0)
  have hxN : x ∈ Λ N := by
    rw [HXP2CFACEAux.mem_YU]
    intro a ha
    rw [hx, ite_eq_right (fun h : a = l => ha (by rw [h]; exact mk' l hl)), ite_eq_right (fun h : a = k => ha (by rw [h]; exact mk' k hk))]
  have ev : ∀ δ : B → ℤ, Bf (sv s δ) x = ((δ l * γ k - δ k * γ l : ℤ) : ℝ) * (s k * s l) := by
    intro δ
    rw [sv, map_sum, LinearMap.sum_apply]
    have e1 : ∀ a, Bf (((δ a : ℝ) * s a) • α a) x = (if a = l then (δ l * s l) * (γ k * s k) else 0) + (if a = k then -((δ k * s k) * (γ l * s l)) else 0) := by
      intro a
      rw [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
      by_cases ha : a = l
      · subst ha; simp [Ne.symm hkl]
      · by_cases hb : a = k
        · subst hb; simp [ha]
        · simp [ha, hb]
    simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast; ring
  have h1 : x ∈ Λ N ⊓ ker cs s γ := ⟨hxN, mem_ker.mpr (by rw [ev]; simp [mul_comm])⟩
  rw [he] at h1
  have h2 := mem_ker.mp h1.2
  rw [ev] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_right (mul_pos (m.pos k) (m.pos l)).ne'
  have h4 : γ' l * γ k - γ' k * γ l = 0 := by exact_mod_cast h3
  linarith

include m hN in
/-- **One representative only.** -/
theorem rep_inj (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {γ γ' : B → ℤ} (hγ : γ ∈ Rep Φ i j) (hγ' : γ' ∈ Rep Φ i j)
    (he : Λ N ⊓ ker cs s γ = Λ N ⊓ ker cs s γ') : γ = γ' := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  have cl : ∀ γ ∈ Rep Φ i j, γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧ val (Φ.cor (Pi.single j 1)) γ = 0 ∧
      (val (Φ.cor (Pi.single i 1)) γ = 1 ∨ (val (Φ.cor (Pi.single i 1)) γ = 0 ∧ ∀ k, 0 ≤ γ k)) := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h1 | h1
    · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := mem_Rc.mp h1; exact ⟨h2, h3, h5, Or.inl h4⟩
    · obtain ⟨h1, h6⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨h2, h3⟩, h4, h5⟩ := mem_Rc.mp h1; exact ⟨h2, h3, h5, Or.inr ⟨h4, h6⟩⟩
  obtain ⟨hR, ⟨k, hki, hkj, hk⟩, hj0, hi1⟩ := cl γ hγ
  obtain ⟨hR', ⟨k', hki', hkj', hk'⟩, hj0', hi1'⟩ := cl γ' hγ'
  have hk2 : γ' k ≠ 0 := by
    intro h0
    have := wall_prop m hN he ⟨hki, hkj⟩ ⟨hki', hkj'⟩
    rw [h0, zero_mul] at this
    rcases mul_eq_zero.mp this with h | h; exacts [hk' h, hk h]
  -- the combination in the span of the edge
  have hcomb : ∃ x y : ℤ, γ k • γ' = γ' k • γ + (x • Pi.single i 1 + y • Pi.single j 1) := by
    refine ⟨γ k * γ' i - γ' k * γ i, γ k * γ' j - γ' k * γ j, ?_⟩
    funext l
    by_cases hli : l = i
    · subst hli; simp [hij]
    · by_cases hlj : l = j
      · subst hlj; simp [Ne.symm hij]
      · have := wall_prop m hN he ⟨hki, hkj⟩ ⟨hli, hlj⟩
        simp [hli, hlj]; linarith
  obtain ⟨x, y, hxy⟩ := hcomb
  have p1 := congrArg (val (Φ.cor (Pi.single i 1))) hxy
  have p2 := congrArg (val (Φ.cor (Pi.single j 1))) hxy
  have p3 := congrArg (val (Φ.cor γ)) hxy
  have p4 := congrArg (val (Φ.cor γ')) hxy
  have sy : ∀ δ ∈ Φ.R, Φ.cor δ i = val (Φ.cor (Pi.single i 1)) δ ∧ Φ.cor δ j = val (Φ.cor (Pi.single j 1)) δ := fun δ hδ => by
    rw [← pr_symm m h hδ (Φ.simple_mem i), ← pr_symm m h hδ (Φ.simple_mem j), val_single, val_single]; exact ⟨rfl, rfl⟩
  simp only [val_add, val_smul, val_single, hii, hjj, hC, hC', Φ.cor_self γ hR, Φ.cor_self γ' hR', (sy γ hR).1, (sy γ hR).2, (sy γ' hR').1, (sy γ' hR').2,
    hj0, hj0', pr_symm m h hR' hR] at p1 p2 p3 p4
  obtain ⟨z, hz⟩ : ∃ z, z = val (Φ.cor γ) γ' := ⟨_, rfl⟩
  rw [← hz] at p3 p4
  have two : z = 2 → γ = γ' := fun h2 => pr_two m h hR hR' (by rw [← hz, h2])
  obtain ⟨a, ha⟩ : ∃ a, a = γ k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = γ' k := ⟨_, rfl⟩
  rw [← ha, ← hb] at p1 p2 p3 p4
  rw [← ha] at hk; rw [← hb] at hk2
  have hxy2 : x = 2 * y := by linarith
  subst hxy2
  rcases hi1 with e | ⟨e, epos⟩ <;> rcases hi1' with e' | ⟨e', epos'⟩ <;> rw [e, e'] at p1 <;> rw [e] at p3 <;> rw [e'] at p4
  · -- both of the first class
    have q1 : a - b = 3 * y := by linarith
    have q2 : 3 * (y * (z + 2)) = 4 * y := by
      have : a * z - b * 2 + (a * 2 - b * z) = 4 * y := by linarith
      have q3 : (a - b) * (z + 2) = 4 * y := by linarith
      rw [q1] at q3; linarith
    by_cases hy : y = 0
    · subst hy
      apply two
      have : a * (z - 2) = 0 := by have : a = b := by linarith
                                   subst this; linarith
      have := (mul_eq_zero.mp this).resolve_left hk; linarith
    · exfalso
      have : y * (3 * (z + 2) - 4) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hy; omega
  · exfalso
    have q1 : b = -(3 * y) := by linarith
    have q2 : a * z = 2 * b + 2 * y := by linarith
    have q3 : a * 2 = b * z := by linarith
    have hy : y ≠ 0 := by rintro rfl; apply hk2; linarith
    have q4 : y * (3 * (z * z) - 8) = 0 := by
      have : a * 2 * z = b * z * z := by rw [q3]
      have h5 : 2 * (2 * b + 2 * y) = b * z * z := by rw [← q2]; linarith
      rw [q1] at h5; linarith
    have q5 := (mul_eq_zero.mp q4).resolve_left hy
    omega
  · exfalso
    have q1 : a = 3 * y := by linarith
    have q2 : a * z = 2 * b := by linarith
    have q3 : a * 2 = b * z + 2 * y := by linarith
    have hy : y ≠ 0 := by rintro rfl; apply hk; linarith
    have q4 : y * (3 * (z * z) - 8) = 0 := by
      have : a * z * z = 2 * b * z := by rw [q2]
      have h5 : a * z * z = 2 * (a * 2 - 2 * y) := by rw [this]; linarith
      rw [q1] at h5; linarith
    have q5 := (mul_eq_zero.mp q4).resolve_left hy
    omega
  · have hy : y = 0 := by linarith
    subst hy
    have q2 : a * z = 2 * b := by linarith
    have q3 : a * 2 = b * z := by linarith
    have q4 : a * ((z - 2) * (z + 2)) = 0 := by
      have : a * z * z = 2 * (a * 2) := by rw [q2, q3]; ring
      linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp q4).resolve_left hk) with h5 | h5
    · exact two (by linarith)
    · exfalso
      have h6 : z = -2 := by linarith
      have h7 : γ = -γ' := pr_two m h hR (neg_mem Φ hR') (by rw [val_neg, ← hz, h6]; norm_num)
      refine pos_ne_neg Φ hR epos (fun l => ?_)
      have := epos' l
      rw [h7, Pi.neg_apply]; linarith

include m hN in
/-- Each wall has a representative. -/
theorem rep_surj (h : SL M s Φ) (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) {H : 𝒮} (hH : H ∈ HXP53AAux.wallsOf cs (Λ N)) :
    ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
  have hC' := cji m h hC
  have hii : Φ.cor (Pi.single i 1) i = 2 := by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hjj : Φ.cor (Pi.single j 1) j = 2 := by have := Φ.cor_self _ (Φ.simple_mem j); rwa [val_single] at this
  obtain ⟨h1, h2, h3⟩ := (HXP53AAux.mem_wallsOf cs).mp hH
  -- a root
  obtain ⟨γ, hγ, hoff, hγH⟩ : ∃ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) ∧ Λ N ⊓ ker cs s γ = H := by
    obtain ⟨T, hT, he⟩ := h1
    have hex : ∃ t ∈ T, ¬ Λ N ≤ PRINTBR.fixSp cs t := by
      by_contra! hc
      have : Λ N ≤ H := by rw [he]; exact le_iInf₂ hc
      have := le_antisymm h2 this
      rw [this] at h3; omega
    obtain ⟨t, ht, hnt⟩ := hex
    obtain ⟨γ, hγ, hx⟩ := mirror_root m (hT t ht)
    have e : ker cs s γ = PRINTBR.fixSp cs t := by ext x; rw [mem_ker, hx]
    have hoff := root_off m hN (γ := γ) (by rw [e]; exact hnt)
    refine ⟨γ, hγ, hoff, ?_⟩
    have h5 := (HXP53AAux.mem_wallsOf cs).mp (root_wall m hN hγ hoff)
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · refine le_inf h2 ?_
      rw [e, he]; exact iInf₂_le t ht
    · omega
  -- moves that keep the wall
  have mv : ∀ γ : B → ℤ, γ ∈ Φ.R → (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H →
      (-γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ (-γ) k ≠ 0) ∧ Λ N ⊓ ker cs s (-γ) = H) ∧
      ∀ a, (a = i ∨ a = j) → (rf Φ (Pi.single a 1) γ ∈ Φ.R ∧ (∃ k, k ≠ i ∧ k ≠ j ∧ (rf Φ (Pi.single a 1) γ) k ≠ 0) ∧ Λ N ⊓ ker cs s (rf Φ (Pi.single a 1) γ) = H) := by
    intro γ g1 ⟨k, g2, g3, g4⟩ g5
    refine ⟨⟨neg_mem Φ g1, ⟨k, g2, g3, by simpa using g4⟩, ?_⟩, fun a ha => ⟨Φ.refl_mem _ (Φ.simple_mem a) _ g1, ⟨k, g2, g3, ?_⟩, ?_⟩⟩
    · rw [← g5]; ext x
      have h4 : sv s (-γ) = - sv s γ := by have := sv_smul s (-1) γ; simpa using this
      simp only [Submodule.mem_inf, mem_ker, h4, map_neg, LinearMap.neg_apply, neg_eq_zero]
    · have hka : k ≠ a := by rcases ha with rfl | rfl; exacts [g2, g3]
      simpa [rf, hka] using g4
    · rw [← g5]; ext x
      simp only [Submodule.mem_inf, mem_ker]
      refine and_congr_right (fun hx => ?_)
      have h0 := (HXP2CFACEAux.mem_YU cs N x).mp hx a ((hN a).mpr ha)
      rw [rf, sv_sub, sv_smul, sv_single, map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h0, smul_zero, smul_zero, sub_zero]
  have pv : ∀ γ : B → ℤ, val (Φ.cor (Pi.single i 1)) (rf Φ (Pi.single i 1) γ) = -val (Φ.cor (Pi.single i 1)) γ ∧
      val (Φ.cor (Pi.single j 1)) (rf Φ (Pi.single i 1) γ) = val (Φ.cor (Pi.single j 1)) γ + val (Φ.cor (Pi.single i 1)) γ ∧
      val (Φ.cor (Pi.single i 1)) (rf Φ (Pi.single j 1) γ) = val (Φ.cor (Pi.single i 1)) γ + val (Φ.cor (Pi.single j 1)) γ ∧
      val (Φ.cor (Pi.single j 1)) (rf Φ (Pi.single j 1) γ) = -val (Φ.cor (Pi.single j 1)) γ := by
    intro γ
    simp only [rf, val_sub, val_smul, val_single, hii, hjj, hC, hC']
    refine ⟨by ring, by ring, by ring, by ring⟩
  have base : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 1 → val (Φ.cor (Pi.single j 1)) γ = 0 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := fun γ g1 g2 g3 g4 g5 => ⟨γ, Finset.mem_union_left _ (mem_Rc.mpr ⟨⟨g1, g2⟩, g4, g5⟩), g3⟩
  have bneg : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = -1 → val (Φ.cor (Pi.single j 1)) γ = 0 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact base _ k1 k2 k3 (by rw [val_neg, g4]; norm_num) (by rw [val_neg, g5]; norm_num)
  have b1 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = -1 → val (Φ.cor (Pi.single j 1)) γ = 1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨_, k0⟩ := mv γ g1 g2 g3
    obtain ⟨k1, k2, k3⟩ := k0 i (Or.inl rfl)
    exact base _ k1 k2 k3 (by rw [(pv γ).1, g4]; norm_num) (by rw [(pv γ).2.1, g4, g5]; norm_num)
  have b2 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 1 → val (Φ.cor (Pi.single j 1)) γ = -1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact b1 _ k1 k2 k3 (by rw [val_neg, g4]) (by rw [val_neg, g5]; norm_num)
  have b3 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 0 → val (Φ.cor (Pi.single j 1)) γ = 1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨_, k0⟩ := mv γ g1 g2 g3
    obtain ⟨k1, k2, k3⟩ := k0 j (Or.inr rfl)
    exact b2 _ k1 k2 k3 (by rw [(pv γ).2.2.1, g4, g5]; norm_num) (by rw [(pv γ).2.2.2, g5])
  have b4 : ∀ γ ∈ Φ.R, (∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0) → Λ N ⊓ ker cs s γ = H → val (Φ.cor (Pi.single i 1)) γ = 0 → val (Φ.cor (Pi.single j 1)) γ = -1 →
      ∃ γ ∈ Rep Φ i j, Λ N ⊓ ker cs s γ = H := by
    intro γ g1 g2 g3 g4 g5
    obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ g1 g2 g3
    exact b3 _ k1 k2 k3 (by rw [val_neg, g4]; norm_num) (by rw [val_neg, g5]; norm_num)
  have hcl := classes m h hij hC (Finset.mem_filter.mpr ⟨hγ, hoff⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcl
  rcases hcl with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases Φ.sign γ hγ with hp | hn
    · exact ⟨γ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨hγ, hoff⟩, e1, e2⟩, hp⟩), hγH⟩
    · obtain ⟨⟨k1, k2, k3⟩, _⟩ := mv γ hγ hoff hγH
      refine ⟨-γ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_Rc.mpr ⟨⟨k1, k2⟩, by rw [val_neg, e1, neg_zero], by rw [val_neg, e2, neg_zero]⟩, fun l => ?_⟩), k3⟩
      have := hn l; simp only [Pi.neg_apply]; linarith
  · exact base γ hγ hoff hγH e1 e2
  · exact b3 γ hγ hoff hγH e1 e2
  · exact bneg γ hγ hoff hγH e1 e2
  · exact b4 γ hγ hoff hγH e1 e2
  · exact b2 γ hγ hoff hγH e1 e2
  · exact b1 γ hγ hoff hγH e1 e2

variable {mk : B → ℕ}

include m hN in
/-- **The number of walls**: `2 N_X = n h - 4 h + 6`. -/
theorem card_walls_edge (I : Irr Φ) (h : SL M s Φ) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    (hij : i ≠ j) (hC : Φ.cor (Pi.single i 1) j = -1) :
    2 * ((HXP53AAux.wallsOf cs (Λ N)).card : ℤ) = (Fintype.card B : ℤ) * (1 + ∑ i, (mk i : ℤ)) - 4 * (1 + ∑ i, (mk i : ℤ)) + 6 := by
  obtain ⟨h1, h2⟩ := class_sizes m I h hm hmp hmax hij hC
  have h3 := card_Rep m (i := i) (j := j)
  have h4 : (Rep Φ i j).card = (HXP53AAux.wallsOf cs (Λ N)).card := by
    refine Finset.card_nbij (fun γ => Λ N ⊓ ker cs s γ) ?_ ?_ ?_
    · intro γ hγ
      have : γ ∈ Φ.R ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ γ k ≠ 0 := by
        rcases Finset.mem_union.mp hγ with h5 | h5
        · exact (mem_Rc.mp h5).1
        · exact (mem_Rc.mp (Finset.mem_filter.mp h5).1).1
      exact root_wall m hN this.1 this.2
    · intro γ hγ γ' hγ' he
      exact rep_inj m hN h hij hC hγ hγ' he
    · intro H hH
      obtain ⟨γ, hγ, he⟩ := rep_surj m hN h hij hC hH
      exact ⟨γ, hγ, he⟩
  rw [← h4]
  have h5 : (2 : ℤ) * (Rep Φ i j).card = 2 * (Rc Φ i j (1, 0)).card + (Rc Φ i j (0, 0)).card := by exact_mod_cast h3
  rw [h5]; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Λ" => P2FCS.YU cs

/-- The characteristic function fixes the dimension. -/
theorem walls_dim_aux {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X Y : 𝒮} (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y)
    (he : ∀ t : ℤ, P2T1.chiX cs μ Y t = P2T1.chiX cs μ X t) : Module.finrank ℝ Y = Module.finrank ℝ X := by
  have key : ∀ Z : 𝒮, P2T1.IsFlat cs Z → ∃ p : Polynomial ℤ, p.natDegree = Module.finrank ℝ Z ∧ ∀ t : ℤ, P2T1.chiX cs μ Z t = p.eval t := by
    intro Z hZ
    by_cases h0 : Z = ⊥
    · subst h0
      refine ⟨1, by simp, fun t => ?_⟩
      have h1 := HXP53AAux.factor_low cs hμ hZ (by simp)
      obtain ⟨k, hk⟩ := h1
      haveI : IsEmpty (Fin (Module.finrank ℝ (⊥ : 𝒮))) := by rw [finrank_bot]; infer_instance
      rw [hk, Finset.univ_eq_empty, Finset.prod_empty]; simp
    · obtain ⟨q, hq, hdeg, hq'⟩ := HXP53AAux.exists_monic_quotient cs hμ hZ h0
      have hpos : 0 < Module.finrank ℝ Z := Nat.pos_of_ne_zero (fun h => h0 (Submodule.finrank_eq_zero.mp h))
      refine ⟨(Polynomial.X - Polynomial.C 1) * q, ?_, fun t => by rw [hq']; simp⟩
      rw [(Polynomial.monic_X_sub_C (1 : ℤ)).natDegree_mul hq, Polynomial.natDegree_X_sub_C, hdeg]; omega
  obtain ⟨p, h1, h2⟩ := key X hX
  obtain ⟨q, h3, h4⟩ := key Y hY
  have : q = p := Polynomial.funext (fun t => by rw [← h4, ← h2, he])
  rw [← h1, ← h3, this]

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

/-- The number of walls of the short flat. -/
theorem walls_zero (hs : A.s = 0) {N : Finset B} (hN : A.Shape (fun k => k ∈ hat N)) :
    (Cls cs (Λ N)).card = 5 + A.b ∧ ((HXP53AAux.wallsOf cs (Λ N)).card : ℤ) = 15 + 15 * A.b := by
  rcases hN with ⟨h3, _⟩ | ⟨_, a, ha, hN⟩
  · omega
  have h4 : hat N = {A.c, A.y a 1} := by ext k; rw [Finset.mem_insert, Finset.mem_singleton]; exact hN k
  refine ⟨by rw [cnt_zero m I h h2 hm hmp hmax A h4, hs, add_zero], ?_⟩
  obtain ⟨i, hi, hci⟩ := mem_hat.mp ((hN A.c).mpr (Or.inl rfl))
  obtain ⟨j, hj, hyj⟩ := mem_hat.mp ((hN (A.y a 1)).mpr (Or.inr rfl))
  have hij : i ≠ j := by
    rintro rfl
    exact A.ne a 1 le_rfl (by have := A.hp a; omega) (hyj.trans hci.symm)
  have hC : Φ.cor (Pi.single i 1) j = -1 := by
    have h5 := A.adjc a
    rw [(ext m I h h2 hm hmp hmax).symm, hci, hyj] at h5
    change val (Φ.cor (Pi.single i 1)) (Pi.single j 1) = -1 at h5
    rwa [val_single] at h5
  have hN' : ∀ k, k ∉ N ↔ k = i ∨ k = j := by
    intro k
    have h6 : k ∉ N ↔ some k ∈ hat N := by
      rw [mem_hat]; constructor
      · intro h; exact ⟨k, h, rfl⟩
      · rintro ⟨l, hl, he⟩; rw [Option.some_inj] at he; rwa [he]
    rw [h6]
    have h7 := hN (some k)
    rw [hci, hyj, Option.some_inj, Option.some_inj] at h7
    exact h7
  have h8 := card_walls_edge m hN' I h hm hmp hmax hij hC
  have hc := A.card
  rw [Fintype.card_option] at hc
  have h9 : 1 + ∑ i, (mk i : ℤ) = ∑ i, (ext m I h h2 hm hmp hmax).mu i := (Fintype.sum_option (fun k => (ext m I h h2 hm hmp hmax).mu k)).symm
  have h10 := A.deficits.2.2.2
  rw [h9] at h8
  have hb := A.hb
  have hb' : A.b = 0 ∨ A.b = 1 := by omega
  have hn : (Fintype.card B : ℤ) = 6 + A.b := by rw [hs] at hc; exact_mod_cast (by omega : Fintype.card B = 6 + A.b)
  rw [hn] at h8
  rcases hb' with e | e <;> rw [hs, e] at h10 <;> rw [e] at h8 ⊢ <;> norm_num at h8 h10 ⊢ <;> linarith

/-- **The short dimension for `s = 0`.** -/
theorem pf_zero (hs : A.s = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 4 + A.b) (h1 : P2T1.chiX cs μ X 1 = 0) (h5 : P2T1.chiX cs μ X 5 = 0)
    (h7 : A.b = 1 → P2T1.chiX cs μ X 7 = 0) : PF cs μ X := by
  have hb := A.hb
  have hb' : A.b = 0 ∨ A.b = 1 := by omega
  rcases hb' with e | e
  · rw [e] at hd
    by_cases hne : P2T1.chiX cs μ X 7 = 0
    · refine factor_of_zeros hμ hX {1, 5, 7} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h1, h5, hne]
    · obtain ⟨p, c, hq, hp⟩ := quad_of_zeros hμ hX {1, 5} (by rw [hd]; decide) (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [h1, h5])
      have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 5) * (t ^ 2 - p * t + c) := by
        intro t; rw [hq, Finset.prod_pair (by norm_num)]; norm_num
      obtain ⟨_, k2, N, k3, k4, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 7) (by rw [e]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
      obtain ⟨k6, k7⟩ := walls_zero m I h h2 hm hmp hmax A hs k3
      obtain ⟨p', c', hq2, hp2⟩ := quad_of_zeros hμ (std_flat (cs := cs) N) {1, 5} (by
          have := walls_dim_aux hμ hX (std_flat (cs := cs) N) k5
          rw [this, hd]; decide) (fun t ht => by
        rw [k5]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [h1, h5])
      have hpp : p' = p ∧ c' = c := by
        have e0 := k5 0
        have e2 := k5 2
        rw [hq2, hq', Finset.prod_pair (by norm_num)] at e0 e2
        norm_num at e0 e2
        constructor <;> linarith
      rw [k7, e, hpp.1, Finset.sum_pair (by norm_num)] at hp2
      norm_num at hp2
      have hp9 : p = 9 := by linarith
      rw [k4, k6, e, hd, hq', hq', hp9] at k2
      norm_num at k2
      refine factor_of_zeros hμ hX {1, 4, 5} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact h1
      · rw [hq', hp9]; push_cast; linarith
      · exact h5
  · rw [e] at hd
    by_cases hne : P2T1.chiX cs μ X 11 = 0
    · refine factor_of_zeros hμ hX {1, 5, 7, 11} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [h1, h5, h7 e, hne]
    · obtain ⟨p, c, hq, hp⟩ := quad_of_zeros hμ hX {1, 5, 7} (by rw [hd]; decide) (fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [h1, h5, h7 e])
      have tri : ∀ f : ℕ → ℤ, ∏ x ∈ ({1, 5, 7} : Finset ℕ), f x = f 1 * (f 5 * f 7) := fun f => by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have hq' : ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - 5) * (t - 7) * (t ^ 2 - p * t + c) := by
        intro t; rw [hq, tri]; push_cast; ring
      obtain ⟨_, k2, N, k3, k4, k5⟩ := ratio m I h h2 hm hmp hmax A (t := 11) (by rw [e]; norm_num) hμ hX (by omega) (by exact_mod_cast hne)
      obtain ⟨k6, k7⟩ := walls_zero m I h h2 hm hmp hmax A hs k3
      obtain ⟨p', c', hq2, hp2⟩ := quad_of_zeros hμ (std_flat (cs := cs) N) {1, 5, 7} (by
          have := walls_dim_aux hμ hX (std_flat (cs := cs) N) k5
          rw [this, hd]; decide) (fun t ht => by
        rw [k5]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [h1, h5, h7 e])
      have hpp : p' = p ∧ c' = c := by
        have e0 := k5 0
        have e2 := k5 2
        rw [hq2, hq', tri] at e0 e2
        norm_num at e0 e2
        constructor <;> linarith
      rw [k7, e, hpp.1, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)] at hp2
      norm_num at hp2
      have hp17 : p = 17 := by linarith
      rw [k4, k6, e, hd, hq', hq', hp17] at k2
      norm_num at k2
      refine factor_of_zeros hμ hX {1, 5, 7, 8} (by rw [hd]; decide) (fun t ht => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact h1
      · exact h5
      · exact h7 e
      · rw [hq', hp17]; push_cast; linarith

end
end L93Glue

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical
open private powers_on_flats from Library.Steps.F53r

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- Point counting with totals only below `X`. -/
theorem chi_points' {ι : Type} (P : Finset ι) (mf : ι → 𝒮) (hf : ∀ y ∈ P, P2T1.IsFlat cs (mf y)) (t : ℕ)
    {X : 𝒮} (total : ∀ Z : 𝒮, P2T1.IsFlat cs Z → Z ≤ X → (P.filter (fun y => mf y ≤ Z)).card = t ^ Module.finrank ℝ Z)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) (hX : P2T1.IsFlat cs X) :
    P2T1.chiX cs μ X t = (P.filter (fun y => mf y = X)).card := by
  let F := (HXP1FLMAux.flats_finite cs).toFinset
  have fm {Z : 𝒮} : Z ∈ F ↔ P2T1.IsFlat cs Z := (HXP1FLMAux.flats_finite cs).mem_toFinset
  let down (Z : 𝒮) := F.filter (· ≤ Z)
  have dm (Z : 𝒮) {H : 𝒮} : H ∈ down Z ↔ P2T1.IsFlat cs H ∧ H ≤ Z := by
    simp only [down, Finset.mem_filter, fm]
  have tot {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) (hZX : Z ≤ X) :
      (t : ℤ) ^ Module.finrank ℝ Z = ∑ Y ∈ down Z, ((P.filter (fun y => mf y = Y)).card : ℤ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := mf) (s := P.filter (fun y => mf y ≤ Z)) (t := down Z)
      (fun y hy => (dm Z).mpr ⟨hf y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩)
    rw [total Z hZ hZX] at h1
    have h2 : ((t ^ Module.finrank ℝ Z : ℕ) : ℤ) = _ := congrArg (fun x : ℕ => (x : ℤ)) h1
    push_cast at h2
    rw [h2]
    apply Finset.sum_congr rfl
    intro Y hY
    obtain ⟨_, hl⟩ := (dm Z).mp hY
    congr 2
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h3, _⟩, h5⟩; exact ⟨h3, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4 ▸ hl⟩, h4⟩
  suffices main : ∀ m : ℕ, ∀ Z : 𝒮, P2T1.IsFlat cs Z → Z ≤ X → Module.finrank ℝ Z = m →
      P2T1.chiX cs μ Z t = (P.filter (fun y => mf y = Z)).card from main _ X hX le_rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Z hZ hZX hd
    have h1 := powers_on_flats cs hμ (down Z) (dm Z) (t : ℤ) Z ((dm Z).mpr ⟨hZ, le_rfl⟩)
    rw [tot hZ hZX] at h1
    have h2 : (∑ Y ∈ down Z, if Y ≤ Z then P2T1.chiX cs μ Y t else 0) = ∑ Y ∈ down Z, P2T1.chiX cs μ Y t :=
      Finset.sum_congr rfl (fun Y hY => ite_eq_left ((dm Z).mp hY).2)
    rw [h2] at h1
    have hZm : Z ∈ down Z := (dm Z).mpr ⟨hZ, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hZm, ← Finset.add_sum_erase _ _ hZm] at h1
    have h3 : ∑ Y ∈ (down Z).erase Z, ((P.filter (fun y => mf y = Y)).card : ℤ) =
        ∑ Y ∈ (down Z).erase Z, P2T1.chiX cs μ Y t := by
      apply Finset.sum_congr rfl
      intro Y hY
      obtain ⟨hne, hY'⟩ := Finset.mem_erase.mp hY
      obtain ⟨hf', hl⟩ := (dm Z).mp hY'
      have hlt : Module.finrank ℝ Y < m := by
        rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
      exact (ih _ hlt Y hf' (hl.trans hZX) rfl).symm
    rw [h3] at h1
    exact (add_right_cancel h1).symm

/-- One arm of the form. -/
theorem arm_one (x z : Fin 3 → ℤ) (h : ∑ a, (x a * x a + z a * z a - x a * z a) = 1) :
    ∃ a, (∀ b, b ≠ a → x b = 0 ∧ z b = 0) ∧ x a * x a + z a * z a - x a * z a = 1 := by
  have nn : ∀ a, 0 ≤ x a * x a + z a * z a - x a * z a := fun a => by nlinarith [sq_nonneg (x a - z a), sq_nonneg (x a), sq_nonneg (z a)]
  have hz : ∀ a, x a * x a + z a * z a - x a * z a = 0 → x a = 0 ∧ z a = 0 := fun a h0 => by
    have h1 : x a * x a = 0 := by nlinarith [sq_nonneg (x a - z a), mul_self_nonneg (x a), mul_self_nonneg (z a)]
    have h2 : z a * z a = 0 := by nlinarith [sq_nonneg (x a - z a), mul_self_nonneg (x a), mul_self_nonneg (z a)]
    exact ⟨mul_self_eq_zero.mp h1, mul_self_eq_zero.mp h2⟩
  by_contra! hc
  have h0 : ∃ a, x a * x a + z a * z a - x a * z a ≠ 0 := by
    by_contra! h1
    rw [Finset.sum_eq_zero (fun a _ => h1 a)] at h; norm_num at h
  obtain ⟨a, ha⟩ := h0
  have h1 : 1 ≤ x a * x a + z a * z a - x a * z a := by have := nn a; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  have h2 : 0 ≤ ∑ b ∈ Finset.univ.erase a, (x b * x b + z b * z b - x b * z b) := Finset.sum_nonneg (fun b _ => nn b)
  have h3 : ∑ b ∈ Finset.univ.erase a, (x b * x b + z b * z b - x b * z b) = 0 := by omega
  exact hc a (fun b hb => hz b ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => nn b)).mp h3 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩))) (by omega)

theorem arm_two (x z x' z' : ℤ) (h : x * x + z * z - x * z = 1) (h' : x' * x' + z' * z' - x' * z' = 1) (h0 : 2 * x * x' + 2 * z * z' - x * z' - z * x' = 0) : False := by
  have b : ∀ x z : ℤ, x * x + z * z - x * z = 1 → (x = -1 ∨ x = 0 ∨ x = 1) ∧ (z = -1 ∨ z = 0 ∨ z = 1) := by
    intro x z h
    have h1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 2 * z)]
    have h2 : -1 ≤ x := by nlinarith [sq_nonneg (x - 2 * z)]
    have h3 : z ≤ 1 := by nlinarith [sq_nonneg (z - 2 * x)]
    have h4 : -1 ≤ z := by nlinarith [sq_nonneg (z - 2 * x)]
    omega
  obtain ⟨h1, h2⟩ := b x z h
  obtain ⟨h3, h4⟩ := b x' z' h'
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> omega

/-- No chain of three roots inside three separate arms. -/
theorem arm_three (x z : Fin 3 → Fin 3 → ℤ) (h : ∀ i, ∑ a, (x i a * x i a + z i a * z i a - x i a * z i a) = 1)
    (h01 : ∑ a, (2 * x 0 a * x 1 a + 2 * z 0 a * z 1 a - x 0 a * z 1 a - z 0 a * x 1 a) ≠ 0)
    (h02 : ∑ a, (2 * x 0 a * x 2 a + 2 * z 0 a * z 2 a - x 0 a * z 2 a - z 0 a * x 2 a) ≠ 0)
    (h12 : ∑ a, (2 * x 1 a * x 2 a + 2 * z 1 a * z 2 a - x 1 a * z 2 a - z 1 a * x 2 a) = 0) : False := by
  have key : ∀ i j, ∑ a, (2 * x i a * x j a + 2 * z i a * z j a - x i a * z j a - z i a * x j a) ≠ 0 →
      ∀ a, (∀ b, b ≠ a → x i b = 0 ∧ z i b = 0) → ∀ a', (∀ b, b ≠ a' → x j b = 0 ∧ z j b = 0) → a = a' := by
    intro i j hne a ha a' ha'
    by_contra hc
    apply hne
    refine Finset.sum_eq_zero (fun b _ => ?_)
    by_cases hb : b = a
    · rw [(ha' b (by rw [hb]; exact hc)).1, (ha' b (by rw [hb]; exact hc)).2]; ring
    · rw [(ha b hb).1, (ha b hb).2]; ring
  obtain ⟨a0, p0, q0⟩ := arm_one (x 0) (z 0) (h 0)
  obtain ⟨a1, p1, q1⟩ := arm_one (x 1) (z 1) (h 1)
  obtain ⟨a2, p2, q2⟩ := arm_one (x 2) (z 2) (h 2)
  have e1 := key 0 1 h01 a0 p0 a1 p1
  have e2 := key 0 2 h02 a0 p0 a2 p2
  subst e1; subst e2
  rw [Finset.sum_eq_single a0 (fun b _ hb => by rw [(p1 b hb).1, (p1 b hb).2]; ring) (by simp)] at h12
  exact arm_two _ _ _ _ q1 q2 h12

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)

include m in
theorem pr_ac (h : SL M s Φ) (w : W) {β γ : B → ℤ} (hβ : β ∈ Φ.R) : val (Φ.cor (ac m w β)) (ac m w γ) = val (Φ.cor β) γ := by
  obtain ⟨L, hL, hL'⟩ := h
  have h1 := pr_qf m hL hL' (ac_root m w hβ) (ac m w γ)
  rw [qf_ac, ← pr_qf m hL hL' hβ γ] at h1
  exact_mod_cast mul_right_cancel₀ hL.ne' h1

include m in
theorem kz_ac {w : W} {Z Z' : 𝒮} (hZ : Z.map (σ w) = Z') {β : B → ℤ} (hβ : β ∈ KZ M s Φ Z) : ac m w β ∈ KZ M s Φ Z' := by
  refine ⟨ac_root m w hβ.1, ?_⟩
  rw [← hZ]; rintro _ ⟨x, hx, rfl⟩
  rw [sv_ac]
  change Bf (σ w (sv s β)) (σ w x) = 0
  rw [F16.Glue.geometricForm_geometricRepresentation]; exact hβ.2 x hx

theorem finrank_mapσ (w : W) (Z : 𝒮) : Module.finrank ℝ (Z.map (σ w)) = Module.finrank ℝ Z := by
  have hi : Function.Injective (σ w) := fun x y hxy => by
    have := congrArg (σ w⁻¹) hxy
    rwa [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at this
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

include m in
/-- Each point has a normal form. -/
theorem norm_pt (h : SL M s Φ) {t : ℕ} [NeZero t] (y : B → ZMod t) : ∃ (w : W) (Y : B → ℤ), tw m t w y = red t Y ∧ (∀ i, 0 ≤ Y i) ∧
    (∀ β ∈ Φ.R, val Y β ≤ t) ∧ (mf cs s Φ t (red t Y)).map (σ w) = mf cs s Φ t y := by
  have ht0 : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hr : red t (lift t y) = y := by
    funext i; simp only [red, lift]; rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
  obtain ⟨Y, w, h1, _, h4, h5⟩ := normal m h (t := (t : ℤ)) (by exact_mod_cast ht0) (lift t y)
  have hw : tw m t w y = red t Y := by
    funext i
    have h6 := h1 (Pi.single i 1)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← zv_red, ← zv_red, hr, sub_eq_zero] at h6
    change zv t y _ = _
    rw [h6, zv_single]
  have hf := mf_tw m t w y
  rw [hw] at hf
  exact ⟨w, Y, hw, h4, h5, hf⟩

include m in
theorem mf_le_of (t : ℕ) (y : B → ZMod t) {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) (h : ∀ β ∈ KZ M s Φ Z, zv t y β = 0) : mf cs s Φ t y ≤ Z := by
  obtain ⟨T, hT, he⟩ := hZ
  intro x hx
  rw [he, Submodule.mem_iInf]
  intro r
  rw [Submodule.mem_iInf]
  intro hr
  obtain ⟨γ, hγ, hx'⟩ := mirror_root m (hT r hr)
  rw [hx']
  refine (mem_mf m t y x).mp hx γ hγ (h γ ⟨hγ, fun z hz => ?_⟩)
  rw [← hx']
  rw [he, Submodule.mem_iInf] at hz
  exact (Submodule.mem_iInf _).mp (hz r) hr

variable {mk : B → ℕ}

include m in
/-- **Saturation.** A point in normal form with a node of mark one outside its zero set kills every root that vanishes on its flat. -/
theorem sat {t : ℕ} (ht0 : 0 < t) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) {Y : B → ℤ}
    (hY : ∀ i, 0 ≤ Y i) (hle : ∀ β ∈ Φ.R, val Y β ≤ t) (hz : ∑ i, (mk i : ℤ) * Y i < t ∨ ∃ a, mk a = 1 ∧ Y a ≠ 0)
    {β : B → ℤ} (hβ : ∀ x ∈ mf cs s Φ t (red t Y), Bf (sv s β) x = 0) : (t : ℤ) ∣ val Y β := by
  by_cases hlt : ∑ i, (mk i : ℤ) * Y i < t
  · rcases mf_normal m ht0 hm hmp hmax hY hle with ⟨_, h1⟩ | ⟨h1, _⟩
    · rw [h1] at hβ
      have h2 := kz_std m _ hβ
      have : val Y β = 0 := by
        rw [val_lin]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases h3 : Y i = 0
        · rw [h3, mul_zero]
        · rw [h2 i (by simp [h3]), zero_mul]
      rw [this]; exact dvd_zero _
    · omega
  · obtain ⟨a, ha, hYa⟩ := hz.resolve_left hlt
    have hθ : ∑ i, (mk i : ℤ) * Y i = t := le_antisymm (hle _ hm) (not_lt.mp hlt)
    have key : ∀ k, k ≠ a → Y k ≠ 0 → β k = β a * mk k := by
      intro k hka hk
      obtain ⟨x, hx⟩ := HXP2CFACEAux.exists_dual cs (fun i => if i = k then 1 / s k else if i = a then -(mk k : ℝ) / s a else 0)
      have ev : ∀ γ : B → ℤ, Bf (sv s γ) x = ((γ k - γ a * mk k : ℤ) : ℝ) := by
        intro γ
        rw [sv, map_sum, LinearMap.sum_apply]
        have e1 : ∀ i, Bf (((γ i : ℝ) * s i) • α i) x = (if i = k then (γ k : ℝ) else 0) + (if i = a then -((γ a : ℝ) * mk k) else 0) := by
          intro i
          rw [map_smul, LinearMap.smul_apply, hx, smul_eq_mul]
          have hs := (m.pos i).ne'
          by_cases h1 : i = k
          · subst h1; simp only [ite_true, hka, ite_false, add_zero]; field_simp
          · by_cases h2 : i = a
            · subst h2; simp only [h1, ite_true, ite_false, zero_add]; field_simp
            · simp [h1, h2]
        simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        push_cast; ring
      have hxm : x ∈ mf cs s Φ t (red t Y) := by
        rw [mem_mf m]
        have pos' : ∀ γ ∈ Φ.R, (∀ i, 0 ≤ γ i) → (t : ℤ) ∣ val Y γ → Bf (sv s γ) x = 0 := by
          intro γ hγ hp hd
          have h3 : 0 ≤ val Y γ := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hY i))
          have h4 := hle γ hγ
          have h5 : val Y γ = 0 ∨ val Y γ = t := by
            obtain ⟨c, hc⟩ := hd
            have ht : (0 : ℤ) < t := by exact_mod_cast ht0
            have hc0 : 0 ≤ c := by by_contra hc'; nlinarith
            have hc1 : c ≤ 1 := by by_contra hc'; nlinarith
            have : c = 0 ∨ c = 1 := by omega
            rcases this with rfl | rfl
            · left; rw [hc, mul_zero]
            · right; rw [hc, mul_one]
          rw [ev]
          rcases h5 with h5 | h5
          · have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hY i))).mp h5
            have e1 := (mul_eq_zero.mp (h6 k (Finset.mem_univ k))).resolve_right hk
            have e2 := (mul_eq_zero.mp (h6 a (Finset.mem_univ a))).resolve_right hYa
            rw [e1, e2]; simp
          · have h7 : ∑ i, ((mk i : ℤ) - γ i) * Y i = 0 := by
              simp only [sub_mul, Finset.sum_sub_distrib]
              rw [hθ]; change (t : ℤ) - val Y γ = 0; rw [h5, sub_self]
            have h6 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hmax γ hγ i)) (hY i))).mp h7
            have e1 := (mul_eq_zero.mp (h6 k (Finset.mem_univ k))).resolve_right hk
            have e2 := (mul_eq_zero.mp (h6 a (Finset.mem_univ a))).resolve_right hYa
            have e3 : γ a = 1 := by rw [ha] at e2; push_cast at e2; linarith
            have e4 : γ k = mk k := by linarith
            rw [e3, e4]; simp
        intro γ hγ hz
        rw [zv_red_zero] at hz
        rcases Φ.sign γ hγ with hp | hn
        · exact pos' γ hγ hp hz
        · have h3 := pos' (-γ) (neg_mem Φ hγ) (fun i => by simp only [Pi.neg_apply]; linarith [hn i]) (by rw [val_neg]; exact (dvd_neg).mpr hz)
          have h4 : sv s (-γ) = - sv s γ := by have := sv_smul s (-1) γ; simpa using this
          rw [h4, map_neg, LinearMap.neg_apply, neg_eq_zero] at h3; exact h3
      have h8 := hβ x hxm
      rw [ev] at h8
      have h9 : β k - β a * mk k = 0 := by exact_mod_cast h8
      linarith
    have : val Y β = β a * t := by
      rw [← hθ, val_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h1 : Y i = 0
      · rw [h1]; ring
      · by_cases h2 : i = a
        · subst h2; rw [ha]; push_cast; ring
        · rw [key i h2 h1]; ring
    rw [this]; exact Dvd.intro_left _ rfl

end

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}
  (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
  (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (A : Std (ext m I h h2 hm hmp hmax))

include A in
/-- At `5`: a flat of dimension three with a point has a chain of three roots. -/
theorem chain_five (hs : A.s = 0) (hb : A.b = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 3) (hne : P2T1.chiX cs μ X 5 ≠ 0) :
    ∃ β₀ β₁ β₂, β₀ ∈ KZ M s Φ X ∧ β₁ ∈ KZ M s Φ X ∧ β₂ ∈ KZ M s Φ X ∧ val (Φ.cor β₀) β₁ ≠ 0 ∧ val (Φ.cor β₀) β₂ ≠ 0 ∧ val (Φ.cor β₁) β₂ = 0 := by
  have hM : (ext m I h h2 hm hmp hmax).mu A.c = 3 := by have := A.M; rw [hs, hb] at this; simpa using this
  have hq : ∀ a, A.q a = 1 := by
    have h0 := A.q0; have h1 := A.q1; have h3 := A.q2
    rw [hs] at h1; rw [hs, hb] at h3
    intro a; fin_cases a
    · exact h0
    · simpa using h1
    · simpa using h3
  have hp : ∀ a, A.p a = 3 := by
    have h0 := A.p0; have h1 := A.p1; have h3 := A.p2
    rw [hs, hb] at h0; rw [hs, hb] at h1; rw [hb] at h3
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h3
  have hmu : ∀ k, k ≠ A.c → (ext m I h h2 hm hmp hmax).mu k ≤ 2 ∧ ((ext m I h h2 hm hmp hmax).mu k = 2 → ∃ a, k = A.y a 1) := by
    intro k hk
    obtain ⟨a, j, h3, h4, rfl⟩ := A.cover k hk
    have h5 := A.mark a j h4
    rw [hM, hq a, mul_one] at h5
    refine ⟨by omega, fun h6 => ⟨a, by rw [show j = 1 by omega]⟩⟩
  have hco : ∀ i, Nat.Coprime 5 (mk i) := fun i => by
    have h3 : (mk i : ℤ) ≤ 3 := by
      change (ext m I h h2 hm hmp hmax).mu (some i) ≤ 3
      by_cases hc : some i = A.c
      · rw [hc, hM]
      · have := (hmu _ hc).1; omega
    have h4 := hmp i
    have : mk i = 1 ∨ mk i = 2 ∨ mk i = 3 := by omega
    rcases this with e | e | e <;> rw [e] <;> decide
  have e1 := chi_eq_card m 5 hm hmp hmax hco hμ hX
  push_cast at e1
  rw [e1] at hne
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by exact_mod_cast hne : (Finset.univ.filter (fun y : B → ZMod 5 => mf cs s Φ 5 y = X)).card ≠ 0))
  have hy := (Finset.mem_filter.mp hy).2
  obtain ⟨w, Y, _, h4, h5, hf⟩ := norm_pt m h y
  rw [hy] at hf
  have hfd : Module.finrank ℝ (mf cs s Φ 5 (red 5 Y)) = 3 := by rw [← hd, ← hf, finrank_mapσ]
  let E := ext m I h h2 hm hmp hmax
  have hsum : ∑ k, E.mu k * aff mk 5 Y k = 5 := by
    simp only [mul_comm]
    rw [aff_sum]
    change (5 - ∑ i, (mk i : ℤ) * Y i) * 1 + ∑ i, Y i * (mk i : ℤ) = 5
    simp only [mul_comm (Y _)]; ring
  have hle : ∑ i, (mk i : ℤ) * Y i ≤ 5 := h5 _ hm
  have hnn : ∀ k, 0 ≤ aff mk 5 Y k := by
    rintro (_ | i)
    · change 0 ≤ (5 : ℤ) - _; omega
    · exact h4 i
  have hcase := mf_normal m (by norm_num : 0 < 5) hm hmp hmax h4 h5
  have hcard : 4 ≤ (Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0)).card := by
    rcases hcase with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h7] at hfd
      have h8 : Module.finrank ℝ (Λ (supp Y)) = (supp Y).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
      have h9 : Finset.insertNone (supp Y) ⊆ Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0) := by
        intro k hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rcases k with _ | i
        · change (5 : ℤ) - _ ≠ 0; push_cast at h6; omega
        · have : i ∈ supp Y := by simpa using hk
          exact (Finset.mem_filter.mp this).2
      have h10 := Finset.card_le_card h9
      rw [Finset.card_insertNone] at h10
      change Module.finrank ℝ (Λ (supp Y)) = _ at hfd
      omega
    · have h9 : (supp Y).map Function.Embedding.some ⊆ Finset.univ.filter (fun k => aff mk 5 Y k ≠ 0) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have h10 := Finset.card_le_card h9
      rw [Finset.card_map] at h10
      change _ ≤ (supp Y).card at h7
      omega
  -- the zero set
  set R := Finset.univ.filter (fun k => aff mk 5 Y k = 0) with hR
  have hc := A.card
  have hRc : R.card ≤ 3 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Option B))) (fun k => aff mk 5 Y k = 0)
    rw [Finset.card_univ, hc] at this
    change R.card + _ = _ at this
    simp only [ne_eq] at hcard; omega
  have htot : ∑ k, E.mu k = 12 := by
    have h6 : 2 * ∑ k, E.mu k = _ := A.deficits.2.2.2
    rw [hs, hb] at h6; push_cast at h6; linarith
  have hR7 : 7 ≤ ∑ k ∈ R, E.mu k := by
    have h6 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => aff mk 5 Y k = 0) (fun k => E.mu k)
    have h7 : ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k * aff mk 5 Y k := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have h8 := (Finset.mem_filter.mp hk).2
      have h9 := hnn k
      have h10 := E.pos k
      nlinarith [show (1 : ℤ) ≤ aff mk 5 Y k by omega]
    have h8 : ∑ k ∈ Finset.univ.filter (fun k => ¬ aff mk 5 Y k = 0), E.mu k * aff mk 5 Y k ≤ 5 := by
      refine le_of_le_of_eq ?_ hsum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => mul_nonneg (E.pos k).le (hnn k))
    rw [htot] at h6
    have h9 : ∑ k ∈ R, E.mu k = ∑ k ∈ Finset.univ.filter (fun k => aff mk 5 Y k = 0), E.mu k := rfl
    linarith
  have bd : ∀ S : Finset (Option B), A.c ∉ S → ∑ k ∈ S, E.mu k ≤ 2 * S.card := by
    intro S hS
    have := Finset.sum_le_sum (fun k hk => (hmu k (fun he => hS (he ▸ hk))).1 : ∀ k ∈ S, E.mu k ≤ 2)
    rw [Finset.sum_const, nsmul_eq_mul] at this; linarith
  have hcR : A.c ∈ R := by
    by_contra hc'
    have := bd R hc'
    have : (R.card : ℤ) ≤ 3 := by exact_mod_cast hRc
    linarith
  have h6 := Finset.add_sum_erase R (fun k => E.mu k) hcR
  have hM' : E.mu A.c = 3 := hM
  beta_reduce at h6
  rw [hM'] at h6
  have hEc : (R.erase A.c).card ≤ 2 := by rw [Finset.card_erase_of_mem hcR]; omega
  have h7 : ∑ k ∈ R.erase A.c, E.mu k = ∑ k ∈ R.erase A.c, 2 := by
    have := bd _ (Finset.notMem_erase A.c R)
    have h8 : ((R.erase A.c).card : ℤ) ≤ 2 := by exact_mod_cast hEc
    rw [Finset.sum_const, nsmul_eq_mul]; linarith
  have h7' : (R.erase A.c).card = 2 := by
    have h9 := h7
    rw [Finset.sum_const, nsmul_eq_mul] at h9
    have h8 : ((R.erase A.c).card : ℤ) ≤ 2 := by exact_mod_cast hEc
    have : ((R.erase A.c).card : ℤ) = 2 := by linarith
    exact_mod_cast this
  have h8 := (Finset.sum_eq_sum_iff_of_le (fun k hk => (hmu k (Finset.ne_of_mem_erase hk)).1)).mp h7
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h7'
  have hu : u ∈ R.erase A.c := by rw [he]; simp
  have hv : v ∈ R.erase A.c := by rw [he]; simp
  obtain ⟨a, rfl⟩ := (hmu u (Finset.ne_of_mem_erase hu)).2 (h8 u hu)
  obtain ⟨b, rfl⟩ := (hmu v (Finset.ne_of_mem_erase hv)).2 (h8 v hv)
  have hab : a ≠ b := fun h => huv (by rw [h])
  -- the zero nodes are finite and give roots of `X`
  have fin : ∀ k, k ∈ R → 2 ≤ E.mu k → ∃ i, k = some i ∧ ac m w (Pi.single i 1) ∈ KZ M s Φ X := by
    intro k hk h2k
    rcases k with _ | i
    · have : E.mu none = 1 := rfl
      omega
    · refine ⟨i, rfl, kz_ac m hf ⟨Φ.simple_mem i, fun x hx => ?_⟩⟩
      have h9 : Y i = 0 := (Finset.mem_filter.mp hk).2
      exact (mem_mf m 5 _ x).mp hx _ (Φ.simple_mem i) (by rw [zv_red_zero, val_single, h9]; exact dvd_zero _)
  obtain ⟨i₀, e0, k0⟩ := fin A.c hcR (by rw [hM']; norm_num)
  obtain ⟨i₁, e1', k1⟩ := fin (A.y a 1) (Finset.mem_of_mem_erase hu) (by rw [h8 _ hu])
  obtain ⟨i₂, e2, k2⟩ := fin (A.y b 1) (Finset.mem_of_mem_erase hv) (by rw [h8 _ hv])
  have pc : ∀ i j, val (Φ.cor (ac m w (Pi.single i 1))) (ac m w (Pi.single j 1)) = E.C (some i) (some j) := fun i j => by
    rw [pr_ac m h w (Φ.simple_mem i)]; rfl
  refine ⟨_, _, _, k0, k1, k2, ?_, ?_, ?_⟩
  · rw [pc, ← e0, ← e1', E.symm, A.adjc a]; norm_num
  · rw [pc, ← e0, ← e2, E.symm, A.adjc b]; norm_num
  · rw [pc, ← e1', ← e2]
    exact A.nadj' hab 1 1 le_rfl (by rw [hp a]; norm_num) le_rfl (by rw [hp b]; norm_num)

include A in
/-- At `3`: a point that kills a chain of three roots has a node of mark one outside its zero set. -/
theorem no_branch (hs : A.s = 0) (hb : A.b = 0) {Y : B → ℤ} (hY : ∀ i, 0 ≤ Y i) (hle : ∀ β ∈ Φ.R, val Y β ≤ 3)
    {β : Fin 3 → B → ℤ} (hβ : ∀ i, β i ∈ Φ.R) (hk : ∀ i, (3 : ℤ) ∣ val Y (β i)) (h01 : val (Φ.cor (β 0)) (β 1) ≠ 0)
    (h02 : val (Φ.cor (β 0)) (β 2) ≠ 0) (h12 : val (Φ.cor (β 1)) (β 2) = 0) : ∑ i, (mk i : ℤ) * Y i < 3 ∨ ∃ a, mk a = 1 ∧ Y a ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  let E := ext m I h h2 hm hmp hmax
  have hθ : ∑ i, (mk i : ℤ) * Y i = 3 := le_antisymm (hle _ hm) hc1
  have hM : E.mu A.c = 3 := by have := A.M; rw [hs, hb] at this; simpa using this
  have hq : ∀ a, A.q a = 1 := by
    have h0 := A.q0; have h1 := A.q1; have h3 := A.q2
    rw [hs] at h1; rw [hs, hb] at h3
    intro a; fin_cases a
    · exact h0
    · simpa using h1
    · simpa using h3
  have hp : ∀ a, A.p a = 3 := by
    have h0 := A.p0; have h1 := A.p1; have h3 := A.p2
    rw [hs, hb] at h0; rw [hs, hb] at h1; rw [hb] at h3
    intro a; fin_cases a
    · simpa using h0
    · simpa using h1
    · simpa using h3
  have hmu : ∀ k, k ≠ A.c → E.mu k ≤ 2 := by
    intro k hk
    obtain ⟨a, j, h3, h4, rfl⟩ := A.cover k hk
    have h5 := A.mark a j h4
    change E.mu _ = E.mu _ - _ at h5
    rw [hM, hq a, mul_one] at h5
    omega
  -- only the branch node is not zero
  obtain ⟨i₀, hi₀⟩ : ∃ i, A.c = some i := by
    rcases hcc : A.c with _ | i
    · rw [hcc] at hM; change (1 : ℤ) = 3 at hM; norm_num at hM
    · exact ⟨i, rfl⟩
  have hsup : ∀ i, i ≠ i₀ → Y i = 0 := by
    intro i hi
    by_contra hYi
    have h3 : (mk i : ℤ) ≤ 2 := hmu (some i) (fun he => hi (Option.some_injective _ (he.trans hi₀)))
    have h4 := hmp i
    have h5 : mk i ≠ 1 := fun h6 => hYi (hc2 i h6)
    have h6 : (mk i : ℤ) = 2 := by omega
    have h7 := Finset.add_sum_erase Finset.univ (fun i => (mk i : ℤ) * Y i) (Finset.mem_univ i)
    beta_reduce at h7
    rw [hθ, h6] at h7
    have h8 := hY i
    have h9 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j := Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (hY j))
    have h10 : ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j = 1 := by omega
    obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [h10]; norm_num : ∑ j ∈ Finset.univ.erase i, (mk j : ℤ) * Y j ≠ 0)
    have h11 := Finset.single_le_sum (f := fun j => (mk j : ℤ) * Y j) (fun j _ => mul_nonneg (by positivity) (hY j)) hj
    beta_reduce at h11
    rw [h10] at h11
    have h12 := hY j
    have h13 : Y j ≠ 0 := right_ne_zero_of_mul hj'
    have h14 := hmp j
    have h15 : mk j ≠ 1 := fun h => h13 (hc2 j h)
    nlinarith [show (2 : ℤ) ≤ mk j by omega, show (1 : ℤ) ≤ Y j by omega]
  have hY0 : Y i₀ = 1 := by
    have h3 : (mk i₀ : ℤ) = 3 := by have := hM; rw [hi₀] at this; exact this
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hsup j hj, mul_zero]) (by simp), h3] at hθ
    linarith
  have hv : ∀ γ : B → ℤ, val Y γ = γ i₀ := fun γ => by
    rw [val_lin, Finset.sum_eq_single i₀ (fun j _ hj => by rw [hsup j hj, mul_zero]) (by simp), hY0, mul_one]
  -- coordinates
  have coord : ∀ γ ∈ Φ.R, (3 : ℤ) ∣ val Y γ → ∃ v : Option B → ℤ, v A.c = 0 ∧ γ = ∑ k, v k • nd mk k := by
    intro γ hγ hd
    rw [hv] at hd
    obtain ⟨c, hc⟩ := hd
    refine ⟨fun k => Option.elim k 0 γ - c * E.mu k, ?_, ?_⟩
    · beta_reduce
      rw [hM, hi₀]; change γ i₀ - c * 3 = 0; rw [hc]; ring
    · rw [nd_sum]
      funext i
      change γ i = (γ i - c * (mk i : ℤ)) - (0 - c * 1) * mk i
      ring
  choose! v hv0 hvs using coord
  have pair : ∀ γ ∈ Φ.R, (3 : ℤ) ∣ val Y γ → ∀ δ ∈ Φ.R, (3 : ℤ) ∣ val Y δ → val (Φ.cor γ) δ =
      ∑ a, (2 * v γ (A.y a 1) * v δ (A.y a 1) + 2 * v γ (A.y a 2) * v δ (A.y a 2) - v γ (A.y a 1) * v δ (A.y a 2) - v γ (A.y a 2) * v δ (A.y a 1)) := by
    intro γ hγ hd δ hδ hd'
    have hR : ∀ k, nd mk k ∈ Φ.R := by
      rintro (_ | i)
      · exact neg_mem Φ hm
      · exact Φ.simple_mem i
    have h3 : val (Φ.cor γ) δ = ∑ k, v δ k * val (Φ.cor γ) (nd mk k) := by
      conv_lhs => rw [hvs δ hδ hd']
      rw [val_sum_right]; simp only [val_smul]
    have h4 : ∀ k, val (Φ.cor γ) (nd mk k) = ∑ l, v γ l * E.C k l := by
      intro k
      rw [pr_symm m h hγ (hR k)]
      conv_lhs => rw [hvs γ hγ hd]
      rw [val_sum_right]; simp only [val_smul]; rfl
    have ico : Finset.Ico 1 3 = {1, 2} := by decide
    have h5 : ∀ f : Option B → ℤ, ∑ k, f k = f A.c + ∑ a, (f (A.y a 1) + f (A.y a 2)) := by
      intro f
      rw [A.sum_nodes f]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hp a, ico, Finset.sum_pair (by norm_num)]
    have ad : ∀ a, E.C (A.y a 2) (A.y a 1) = -1 := fun a => A.adj a 2 (by norm_num) (by rw [hp a]; norm_num)
    have h6 : ∀ a, ∑ l, v γ l * E.C (A.y a 1) l = 2 * v γ (A.y a 1) - v γ (A.y a 2) := by
      intro a
      rw [h5, hv0 γ hγ hd, zero_mul, zero_add, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · rw [E.diag, E.symm (A.y a 1) (A.y a 2), ad a]; ring
      · rw [A.nadj' hb.symm 1 1 le_rfl (by rw [hp]; norm_num) le_rfl (by rw [hp]; norm_num),
          A.nadj' hb.symm 1 2 le_rfl (by rw [hp]; norm_num) (by norm_num) (by rw [hp]; norm_num)]; ring
    have h7 : ∀ a, ∑ l, v γ l * E.C (A.y a 2) l = 2 * v γ (A.y a 2) - v γ (A.y a 1) := by
      intro a
      rw [h5, hv0 γ hγ hd, zero_mul, zero_add, Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)]
      · rw [E.diag, ad a]; ring
      · rw [A.nadj' hb.symm 2 1 (by norm_num) (by rw [hp]; norm_num) le_rfl (by rw [hp]; norm_num),
          A.nadj' hb.symm 2 2 (by norm_num) (by rw [hp]; norm_num) (by norm_num) (by rw [hp]; norm_num)]; ring
    rw [h3, h5, hv0 δ hδ hd', zero_mul, zero_add]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [h4, h4, h6, h7]; ring
  refine arm_three (fun i a => v (β i) (A.y a 1)) (fun i a => v (β i) (A.y a 2)) (fun i => ?_) ?_ ?_ ?_
  · have h3 := Φ.cor_self _ (hβ i)
    rw [pair _ (hβ i) (hk i) _ (hβ i) (hk i)] at h3
    have h4 : 2 * ∑ a, (v (β i) (A.y a 1) * v (β i) (A.y a 1) + v (β i) (A.y a 2) * v (β i) (A.y a 2) - v (β i) (A.y a 1) * v (β i) (A.y a 2)) = 2 := by
      refine Eq.trans ?_ h3; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
    linarith
  · rw [← pair _ (hβ 0) (hk 0) _ (hβ 1) (hk 1)]; exact h01
  · rw [← pair _ (hβ 0) (hk 0) _ (hβ 2) (hk 2)]; exact h02
  · rw [← pair _ (hβ 1) (hk 1) _ (hβ 2) (hk 2)]; exact h12

/-- **Dimension three for `s = b = 0`.** -/
theorem pf_three (hs : A.s = 0) (hb : A.b = 0) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 3) (h1 : P2T1.chiX cs μ X 1 = 0) : PF cs μ X := by
  by_cases h5 : P2T1.chiX cs μ X 5 = 0
  · refine factor_of_zeros hμ hX {1, 5} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1, h5]
  · obtain ⟨β₀, β₁, β₂, k0, k1, k2, h01, h02, h12⟩ := chain_five m I h h2 hm hmp hmax A hs hb hμ hX hd h5
    let P : Finset (B → ZMod 3) := Finset.univ.filter (fun y => ∀ β ∈ KZ M s Φ X, zv 3 y β = 0)
    have h3 := chi_points' (cs := cs) P (mf cs s Φ 3) (fun y _ => mf_flat 3 y) 3 (X := X) (fun Z hZ hZX => by
      rw [← count_flat m 3 hZ]
      congr 1
      ext y
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy, hyZ⟩ β hβ
        obtain ⟨w, Y, g1, g2, g3, g4⟩ := norm_pt m h y
        have back : ∀ γ : B → ℤ, zv 3 (red 3 Y) (ac m w⁻¹ γ) = zv 3 y γ := fun γ => by rw [← g1, zv_tw, ac_inv]
        have hz := no_branch m I h h2 hm hmp hmax A hs hb g2 (by exact_mod_cast g3) (β := fun i => ac m w⁻¹ (![β₀, β₁, β₂] i))
          (fun i => ac_root m _ (by fin_cases i; exacts [k0.1, k1.1, k2.1]))
          (fun i => by
            have := (zv_red_zero 3 Y (ac m w⁻¹ (![β₀, β₁, β₂] i))).mp (by rw [back]; fin_cases i; exacts [hy _ k0, hy _ k1, hy _ k2])
            exact_mod_cast this)
          (by rw [pr_ac m h _ (by exact k0.1)]; exact h01) (by rw [pr_ac m h _ (by exact k0.1)]; exact h02) (by rw [pr_ac m h _ (by exact k1.1)]; exact h12)
        rw [← back, zv_red_zero]
        refine sat m (by norm_num) hm hmp hmax g2 g3 (by exact_mod_cast hz) (fun x hx => ?_)
        have h6 := hβ.2 (σ w x) (hyZ (by rw [← g4]; exact ⟨x, hx, rfl⟩))
        rw [sv_ac]
        have h7 := F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ (sv s β)) x
        rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h7
        rw [← h7]; exact h6
      · intro hy
        refine ⟨fun β hβ => hy β ⟨hβ.1, fun x hx => hβ.2 x (hZX hx)⟩, mf_le_of m 3 y hZ hy⟩) hμ hX
    have h4 : P2T1.chiX cs μ X 3 = 0 := by
      push_cast at h3
      rw [h3]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      obtain ⟨w, Y, _, g2, g3, g4⟩ := norm_pt m h y
      have hfd : Module.finrank ℝ (mf cs s Φ 3 (red 3 Y)) = 3 := by
        have g9 := finrank_mapσ (cs := cs) w (mf cs s Φ 3 (red 3 Y))
        rw [g4, hy, hd] at g9; exact g9.symm
      have hge : ((Finset.univ.filter (fun i => Y i ≠ 0)).card : ℤ) ≤ ∑ i, (mk i : ℤ) * Y i := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast
        refine Finset.sum_le_sum (fun i _ => ?_)
        have g5 := g2 i; have g6 := hmp i
        split_ifs with g7
        · nlinarith [show (1 : ℤ) ≤ Y i by omega, show (1 : ℤ) ≤ mk i by omega]
        · positivity
      rcases mf_normal m (by norm_num : 0 < 3) hm hmp hmax g2 g3 with ⟨g5, g6⟩ | ⟨g5, g6⟩
      · have g8 : Module.finrank ℝ (Λ (Finset.univ.filter (fun i => Y i ≠ 0))) = (Finset.univ.filter (fun i => Y i ≠ 0)).card := P2DIMYU.unitProof_P2DIMYU B W M cs _
        rw [g6, g8] at hfd
        rw [hfd] at hge; push_cast at g5 hge; omega
      · rw [hfd] at g6
        have : (4 : ℤ) ≤ (Finset.univ.filter (fun i => Y i ≠ 0)).card := by exact_mod_cast g6
        push_cast at g5; omega
    refine factor_of_zeros hμ hX {1, 3} (by rw [hd]; decide) (fun t ht => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1, h4]

include m in
/-- **The product form with one root length and a mark at least three.** -/
theorem pf_all (hirr : F16.IsIrreducible M) (I : Irr Φ) (h : SL M s Φ) (h2 : 2 ≤ Fintype.card B) (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)
    (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (h3 : ∃ i, 3 ≤ mk i)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  obtain ⟨i, hi⟩ := h3
  obtain ⟨A⟩ := exists_std (E := ext m I h h2 hm hmp hmax) ⟨some i, by change (3 : ℤ) ≤ mk i; exact_mod_cast hi⟩
  have hsb := A.hsb; have hb := A.hb
  by_cases hd0 : X = ⊥
  · exact HXP53AAux.factor_low cs hμ hX (by rw [hd0]; simp)
  have h1 : P2T1.chiX cs μ X 1 = 0 := by
    obtain ⟨q, _, _, hq⟩ := HXP53AAux.exists_monic_quotient cs hμ hX hd0
    rw [hq]; simp
  rcases pf_out m hirr I h h2 hm hmp hmax A hμ hX with h4 | ⟨h4, h5, h6⟩ | ⟨h4, _, T, h5, h6, h7⟩
  · exact h4
  · exact pf_three m I h h2 hm hmp hmax A h4 h5 hμ hX h6 h1
  · have zero : ∀ t : ℕ, (((t : ℤ) - 1) * (t - (5 + 2 * A.s)) * (if A.b = A.s then 1 else (t : ℤ) - 7)) = 0 → P2T1.chiX cs μ X t = 0 := by
      intro t ht
      rw [← h7] at ht
      obtain ⟨x, hx, hx'⟩ := Finset.prod_eq_zero_iff.mp ht
      have : t = x := by have : (t : ℤ) = x := by linarith
                         exact_mod_cast this
      rw [this]; exact h6 x hx
    have hs : A.s = 0 ∨ A.s = 1 := by omega
    rcases hs with hs | hs
    · refine pf_zero m I h h2 hm hmp hmax A hs hμ hX (by omega) h1 (by exact_mod_cast zero 5 (by rw [hs]; norm_num)) (fun hb1 => ?_)
      exact_mod_cast zero 7 (by rw [hs, hb1]; norm_num)
    · refine pf_one m I h h2 hm hmp hmax A hs hμ hX (by omega) h1 (by exact_mod_cast zero 7 (by rw [hs]; norm_num))

end
end L93Glue

namespace L93Hvy
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

structure Gr (V : Type) [Fintype V] [DecidableEq V] where
  A : V → V → Prop
  dec : ∀ i j, Decidable (A i j)
  symm : ∀ i j, A i j → A j i
  irr : ∀ i, ¬ A i i
  conn : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, A i j
  x : V → ℤ
  pos : ∀ i, 1 ≤ x i
  z : V → Prop
  HL : V → Prop
  nl : ∀ i, ¬ HL i → ∑ j ∈ univ.filter (fun j => A i j), x j ≤ 2 * x i ∧ (z i ↔ ∑ j ∈ univ.filter (fun j => A i j), x j = 2 * x i)
  lf : ∀ i, HL i → ∀ j, A i j → (∀ j', A i j' → j' = j) ∧ x j ≤ x i ∧ (z i ↔ x j = x i)
  nz : ∃ k, ¬ z k
  bd : ∀ i, ¬ HL i → ¬ z i → x i ≤ 2

attribute [instance] Gr.dec

namespace Gr
variable (G : Gr V)

theorem closed (S : Finset V) (hS : S.Nonempty) (h : ∀ i ∈ S, ∀ j, G.A i j → j ∈ S) : S = univ := by
  by_contra hc
  obtain ⟨i, hi, j, hj, hA⟩ := G.conn S hS hc
  exact hi (h j hj i (G.symm _ _ hA))

/-- Neighbours in a finite set. -/
theorem sub_le (i : V) (h : ¬ G.HL i) (T : Finset V) (hT : ∀ j ∈ T, G.A i j) : ∑ j ∈ T, G.x j ≤ 2 * G.x i :=
  le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_filter.mpr ⟨mem_univ j, hT j hj⟩) (fun j _ _ => by have := G.pos j; omega)) (G.nl i h).1

/-- **The heavy leaf has the greatest value.** -/
theorem max_leaf {e : V} (he : G.HL e) : ∀ i, G.x i ≤ G.x e := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → ∃ S : Finset V, S.card = k ∧ S.Nonempty ∧ (∀ i ∈ S, G.x i ≤ G.x e) ∧
      ∀ i ∈ S, ∑ j ∈ univ.filter (fun j => G.A i j ∧ j ∉ S), G.x j ≤ G.x i by
    obtain ⟨S, h1, _, h2, _⟩ := h (Fintype.card V) (Fintype.card_pos_iff.mpr ⟨e⟩) le_rfl
    have h3 : S = univ := (card_eq_iff_eq_univ S).mp h1
    intro i; exact h2 i (by rw [h3]; exact mem_univ i)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{e}, by simp, by simp, fun i hi => by rw [mem_singleton.mp hi], fun i hi => ?_⟩
    rw [mem_singleton.mp hi]
    by_cases hf : ∃ f, G.A e f
    · obtain ⟨f, hf⟩ := hf
      obtain ⟨h1, h2, _⟩ := G.lf e he f hf
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := {f}) (fun j hj => ?_) (fun j _ _ => by have := G.pos j; omega)) (by rw [sum_singleton]; exact h2)
      exact mem_singleton.mpr (h1 j (mem_filter.mp hj).2.1)
    · push Not at hf
      rw [sum_eq_zero (fun j hj => absurd (mem_filter.mp hj).2.1 (hf j))]
      have := G.pos e; omega
  | succ k _ ih =>
    intro hk'
    obtain ⟨S, h1, h2, h3, h4⟩ := ih (by omega)
    have hU : S ≠ univ := by rintro rfl; rw [card_univ] at h1; omega
    obtain ⟨j, hj, i, hi, hA⟩ := G.conn S h2 hU
    have hji : G.x j ≤ G.x i := le_trans (single_le_sum (f := G.x) (fun j _ => by have := G.pos j; omega) (mem_filter.mpr ⟨mem_univ j, G.symm _ _ hA, hj⟩)) (h4 i hi)
    refine ⟨insert j S, by rw [card_insert_of_notMem hj, h1], ⟨j, mem_insert_self _ _⟩, fun a ha => ?_, fun a ha => ?_⟩
    · rcases mem_insert.mp ha with rfl | ha
      · exact hji.trans (h3 i hi)
      · exact h3 a ha
    · rcases mem_insert.mp ha with rfl | ha
      · by_cases hl : G.HL a
        · rw [sum_eq_zero (fun b hb => ?_)]
          · have := G.pos a; omega
          · obtain ⟨_, hb1, hb2⟩ := mem_filter.mp hb
            exact absurd (mem_insert_of_mem (by rw [(G.lf a hl i hA).1 b hb1]; exact hi)) hb2
        · have h5 := G.sub_le a hl (insert i (univ.filter (fun b => G.A a b ∧ b ∉ insert a S))) (fun b hb => by
            rcases mem_insert.mp hb with rfl | hb
            · exact hA
            · exact (mem_filter.mp hb).2.1)
          rw [sum_insert (by simp [hi])] at h5
          linarith
      · refine le_trans (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun j _ _ => by have := G.pos j; omega)) (h4 a ha)
        obtain ⟨_, hb1, hb2⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨mem_univ b, hb1, fun h => hb2 (mem_insert_of_mem h)⟩

/-- **With equality at the heavy leaf, all values are at most two.** -/
theorem le_two_of_z {e : V} (he : G.HL e) (hz : G.z e) (h2 : 2 ≤ Fintype.card V) : G.x e ≤ 2 := by
  by_contra hK
  have allz : ∀ S : Finset V, S.Nonempty → (∀ i ∈ S, G.z i) → (∀ i ∈ S, ∀ j, G.A i j → j ∈ S) → False := by
    intro S h1 h3 h4
    obtain ⟨k, hk⟩ := G.nz
    exact hk (h3 k (by rw [G.closed S h1 h4]; exact mem_univ k))
  suffices h : ∀ n : ℕ, 1 ≤ n → ∃ (S : Finset V) (i : V), S.card = n ∧ i ∈ S ∧ (∀ a ∈ S, G.x a = G.x e ∧ G.z a) ∧
      (∀ a ∈ S, a ≠ i → ∀ b, G.A a b → b ∈ S) ∧ ∑ j ∈ univ.filter (fun j => G.A i j ∧ j ∉ S), G.x j = G.x e by
    obtain ⟨S, _, h1, _⟩ := h (Fintype.card V + 1) (by omega)
    have := card_le_univ S; omega
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hne : ({e} : Finset V) ≠ univ := by intro h; have := congrArg card h; rw [card_univ, card_singleton] at this; omega
    obtain ⟨f, hf, e', he', hA⟩ := G.conn {e} (by simp) hne
    rw [mem_singleton.mp he'] at hA
    obtain ⟨h1, _, h3⟩ := G.lf e he f (G.symm _ _ hA)
    refine ⟨{e}, e, by simp, by simp, fun a ha => by rw [mem_singleton.mp ha]; exact ⟨rfl, hz⟩, fun a ha hc => absurd (mem_singleton.mp ha) hc, ?_⟩
    have : univ.filter (fun j => G.A e j ∧ j ∉ ({e} : Finset V)) = {f} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; exact h1 j h.1
      · rintro rfl; exact ⟨G.symm _ _ hA, by simpa using hf⟩
    rw [this, sum_singleton]; exact h3.mp hz
  | succ n _ ih =>
    obtain ⟨S, i, h1, hi, h3, h4, h5⟩ := ih
    set N := univ.filter (fun j => G.A i j ∧ j ∉ S) with hN
    have mN : ∀ j, j ∈ N ↔ G.A i j ∧ j ∉ S := fun j => by simp [hN]
    have hKi := (h3 i hi).1
    have hne : N.Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      rw [hc, sum_empty] at h5; omega
    obtain ⟨g, hg⟩ := hne
    obtain ⟨hg1, hg2⟩ := (mN g).mp hg
    -- neighbours of an outer node inside `S`
    have inn : ∀ g, g ∉ S → ∀ b ∈ S, G.A g b → b = i := by
      intro g hg b hb hA
      by_contra hc
      exact hg (h4 b hb hc g (G.symm _ _ hA))
    by_cases hs : ∃ g' ∈ N, g' ≠ g
    · exfalso
      obtain ⟨g', hg', hne'⟩ := hs
      obtain ⟨hg1', hg2'⟩ := (mN g').mp hg'
      have h6 := add_sum_erase N G.x hg
      have h7 := add_sum_erase (N.erase g) G.x (mem_erase.mpr ⟨hne', hg'⟩)
      have h8 : 0 ≤ ∑ j ∈ (N.erase g).erase g', G.x j := sum_nonneg (fun j _ => by have := G.pos j; omega)
      have key : ∀ a, a ∈ N → G.x a < G.x e → ¬ G.HL a ∧ G.x e ≤ 2 * G.x a := by
        intro a ha hlt
        obtain ⟨a1, a2⟩ := (mN a).mp ha
        have hl : ¬ G.HL a := fun hl => by have := (G.lf a hl i (G.symm _ _ a1)).2.1; omega
        have := G.sub_le a hl {i} (fun j hj => by rw [mem_singleton.mp hj]; exact G.symm _ _ a1)
        rw [sum_singleton] at this
        exact ⟨hl, by omega⟩
      have p1 := G.pos g; have p2 := G.pos g'
      obtain ⟨l1, l2⟩ := key g hg (by omega)
      obtain ⟨l3, l4⟩ := key g' hg' (by omega)
      have h9 : (N.erase g).erase g' = ∅ := by
        by_contra hc
        obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hc
        have := single_le_sum (f := G.x) (fun j _ => by have := G.pos j; omega) hb
        have := G.pos b; omega
      have hNe : ∀ b ∈ N, b = g ∨ b = g' := by
        intro b hb
        by_contra hc
        push Not at hc
        have : b ∈ (N.erase g).erase g' := mem_erase.mpr ⟨hc.2, mem_erase.mpr ⟨hc.1, hb⟩⟩
        rw [h9] at this; simp at this
      -- both are leaves with equality
      have lea : ∀ a, a ∈ N → ¬ G.HL a → 2 * G.x a = G.x e → (∀ b, G.A a b → b = i) ∧ G.z a := by
        intro a ha hl h2a
        obtain ⟨a1, a2⟩ := (mN a).mp ha
        have q : ∀ b, G.A a b → b = i := by
          intro b hb
          by_contra hc
          have := G.sub_le a hl {i, b} (fun j hj => by
            rcases mem_insert.mp hj with rfl | hj
            · exact G.symm _ _ a1
            · rw [mem_singleton.mp hj]; exact hb)
          rw [sum_pair (Ne.symm hc)] at this
          have := G.pos b; omega
        refine ⟨q, (G.nl a hl).2.mpr ?_⟩
        have : univ.filter (fun j => G.A a j) = {i} := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨q j, fun h => by rw [h]; exact G.symm _ _ a1⟩
        rw [this, sum_singleton, hKi, h2a]
      obtain ⟨c1, c2⟩ := lea g hg l1 (by omega)
      obtain ⟨c3, c4⟩ := lea g' hg' l3 (by omega)
      refine allz (insert g (insert g' S)) ⟨g, by simp⟩ (fun a ha => ?_) (fun a ha b hb => ?_)
      · rcases mem_insert.mp ha with rfl | ha
        · exact c2
        rcases mem_insert.mp ha with rfl | ha
        · exact c4
        exact (h3 a ha).2
      · rw [mem_insert, mem_insert]
        rcases mem_insert.mp ha with rfl | ha
        · right; right; rw [c1 b hb]; exact hi
        rcases mem_insert.mp ha with rfl | ha
        · right; right; rw [c3 b hb]; exact hi
        by_cases hai : a = i
        · subst hai
          by_cases hbS : b ∈ S
          · exact Or.inr (Or.inr hbS)
          · rcases hNe b ((mN b).mpr ⟨hb, hbS⟩) with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (h4 a ha hai b hb))
    · push Not at hs
      have hNg : N = {g} := by ext j; rw [mem_singleton]; exact ⟨hs j, fun h => by rw [h]; exact hg⟩
      rw [hNg, sum_singleton] at h5
      have clo : ∀ a ∈ S, ∀ b, G.A a b → b ∈ insert g S := by
        intro a ha b hb
        rw [mem_insert]
        by_cases hai : a = i
        · subst hai
          by_cases hbS : b ∈ S
          · exact Or.inr hbS
          · exact Or.inl (hs b ((mN b).mpr ⟨hb, hbS⟩))
        · exact Or.inr (h4 a ha hai b hb)
      by_cases hl : G.HL g
      · exfalso
        obtain ⟨l1, _, l3⟩ := G.lf g hl i (G.symm _ _ hg1)
        refine allz (insert g S) ⟨g, by simp⟩ (fun a ha => ?_) (fun a ha b hb => ?_)
        · rcases mem_insert.mp ha with rfl | ha
          · exact l3.mpr (by rw [hKi, h5])
          · exact (h3 a ha).2
        · rcases mem_insert.mp ha with rfl | ha
          · rw [l1 b hb]; exact mem_insert_of_mem hi
          · exact clo a ha b hb
      · have hzg : G.z g := by by_contra hc; have := G.bd g hl hc; omega
        refine ⟨insert g S, g, by rw [card_insert_of_notMem hg2, h1], mem_insert_self _ _, fun a ha => ?_, fun a ha hag => ?_, ?_⟩
        · rcases mem_insert.mp ha with rfl | ha
          · exact ⟨h5, hzg⟩
          · exact h3 a ha
        · exact clo a ((mem_insert.mp ha).resolve_left hag)
        · have h6 := (G.nl g hl).2.mp hzg
          have h7 : univ.filter (fun j => G.A g j) = insert i (univ.filter (fun j => G.A g j ∧ j ∉ insert g S)) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
            constructor
            · intro hj
              by_cases hjS : j ∈ S
              · exact Or.inl (inn g hg2 j hjS hj)
              · exact Or.inr ⟨hj, fun h => G.irr g (by rw [h] at hj; exact hj), hjS⟩
            · rintro (rfl | hj)
              · exact G.symm _ _ hg1
              · exact hj.1
          rw [h7, sum_insert (by simp [hi]), hKi, h5] at h6
          linarith

/-- **With slack only at the heavy leaf of value four, there are at most four nodes.** -/
theorem card_of_four {e : V} (he : G.HL e) (h4 : G.x e = 4) (hlt : ¬ G.z e) (hz : ∀ i, i ≠ e → G.z i) (hn : 5 ≤ Fintype.card V) : False := by
  have big : ∀ S : Finset V, S.card ≤ 4 → S ≠ univ := by rintro S h rfl; rw [card_univ] at h; omega
  obtain ⟨f, hf, e', he', hA⟩ := G.conn {e} (by simp) (big _ (by simp))
  rw [mem_singleton.mp he'] at hA
  have hfe : f ≠ e := by simpa using hf
  obtain ⟨e1, e2, e3⟩ := G.lf e he f (G.symm _ _ hA)
  have hf3 : G.x f ≤ 3 := by
    have : G.x f ≠ G.x e := fun h => hlt (e3.mpr h)
    omega
  have card2 : ∀ a b : V, ({a, b} : Finset V).card ≤ 2 := fun a b => card_le_two
  have hlf : ¬ G.HL f := by
    intro hl
    have := G.closed {e, f} ⟨e, by simp⟩ (fun i hi j hj => by
      rcases mem_insert.mp hi with rfl | hi
      · rw [e1 j hj]; simp
      · rw [mem_singleton] at hi; subst hi; rw [(G.lf i hl e hA).1 j hj]; simp)
    exact big _ (by have := card2 e f; omega) this
  have ef := (G.nl f hlf).2.mp (hz f hfe)
  have tw : ∀ i, ¬ G.HL i → ∀ T : Finset V, (∀ j ∈ T, G.A i j) → ∑ j ∈ T, G.x j ≤ 2 * G.x i := G.sub_le
  -- the third node
  obtain ⟨g, hg, j, hj, hgA⟩ := G.conn {e, f} ⟨e, by simp⟩ (big _ (by have := card2 e f; omega))
  simp only [mem_insert, mem_singleton, not_or] at hg hj
  have hgf : G.A g f := by
    rcases hj with rfl | rfl
    · exact absurd (e1 g (G.symm _ _ hgA)) hg.2
    · exact hgA
  have pg := G.pos g
  have t1 := tw f hlf {e, g} (fun j hj => by
    rcases mem_insert.mp hj with rfl | hj
    · exact hA
    · rw [mem_singleton.mp hj]; exact G.symm _ _ hgf)
  rw [sum_pair (Ne.symm hg.1), h4] at t1
  have hlg : ¬ G.HL g := fun hl => by have := (G.lf g hl f hgf).2.1; omega
  have t2 := tw g hlg {f} (fun j hj => by rw [mem_singleton.mp hj]; exact hgf)
  rw [sum_singleton] at t2
  have xf : G.x f = 3 := by omega
  have xg : G.x g = 2 := by omega
  -- the fourth node
  obtain ⟨h, hh, j, hj, hhA⟩ := G.conn {e, f, g} ⟨e, by simp⟩ (big _ (by have := card_le_three (a := e) (b := f) (c := g); omega))
  simp only [mem_insert, mem_singleton, not_or] at hh hj
  have ph := G.pos h
  have noF : ∀ p, p ≠ e → p ≠ g → ¬ G.A f p := by
    intro p h1 h3 hp
    have := tw f hlf {e, g, p} (fun j hj => by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      exacts [hA, G.symm _ _ hgf, hp])
    rw [sum_insert (by simp [Ne.symm hg.1, Ne.symm h1]), sum_pair (Ne.symm h3), h4, xg, xf] at this
    have := G.pos p; omega
  have hhg : G.A h g := by
    rcases hj with rfl | rfl | rfl
    · exact absurd (e1 h (G.symm _ _ hhA)) hh.2.1
    · exact absurd (G.symm _ _ hhA) (noF h hh.1 hh.2.2)
    · exact hhA
  have t3 := tw g hlg {f, h} (fun j hj => by
    rcases mem_insert.mp hj with rfl | hj
    · exact hgf
    · rw [mem_singleton.mp hj]; exact G.symm _ _ hhg)
  rw [sum_pair (Ne.symm hh.2.1), xf, xg] at t3
  have xh : G.x h = 1 := by omega
  have hlh : ¬ G.HL h := fun hl => by have := (G.lf h hl g hhg).2.1; omega
  -- the fifth node
  obtain ⟨p, hp, j, hj, hpA⟩ := G.conn {e, f, g, h} ⟨e, by simp⟩ (big _ card_le_four)
  simp only [mem_insert, mem_singleton, not_or] at hp hj
  have pp := G.pos p
  rcases hj with rfl | rfl | rfl | rfl
  · exact hp.2.1 (e1 p (G.symm _ _ hpA))
  · exact noF p hp.1 hp.2.2.1 (G.symm _ _ hpA)
  · have := tw j hlg {f, h, p} (fun k hk => by
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      exacts [hgf, G.symm _ _ hhg, G.symm _ _ hpA])
    rw [sum_insert (by simp [Ne.symm hh.2.1, Ne.symm hp.2.1]), sum_pair (Ne.symm hp.2.2.2), xf, xg, xh] at this
    omega
  · have := tw j hlh {g, p} (fun k hk => by
      rcases mem_insert.mp hk with rfl | hk
      · exact hhg
      · rw [mem_singleton.mp hk]; exact G.symm _ _ hpA)
    rw [sum_pair (Ne.symm hp.2.2.1), xg, xh] at this
    omega

end Gr
end L93Hvy

namespace L93Glue
open F1 F16 L93Core L93Arms
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

/-- Joined nodes. -/
def Adj (M : CoxeterMatrix B) (i j : B) : Prop := i ≠ j ∧ M i j ≠ 2

theorem Adj.symm' {i j : B} (h : Adj M i j) : Adj M j i := ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩

/-- One end of an edge with label four is a leaf. -/
theorem leaf_end (cs : CoxeterSystem M W) (hconn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, Adj M i j) (hn : 5 ≤ Fintype.card B) {u v : B} (h : M u v = 4) :
    (∀ j, Adj M u j → j = v) ∨ (∀ j, Adj M v j → j = u) := by
  have huv : u ≠ v := by rintro rfl; rw [M.diagonal] at h; norm_num at h
  have hv : M v u = 4 := by rw [M.symmetric]; exact h
  have ad : ∀ {i j : B}, Adj M i j → (F25.coxeterGraph M).Adj i j := fun h => F25.Glue.coxeterGraph_adj_iff.mpr h
  have auv : Adj M u v := ⟨huv, by rw [h]; norm_num⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyu⟩⟩ := hc
  have hxu : x ≠ u := hx.1.symm
  have hyv : y ≠ v := hy.1.symm
  have hxy : x ≠ y := by
    rintro rfl
    exact F25.TVGraph.triangle_false cs (ad hx.symm') (ad auv) (ad hy.symm')
  obtain ⟨p, hp, j, hj, hA⟩ := hconn {x, u, v, y} ⟨x, by simp⟩ (by
    intro he
    have := congrArg Finset.card he
    rw [Finset.card_univ] at this
    have := Finset.card_le_four (a := x) (b := u) (c := v) (d := y); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hj
  obtain ⟨p1, p2, p3, p4⟩ := hp
  rcases hj with rfl | rfl | rfl | rfl
  · exact F25.TVGraph.heavyChain_false cs (ad hA) (ad hx.symm') h.ge (ad hy) p2 p3 p4 hxv hxy hyu.symm
  · exact F25.TVGraph.heavyBranch_false cs (ad hA) (ad hx.symm') h.ge p1 p3 hxv
  · exact F25.TVGraph.heavyBranch_false cs (ad hA) (ad hy.symm') hv.ge p4 p2 hyu
  · exact F25.TVGraph.heavyChain_false cs (ad hA) (ad hy.symm') hv.ge (ad hx) p3 p2 p1 hyu hxy.symm hxv.symm

section
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ)
include m

theorem cor_real (i j : B) : (Φ.cor (Pi.single i 1) j : ℝ) * s i = 2 * s j * Bf (α i) (α j) := by
  have h1 := cor_form m (Φ.simple_mem i) (Pi.single j 1)
  rw [val_single] at h1
  simp only [qf, sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self, mul_one] at h1
  have hs := m.pos i
  have : s i * ((Φ.cor (Pi.single i 1) j : ℝ) * s i - 2 * s j * Bf (α i) (α j)) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hs.ne'
  linarith

theorem cor_prod (i j : B) : (Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i = 4 * (Bf (α i) (α j)) ^ 2 := by
  have h1 := cor_real m i j
  have h2 := cor_real m j i
  rw [F16.Glue.geometricForm_comm (M := M) (α j) (α i)] at h2
  have hi := m.pos i; have hj := m.pos j
  have : (s i * s j) * ((Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i - 4 * (Bf (α i) (α j)) ^ 2) = 0 := by
    have e : (s i * s j) * ((Φ.cor (Pi.single i 1) j : ℝ) * Φ.cor (Pi.single j 1) i) = (Φ.cor (Pi.single i 1) j * s i) * (Φ.cor (Pi.single j 1) i * s j) := by ring
    rw [mul_sub, e, h1, h2]; ring
  have := (mul_eq_zero.mp this).resolve_left (mul_pos hi hj).ne'
  linarith

/-- The entries for the labels. -/
theorem entries (I : Irr Φ) {i j : B} (hij : i ≠ j) :
    (M i j = 2 → Φ.cor (Pi.single i 1) j = 0) ∧ (M i j = 3 → Φ.cor (Pi.single i 1) j = -1) ∧
    (M i j = 4 → (Φ.cor (Pi.single i 1) j = -1 ∧ Φ.cor (Pi.single j 1) i = -2) ∨ (Φ.cor (Pi.single i 1) j = -2 ∧ Φ.cor (Pi.single j 1) i = -1)) := by
  have h1 := I.off i j hij
  have h2 := I.off j i hij.symm
  have hp := cor_prod m i j
  have hr := cor_real m i j
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at hp hr
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at hr
    norm_num at hr
    rcases hr with h3 | h3
    · exact_mod_cast h3
    · exact absurd h3 (m.pos i).ne'
  · rw [h] at hp
    norm_num [Real.cos_pi_div_three] at hp
    have h3 : Φ.cor (Pi.single i 1) j * Φ.cor (Pi.single j 1) i = 1 := by exact_mod_cast hp
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h3 with h4 | h4 <;> omega
  · rw [h] at hp
    have h5 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h6 : 4 * (-Real.cos (Real.pi / ((4 : ℕ) : ℝ))) ^ 2 = 2 := by
      push_cast; rw [Real.cos_pi_div_four]; nlinarith
    rw [h6] at hp
    have h3 : Φ.cor (Pi.single i 1) j * Φ.cor (Pi.single j 1) i = 2 := by exact_mod_cast hp
    generalize Φ.cor (Pi.single i 1) j = a at *
    generalize Φ.cor (Pi.single j 1) i = b at *
    have ha : -2 ≤ a := by by_contra hc; nlinarith [show b ≤ -1 by by_contra h; have : b = 0 := by omega
                                                                   rw [this] at h3; norm_num at h3]
    have : a = 0 ∨ a = -1 ∨ a = -2 := by omega
    rcases this with rfl | rfl | rfl
    · norm_num at h3
    · left; exact ⟨rfl, by omega⟩
    · right; exact ⟨rfl, by omega⟩

/-- **A label four and rank at least five: all marks are at most two.** -/
theorem marks_le_two (I : Irr Φ) (hle : ∀ i j, M i j ≤ 4) (hpos : ∀ i j, M i j ≠ 0) (hn : 5 ≤ Fintype.card B) {u₀ v₀ : B} (h4 : M u₀ v₀ = 4)
    {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) : ∀ i, mk i ≤ 2 := by
  set θ : B → ℤ := fun i => (mk i : ℤ) with hθ
  let c (i j : B) : ℤ := Φ.cor (Pi.single i 1) j
  let v (i : B) : ℤ := val (Φ.cor (Pi.single i 1)) θ
  let w (i : B) : ℤ := Φ.cor θ i
  have hlab : ∀ {i j}, Adj M i j → M i j = 3 ∨ M i j = 4 := fun {i j} h => by
    have := M.off_diagonal i j h.1; have := h.2; have := hle i j; have := hpos i j; omega
  have hcadj : ∀ {i j : B}, i ≠ j → ¬ Adj M i j → c i j = 0 := fun {i j} hij h => (entries m I hij).1 (by by_contra h2; exact h ⟨hij, h2⟩)
  have hconn : ∀ S : Finset B, S.Nonempty → S ≠ Finset.univ → ∃ i, i ∉ S ∧ ∃ j ∈ S, Adj M i j := by
    intro S h1 h2
    obtain ⟨i, hi, j, hj, hA⟩ := I.conn S h1 h2
    refine ⟨i, hi, j, hj, ?_⟩
    by_contra hc
    have hij : i ≠ j := by rintro rfl; exact hi hj
    have : c i j = 0 := hcadj hij hc
    change c i j < 0 at hA; omega
  have hlf : ∀ {u v : B}, M u v = 4 → (∀ j, Adj M u j → j = v) ∨ (∀ j, Adj M v j → j = u) := fun h => leaf_end cs hconn hn h
  have cii : ∀ i, c i i = 2 := fun i => by have := Φ.cor_self _ (Φ.simple_mem i); rwa [val_single] at this
  have hv0 : ∀ i, 0 ≤ v i := by
    intro i
    by_contra hc
    have h1 := hmax _ (Φ.refl_mem _ (Φ.simple_mem i) θ hm) i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
    change θ i - v i ≤ θ i at h1; omega
  have hvw : ∀ i, 0 ≤ w i ∧ (w i = 0 ↔ v i = 0) := by
    intro i
    have h1 := cor_form m (Φ.simple_mem i) θ
    have h2 := cor_form m hm (Pi.single i 1)
    rw [val_single, qf_comm s θ (Pi.single i 1)] at h2
    rw [← h1] at h2
    have p1 := qf_pos m (Φ.simple_mem i)
    have p2 := qf_pos m hm
    have h3 : (w i : ℝ) * qf M s θ θ = (v i : ℝ) * qf M s (Pi.single i 1) (Pi.single i 1) := h2
    have h4 : (0 : ℝ) ≤ v i := by exact_mod_cast hv0 i
    refine ⟨?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ w i := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg h4 p1.le, mul_neg_of_neg_of_pos hc p2]
      exact_mod_cast this
    · intro h; rw [h] at h3; push_cast at h3; rw [zero_mul] at h3
      exact_mod_cast (mul_eq_zero.mp h3.symm).resolve_right p1.ne'
    · intro h; rw [h] at h3; push_cast at h3; rw [zero_mul] at h3
      exact_mod_cast (mul_eq_zero.mp h3).resolve_right p2.ne'
  have hsum : ∑ i, (mk i : ℤ) * w i = 2 := Φ.cor_self θ hm
  have hterm : ∀ i, (mk i : ℤ) * w i ≤ 2 := fun i => by
    rw [← hsum]; exact Finset.single_le_sum (f := fun i => (mk i : ℤ) * w i) (fun j _ => mul_nonneg (by positivity) (hvw j).1) (Finset.mem_univ i)
  have hbd : ∀ i, v i ≠ 0 → mk i ≤ 2 := by
    intro i hi
    have h1 := (hvw i).1
    have h2 : w i ≠ 0 := fun h => hi ((hvw i).2.mp h)
    have h3 := hterm i
    have : (mk i : ℤ) ≤ 2 := by nlinarith [show (1 : ℤ) ≤ w i by omega, show (0 : ℤ) ≤ mk i by positivity]
    exact_mod_cast this
  have vexp : ∀ i, v i = 2 * mk i + ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), c i j * mk j := by
    intro i
    have h1 : v i = ∑ j, c i j * mk j := by change val _ _ = _; rw [val_lin]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), cii]
    congr 1
    symm
    refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1.symm, Finset.mem_univ j⟩) (fun j hj hj' => ?_)
    rw [hcadj (Finset.ne_of_mem_erase hj).symm (fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)), zero_mul]
  let HL (i : B) : Prop := ∃ j, M i j = 4 ∧ ∀ j', Adj M i j' → j' = j
  let LL (i : B) : Prop := ∃ j, M i j = 4 ∧ (∀ j', Adj M i j' → j' = j) ∧ c j i = -2
  have adj4 : ∀ {i j : B}, M i j = 4 → Adj M i j := fun {i j} h => ⟨by rintro rfl; rw [M.diagonal] at h; norm_num at h, by rw [h]; norm_num⟩
  have LH : ∀ i, LL i → HL i := fun i ⟨j, h1, h2, _⟩ => ⟨j, h1, h2⟩
  let x (i : B) : ℤ := if LL i then 2 * mk i else mk i
  have xge : ∀ i, (mk i : ℤ) ≤ x i := fun i => by
    have : (0 : ℤ) ≤ mk i := by positivity
    change _ ≤ ite _ _ _; split_ifs <;> omega
  -- a plain node
  have hnl : ∀ i, ¬ HL i → ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), x j = 2 * x i - v i := by
    intro i hi
    have hxi : x i = mk i := ite_eq_right (fun h => hi (LH i h))
    rw [hxi, vexp i]
    have : ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), x j = - ∑ j ∈ Finset.univ.filter (fun j => Adj M i j), c i j * mk j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hA := (Finset.mem_filter.mp hj).2
      rcases hlab hA with h3 | h3
      · have h5 : c i j = -1 := (entries m I hA.1).2.1 h3
        have h6 : ¬ LL j := by
          rintro ⟨j', h7, h8, _⟩
          rw [← h8 i hA.symm', M.symmetric, h3] at h7; norm_num at h7
        rw [h5]; change ite _ _ _ = _; rw [ite_eq_right h6]; ring
      · have h7 : ∀ j', Adj M j j' → j' = i := (hlf h3).resolve_left (fun h => hi ⟨j, h3, h⟩)
        rcases (entries m I hA.1).2.2 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · have h8 : ¬ LL j := by
            rintro ⟨j', _, h9, h10⟩
            rw [← h9 i hA.symm'] at h10
            change c i j = -1 at h5; omega
          change _ = -(c i j * _); change c i j = -1 at h5
          rw [h5]; change ite _ _ _ = _; rw [ite_eq_right h8]; ring
        · have h8 : LL j := ⟨i, by rw [M.symmetric]; exact h3, h7, h5⟩
          change _ = -(c i j * _); change c i j = -2 at h5
          rw [h5]; change ite _ _ _ = _; rw [ite_eq_left h8]; ring
    rw [this]; ring
  -- a heavy leaf
  have hll : ∀ i, HL i → ∀ j, Adj M i j → (∀ j', Adj M i j' → j' = j) ∧ x j ≤ x i ∧ (v i = 0 ↔ x j = x i) := by
    rintro i ⟨j₀, h1, h2⟩ j hA
    obtain rfl := h2 j hA
    have hnj : ¬ HL j := by
      rintro ⟨i', _, h3⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hconn {i, j} ⟨i, by simp⟩ (by
        intro he; have := congrArg Finset.card he; rw [Finset.card_univ] at this
        have := Finset.card_le_two (a := i) (b := j); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
      rcases hb with rfl | rfl
      · exact ha.2 (h2 a hab.symm')
      · exact ha.1 ((h3 a hab.symm').trans (h3 i hA.symm').symm)
    have hxj : x j = mk j := ite_eq_right (fun h => hnj (LH j h))
    have hvi : v i = 2 * mk i + c i j * mk j := by
      rw [vexp i]
      have : Finset.univ.filter (fun j => Adj M i j) = {j} := by
        ext a; rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h2 a h.2, fun h => by rw [h]; exact ⟨Finset.mem_univ j, hA⟩⟩
      rw [this, Finset.sum_singleton]
    have hv := hv0 i
    refine ⟨h2, ?_⟩
    rcases (entries m I hA.1).2.2 h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have hxi : x i = 2 * mk i := ite_eq_left ⟨j, h1, h2, h6⟩
      change c i j = -1 at h5
      rw [h5] at hvi; rw [hxj, hxi]
      constructor
      · omega
      · omega
    · have hxi : x i = mk i := ite_eq_right (by
        rintro ⟨j', _, h7, h8⟩
        rw [← h7 j hA] at h8
        change c j i = -1 at h6; omega)
      change c i j = -2 at h5
      rw [h5] at hvi; rw [hxj, hxi]
      constructor
      · omega
      · omega
  let G : L93Hvy.Gr B :=
    { A := Adj M
      dec := fun _ _ => Classical.dec _
      symm := fun _ _ h => h.symm'
      irr := fun i h => h.1 rfl
      conn := hconn
      x := x
      pos := fun i => by have := xge i; have := hmp i; omega
      z := fun i => v i = 0
      HL := HL
      nl := fun i hi => by
        have h1 := hnl i hi
        have h2 := hv0 i
        have h3 : ∀ inst : DecidablePred (fun j => Adj M i j), ∑ j ∈ @Finset.filter _ (fun j => Adj M i j) inst Finset.univ, x j = 2 * x i - v i := fun inst => by
          rw [← h1]; congr
        rw [h3]; exact ⟨by omega, by omega⟩
      lf := hll
      nz := by
        by_contra! hc
        rw [Finset.sum_eq_zero (fun i _ => by rw [(hvw i).2.mpr (hc i), mul_zero])] at hsum
        norm_num at hsum
      bd := fun i hi hz => by
        have hxi : x i = mk i := ite_eq_right (fun h => hi (LH i h))
        rw [hxi]; exact_mod_cast hbd i hz }
  obtain ⟨e, he⟩ : ∃ e, HL e := by
    rcases hlf h4 with h | h
    · exact ⟨u₀, v₀, h4, h⟩
    · exact ⟨v₀, u₀, by rw [M.symmetric]; exact h4, h⟩
  have hmx : ∀ i, x i ≤ x e := G.max_leaf he
  suffices h : x e ≤ 2 by
    intro i
    have h1 := xge i; have h2 := hmx i
    exact_mod_cast (by omega : (mk i : ℤ) ≤ 2)
  by_cases hz : v e = 0
  · exact G.le_two_of_z he hz (by omega)
  · have h5 := hbd e hz
    have h6 := hmp e
    by_cases hL : LL e
    · have hxe : x e = 2 * mk e := ite_eq_left hL
      by_cases h7 : mk e = 1
      · rw [hxe, h7]; norm_num
      · exfalso
        have h8 : mk e = 2 := by omega
        have h9 : ∀ i, i ≠ e → v i = 0 := by
          intro i hi
          have a1 := Finset.add_sum_erase Finset.univ (fun i => (mk i : ℤ) * w i) (Finset.mem_univ e)
          have a2 := Finset.single_le_sum (f := fun i => (mk i : ℤ) * w i) (fun j _ => mul_nonneg (by positivity) (hvw j).1) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
          beta_reduce at a1 a2
          rw [hsum, h8] at a1
          have a3 := (hvw e).1
          have a4 : w e ≠ 0 := fun h => hz ((hvw e).2.mp h)
          have a5 : (mk i : ℤ) * w i ≤ 0 := by push_cast at a1; omega
          have a6 := (hvw i).1
          have a7 := hmp i
          have a8 : w i = 0 := by nlinarith [show (1 : ℤ) ≤ mk i by omega]
          exact (hvw i).2.mp a8
        exact G.card_of_four he (by change x e = 4; rw [hxe, h8]; norm_num) hz h9 hn
    · have hxe : x e = mk e := ite_eq_right hL
      rw [hxe]; exact_mod_cast h5

end

/-- **The product form for every irreducible system.** -/
theorem product_form (cs : CoxeterSystem M W) (hirr : F16.IsIrreducible M) {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) : PF cs μ X := by
  by_cases hd : Module.finrank ℝ X ≤ 2
  · exact HXP53AAux.factor_low cs hμ hX hd
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    rw [← Module.finrank_finsupp_self (R := ℝ) (ι := B)]; exact Submodule.finrank_le X
  by_cases hn : Fintype.card B ≤ 4
  · exact pf_big hirr (by omega) hμ hX (by omega)
  have hn5 : 5 ≤ Fintype.card B := by omega
  obtain ⟨s, Φ, m⟩ := exists_model cs (P53G.high_rank cs hirr hn5)
  have I := irr_of_model m hirr
  obtain ⟨mk, h1, h2, h3⟩ := highest I
  by_cases h4 : ∀ i, mk i ≤ 2
  · exact roots_of_le_two m I h1 h2 h3 h4 hμ hX
  push Not at h4
  obtain ⟨i₀, hi₀⟩ := h4
  have hle4 := P53D.labels_le_four cs hirr hn5
  have hpos : ∀ i j, M i j ≠ 0 := by
    intro i j h
    have hp := orderOf_pos (cs.simple i * cs.simple j)
    rw [F16.Glue.orderOf_simple_mul_simple, h] at hp
    exact lt_irrefl _ hp
  have hlab : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3 := by
    intro i j
    have h5 : M i j ≠ 4 := fun h => by have := marks_le_two m I hle4 hpos hn5 h h1 h2 h3 i₀; omega
    have := hle4 i j; have := hpos i j; omega
  exact pf_all m hirr I (sl_of_labels m hirr hlab) (by omega) h1 h2 h3 ⟨i₀, by omega⟩ hμ hX

end L93Glue

namespace L93PROD
open F1 F16

/-- The exponents of all flats at the same time. -/
def EXPO : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Fintype W] [DecidableEq W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      (∃ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ) ∧
      ∀ μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ, P2T1.IsMobius cs μ →
        ∃ b : (X : Submodule ℝ (B →₀ ℝ)) → Fin (Module.finrank ℝ X) → ℕ, P1T63.IsExp cs μ b

def UNIT_L93PROD : Prop :=
  P1T53R.FACT53 ∧ (P1BLC.THM53D ∧ P1H12.H12 ∧ P1T53R.FACT53) ∧ EXPO ∧ P1T63.UNIT_P1T63

end L93PROD

open private HXP1K57BAux.exists_mobius from Library.Steps.P1k57

theorem L93PROD.fact53 : P1T53R.FACT53 := by
  intro B W _ _ M _ _ _ cs hirr μ hμ X hX
  exact L93Glue.product_form cs hirr hμ hX

theorem L93PROD.unitProof_L93PROD : L93PROD.UNIT_L93PROD := by
  classical
  refine ⟨L93PROD.fact53, P1T53R.unitProof_P1T53R L93PROD.fact53, ?_, P1T63.unitProof_P1T63⟩
  intro B W _ _ M _ _ _ cs hir
  refine ⟨HXP1K57BAux.exists_mobius cs, fun μ hμ => ?_⟩
  have h (X : Submodule ℝ (B →₀ ℝ)) : ∃ e : Fin (Module.finrank ℝ X) → ℕ, P2T1.IsFlat cs X →
      ∀ t : ℤ, P2T1.chiX cs μ X t = ∏ i : Fin (Module.finrank ℝ X), (t - (e i : ℤ)) := by
    by_cases hX : P2T1.IsFlat cs X
    · obtain ⟨e, he⟩ := L93PROD.fact53 B W M cs hir μ hμ X hX
      exact ⟨e, fun _ => he⟩
    · exact ⟨fun _ => 0, fun h => (hX h).elim⟩
  choose b hb using h
  exact ⟨b, fun X hX t => hb X hX t⟩
