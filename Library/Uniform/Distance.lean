/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Uniform.Higher

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The distance test for a path of simple edges

Geometry paper, Section 5.3, the lemma that gives a test for strict convexity on a path of simple edges (Lemma 5.4). The theorem is
`distance_test`. The definitions of its statement are `vS`, `zS`, `IsDist`, `Bounded`, `Tight` and `DistanceRule`.

*Hand proof.* Write `h = n + 1`, `L = m h + 2`, and `z`, `u`, `v`, `d` as in the lemma.
(1) Counting. Let the exponents of two tight pairs differ by `D = m q + ε`, where `q` is the difference of the times of two places of
sizes `|S|` and `|T|`, and `ε` is `0` in one copy and `1` between the copies. The colours alternate, so `q` has the parity of `z`.
Suppose `d ≠ m z + 1`. Then the distance rule excludes `u < z < v`. If `z = u`, then the sets are nested and `d ≤ m z`; if `z = v`, then `S`
and the complement of `T` are nested and `L - d ≤ m (h - z)`, with the parity in both cases. So, after a number of half turns, the sets
are nested, and the difference of the exponents is at most `m` times the difference of the sizes. This is the pair rule of the library. The sets are
strictly nested, because otherwise the two vectors are equal (theorem `core`).
(2) One copy. There `d = m z + 1` is excluded by parity. So any two different tight vectors of a copy satisfy the pair rule. By the model of
the generalized cluster parking functions of type `A` by subsets, the tight vertices of a copy are a face, and there are at most `n`.
(3) Two copies. Choose the places with `0 ≤ q < L`. If `d = m z + 1`, then the bounds on `q` give `q = z ≤ h`, and the two intervals of the
places overlap in `(|S| + |T| - z) / 2 = |S ∩ T|` residues. If not, the pair rule gives this number and also that the pairing of the
two places vanishes. So `q ≤ h` or the pairing vanishes, and one permutation takes the two intervals to `S` and `T`. This is the
definition of a linked pair (theorems `arcs_mixed` and `tight_link`).
(4) If the tight vectors span the space, there are at least `2 n` of them. So each copy gives a facet, the two facets are linked, and the
tight vectors are the vectors on the rays of a maximal cone. The criterion of the library (test at the vertices of the polytope of the
bounded functions) gives the strictly convex function. A function that is linear on the cones is known from its values on the rays.
The printed proof makes the permutation of one copy by hand; here the model by subsets contains this step.

*Fidelity.* The diagram is the path with `n ≥ 1` nodes, `CoxeterMatrix.A n`, so `h = n + 1`; the colouring is arbitrary and `m ≥ 2`. The space
`V ⊗ ℂ` is `V × V`, with `V` in the basis of the simple roots, and `zS m k S` is `ζ ^ k v_S` with `ζ = exp (π i / L)`. The theorem `psi_vS` shows that
`vS S` is `∑_(j ∈ S) e_j - (|S| / h) ∑_j e_j` in the coordinates `α_i = e_i - e_(i+1)`. The indices are `0, ..., n` in place of `1, ..., h`.
The theorem `orbits` is the remark on `ω_i` and `W ω_i`, and `ray_vectors` is the remark that the ray vectors are precisely the `ζ ^ k v_S` with
`0 < |S| < h`. The heights are a function `H` with `H i > 0` and `H i = H (h - i)` for `1 ≤ i < h`. The values `H 0 = H h = 0` of the paper belong to
the zero vectors `v_∅` and `v_{1, ..., h}`, for which the inequality is `0 ≤ 0`; so `Bounded` leaves these two sets out. `DistanceRule` is condition
(5.1) of the lemma for all bounded linear functions and all tight pairs with different vectors; `IsDist` is the distance modulo `2 L`, and
`dist_unique` shows that there is exactly one. `IsClusterFan cs χ m Φ` says that `Φ` is the fan of level `m`, and `fan_exists` that there is one. The
conclusion has three parts: a function that is linear on the cones and has the heights `H |S|` at the vectors `ζ ^ k v_S` exists, it is the
only one, and it is strictly convex. The lemma states the third part; the first two are contained in its words "the function".
-/

set_option linter.all false
set_option maxHeartbeats 1600000

namespace UniformBC
namespace Distance
open Finset FUSSFIX

/-! ### Counting -/
section Count
variable {n : ℕ}

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)

/-- The four parts of the index set that two subsets cut out. -/
theorem parts (S T : Finset ZN) : ∃ a b c e : ℕ, (S \ T).card = a ∧ (T \ S).card = b ∧ (S ∩ T).card = c ∧ (S ∪ T)ᶜ.card = e ∧
    S.card = a + c ∧ T.card = b + c ∧ (symmDiff S T).card = a + b ∧ a + b + c + e = n + 1 := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact (card_sdiff_add_card_inter S T).symm
  · rw [inter_comm]; exact (card_sdiff_add_card_inter T S).symm
  · rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
  · have h1 := card_add_card_compl (S ∪ T)
    rw [ZMod.card] at h1
    have h2 := card_union_add_card_inter S T
    have h3 := card_sdiff_add_card_inter S T
    have h4 := card_sdiff_add_card_inter T S
    rw [inter_comm] at h4
    omega

/-- Two tight pairs whose exponents differ by `m q + ε`: the distance rule gives nested sets with the bound of the pair
rule, unless the distance is `m z + 1` or the two vectors are equal. -/
theorem core {m : ℕ} (hm : 1 ≤ m) {S T : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {t t' ε r e : ℤ}
    (hε : ε = 0 ∨ ε = 1) (par : (t' - t - S.card - T.card) % 2 = 0) (he : e = m * (t' - t) + ε - 2 * r * (m * N + 2)) (heL : |e| ≤ m * N + 2)
    (H1 : |(S.card : ℤ) - T.card| < (symmDiff S T).card → (m : ℤ) * (symmDiff S T).card + 1 ≤ |e|)
    (H2 : ((symmDiff S T).card : ℤ) < min ((S.card : ℤ) + T.card) (2 * N - S.card - T.card) → |e| ≤ (m : ℤ) * (symmDiff S T).card + 1)
    (hd : |e| ≠ (m : ℤ) * (symmDiff S T).card + 1) :
    Rule n m S T t t' ∨ (ε = 0 ∧ ∃ j : ℤ, S = cpl j T ∧ (m : ℤ) * (t' - t) = j * (m * N + 2)) := by
  have cT := card_compl' T
  have p1 := card_pos.2 hS
  have p2 := card_pos.2 hT
  have p3 := card_lt_card (ssubset_univ_iff.2 hS')
  have p4 := card_lt_card (ssubset_univ_iff.2 hT')
  rw [card_univ, ZMod.card] at p3 p4
  obtain ⟨a, b, c, d, ha, hb, hc, hf, h1, h2, h3, h4⟩ := parts S T
  rw [h3] at H1 H2 hd
  obtain ⟨x, hx⟩ : ∃ x, t' - t = a + b + 2 * x := ⟨(t' - t - a - b) / 2, by omega⟩
  have hN : N = a + b + c + d := by exact_mod_cast h4.symm
  have eL : (m : ℤ) * N + 2 = m * a + m * b + m * c + m * d + 2 := by rw [hN]; ring
  have eq : (m : ℤ) * (t' - t) = m * a + m * b + 2 * (m * x) := by rw [hx]; ring
  have ez : (m : ℤ) * ((a + b : ℕ) : ℤ) = m * a + m * b := by push_cast; ring
  have ma : (0 : ℤ) ≤ m * a := by positivity
  have mb : (0 : ℤ) ≤ m * b := by positivity
  have mc : (0 : ℤ) ≤ m * c := by positivity
  have md : (0 : ℤ) ≤ m * d := by positivity
  have zero : ∀ y : ℕ, y ≠ 0 → (1 : ℤ) ≤ m * y := fun y hy => by
    have : 1 ≤ m * y := Nat.mul_pos hm (Nat.pos_of_ne_zero hy)
    exact_mod_cast this
  have e2 : ∀ j : ℤ, (2 * r + j) * ((m : ℤ) * N + 2) = 2 * (r * (m * N + 2)) + j * (m * N + 2) := fun j => by ring
  have he' : e = m * (t' - t) + ε - 2 * (r * (m * N + 2)) := by rw [he]; ring
  have ev : cpl (2 * r + 0) T = T := cpl_even ⟨r, by ring⟩ T
  have od : ∀ j : ℤ, j = 1 ∨ j = -1 → cpl (2 * r + j) T = Tᶜ := fun j hj => cpl_odd (by rw [Int.not_even_iff_odd]; rcases hj with rfl | rfl; exacts [⟨r, rfl⟩, ⟨r - 1, by ring⟩]) T
  rw [ez] at H1 H2 hd
  rw [eq] at he'
  rw [eL] at heL he' e2
  obtain ⟨R, hR⟩ : ∃ R, R = r * ((m : ℤ) * a + m * b + m * c + m * d + 2) := ⟨_, rfl⟩
  rw [← hR] at he' e2
  have ae := abs_cases e
  -- nested sets
  by_cases A : a = 0
  · have sub : S ⊆ T := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (ha.trans A))
    have hc0 : c ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    have H := H2 (by rw [lt_min_iff]; push_cast; omega)
    have a0 : (m : ℤ) * a = 0 := by rw [A]; simp
    rw [abs_le] at H
    by_cases B : b = 0
    · have b0 : (m : ℤ) * b = 0 := by rw [B]; simp
      refine Or.inr ⟨by omega, 2 * r + 0, ?_, ?_⟩
      · rw [ev]; exact subset_antisymm sub (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (hb.trans B)))
      · rw [eq, eL, e2]; omega
    · refine Or.inl ⟨2 * r + 0, Or.inl ⟨by rw [ev]; exact ssub_of_card sub (by omega), ?_⟩⟩
      rw [ev, eq, eL, e2, h1, h2, show (m : ℤ) * (((b + c : ℕ) : ℤ) - ((a + c : ℕ) : ℤ)) = m * b by rw [A]; push_cast; ring]
      have := zero b B
      rw [abs_le]
      omega
  by_cases B : b = 0
  · have sub : T ⊆ S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (hb.trans B))
    have hc0 : c ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    have H := H2 (by rw [lt_min_iff]; push_cast; omega)
    have b0 : (m : ℤ) * b = 0 := by rw [B]; simp
    rw [abs_le] at H
    refine Or.inl ⟨2 * r + 0, Or.inr ⟨by rw [ev]; exact ssub_of_card sub (by omega), ?_⟩⟩
    rw [ev, eq, eL, e2, h1, h2, show (m : ℤ) * (((a + c : ℕ) : ℤ) - ((b + c : ℕ) : ℤ)) = m * a by rw [B]; push_cast; ring]
    have := zero a A
    rw [abs_le]
    omega
  -- incomparable sets
  have H := H1 (by rw [abs_lt]; push_cast; omega)
  have hcd : c = 0 ∨ d = 0 := by
    by_contra hcon
    push Not at hcon
    have := H2 (by rw [lt_min_iff]; push_cast; omega)
    exact hd (le_antisymm this H)
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℤ, (j = 1 ∨ j = -1) ∧ (m : ℤ) * a + m * b + 2 * (m * x) + ε - (2 * R + j * (m * a + m * b + m * c + m * d + 2)) ≤ m * c + m * d ∧
      -(m * c + m * d) ≤ (m : ℤ) * a + m * b + 2 * (m * x) + ε - (2 * R + j * (m * a + m * b + m * c + m * d + 2)) := by
    rcases abs_cases e with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨1, Or.inl rfl, by omega, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
  have hjp : ∃ y, j * ((m : ℤ) * a + m * b + m * c + m * d + 2) = m * a + m * b + m * c + m * d + 2 * y := by
    rcases hj with rfl | rfl
    · exact ⟨1, by ring⟩
    · exact ⟨-(m * a + m * b + m * c + m * d) - 1, by ring⟩
  have cc := od j hj
  by_cases C : c = 0
  · have dis : S ⊆ Tᶜ := subset_compl_iff_disjoint_right.2 (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (hc.trans C)))
    have c0 : (m : ℤ) * c = 0 := by rw [C]; simp
    by_cases D : d = 0
    · have d0 : (m : ℤ) * d = 0 := by rw [D]; simp
      refine Or.inr ⟨by omega, 2 * r + j, ?_, ?_⟩
      · rw [cc]; exact eq_of_subset_of_card_le dis (by omega)
      · rw [eq, eL, e2]; omega
    · refine Or.inl ⟨2 * r + j, Or.inl ⟨by rw [cc]; exact ssub_of_card dis (by omega), ?_⟩⟩
      rw [cc, eq, eL, e2, show (m : ℤ) * (((Tᶜ).card : ℤ) - S.card) = m * d by rw [cT, h1, h2, hN, C]; push_cast; ring]
      have := zero d D
      rw [abs_le]
      omega
  · have D : d = 0 := hcd.resolve_left C
    have full : S ∪ T = univ := (compl_eq_empty_iff _).1 (card_eq_zero.1 (hf.trans D))
    have dis : Tᶜ ⊆ S := fun y hy => (mem_union.1 (show y ∈ S ∪ T by rw [full]; exact mem_univ _)).resolve_right (mem_compl.1 hy)
    have d0 : (m : ℤ) * d = 0 := by rw [D]; simp
    refine Or.inl ⟨2 * r + j, Or.inr ⟨by rw [cc]; exact ssub_of_card dis (by omega), ?_⟩⟩
    rw [cc, eq, eL, e2, show (m : ℤ) * ((S.card : ℤ) - (Tᶜ).card) = m * c by rw [cT, h1, h2, hN, D]; push_cast; ring]
    have := zero c C
    rw [abs_le]
    omega

/-- Two overlapping intervals. -/
theorem arc_overlap {a b a' b' : ℤ} (h1 : a ≤ a') (h2 : a' ≤ b) (h3 : b ≤ b') (h4 : b' ≤ a + N) : arc n a b ∩ arc n a' b' = arc n a' b := by
  ext x
  obtain ⟨c, rfl⟩ := exists_int x
  rw [mem_inter, mem_arc, mem_arc, mem_arc]
  constructor
  · rintro ⟨⟨k, k1, k2⟩, ⟨l, l1, l2⟩⟩
    have e1 : l < k + 1 := mul_lt_cancel (n := n) (by linarith)
    have e2 : k < l + 1 := mul_lt_cancel (n := n) (by linarith)
    obtain rfl : l = k := by omega
    exact ⟨l, l1, k2⟩
  · rintro ⟨k, k1, k2⟩
    exact ⟨⟨k, by linarith, k2⟩, ⟨k, k1, by linarith⟩⟩

/-- Two tight pairs of different copies: the sets meet in as many indices as the intervals of the places, and the places
are at most `h` apart or compatible. -/
theorem arcs_mixed {m : ℕ} (hm : 1 ≤ m) {S T : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ univ) (hT : T.Nonempty) (hT' : T ≠ univ) {a b a' b' r e : ℤ}
    (hb : (S.card : ℤ) = b - a) (hb' : (T.card : ℤ) = b' - a') (h0 : 0 ≤ a' + b' - (a + b)) (h0' : a' + b' - (a + b) ≤ m * N + 1)
    (he : e = m * (a' + b' - (a + b)) + 1 - 2 * r * (m * N + 2)) (heL : |e| ≤ m * N + 2)
    (H1 : |(S.card : ℤ) - T.card| < (symmDiff S T).card → (m : ℤ) * (symmDiff S T).card + 1 ≤ |e|)
    (H2 : ((symmDiff S T).card : ℤ) < min ((S.card : ℤ) + T.card) (2 * N - S.card - T.card) → |e| ≤ (m : ℤ) * (symmDiff S T).card + 1) :
    (arc n a b ∩ arc n a' b').card = (S ∩ T).card ∧ (a' + b' - (a + b) ≤ N ∨ ((a : ZN) ∈ arc n a' b' ↔ (b : ZN) ∈ arc n a' b')) := by
  have p1 := card_pos.2 hS
  have p2 := card_pos.2 hT
  have p3 := card_lt_card (ssubset_univ_iff.2 hS')
  have p4 := card_lt_card (ssubset_univ_iff.2 hT')
  rw [card_univ, ZMod.card] at p3 p4
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  by_cases hd : |e| = (m : ℤ) * (symmDiff S T).card + 1
  · obtain ⟨x, y, c, d, -, -, hc, -, h1, h2, h3, h4⟩ := parts S T
    rw [h3] at hd
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = a' + b' - (a + b) := ⟨_, rfl⟩
    rw [← hτ] at h0 h0' he ⊢
    have key : τ = x + y := by
      obtain ⟨w, hw⟩ : ∃ w, τ = x + y + 2 * w := ⟨(τ - x - y) / 2, by omega⟩
      push_cast at hd
      have hN : N = x + y + c + d := by exact_mod_cast h4.symm
      rcases abs_cases e with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have e1 : (m : ℤ) * (w - r * N) = 2 * r := by
          have : 2 * ((m : ℤ) * (w - r * N)) = 2 * (2 * r) := by
            have : e = m * (x + y) + 1 := by linarith
            rw [this, hw] at he; linear_combination -he
          linarith
        rcases lt_trichotomy (w - r * N) 0 with h | h | h
        · have : (m : ℤ) * (w - r * N) ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          have hr : r ≤ -1 := by omega
          have : r * N ≤ -1 * N := mul_le_mul_of_nonneg_right hr (by omega)
          omega
        · rw [h, mul_zero] at e1
          have : r = 0 := by omega
          subst this
          omega
        · have h7 : (m : ℤ) * 1 ≤ m * (w - r * N) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h8 : (m : ℤ) * N ≤ 2 * r * N := mul_le_mul_of_nonneg_right (by omega) (by omega)
          have h9 : 2 * r * N = 2 * (r * N) := by ring
          omega
      · have e1 : (m : ℤ) * (x + y + w - r * N) = 2 * r - 1 := by
          have : 2 * ((m : ℤ) * (x + y + w - r * N)) = 2 * (2 * r - 1) := by
            have : e = -(m * (x + y) + 1) := by linarith
            rw [this, hw] at he; linear_combination -he
          linarith
        rcases lt_trichotomy (x + y + w - r * N) 0 with h | h | h
        · have h7 : (m : ℤ) * (x + y + w - r * N) ≤ m * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h8 : r * N ≤ 0 * N := mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · rw [h, mul_zero] at e1; omega
        · have h7 : (m : ℤ) * 1 ≤ m * (x + y + w - r * N) := mul_le_mul_of_nonneg_left (by omega) (by omega)
          have h8 : (m + 1 : ℤ) * N ≤ 2 * r * N := mul_le_mul_of_nonneg_right (by omega) (by omega)
          have h9 : 2 * r * N = 2 * (r * N) := by ring
          have h10 : (m + 1 : ℤ) * N = m * N + N := by ring
          omega
    refine ⟨?_, Or.inl (by omega)⟩
    rw [arc_overlap (by omega) (by omega) (by omega) (by omega)]
    have := card_arc (n := n) (a := a') (b := b) (by omega) (by omega)
    omega
  · rcases core hm hS hS' hT hT' (t := a + b + 0) (t' := a' + b' + 0) (ε := 1) (r := r) (e := e) (Or.inr rfl) (by omega) (by rw [he]; ring) heL H1 H2 hd with h | ⟨h, -⟩
    · have := of_rule (n := n) (a₁ := a) (b₁ := b) (a₂ := a') (b₂ := b') (by omega) (by omega) (by omega) (by omega) hm h0 h0' hb hb' h
      exact ⟨this.2.2, Or.inr this.1⟩
    · omega

/-- `d` is the distance of `k` and `l` modulo `2 L`, with `0 ≤ d ≤ L`. -/
def IsDist (L k l d : ℤ) : Prop := 0 ≤ d ∧ d ≤ L ∧ (2 * L ∣ l - k - d ∨ 2 * L ∣ l - k + d)

/-- The representative of a difference of exponents nearest to zero. -/
theorem dist_ex {L : ℤ} (hL : 0 < L) (k l : ℤ) : ∃ r e : ℤ, e = l - k - 2 * r * L ∧ |e| ≤ L ∧ IsDist L k l |e| := by
  have h1 := Int.ediv_mul_le (l - k + L) (show 2 * L ≠ 0 by omega)
  have h2 := Int.lt_ediv_add_one_mul_self (l - k + L) (show 0 < 2 * L by omega)
  set r := (l - k + L) / (2 * L)
  have hb : |l - k - 2 * r * L| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨r, _, rfl, hb, abs_nonneg _, hb, ?_⟩
  rcases abs_cases (l - k - 2 * r * L) with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl ⟨r, by rw [h]; ring⟩
  · exact Or.inr ⟨r, by rw [h]; ring⟩

/-- There is exactly one distance. -/
theorem dist_unique {L : ℤ} (hL : 0 < L) (k l : ℤ) : ∃! d, IsDist L k l d := by
  obtain ⟨r, e, -, -, h⟩ := dist_ex hL k l
  refine ⟨|e|, h, fun d hd => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := hd
  have key : ∀ y : ℤ, |y| ≤ 2 * L → 2 * L ∣ y → y = 0 ∨ y = 2 * L ∨ y = -(2 * L) := by
    rintro y hy ⟨c, rfl⟩
    rw [abs_le] at hy
    have : c ≤ 1 := by by_contra hc; nlinarith
    have : -1 ≤ c := by by_contra hc; nlinarith
    rcases (show c = 0 ∨ c = 1 ∨ c = -1 by omega) with rfl | rfl | rfl <;> simp
  rcases a3 with a3 | a3 <;> rcases b3 with b3 | b3
  · have := key _ (abs_le.2 ⟨by omega, by omega⟩) (dvd_sub a3 b3); omega
  · have := key _ (abs_le.2 ⟨by omega, by omega⟩) (dvd_sub b3 a3); omega
  · have := key _ (abs_le.2 ⟨by omega, by omega⟩) (dvd_sub a3 b3); omega
  · have := key _ (abs_le.2 ⟨by omega, by omega⟩) (dvd_sub a3 b3); omega

end Count
end Distance

namespace Distance
open F1 F16 F74 FUSSNP
open PathRealization (Low Tt mem_Tt criterion)
open FUSSRED (Cop)
open FUSSFIX (lz wS Ar av bv Adm cpl arc Rule taue)
open ROTCM (rotL)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

section Main
variable {n : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

local notation "N" => ((n : ℤ) + 1)
local notation "ZN" => ZMod (n + 1)
local notation "V" => (Fin n →₀ ℝ)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Vx" => FUSS.FussVtx (Fin n)

theorem irr (hn : 0 < n) : IsIrreducible (CoxeterMatrix.A n) := FUSSFIX.irr_typeA hn

/-- a place given by its time and its node, in the form of the model of the vertices -/
noncomputable def pl (x : ℤ × Fin n) : ℤ × (Fin n →₀ ℝ) := (x.1, SGINST.rt cs χ x.1 x.2)

theorem isPl_pl (x : ℤ × Fin n) : FUSSP1.IsPl cs χ (pl cs χ x) ↔ FUSSPL.IsPl χ x := by
  constructor
  · rintro ⟨i, h1, h2⟩
    have : x.2 = i := SGINST.rt_inj cs χ _ h2
    unfold FUSSPL.IsPl; rw [this]; exact h1
  · intro h; exact ⟨x.2, h, rfl⟩

theorem ex_pl {y : ℤ × V} (hy : FUSSP1.IsPl cs χ y) : ∃ x, FUSSPL.IsPl χ x ∧ y = pl cs χ x := by
  obtain ⟨i, h1, h2⟩ := hy
  exact ⟨(y.1, i), h1, Prod.ext rfl h2⟩

theorem pl_snd (x : ℤ × Fin n) : (pl cs χ x).2 = ρ (χ.prod false) (FUSSPL.dv χ x) := by
  unfold pl SGINST.rt FUSSPL.dv
  dsimp only
  rw [FUSSFAN.gT_F, F16.Glue.geometricRepresentation_mul_apply]

include hn in
theorem lw_pl {x : ℤ × Fin n} (hx : FUSSPL.IsPl χ x) : FUSSP1.lw χ (pl cs χ x) = ρ (χ.prod false) (FUSSPL.lv χ x) := by
  unfold FUSSP1.lw
  refine FUSSFAN.xv_of cs χ (irr hn) ?_
  rw [pl_snd]
  have h1 : ρ (SGINST.cox cs χ) (ρ (χ.prod false) (FUSSPL.lv χ x)) = ρ (χ.prod false) (FUSSPL.lv χ (x.1 + 2, x.2)) := by
    unfold SGINST.cox FUSSPL.lv
    rw [← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    congr 2
    unfold FUSSPL.Fw
    dsimp only
    rw [show (x.1 + 2) / 2 = 1 + x.1 / 2 by omega, show (x.1 + 2) % 2 = x.1 % 2 by omega, zpow_one_add]
    have hK := HXT190.colour_prod_sq cs χ false
    simp only [mul_assoc]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
    rw [← mul_assoc (χ.prod false) (χ.prod false) (_ * _), hK, one_mul]
  rw [h1, ← map_sub]
  congr 1
  have hx2 : FUSSPL.IsPl χ (x.1 + 2, x.2) := by unfold FUSSPL.IsPl at hx ⊢; dsimp only; rw [hx]; exact decide_eq_decide.2 (by omega)
  have hp := (FUSSFIX.isPl_iff cs χ hn x).1 hx
  have h3 := (FUSSFIX.mesh cs χ hn x.1 x.2 hp).2
  unfold FUSSPL.dv FUSSPL.lv
  rw [h3]
  unfold FUSSFIX.Lt
  rw [FUSSFIX.om'_nat]

/-- the vector of a set of residues -/
noncomputable def ws (S : Finset (ZMod (n + 1))) : Fin n →₀ ℝ := wS cs χ hn S

theorem ws_compl (S : Finset ZN) : ws cs χ hn Sᶜ = -ws cs χ hn S := (FUSSFIX.neg_wS cs χ hn S).symm

theorem ne_univ_of_card {S : Finset ZN} (h : S.card ≤ n) : S ≠ Finset.univ := fun e => by
  rw [e, Finset.card_univ, ZMod.card] at h; omega

theorem compl_ne {S : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) : Sᶜ.Nonempty ∧ Sᶜ ≠ Finset.univ :=
  ⟨by rw [Finset.nonempty_iff_ne_empty]; intro e; exact hS' (Finset.compl_eq_empty_iff _ |>.1 e), fun e => hS.ne_empty (Finset.compl_eq_univ_iff _ |>.1 e)⟩

theorem ws_ne {S : Finset ZN} (h : S.Nonempty) (h' : S ≠ Finset.univ) : ws cs χ hn S ≠ 0 := by
  intro h0
  have h1 := FUSSFIX.wS_inj cs χ hn h h' (compl_ne h h').1 (compl_ne h h').2 (by
      change ws cs χ hn S = ws cs χ hn Sᶜ
      rw [ws_compl, h0, neg_zero])
  obtain ⟨x, hx⟩ := h
  have : x ∈ Sᶜ := h1 ▸ hx
  exact Finset.mem_compl.1 this hx

/-- equal rays have equal sets or complementary sets -/
theorem ray_card {S T : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (hT : T.Nonempty) (hT' : T ≠ Finset.univ) {θ η : ℝ}
    (h : rotL (Fin n) θ (ws cs χ hn S, 0) = rotL (Fin n) η (ws cs χ hn T, 0)) : S = T ∨ S = Tᶜ := by
  have h1 : (ws cs χ hn S, (0 : V)) = rotL (Fin n) (η - θ) (ws cs χ hn T, 0) := by
    have h2 := congrArg (rotL (Fin n) (-θ)) h
    rw [← ROTCM.rotL_add, ← ROTCM.rotL_add, neg_add_cancel] at h2
    rw [show η - θ = -θ + η by ring, ← h2, ROTCM.rotL_apply]; simp
  rw [ROTCM.rotL_apply] at h1
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [smul_zero, sub_zero, add_zero] at e1 e2
  have hs : Real.sin (η - θ) = 0 := (smul_eq_zero.1 e2.symm).resolve_right (ws_ne cs χ hn hT hT')
  have hc : Real.cos (η - θ) = 1 ∨ Real.cos (η - θ) = -1 := by
    have := Real.sin_sq_add_cos_sq (η - θ)
    rw [hs] at this
    exact mul_self_eq_one_iff.1 (by nlinarith)
  rcases hc with hc | hc
  · rw [hc, one_smul] at e1
    exact Or.inl (FUSSFIX.wS_inj cs χ hn hS hS' hT hT' e1)
  · rw [hc, neg_one_smul, ← ws_compl] at e1
    exact Or.inr (FUSSFIX.wS_inj cs χ hn hS hS' (compl_ne hT hT').1 (compl_ne hT hT').2 e1)

variable {m : ℕ} (hm : 2 ≤ m) {vt : ℤ × (Fin n →₀ ℝ) → (Fin n →₀ ℝ) → FUSS.FussVtx (Fin n)} (hV : FUSSFAN.Mdl cs χ m vt)

/-- the angle of an exponent: `k π / L`, `L = m h + 2`, `h = n + 1` -/
noncomputable def ag (n m : ℕ) (k : ℤ) : ℝ := k * (Real.pi / (m * (n + 1) + 2))

include hn in
theorem ord : χ.order = n + 1 := FUSSFIX.order_A cs χ hn

theorem Lpos : (0 : ℤ) < m * N + 2 := by positivity

theorem ag_turn (k j : ℤ) : ag n m (k + j * (m * N + 2)) = ag n m k + j * Real.pi := by
  unfold ag
  have : ((m : ℝ) * (n + 1) + 2) ≠ 0 := by positivity
  push_cast; field_simp

include hn in
theorem ag_eq (t : ℤ) (b : Bool) : Real.pi * ((m : ℝ) * (t : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2) = ag n m (m * t + if b then 1 else 0) := by
  rw [ord cs χ hn]; unfold ag
  have : ((m : ℝ) * (n + 1) + 2) ≠ 0 := by positivity
  cases b <;> simp <;> field_simp

/-- half turns -/
theorem turn (S : Finset ZN) (k j : ℤ) : rotL (Fin n) (ag n m (k + j * (m * N + 2))) (ws cs χ hn (cpl j S), 0) = rotL (Fin n) (ag n m k) (ws cs χ hn S, 0) := by
  rw [ag_turn]; exact FUSSFIX.rot_cpl cs χ hn _ j S

/-- `v` is the vertex of the place `x` and the set `S` -/
def Is (vt : ℤ × (Fin n →₀ ℝ) → (Fin n →₀ ℝ) → FUSS.FussVtx (Fin n)) (v : FUSS.FussVtx (Fin n)) (x : ℤ × Fin n) (S : Finset (ZMod (n + 1))) : Prop :=
  FUSSPL.IsPl χ x ∧ S.card = (x.2 : ℕ) + 1 ∧ ∃ g : W, v = vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x))) ∧ ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ hn S

theorem card_pp {x : ℤ × Fin n} {S : Finset ZN} (h : S.card = (x.2 : ℕ) + 1) : S.Nonempty ∧ S ≠ Finset.univ := by
  have := x.2.2
  exact ⟨Finset.card_pos.1 (by omega), ne_univ_of_card (by omega)⟩

include hV in
theorem Is_ray {v : Vx} {x : ℤ × Fin n} {S : Finset ZN} (h : Is cs χ hn vt v x S) (b : Bool) :
    rays χ m ⟨b, v⟩ = rotL (Fin n) (ag n m (m * x.1 + if b then 1 else 0)) (ws cs χ hn S, 0) := by
  obtain ⟨h1, -, g, rfl, h2⟩ := h
  have := hV.ray _ ((isPl_pl cs χ x).2 h1) g b
  rw [h2] at this ⊢
  rw [show rays χ m ⟨b, _⟩ = FUSSRAY.ray χ m b _ from rfl, this, ← ag_eq cs χ hn]; rfl

theorem Is_mk {x : ℤ × Fin n} (hx : FUSSPL.IsPl χ x) (g : W) : ∃ S, Is cs χ hn vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x S := by
  obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ hn (g * χ.prod false)
  refine ⟨(Ar cs χ hn x).image σ, hx, (FUSSFIX.Ar_prop cs χ hn x σ).2.2, g, rfl, ?_⟩
  rw [lw_pl cs χ hn hx, ← F16.Glue.geometricRepresentation_mul_apply, FUSSFIX.lv_arc cs χ hn hx, FUSSFIX.act_wS cs χ hn hσ]; rfl

/-- a place and a set of the right size give a vertex -/
theorem Is_ex {x : ℤ × Fin n} (hx : FUSSPL.IsPl χ x) {S : Finset ZN} (hS : S.card = (x.2 : ℕ) + 1) : ∃ g : W, ρ g (FUSSP1.lw χ (pl cs χ x)) = ws cs χ hn S := by
  obtain ⟨σ, h1, -⟩ := PathRealization.two_sets (A := Ar cs χ hn x) (B := ∅) (S := S) (T := ∅) (by rw [FUSSFIX.card_Ar, hS]) rfl (by simp)
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ hn σ
  refine ⟨w * (χ.prod false)⁻¹, ?_⟩
  rw [lw_pl cs χ hn hx, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ hn hx, FUSSFIX.act_wS cs χ hn hw, h1]; rfl

include hV hm in
/-- each vertex has a place in each window -/
theorem Is_win {v : Vx} (hv : v ∈ verts (P1OF.cpfL cs χ m)) (s : ℤ) : ∃ x S, Is cs χ hn vt v x S ∧ s ≤ x.1 ∧ x.1 < s + (m * N + 2) := by
  obtain ⟨y, g, hy, rfl⟩ := (hV.vert v).1 hv
  have hper : FUSSP1.per χ m = m * N + 2 := by unfold FUSSP1.per; rw [ord cs χ hn]; push_cast; ring
  have hL : (0 : ℤ) < m * N + 2 := Lpos
  set k := -((y.1 - s) / ((m : ℤ) * N + 2)) with hk
  have h1 := FUSSFAN.vt_sh cs χ (irr hn) hV hy.1 g (g * (SGINST.cox cs χ ^ k)⁻¹) k (by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right])
  obtain ⟨x, hx, he⟩ := ex_pl cs χ (FUSSFAN.sh_pl cs χ (irr hn) hy.1 (m := m) k)
  rw [h1, he]
  obtain ⟨S, hS⟩ := Is_mk cs χ hn (vt := vt) hx (g * (SGINST.cox cs χ ^ k)⁻¹)
  refine ⟨x, S, hS, ?_⟩
  have e : x.1 = y.1 + k * (m * N + 2) := by
    have := congrArg Prod.fst he
    unfold FUSSP1.sh pl at this
    dsimp only at this
    rw [← this, hper]
  have e1 := Int.ediv_mul_le (y.1 - s) hL.ne'
  have e2 := Int.lt_ediv_add_one_mul_self (y.1 - s) hL
  rw [e, hk]
  constructor <;> linarith

include hV hm in
theorem Is_face {v : Vx} {x : ℤ × Fin n} {S : Finset ZN} (h : Is cs χ hn vt v x S) : ({v} : Finset Vx) ∈ P1OF.cpfL cs χ m := by
  obtain ⟨h1, -, g, h2, -⟩ := h
  have := hV.win {pl cs χ x} x.1 g (fun y hy => by
    rw [Finset.mem_singleton.1 hy]
    exact ⟨(isPl_pl cs χ x).2 h1, le_rfl, by have := FUSSP1.per_pos cs χ m; change x.1 < _; linarith⟩)
    (fun y hy z hz hne => absurd ((Finset.mem_singleton.1 hy).trans (Finset.mem_singleton.1 hz).symm) hne)
  rwa [Finset.image_singleton, ← h2] at this

include hV hm in
theorem Is_vert {v : Vx} {x : ℤ × Fin n} {S : Finset ZN} (h : Is cs χ hn vt v x S) : v ∈ verts (P1OF.cpfL cs χ m) :=
  FUSSFAN.fa_vert cs χ (irr hn) hV (by omega) (Is_face cs χ hn hm hV h) (Finset.mem_singleton_self _)

/-- the vertices of the two copies -/
noncomputable def VS (m : ℕ) : Finset (Cop Bool (FUSS.FussVtx (Fin n))) :=
  (verts (P1OF.cpfL cs χ m)).image (Cop.mk false) ∪ (verts (P1OF.cpfL cs χ m)).image (Cop.mk true)

theorem mem_VS {a : Cop Bool Vx} : a ∈ VS cs χ m ↔ a.vx ∈ verts (P1OF.cpfL cs χ m) := by
  obtain ⟨c, v⟩ := a
  unfold VS
  cases c <;> simp

include hn in
/-- the exponents of the vertices of the two copies are all exponents -/
theorem phases (S : Finset ZN) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (k : ℤ) : ∃ (x : ℤ × Fin n) (c : Bool) (j : ℤ), FUSSPL.IsPl χ x ∧ (cpl j S).card = (x.2 : ℕ) + 1 ∧
    (m : ℤ) * x.1 + (if c then 1 else 0) = k + j * (m * N + 2) := by
  have h1 := Finset.card_pos.2 hS
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
  rw [Finset.card_univ, ZMod.card] at h2
  have hcc := FUSSFIX.card_compl' S
  set e : ℤ := FUSSFIX.c0 cs χ hn + S.card - 1 with he
  set c := (m * e - k + 1) / 2 with hc
  -- the time `e + c h` and the exponent `k + c L`
  have h3 : 1 ≤ (cpl c S).card ∧ (cpl c S).card ≤ n ∧ ((e + c * N) - FUSSFIX.c0 cs χ hn - ((cpl c S).card - 1)) % 2 = 0 := by
    by_cases h : Even c
    · rw [FUSSFIX.cpl_even h]
      obtain ⟨y, hy⟩ := h
      refine ⟨by omega, by omega, ?_⟩
      rw [hy, show (y + y) * N = 2 * (y * N) by ring]; omega
    · rw [FUSSFIX.cpl_odd h]
      obtain ⟨y, hy⟩ := Int.not_even_iff_odd.1 h
      refine ⟨by omega, by omega, ?_⟩
      rw [hy, show (2 * y + 1) * N = 2 * (y * N) + N by ring]; omega
  refine ⟨(e + c * N, ⟨(cpl c S).card - 1, by omega⟩), decide ((m * e - k) % 2 ≠ 0), c, ?_, by simp only; omega, ?_⟩
  · rw [FUSSFIX.isPl_iff cs χ hn]
    have : (((cpl c S).card - 1 : ℕ) : ℤ) = (cpl c S).card - 1 := by push_cast [h3.1]; ring
    simp only [this]; exact h3.2.2
  · simp only [decide_eq_true_eq]
    have e1 : (m : ℤ) * (e + c * N) = m * e + c * (m * N) := by ring
    have e2 : c * ((m : ℤ) * N + 2) = c * (m * N) + 2 * c := by ring
    rw [e1, e2]
    generalize (m : ℤ) * e = u at *
    split_ifs <;> omega

/-! ### Heights -/
variable (H : ℕ → ℝ)

open Classical in
/-- the height of a vertex of a copy -/
noncomputable def Ht (m : ℕ) (a : Cop Bool (FUSS.FussVtx (Fin n))) : ℝ :=
  if h : ∃ S : Finset (ZMod (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ ∃ θ : ℝ, rays χ m a = rotL (Fin n) θ (ws cs χ hn S, 0) then H h.choose.card else 1

variable (hH : ∀ i : ℕ, 1 ≤ i → i ≤ n → 0 < H i) (hH' : ∀ i : ℕ, 1 ≤ i → i ≤ n → H (n + 1 - i) = H i)

theorem card_bd {S : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) : 1 ≤ S.card ∧ S.card ≤ n := by
  have h1 := Finset.card_pos.2 hS
  have h2 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS')
  rw [Finset.card_univ, ZMod.card] at h2
  omega

include hH' in
theorem H_compl {S : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) : H Sᶜ.card = H S.card := by
  have h := card_bd hS hS'
  have := FUSSFIX.card_compl' S
  rw [show Sᶜ.card = n + 1 - S.card by omega]; exact hH' _ h.1 h.2

include hH' in
theorem H_cpl {S : Finset ZN} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (j : ℤ) : (cpl j S).Nonempty ∧ cpl j S ≠ Finset.univ ∧ H (cpl j S).card = H S.card := by
  by_cases hj : Even j
  · rw [FUSSFIX.cpl_even hj]; exact ⟨hS, hS', rfl⟩
  · rw [FUSSFIX.cpl_odd hj]; exact ⟨(compl_ne hS hS').1, (compl_ne hS hS').2, H_compl H hH' hS hS'⟩

include hH' in
theorem Ht_eq {a : Cop Bool Vx} {S : Finset ZN} {θ : ℝ} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (h : rays χ m a = rotL (Fin n) θ (ws cs χ hn S, 0)) :
    Ht cs χ hn H m a = H S.card := by
  have hx : ∃ S : Finset (ZMod (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ ∃ θ : ℝ, rays χ m a = rotL (Fin n) θ (ws cs χ hn S, 0) := ⟨S, hS, hS', θ, h⟩
  unfold Ht
  rw [dif_pos hx]
  obtain ⟨h1, h2, η, h3⟩ := hx.choose_spec
  rcases ray_card cs χ hn h1 h2 hS hS' (h3.symm.trans h) with e | e
  · rw [e]
  · rw [e]; exact H_compl H hH' hS hS'

/-- `L` is at most the height at all vectors -/
def Lw (m : ℕ) (H : ℕ → ℝ) (L : ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop :=
  ∀ S : Finset (ZMod (n + 1)), S.Nonempty → S ≠ Finset.univ → ∀ k, L (rotL (Fin n) (ag n m k) (ws cs χ hn S, 0)) ≤ H S.card

/-- the condition on the distances, for one linear function -/
def Gap (m : ℕ) (H : ℕ → ℝ) (L : ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop :=
  ∀ S T : Finset (ZMod (n + 1)), S.Nonempty → S ≠ Finset.univ → T.Nonempty → T ≠ Finset.univ → ∀ k l : ℤ,
    L (rotL (Fin n) (ag n m k) (ws cs χ hn S, 0)) = H S.card → L (rotL (Fin n) (ag n m l) (ws cs χ hn T, 0)) = H T.card →
    rotL (Fin n) (ag n m k) (ws cs χ hn S, 0) ≠ rotL (Fin n) (ag n m l) (ws cs χ hn T, 0) → ∀ d, IsDist (m * (n + 1) + 2) k l d →
    (|(S.card : ℤ) - T.card| < (symmDiff S T).card → (m : ℤ) * (symmDiff S T).card + 1 ≤ d) ∧
    (((symmDiff S T).card : ℤ) < min ((S.card : ℤ) + T.card) (2 * (n + 1) - S.card - T.card) → d ≤ (m : ℤ) * (symmDiff S T).card + 1)

include hV hm hH' in
/-- each vector `ζ^k v_S` is a ray of the fan, with its height -/
theorem ray_of (S : Finset ZN) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) (k : ℤ) : ∃ a ∈ VS cs χ m, rays χ m a = rotL (Fin n) (ag n m k) (ws cs χ hn S, 0) ∧ Ht cs χ hn H m a = H S.card := by
  obtain ⟨x, c, j, h1, h2, h3⟩ := phases cs χ hn (m := m) S hS hS' k
  obtain ⟨g, hg⟩ := Is_ex cs χ hn h1 h2
  have hI : Is cs χ hn vt (vt (pl cs χ x) (ρ g (FUSSP1.lw χ (pl cs χ x)))) x (cpl j S) := ⟨h1, h2, g, rfl, hg⟩
  have hr := Is_ray cs χ hn hV hI c
  rw [h3, turn] at hr
  exact ⟨⟨c, _⟩, (mem_VS cs χ).2 (Is_vert cs χ hn hm hV hI), hr, Ht_eq cs χ hn H hH' hS hS' hr⟩

include hV hm hH' in
theorem lows {L : (V × V) →ₗ[ℝ] ℝ} (hL : Low (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L) : Lw cs χ hn m H L := by
  intro S hS hS' k
  obtain ⟨a, ha, h1, h2⟩ := ray_of cs χ hn hm hV H hH' S hS hS' k
  have := hL a ha
  rwa [h1, h2] at this

section Pairs
variable {L : ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ} (hG : Gap cs χ hn m H L)

include hV hm hH' hG in
/-- the condition on the distances for two tight vertices -/
theorem tight_gap {v v' : Vx} {x x' : ℤ × Fin n} {S S' : Finset ZN} (h : Is cs χ hn vt v x S) (h' : Is cs χ hn vt v' x' S') {c c' : Bool}
    (hT : (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L) (hT' : (⟨c', v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L)
    (hne : (⟨c, v⟩ : Cop Bool Vx) ≠ ⟨c', v'⟩) :
    ∃ r e : ℤ, e = (((m : ℤ) * x'.1 + if c' then 1 else 0) - (m * x.1 + if c then 1 else 0)) - 2 * r * (m * N + 2) ∧ |e| ≤ m * N + 2 ∧
      (|(S.card : ℤ) - S'.card| < (symmDiff S S').card → (m : ℤ) * (symmDiff S S').card + 1 ≤ |e|) ∧
      (((symmDiff S S').card : ℤ) < min ((S.card : ℤ) + S'.card) (2 * N - S.card - S'.card) → |e| ≤ (m : ℤ) * (symmDiff S S').card + 1) := by
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have e := (mem_Tt.1 hT).2
  have e' := (mem_Tt.1 hT').2
  rw [Ht_eq cs χ hn H hH' g1 g2 (Is_ray cs χ hn hV h c), Is_ray cs χ hn hV h c] at e
  rw [Ht_eq cs χ hn H hH' g1' g2' (Is_ray cs χ hn hV h' c'), Is_ray cs χ hn hV h' c'] at e'
  obtain ⟨r, d, h1, h2, h3⟩ := dist_ex (L := (m : ℤ) * N + 2) Lpos ((m : ℤ) * x.1 + if c then 1 else 0) ((m : ℤ) * x'.1 + if c' then 1 else 0)
  have := hG S S' g1 g2 g1' g2' _ _ e e' (fun he => hne (by
    have inj := (FUSSRAY.unitProof_FUSSRAY (Fin n) W (CoxeterMatrix.A n) cs (irr hn) χ m (by omega)).2.1
    have := (inj _ (Is_vert cs χ hn hm hV h) c).2 _ (Is_vert cs χ hn hm hV h') c' 1 one_pos (by
      rw [one_smul]
      exact (Is_ray cs χ hn hV h c).trans (he.trans (Is_ray cs χ hn hV h' c').symm))
    obtain ⟨q1, q2⟩ := this
    rw [q1, q2])) _ h3
  exact ⟨r, d, h1, h2, this⟩

include hV hm hH' hG in
/-- tight vertices of different copies are linked -/
theorem tight_link {v v' : Vx} (hT : (⟨false, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L)
    (hT' : (⟨true, v'⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L) : FUSSFAN.LK cs χ m vt v v' := by
  obtain ⟨x, S, h, -⟩ := Is_win cs χ hn hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT).1) 0
  obtain ⟨x', S', h', w1, w2⟩ := Is_win cs χ hn hm hV ((mem_VS cs χ).1 (mem_Tt.1 hT').1) x.1
  obtain ⟨r, e, t1, t2, t3, t4⟩ := tight_gap cs χ hn hm hV H hH' hG h h' hT hT' (by simp)
  obtain ⟨g1, g2⟩ := card_pp h.2.1
  obtain ⟨g1', g2'⟩ := card_pp h'.2.1
  have a1 := FUSSFIX.ab_sum cs χ hn h.1
  have a2 := FUSSFIX.ab_len cs χ hn x
  have b1 := FUSSFIX.ab_sum cs χ hn h'.1
  have b2 := FUSSFIX.ab_len cs χ hn x'
  have c1 := h.2.1
  have c2 := h'.2.1
  have et : av cs χ hn x' + bv cs χ hn x' - (av cs χ hn x + bv cs χ hn x) = x'.1 - x.1 := by linarith
  obtain ⟨m1, m2⟩ := arcs_mixed (m := m) (by omega) g1 g2 g1' g2' (a := av cs χ hn x) (b := bv cs χ hn x) (a' := av cs χ hn x') (b' := bv cs χ hn x') (r := r) (e := e)
    (by omega) (by omega) (by omega) (by rw [et]; linarith) (by rw [et, t1]; simp; ring) t2 t3 t4
  change (Ar cs χ hn x ∩ Ar cs χ hn x').card = _ at m1
  change _ ∨ ((av cs χ hn x : ZN) ∈ Ar cs χ hn x' ↔ (bv cs χ hn x : ZN) ∈ Ar cs χ hn x') at m2
  rw [← FUSSFIX.form_dl cs χ hn h.1 h'.1, et] at m2
  obtain ⟨σ, s1, s2⟩ := PathRealization.two_sets (A := Ar cs χ hn x) (B := Ar cs χ hn x') (S := S) (T := S') (by rw [FUSSFIX.card_Ar, c1]) (by rw [FUSSFIX.card_Ar, c2]) m1
  obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ hn σ
  have hh1 : ∀ {y : ℤ × Fin n}, FUSSPL.IsPl χ y → ρ (w * (χ.prod false)⁻¹) (FUSSP1.lw χ (pl cs χ y)) = ws cs χ hn ((Ar cs χ hn y).image σ) := fun {y} hy => by
    rw [lw_pl cs χ hn hy, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, FUSSFIX.lv_arc cs χ hn hy, FUSSFIX.act_wS cs χ hn hw]; rfl
  obtain ⟨k1, -, g, k2, k3⟩ := h
  obtain ⟨k1', -, g', k2', k3'⟩ := h'
  refine ⟨pl cs χ x, pl cs χ x', w * (χ.prod false)⁻¹, (isPl_pl cs χ x).2 k1, (isPl_pl cs χ x').2 k1', by change 0 ≤ x'.1 - x.1; omega, ?_, ?_, ?_, ?_⟩
  · unfold FUSSP1.per; rw [ord cs χ hn]; change x'.1 - x.1 < _; push_cast; linarith
  · refine m2.imp (fun h => by rw [ord cs χ hn]; push_cast; exact h) fun h => ?_
    rw [pl_snd, lw_pl cs χ hn k1', F16.Glue.geometricForm_geometricRepresentation]; exact h
  · change v = _ at k2; rw [k2, k3, hh1 k1, s1]
  · change v' = _ at k2'; rw [k2', k3', hh1 k1', s2]

include hV hm hH' hG in
/-- the tight vertices of one copy are a face -/
theorem tight_face (c : Bool) (f : Finset Vx) (hf : ∀ v ∈ f, (⟨c, v⟩ : Cop Bool Vx) ∈ Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L) : f ∈ P1OF.cpfL cs χ m := by
  obtain ⟨U, hU1, -, hU3, -⟩ := FUSSFIX.letter_model cs χ hn (m := m) (by omega)
  have hfv : ∀ v ∈ f, v ∈ verts (P1OF.cpfL cs χ m) := fun v hv => (mem_VS cs χ).1 (mem_Tt.1 (hf v hv)).1
  have inj := (FUSSRAY.unitProof_FUSSRAY (Fin n) W (CoxeterMatrix.A n) cs (irr hn) χ m (by omega)).2.1
  refine (hU3 f).2 ⟨hfv, fun S t S' t' ha ha' h1 h2 hne => ?_⟩
  have mk : ∀ {S t}, Adm cs χ hn S t → ∃ x : ℤ × Fin n, x.1 = t ∧ Is cs χ hn vt (U S t) x S := by
    intro S t ha
    have hx := FUSSFIX.adm_pl cs χ hn ha
    have hc : S.card = ((FUSSFIX.nd hn S : Fin n) : ℕ) + 1 := by
      obtain ⟨q1, q2⟩ := FUSSFIX.nd_val hn ha.1 ha.2.1; omega
    obtain ⟨g, hg⟩ := Is_ex cs χ hn hx hc
    have hI : Is cs χ hn vt (vt (pl cs χ (t, FUSSFIX.nd hn S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd hn S))))) (t, FUSSFIX.nd hn S) S := ⟨hx, hc, g, rfl, hg⟩
    have e : U S t = vt (pl cs χ (t, FUSSFIX.nd hn S)) (ρ g (FUSSP1.lw χ (pl cs χ (t, FUSSFIX.nd hn S)))) := by
      refine ((inj _ (hU1 S t ha).1 false).2 _ (Is_vert cs χ hn hm hV hI) false 1 one_pos ?_).2
      have e1 := Is_ray cs χ hn hV hI false
      rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at e1
      rw [one_smul, e1, (hU1 S t ha).2 false, ← ag_eq cs χ hn, ord cs χ hn]
      norm_num [ws]
    exact ⟨_, rfl, e ▸ hI⟩
  obtain ⟨x, e1, hI⟩ := mk ha
  obtain ⟨x', e2, hI'⟩ := mk ha'
  obtain ⟨r, e, t1, t2, t3, t4⟩ := tight_gap cs χ hn hm hV H hH' hG hI hI' (hf _ h1) (hf _ h2) (by simpa using hne)
  rw [e1, e2] at t1
  obtain ⟨p1, p2, p3, p4, -, -, -, -, q1, q2, q3, -⟩ := parts S S'
  have par : (t' - t - S.card - S'.card) % 2 = 0 := by have := ha.2.2; have := ha'.2.2; omega
  have e' : e = m * (t' - t) + 0 - 2 * r * (m * N + 2) := by rw [t1]; ring
  rcases core (by omega) ha.1 ha.2.1 ha'.1 ha'.2.1 (Or.inl rfl) par e' t2 t3 t4 (fun hd => by
    obtain ⟨y, hy⟩ : ∃ y, t' - t = p1 + p2 + 2 * y := ⟨(t' - t - p1 - p2) / 2, by omega⟩
    rw [q3] at hd
    rw [hy, show (m : ℤ) * (p1 + p2 + 2 * y) + 0 - 2 * r * (m * N + 2) = m * ((p1 + p2 : ℕ) : ℤ) + 2 * (m * y - r * (m * N + 2)) by push_cast; ring] at e'
    rcases abs_cases e with ⟨h5, -⟩ | ⟨h5, -⟩ <;> omega) with h | ⟨-, j, hj1, hj2⟩
  · exact h
  · refine absurd ((inj _ (hU1 S t ha).1 false).2 _ (hU1 S' t' ha').1 false 1 one_pos ?_).2 hne
    have r1 := Is_ray cs χ hn hV hI false
    have r2 := Is_ray cs χ hn hV hI' false
    rw [show rays χ m ⟨false, _⟩ = FUSSRAY.ray χ m false _ from rfl] at r1 r2
    rw [one_smul, r1, r2, e1, e2, hj1]
    have q : (m : ℤ) * t + (if false then 1 else 0) = (m * t' + if false then 1 else 0) + (-j) * (m * N + 2) := by
      simp only [Bool.false_eq_true, if_false]; linarith
    have q2 : cpl j S' = cpl (-j) S' := by
      by_cases hj : Even j
      · rw [FUSSFIX.cpl_even hj, FUSSFIX.cpl_even (by simpa using hj)]
      · rw [FUSSFIX.cpl_odd hj, FUSSFIX.cpl_odd (by simpa using hj)]
    rw [q2, q]
    exact turn cs χ hn S' _ (-j)

include hV hm hH' hG in
/-- if the tight rays span, they are a cone of the fan -/
theorem tight_mem (hs : Submodule.span ℝ (rays χ m '' (Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L : Set (Cop Bool Vx))) = ⊤) :
    Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L ∈ FUSSFAN.Xi cs χ m vt := by
  classical
  set T := Tt (rays χ m) (VS cs χ m) (Ht cs χ hn H m) L with hTdef
  let A : Bool → Finset Vx := fun c => (T.filter fun a => a.cp = c).image Cop.vx
  have hA : ∀ c v, v ∈ A c ↔ (⟨c, v⟩ : Cop Bool Vx) ∈ T := by
    intro c v
    simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c', v'⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
    · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
  have hface : ∀ c, A c ∈ P1OF.cpfL cs χ m := fun c => tight_face cs χ hn hm hV H hH' hG c (A c) fun v hv => (hA c v).1 hv
  have hle : ∀ c, (A c).card ≤ n := fun c => by
    obtain ⟨f, -, h1, h2⟩ := hV.pure _ (hface c)
    have := Finset.card_le_card h1
    rwa [h2, Fintype.card_fin] at this
  have hTcc : T = FUSSFAN.cc (A false) (A true) := by
    ext a
    obtain ⟨c, v⟩ := a
    rw [FUSSFAN.mem_cc]
    cases c <;> simp [hA]
  have hcard : n + n ≤ T.card := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (rays χ m '' (T : Set (Cop Bool Vx)))) = n + n := by
      rw [hs, finrank_top]; simp [Module.finrank_prod]
    have h2 := finrank_span_finset_le_card (R := ℝ) (T.image (rays χ m))
    rw [Finset.coe_image] at h2
    have h3 : (T.image (rays χ m)).card ≤ T.card := Finset.card_image_le
    have h4 : Set.finrank ℝ (rays χ m '' (T : Set (Cop Bool Vx))) = n + n := h1
    omega
  have h6 : T.card = (A false).card + (A true).card := by
    conv_lhs => rw [hTcc]
    exact FUSSFAN.cc_card _ _
  have h7 := hle false
  have h8 := hle true
  rw [FUSSFAN.mem_Xi]
  refine ⟨A false, A true, ⟨⟨hface _, by rw [Fintype.card_fin]; omega⟩, ⟨hface _, by rw [Fintype.card_fin]; omega⟩, fun v hv v' hv' => ?_⟩, hTcc.le⟩
  exact tight_link cs χ hn hm hV H hH' hG ((hA _ _).1 hv) ((hA _ _).1 hv')

end Pairs

include hV hm hH hH' in
/-- the test, in the words of the residues -/
theorem test (hgap : ∀ L, Lw cs χ hn m H L → Gap cs χ hn m H L) : ∃ f : V × V → ℝ, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f ∧
    (∀ S : Finset ZN, S.Nonempty → S ≠ Finset.univ → ∀ k, f (rotL (Fin n) (ag n m k) (ws cs χ hn S, 0)) = H S.card) ∧
    StrictlyConvexOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f ∧
    ∀ f' : V × V → ℝ, LinearOnFan (rays χ m) (FUSSFAN.Xi cs χ m vt) f' →
      (∀ S : Finset ZN, S.Nonempty → S ≠ Finset.univ → ∀ k, f' (rotL (Fin n) (ag n m k) (ws cs χ hn S, 0)) = H S.card) → f' = f := by
  have hF : IsCompleteFan (⊤ : Submodule ℝ (V × V)) (rays χ m) (FUSSFAN.Xi cs χ m vt) := (xi_fuss (irr hn) hV hm).1.1
  have hm1 : 1 ≤ m := by omega
  have fwd : ∀ a ∈ VS cs χ m, ∃ S : Finset ZN, S.Nonempty ∧ S ≠ Finset.univ ∧ ∃ k, rays χ m a = rotL (Fin n) (ag n m k) (ws cs χ hn S, 0) := by
    rintro ⟨c, v⟩ ha
    obtain ⟨x, S, h, -⟩ := Is_win cs χ hn hm hV ((mem_VS cs χ).1 ha) 0
    exact ⟨S, (card_pp h.2.1).1, (card_pp h.2.1).2, _, Is_ray cs χ hn hV h c⟩
  have hHpos : ∀ a ∈ VS cs χ m, 0 < Ht cs χ hn H m a := fun a ha => by
    obtain ⟨S, h1, h2, k, h3⟩ := fwd a ha
    rw [Ht_eq cs χ hn H hH' h1 h2 h3]; exact hH _ (card_bd h1 h2).1 (card_bd h1 h2).2
  have hsing : ∀ a ∈ VS cs χ m, {a} ∈ FUSSFAN.Xi cs χ m vt := fun a ha => by
    obtain ⟨c, v⟩ := a
    obtain ⟨x, S, h, -⟩ := Is_win cs χ hn hm hV ((mem_VS cs χ).1 ha) 0
    have := (FUSSFAN.halves cs χ (irr hn) hV hm1 c {v}).2 (Is_face cs χ hn hm hV h)
    rwa [Finset.image_singleton] at this
  have hsub : ∀ c ∈ FUSSFAN.Xi cs χ m vt, c ⊆ VS cs χ m := fun c hc a ha => by
    obtain ⟨A, A', ⟨h1, h2, -⟩, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 hc
    rw [mem_VS]
    rcases FUSSFAN.mem_cc.1 (h3 ha) with ⟨-, h⟩ | ⟨-, h⟩
    · exact FUSSFAN.fa_vert cs χ (irr hn) hV hm1 h1.1 h
    · exact FUSSFAN.fa_vert cs χ (irr hn) hV hm1 h2.1 h
  obtain ⟨f, f1, f2, f3, -, -, -⟩ := criterion hF (VS := VS cs χ m) (H := Ht cs χ hn H m) hsub
    ⟨(simpleRoot ⟨0, hn⟩, 0), fun h => by
      have := DFunLike.congr_fun (congrArg Prod.fst h) ⟨0, hn⟩
      simp [simpleRoot] at this⟩
    hHpos (fun L hL hs => tight_mem cs χ hn hm hV H hH' (hgap L (lows cs χ hn hm hV H hH' hL)) hs) hsing
  refine ⟨f, f1, fun S hS hS' k => ?_, f2, fun f' g1 g3 => ?_⟩
  · obtain ⟨a, ha, h1, h2⟩ := ray_of cs χ hn hm hV H hH' S hS hS' k
    rw [← h1, ← h2]; exact f3 a ha
  · funext z
    obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 z trivial
    rw [lin_comb g1 hc c l _ hl fun a ha => cone_ray ha, lin_comb f1 hc c l _ hl fun a ha => cone_ray ha]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨S, h1, h2, k, h3⟩ := fwd a (hsub c hc ha)
    rw [f3 a (hsub c hc ha), Ht_eq cs χ hn H hH' h1 h2 h3, h3, g3 S h1 h2 k]

end Main

/-! ### The statement: the vectors `v_S` in the simple roots -/
section Final
open Finset

/-- `v_S = ∑_(j ∈ S) e_j - (|S| / h) ∑_j e_j`, `h = n + 1`, written in the simple roots `α_i = e_i - e_(i+1)`: the coefficient of
`α_i` is the sum of the first `i` coordinates. The indices are `0, …, n` here, and `1, …, h` in the paper. -/
noncomputable def vS {n : ℕ} (S : Finset (Fin (n + 1))) : Fin n →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => ((S.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i).card : ℝ) - ((i : ℕ) + 1) * S.card / (n + 1)

/-- `ζ ^ k v_S` in `V ⊗ ℂ = V × V`, where `ζ = exp (π i / L)` and `L = m h + 2`. -/
noncomputable def zS {n : ℕ} (m : ℕ) (k : ℤ) (S : Finset (Fin (n + 1))) : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) :=
  rotL (Fin n) (k * (Real.pi / (m * (n + 1) + 2))) (vS S, 0)

variable {n : ℕ}

theorem eq_of_partial {x y : Fin (n + 1) → ℝ} (h : ∀ i : Fin n, ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ i), x j = ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ i), y j)
    (h' : ∑ j, x j = ∑ j, y j) : x = y := by
  have h1 : ∀ k : ℕ, k ≤ n → ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ k), x j = ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ k), y j := by
    intro k hk
    rcases Nat.lt_or_ge k n with h2 | h2
    · exact h ⟨k, h2⟩
    · rw [filter_true_of_mem fun j _ => by omega]; exact h'
  have key : ∀ k : ℕ, ∀ j : Fin (n + 1), (j : ℕ) = k → x j = y j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hj
      have e : univ.filter (fun i : Fin (n + 1) => (i : ℕ) ≤ k) = insert j (univ.filter fun i : Fin (n + 1) => (i : ℕ) < k) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      have h2 := h1 k (by omega)
      rw [e, sum_insert (by simp [hj]), sum_insert (by simp [hj])] at h2
      rw [sum_congr rfl fun i hi => ih _ (mem_filter.1 hi).2 i rfl] at h2
      linarith
  funext j; exact key j j rfl

theorem psi_total (v : Fin n →₀ ℝ) : ∑ j, FUSSFIX.psi n v j = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, sum_add_distrib, ha, hb, add_zero]
  | single k c => rw [FUSSFIX.psi_single]; simp [← mul_sum, sum_sub_distrib, Pi.single_apply]

/-- In the coordinates `α_i = e_i - e_(i+1)` the vector `vS S` is `∑_(j ∈ S) e_j - (|S| / h) ∑_j e_j`. -/
theorem psi_vS (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) : FUSSFIX.psi n (vS S) j = (if j ∈ S then 1 else 0) - (S.card : ℝ) / (n + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine congrFun (eq_of_partial (y := fun j => (if j ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (n + 1)) (fun i => ?_) ?_) j
  · rw [FUSSFIX.psi_sum, sum_sub_distrib, ← sum_filter, sum_const, sum_const, filter_filter]
    have e1 : univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ i ∧ j ∈ S) = S.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i := by ext; simp [and_comm]
    have e2 : (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i).card = (i : ℕ) + 1 := by
      rw [show (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i) = Finset.Iic i.castSucc by ext; simp [Fin.le_def], Fin.card_Iic]; simp
    rw [e1, e2]
    simp only [vS, Finsupp.equivFunOnFinite_symm_apply_apply, nsmul_eq_mul, mul_one]
    push_cast; ring
  · rw [psi_total, sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin]
    simp only [filter_mem_eq_inter, univ_inter, nsmul_eq_mul, mul_one]
    push_cast; field_simp; ring

variable {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (hn : 0 < n)

theorem psi_lz (j p : Fin (n + 1)) : FUSSFIX.psi n (lz cs χ hn (taue cs χ hn j)) p = (if p = j then 1 else 0) - 1 / ((n : ℝ) + 1) := by
  have hn' : ((n : ℝ) + 1) ≠ 0 := by positivity
  set y := FUSSFIX.psi n (lz cs χ hn (taue cs χ hn j)) with hy
  have step : ∀ i : Fin n, y i.castSucc - (if i.castSucc = j then 1 else 0) = y i.succ - (if i.succ = j then 1 else 0) := by
    intro i
    have h1 := FUSSFIX.psi_form i (lz cs χ hn (taue cs χ hn j))
    rw [FUSSFIX.form_lz, ← hy] at h1
    simp only [eq_comm (a := j)] at h1
    split_ifs at h1 ⊢ <;> linarith
  have const : ∀ p : Fin (n + 1), y p - (if p = j then 1 else 0) = y 0 - (if (0 : Fin (n + 1)) = j then 1 else 0) := by
    intro p
    induction p using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← step i, ih]
  have tot : ∑ p, (y p - (if p = j then (1 : ℝ) else 0)) = -1 := by
    rw [sum_sub_distrib, psi_total]; simp
  rw [sum_congr rfl fun p _ => const p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  have := const p
  push_cast at tot
  have h3 : y 0 - (if (0 : Fin (n + 1)) = j then 1 else 0) = -(1 / ((n : ℝ) + 1)) := by field_simp; linarith
  linarith

theorem ws_vS (S : Finset (Fin (n + 1))) : ws cs χ hn (S.map (taue cs χ hn).toEmbedding) = vS S := by
  apply FUSSFIX.psi_inj n
  funext p
  rw [psi_vS]
  unfold ws wS
  rw [sum_map, map_sum, Finset.sum_apply]
  simp only [Equiv.coe_toEmbedding, psi_lz, sum_sub_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
  ring

include cs hn in
theorem fund_vS (i : Fin n) : TWM.fundW (CoxeterMatrix.A n) i = vS (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i) := by
  obtain ⟨χ, -⟩ : ∃ χ : Bicolouring cs, True := by
    obtain ⟨χ, h⟩ := FUSSFIX.colouring_A hn cs 0
    exact ⟨χ, trivial⟩
  have key : ∀ k : ℕ, k < n + 1 → ∑ j ∈ univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ k), lz cs χ hn (taue cs χ hn j) = FUSSFIX.om' n (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [show univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ 0) = {⟨0, h⟩} by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega, sum_singleton, FUSSFIX.lz_tau, FUSSFIX.om'_out (j := _ - 1) (by simp), sub_zero]
    | succ k ih =>
      intro h
      have e : univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ k + 1) = insert ⟨k + 1, h⟩ (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ k) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [e, sum_insert (by simp), ih (by omega), FUSSFIX.lz_tau]
      simp only
      rw [show (((k + 1 : ℕ) : ℤ)) - 1 = k by push_cast; ring, sub_add_cancel]
  rw [← FUSSFIX.om'_nat, ← key i (by omega), ← ws_vS cs χ hn]
  unfold ws wS
  rw [sum_map]; rfl

/-- The orbits of the fundamental weights: `ω_i = v_{1, …, i}`, and `W ω_i` consists of the vectors `v_S` with `|S| = i`.
The node `i` of the paper is the number `i - 1` here. -/
theorem orbits (hn : 0 < n) (i : Fin n) : TWM.fundW (CoxeterMatrix.A n) i = vS (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i) ∧
    {v | ∃ g : W, v = F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW (CoxeterMatrix.A n) i)} = {v | ∃ S : Finset (Fin (n + 1)), S.card = (i : ℕ) + 1 ∧ v = vS S} := by
  obtain ⟨χ, -⟩ : ∃ χ : Bicolouring cs, True := by
    obtain ⟨χ, h⟩ := FUSSFIX.colouring_A hn cs 0
    exact ⟨χ, trivial⟩
  refine ⟨fund_vS cs hn i, ?_⟩
  have hc : (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i).card = (i : ℕ) + 1 := by
    rw [show (univ.filter fun j : Fin (n + 1) => (j : ℕ) ≤ i) = Finset.Iic i.castSucc by ext; simp [Fin.le_def], Fin.card_Iic]; simp
  rw [fund_vS cs hn i, ← ws_vS cs χ hn]
  generalize univ.filter (fun j : Fin (n + 1) => (j : ℕ) ≤ i) = S₀ at *
  have back : ∀ S : Finset (ZMod (n + 1)), S = (S.map (taue cs χ hn).symm.toEmbedding).map (taue cs χ hn).toEmbedding := fun S => by
    ext x; simp
  ext v
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨σ, hσ⟩ := FUSSFIX.perm_of cs χ hn g
    refine ⟨((S₀.map (taue cs χ hn).toEmbedding).image σ).map (taue cs χ hn).symm.toEmbedding, by rw [card_map, card_image_of_injective _ σ.injective, card_map, hc], ?_⟩
    rw [← ws_vS cs χ hn, ← back]
    exact FUSSFIX.act_wS cs χ hn hσ _
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨σ, h1, -⟩ := PathRealization.two_sets (A := S₀.map (taue cs χ hn).toEmbedding) (B := ∅) (S := S.map (taue cs χ hn).toEmbedding) (T := ∅) (by rw [card_map, card_map, hc, hS]) rfl (by simp)
    obtain ⟨w, hw⟩ := FUSSFIX.of_perm cs χ hn σ
    refine ⟨w, ?_⟩
    rw [← ws_vS cs χ hn, ← h1]
    exact (FUSSFIX.act_wS cs χ hn hw _).symm

/-- `lam` is at most `H |S|` at all the vectors `ζ ^ k v_S`. -/
def Bounded (n m : ℕ) (H : ℕ → ℝ) (lam : ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ) : Prop :=
  ∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ univ → ∀ k : ℤ, lam (zS m k S) ≤ H S.card

/-- `(S, k)` is a tight pair of `lam`: `0 < |S| < h`, and `lam` has the prescribed height at `ζ ^ k v_S`. -/
def Tight (n m : ℕ) (H : ℕ → ℝ) (lam : ((Fin n →₀ ℝ) × (Fin n →₀ ℝ)) →ₗ[ℝ] ℝ) (S : Finset (Fin (n + 1))) (k : ℤ) : Prop :=
  0 < S.card ∧ S.card < n + 1 ∧ lam (zS m k S) = H S.card

/-- The condition on the distances of tight pairs, for all bounded linear functions: with `z = |S ∆ T|`, `u = ||S| - |T||`,
`v = min (|S| + |T|) (2 h - |S| - |T|)` and `d` the distance of `k` and `l` modulo `2 L`, `z > u` implies `d ≥ m z + 1`, and
`z < v` implies `d ≤ m z + 1`. -/
def DistanceRule (n m : ℕ) (H : ℕ → ℝ) : Prop :=
  ∀ lam, Bounded n m H lam → ∀ (S T : Finset (Fin (n + 1))) (k l : ℤ), Tight n m H lam S k → Tight n m H lam T l → zS m k S ≠ zS m l T →
    ∀ d, IsDist (m * (n + 1) + 2) k l d →
      (((symmDiff S T).card : ℤ) > |(S.card : ℤ) - T.card| → d ≥ (m : ℤ) * (symmDiff S T).card + 1) ∧
      (((symmDiff S T).card : ℤ) < min ((S.card : ℤ) + T.card) (2 * (n + 1) - S.card - T.card) → d ≤ (m : ℤ) * (symmDiff S T).card + 1)

/-- **The distance test for a path of simple edges.** -/
theorem distance_test (n : ℕ) (hn : 1 ≤ n) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m)
    (H : ℕ → ℝ) (hpos : ∀ i, 1 ≤ i → i < n + 1 → 0 < H i) (hsym : ∀ i, 1 ≤ i → i < n + 1 → H i = H (n + 1 - i)) (hd : DistanceRule n m H)
    (Φ : Finset (Finset (Cop Bool (FUSS.FussVtx (Fin n))))) (hΦ : IsClusterFan cs χ m Φ) :
    ∃ f : (Fin n →₀ ℝ) × (Fin n →₀ ℝ) → ℝ,
      (LinearOnFan (rays χ m) Φ f ∧ ∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → ∀ k : ℤ, f (zS m k S) = H S.card) ∧
      (∀ f', LinearOnFan (rays χ m) Φ f' → (∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → ∀ k : ℤ, f' (zS m k S) = H S.card) → f' = f) ∧
      StrictlyConvexOnFan (rays χ m) Φ f := by
  obtain ⟨vt, hV, rfl⟩ := hΦ
  let τ := (taue cs χ hn).toEmbedding
  have back : ∀ S : Finset (ZMod (n + 1)), ∃ S' : Finset (Fin (n + 1)), S = S'.map τ := fun S => ⟨S.map (taue cs χ hn).symm.toEmbedding, by
    ext x; simp [τ]⟩
  have vec : ∀ (S : Finset (Fin (n + 1))) (k : ℤ), rotL (Fin n) (ag n m k) (ws cs χ hn (S.map τ), 0) = zS m k S := fun S k => by
    rw [ws_vS]; rfl
  have ne1 : ∀ S : Finset (Fin (n + 1)), S.Nonempty → S ≠ univ → 0 < S.card ∧ S.card < n + 1 := fun S h1 h2 =>
    ⟨card_pos.2 h1, by have := card_lt_card (ssubset_univ_iff.2 h2); rwa [card_univ, Fintype.card_fin] at this⟩
  have ne2 : ∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → S.Nonempty ∧ S ≠ univ := fun S h1 h2 =>
    ⟨card_pos.1 h1, fun e => by rw [e, card_univ, Fintype.card_fin] at h2; omega⟩
  have mapne : ∀ S : Finset (Fin (n + 1)), (S.map τ).Nonempty → S.map τ ≠ univ → 0 < S.card ∧ S.card < n + 1 := fun S h1 h2 =>
    ne1 S (map_nonempty.1 h1) fun e => h2 (by rw [e]; exact map_univ_equiv _)
  have mapne' : ∀ S : Finset (Fin (n + 1)), 0 < S.card → S.card < n + 1 → (S.map τ).Nonempty ∧ S.map τ ≠ univ := fun S h1 h2 =>
    ⟨map_nonempty.2 (card_pos.1 h1), ne_univ_of_card (by rw [card_map]; omega)⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := test cs χ hn hm hV H (fun i h1 h2 => hpos i h1 (by omega)) (fun i h1 h2 => (hsym i h1 (by omega)).symm) (by
    intro L hL S T hS hS' hT hT' k l h1 h2 hne d hdist
    obtain ⟨S, rfl⟩ := back S
    obtain ⟨T, rfl⟩ := back T
    rw [vec] at h1 h2 hne
    rw [vec] at hne
    rw [card_map] at h1 h2
    have sd : symmDiff (S.map τ) (T.map τ) = (symmDiff S T).map τ := by
      ext x; simp [τ, mem_symmDiff, mem_map_equiv]
    rw [sd, card_map, card_map, card_map]
    exact hd L (fun S hS hS' k => by
      obtain ⟨q1, q2⟩ := mapne' S (ne1 S hS hS').1 (ne1 S hS hS').2
      have := hL _ q1 q2 k
      rwa [vec, card_map] at this) S T k l ⟨(mapne S hS hS').1, (mapne S hS hS').2, h1⟩ ⟨(mapne T hT hT').1, (mapne T hT hT').2, h2⟩ hne d hdist)
  refine ⟨f, ⟨f1, fun S h1 h2 k => ?_⟩, fun f' g1 g2 => f4 f' g1 fun S hS hS' k => ?_, f3⟩
  · have := f2 _ (mapne' S h1 h2).1 (mapne' S h1 h2).2 k
    rwa [vec, card_map] at this
  · obtain ⟨S, rfl⟩ := back S
    rw [vec, card_map]
    exact g2 S (mapne S hS hS').1 (mapne S hS hS').2 k

/-- The rays of the fan: the chosen vectors on the rays are precisely the vectors `ζ ^ k v_S` with `0 < |S| < h`. -/
theorem ray_vectors (n : ℕ) (hn : 1 ≤ n) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m)
    (Φ : Finset (Finset (Cop Bool (FUSS.FussVtx (Fin n))))) (hΦ : IsClusterFan cs χ m Φ) :
    {z | ∃ a, {a} ∈ Φ ∧ z = rays χ m a} = {z | ∃ (S : Finset (Fin (n + 1))) (k : ℤ), 0 < S.card ∧ S.card < n + 1 ∧ z = zS m k S} := by
  obtain ⟨vt, hV, rfl⟩ := hΦ
  let τ := (taue cs χ hn).toEmbedding
  have vec : ∀ (S : Finset (Fin (n + 1))) (k : ℤ), rotL (Fin n) (ag n m k) (ws cs χ hn (S.map τ), 0) = zS m k S := fun S k => by
    rw [ws_vS]; rfl
  ext z
  constructor
  · rintro ⟨⟨c, v⟩, ha, rfl⟩
    have hv : v ∈ verts (P1OF.cpfL cs χ m) := by
      obtain ⟨A, A', ⟨h1, h2, -⟩, h3⟩ := (FUSSFAN.mem_Xi cs χ).1 ha
      rcases FUSSFAN.mem_cc.1 (h3 (mem_singleton_self _)) with ⟨-, h⟩ | ⟨-, h⟩
      · exact FUSSFAN.fa_vert cs χ (irr hn) hV (by omega) h1.1 h
      · exact FUSSFAN.fa_vert cs χ (irr hn) hV (by omega) h2.1 h
    obtain ⟨x, S, h, -⟩ := Is_win cs χ hn hm hV hv 0
    have hS := card_bd (card_pp h.2.1).1 (card_pp h.2.1).2
    have e : S = (S.map (taue cs χ hn).symm.toEmbedding).map τ := by ext x; simp [τ]
    refine ⟨S.map (taue cs χ hn).symm.toEmbedding, m * x.1 + (if c then 1 else 0), by rw [card_map]; omega, by rw [card_map]; omega, ?_⟩
    rw [← vec, ← e]
    exact Is_ray cs χ hn hV h c
  · rintro ⟨S, k, h1, h2, rfl⟩
    obtain ⟨⟨c, v⟩, ha, h3, -⟩ := ray_of cs χ hn hm hV (fun _ => 1) (fun _ _ _ => rfl) (S.map τ) (map_nonempty.2 (card_pos.1 h1)) (ne_univ_of_card (by rw [card_map]; omega)) k
    refine ⟨⟨c, v⟩, ?_, by rw [h3, vec]⟩
    obtain ⟨x, S', h, -⟩ := Is_win cs χ hn hm hV ((mem_VS cs χ).1 ha) 0
    have := (FUSSFAN.halves cs χ (irr hn) hV (by omega) c {v}).2 (Is_face cs χ hn hm hV h)
    rwa [Finset.image_singleton] at this

/-- There is a fan as in the test, for each path, each colouring and each level at least two. -/
theorem fan_exists (n : ℕ) (hn : 1 ≤ n) (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
    ∃ Φ, IsClusterFan cs χ m Φ := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs (irr hn) χ (show 1 ≤ m by omega)
  exact ⟨_, vt, hV, rfl⟩

end Final
end Distance
end UniformBC
#print axioms UniformBC.Distance.distance_test
#print axioms UniformBC.Distance.ray_vectors
#print axioms UniformBC.Distance.orbits
#print axioms UniformBC.Distance.psi_vS
#print axioms UniformBC.Distance.dist_unique
#print axioms UniformBC.Distance.fan_exists
