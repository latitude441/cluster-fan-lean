/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fussarm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- The numbers of statements in the comments of this file are those of an earlier version of the text, before it was divided into two papers.
`ClusterFan/CORRESPONDENCE.md` gives the present numbers. -/

set_option linter.all false

/-! The lemmas on the row of the Perron vector and on the numbers `B_j`, `P_j`, and the proposition on the test vector, for all `m ≥ 1`. -/

namespace FANMONE

open F1 F16 FUSSPL FUSSARM
open FANTRUNC (ip)

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

/-- **Lemma 4.5 of the geometry paper**, for all `m ≥ 1`.

Statement. `ξ` is a positive eigenvector of `Γ`, `i ∈ I_(t-1)`, and `X`, `b` are the set `X_i` and its numbers. (1) `∑_j N_ij ξ_j = (2 - λ) ξ_i + ∑_(x ∈ X) q_x ξ_x (1 - cos(θ_x - k_x ψ)) ≥ (2 - λ) ξ_i`.
(2) If `g ≥ 0`, `y_j ≥ ξ_j` for all `j`, and `y_j ≥ (1 + g) ξ_j` if there is a place `(t_x, j)` in `X_i`, then `∑_j N_ij y_j ≥ (2 - λ + 2 g sin θ sin ψ) ξ_i`. (3) If `h` is even and `ξ_j ≤ ξ_i` for all `j` with
`α_j ∈ W α_i`, then `k_x = h/2` for all `x ∈ X_i`.

Hand proof. A complex multiple `M` of `Λ` has `M(l_x) = ξ_x e^(iψ(t_x - t))`. Apply `M` to `u - u' = ∑ b_x l_x` and take imaginary parts: `2 sin ψ ξ_i = ∑ b_x ξ_x sin(k_x ψ)`. Apply `M` to
`v = ∑ p_ij l_(t,j)` and take real parts: `2 cos θ cos ψ ξ_i = ∑ p_ij ξ_j + sin θ ∑ b_x ξ_x cot θ_x cos(k_x ψ)`. Multiply the first equation by `sin θ` and add the second one; with `sin θ b_x = q_x sin θ_x` this is (1).
(2): the first equation gives `∑ b_x ξ_x ≥ 2 sin ψ ξ_i`; as `p_ij ≥ 0` and `q_x ≥ sin θ b_x`, `∑ N_ij (y_j - ξ_j) ≥ ∑ q_x g ξ_x ≥ 2 g sin θ sin ψ ξ_i`; add (1). (3): for the latest `a ∈ X_i` the reflection in `d_a` maps
`d = d_(t+1,i)` to `d + b_a d_a`; so `|M(d) + b_a M(d_a)| ≤ |M(d)|`, the angle `(k_a + 1) ψ` between `M(d)` and `M(d_a)` is larger than `π/2`, and `k_a ≥ h/2`; the involution of `X_i` gives the other half.
The proof uses only `h θ + 2 φ = π` and `θ, φ > 0`. So it needs no condition on `m` except `m ≥ 1`.

Fidelity. This is the printed lemma, which is for `m ≥ 1`; the definitions `Car`, `IsNM`, `qx`, `tx`, `la`, `th`, `ps` are those of the theorem for `m ≥ 2`. For `m = 1`:
`θ = φ = π/(h+2)`. No bound on the rank or on `h`. `α_j ∈ W α_i` is stated with half of the roots (`simpleRoot`), which is the same condition. -/
def L1139 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ξ, IsXi M ξ → ∀ (t : ℤ) (i : B), IsPl χ (t - 1, i) → ∀ X b, Car χ t i X b →
      (∀ m : ℕ, 1 ≤ m → ∀ N, IsNM χ m N →
        (∑ j, N i j * ξ j = (2 - la χ.order m) * ξ i + ∑ x ∈ X, qx χ.order m t b x * ξ x.2 * (1 - Real.cos (tx χ.order m t x - ((t - x.1 : ℤ) : ℝ) * ps χ.order)) ∧
          (2 - la χ.order m) * ξ i ≤ ∑ j, N i j * ξ j) ∧
        ∀ (g : ℝ) (y : B → ℝ), 0 ≤ g → (∀ j, ξ j ≤ y j) → (∀ j, (∃ x ∈ X, x.2 = j) → (1 + g) * ξ j ≤ y j) →
          (2 - la χ.order m + 2 * g * Real.sin (th χ.order m) * Real.sin (ps χ.order)) * ξ i ≤ ∑ j, N i j * y j) ∧
      (Even χ.order → (∀ j, (∃ w : W, F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i) = simpleRoot j) → ξ j ≤ ξ i) → ∀ x ∈ X, 2 * (t - x.1) = χ.order)

/-- **Lemma 4.8 of the geometry paper**, for all `m ≥ 1`.

Statement. `h ≥ 2`, `m ≥ 1`. (1) `B_0 = 0`, `B_j > 0` for `1 ≤ j ≤ h/2`, and `T_(k-1) B_(k+1) + T_(k+1) B_(k-1) + 2 sin θ B_1 = 2 T_k B_k` for `k ≥ 1`. (2) `P_(h-j) = P_j` for `0 ≤ j ≤ h`, `P_0 = 0`, `P_j > 0` for
`1 ≤ j ≤ h - 1`; **if `h ≥ 5`, and `h ≥ 6` for `m = 1`**, then `T_(k-1) P_(k+1) + T_(k+1) P_(k-1) + 2 sin θ P_1 > 2 T_k P_k` for `k ≥ 1`. (3) The bound is sharp: for `m = 1` and `2 ≤ h ≤ 5` the strict inequality of (2) is
reversed for each `k ≥ 1`.

Hand proof. For `H_j = c sin(jθ) + c' j cos(jθ + φ)` the difference of the two sides of the recursion is `2 sin θ (c sin θ (1 - cos φ) - c' (cos θ - cos(θ + φ)))`, for each `k`. For `B_j` it is `0`. For `P_j` it is
`4 sin θ sin²(φ/2) ((h/2 - 1) sin θ - sin(θ + φ))`. For `m ≥ 2` we have `φ ≤ θ/2`, so `sin(θ + φ) < (3/2) sin θ ≤ (h/2 - 1) sin θ` for `h ≥ 5`. For `m = 1` we have `φ = θ` and `sin(θ + φ) = 2 sin θ cos θ`; so the difference has the sign
of `h/2 - 1 - 2 cos θ`. It is positive for `h ≥ 6`, because `2 cos θ < 2`. For `h ≤ 4` we have `h/2 - 1 ≤ 1 < √2 ≤ 2 cos θ`, and for `h = 5` we have `3/2 < √3 ≤ 2 cos(π/7)`; so it is negative. The symmetry follows from
`(h - j) θ = π - 2φ - jθ`, and the positive signs from `0 < jθ + φ ≤ π/2` for `1 ≤ j ≤ h/2`.

Fidelity. Parts (1) and (2) are the printed lemma, for `m ≥ 1`, with its condition `h ≥ 6` for `m = 1`. Part (3) shows that this condition cannot be left out; the print
says it in the text after the lemma and in its proof. `T_k`, `B_j`, `P_j`, `θ`, `φ` are the definitions of the theorem for `m ≥ 2`. -/
def L1142 : Prop :=
  ∀ h m : ℕ, 2 ≤ h → 1 ≤ m →
    (Bj h m 0 = 0 ∧ (∀ j, 1 ≤ j → 2 * j ≤ h → 0 < Bj h m j) ∧
      ∀ k : ℕ, 1 ≤ k → T h m (k - 1) * Bj h m (k + 1) + T h m (k + 1) * Bj h m (k - 1) + 2 * Real.sin (th h m) * Bj h m 1 = 2 * T h m k * Bj h m k) ∧
    ((∀ j, j ≤ h → Pj h m (h - j) = Pj h m j) ∧ Pj h m 0 = 0 ∧ (∀ j, 1 ≤ j → j ≤ h - 1 → 0 < Pj h m j) ∧
      (5 ≤ h → (m = 1 → 6 ≤ h) → ∀ k : ℕ, 1 ≤ k →
        2 * T h m k * Pj h m k < T h m (k - 1) * Pj h m (k + 1) + T h m (k + 1) * Pj h m (k - 1) + 2 * Real.sin (th h m) * Pj h m 1)) ∧
    (m = 1 → h ≤ 5 → ∀ k : ℕ, 1 ≤ k →
      T h m (k - 1) * Pj h m (k + 1) + T h m (k + 1) * Pj h m (k - 1) + 2 * Real.sin (th h m) * Pj h m 1 < 2 * T h m k * Pj h m k)

/-- **Proposition 4.10 of the geometry paper**, for all `m ≥ 1`.

Statement. `n ≥ 3`; `W` has more than `10` reflections if `m = 1`, and `h > 4` if `m ≥ 2`. Then there are numbers `y_i > 0`, `i ∈ I`, with `∑_j N_ij y_j ≥ 2 y_i` for all `i`, and with a strict inequality for at least one `i`.

Hand proof. Let `m ≥ 2`: this is the printed proof (the vector of the `P_k` on a path; the vector of the `B_k` on the arms if there is a big node). Let `m = 1`, so `θ =
φ`. If no node is big, the diagram is a path with `n = h - 1` nodes, and `n h > 20` gives `h ≥ 6`; the vector `y_k = P_k` has the strict inequality in each row, by Lemma
4.8 (2). If some node is big, put `y_b = ξ_b` at the big nodes, `y_(e_k) = ξ_b B_k/B_(r+1)` on the arms, and `y_i = (1 - ε) ξ_i`, with a number `0 ≤ ε ≤ 1` that depends
on `h`, at the nodes that are not big and have an edge that is not simple. The rows of the arm nodes give `2 y`, by Lemma 4.7 (2) and Lemma 4.8 (1). For a node `i` of the
third kind, with the big neighbour `b`, the loss is `λ ξ_i`, and it is at most the gain `ε N_ib ξ_b`. At a big node `b` the loss is `λ ξ_b` and a part with the factor `ε`
from a neighbour of the third kind; the gain is `cos θ (B_r/B_(r+1) - U_r/U_(r+1)) ξ_b` for each arm that ends at `b`. If all edges of `b` are simple, there are at least
three arms. If `b` has a neighbour of the third kind, there is one arm; `h = 6` is then the case `n = 3` with `9` reflections, which is excluded, and for `h ≥ 8` the
numerical estimates of the angles show that the gain is larger than the loss. If `b` has an edge that is not simple to a big node, then `h ≥ 8`, and the gain of one arm
is enough. So all rows give at least `2 y`, and the row of a big node gives more. This vector is `≥ 0`. All entries of `N` are `≥ 0`, and `N_ij > 0` on the edges of the
connected diagram. If some `y_i` is `0`, replace `y` by `y + N y`. The new difference is `(N y - 2 y) + N (N y - 2 y)`, so the inequalities stay, one of them is strict,
and the number of the zeros gets smaller. After at most `n` steps `y` is positive.

Fidelity. The print has `m ≥ 1` and asks for the existence of such numbers. The conditions are the printed ones, `h > 4` for `m ≥ 2` and "more than 10 reflections" for `m
= 1`; the number of the reflections is `n h/2`. The statement does not say which vector it is. For `m = 1` the vector of this proof is not the vector of the printed proof
at the leaves. -/
def P1144 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, 3 ≤ Fintype.card B →
    ∀ m : ℕ, 1 ≤ m → (m = 1 → 10 < Nat.card {t : W // cs.IsReflection t}) → (2 ≤ m → 4 < χ.order) →
      ∀ N, IsNM χ m N → ∃ y : B → ℝ, (∀ i, 0 < y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ ∃ i, 2 * y i < ∑ j, N i j * y j

/-- The three statements. -/
def UNIT_FANMONE : Prop := L1139 ∧ L1142 ∧ P1144

end FANMONE

namespace FANMONE

open FANTRUNC (ip)
open F1 F16 F74 VIII93U FUSSARM
open FANPOLY (bit)

theorem proof_L1139 : L1139 := by
  intro B W _ _ M _ _ cs hM χ ξ hξ t i hp X b C
  have hω := om_wt cs
  refine ⟨fun m hm N hN => ?_, ((FUSSARM.proof_L1139 B W M cs hM χ ξ hξ t i hp X b C).2)⟩
  obtain ⟨k, s, Y, h1, h2, h3, h4, rfl, D⟩ := down cs χ hM hp C
  have he := xi_eig cs χ hM hξ
  have P := par (h := χ.order) hm
  have row : ∀ y : B → ℝ, ∑ j, N i j * y j = ∑ j, FUSSNP.entM cs χ (th χ.order m) (ph χ.order m) (om M) (s + 1) Y (fun y => b (em k y)) i j * y j := fun y =>
    Finset.sum_congr rfl fun j _ => by rw [nm_row cs χ hM hm hN h1 h2 h3 h4 D j]
  have e0 : 2 - la χ.order m = 2 * Real.cos (th χ.order m) * Real.cos (Real.pi / χ.order) + 2 * Real.sin (th χ.order m) * Real.sin (Real.pi / χ.order) := by
    unfold la ps; rw [Real.cos_sub]; ring
  refine ⟨⟨?_, ?_⟩, fun g y g0 hy hg => ?_⟩
  · rw [row, FUSSNP.row_perron P hω hM hξ.1 he D h2 h3 h4, e0, Finset.sum_image (em_inj k).injOn]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [qx_em h1, tx_em h1]
    have : ((t - (em k y).1 : ℤ) : ℝ) = (s : ℝ) + 1 - y.1 := by
      have : t - (em k y).1 = (s : ℤ) + 1 - y.1 := by show t - ((y.1 : ℤ) - 2 * k) = _; omega
      rw [this]; push_cast; ring
    rw [this]; rfl
  · have := FUSSNP.gain_row hω hM P hξ.1 he D h2 h3 h4 (y := ξ) (fun j => le_rfl) (G := 0) le_rfl (fun x _ => by rw [add_zero, one_mul])
    rw [mul_zero, add_zero] at this
    rw [row, la_eq]; exact this
  · have := FUSSNP.gain_row hω hM P hξ.1 he D h2 h3 h4 hy g0 fun x hx => hg x.2 ⟨em k x, Finset.mem_image_of_mem _ hx, rfl⟩
    rw [row, la_eq]
    refine le_trans (le_of_eq ?_) this
    unfold ps; ring

/-- for `m = 1` the two angles are equal -/
theorem ph_one (h : ℕ) : ph h 1 = th h 1 := by rw [th_eq]; push_cast; ring

/-- the sign of the surplus of the recursion of `P_j` for `m = 1` -/
theorem surplus (h : ℕ) (hh : 2 ≤ h) : ∃ c : ℝ, 0 < c ∧ Real.sin (th h 1) > 0 ∧
    4 * Real.sin (th h 1) * Real.sin (ph h 1 / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin (th h 1) - Real.sin (th h 1 + ph h 1)) = c * ((h : ℝ) / 2 - 1 - 2 * Real.cos (th h 1)) := by
  have P := par (h := h) (le_refl 1)
  have hπ := Real.pi_pos
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hmu := mul_le_mul_of_nonneg_right h2 P.mu.le
  have a1 := P.sum; have a2 := P.mu; have a3 := P.ph
  have s1 : 0 < Real.sin (th h 1) := Real.sin_pos_of_pos_of_lt_pi a2 (by linarith)
  have s2 : 0 < Real.sin (ph h 1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨4 * Real.sin (th h 1) ^ 2 * Real.sin (ph h 1 / 2) ^ 2, by positivity, s1, ?_⟩
  have e : Real.sin (th h 1 + ph h 1) = 2 * Real.sin (th h 1) * Real.cos (th h 1) := by rw [ph_one, ← two_mul, Real.sin_two_mul]
  rw [e]; ring

theorem surplus_pos (h : ℕ) (hh : 6 ≤ h) : 0 < 4 * Real.sin (th h 1) * Real.sin (ph h 1 / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin (th h 1) - Real.sin (th h 1 + ph h 1)) := by
  obtain ⟨c, c0, s0, e⟩ := surplus h (by omega)
  rw [e]
  have h6 : (6 : ℝ) ≤ h := by exact_mod_cast hh
  have : Real.cos (th h 1) < 1 := by nlinarith [Real.sin_sq_add_cos_sq (th h 1)]
  exact mul_pos c0 (by linarith)

theorem surplus_neg (h : ℕ) (h2 : 2 ≤ h) (h5 : h ≤ 5) : 4 * Real.sin (th h 1) * Real.sin (ph h 1 / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin (th h 1) - Real.sin (th h 1 + ph h 1)) < 0 := by
  obtain ⟨c, c0, -, e⟩ := surplus h h2
  rw [e]
  have hπ := Real.pi_pos
  have t : th h 1 = Real.pi / ((h : ℝ) + 2) := by unfold th; push_cast; ring_nf
  have t0 : 0 ≤ th h 1 := (par (h := h) (le_refl 1)).mu.le
  refine mul_neg_of_pos_of_neg c0 ?_
  rcases (by omega : h ≤ 4 ∨ h = 5) with h4 | rfl
  · have a1 : (2 : ℝ) ≤ h := by exact_mod_cast h2
    have a2 : (h : ℝ) ≤ 4 := by exact_mod_cast h4
    have a3 : th h 1 ≤ Real.pi / 4 := by rw [t]; exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by linarith)
    have a4 := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) a3
    rw [Real.cos_pi_div_four] at a4
    have a5 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have a3 : th 5 1 ≤ Real.pi / 6 := by rw [t]; exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by norm_num)
    have a4 := Real.cos_le_cos_of_nonneg_of_le_pi t0 (by linarith) a3
    rw [Real.cos_pi_div_six] at a4
    have a5 : (1.7 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    push_cast
    linarith

theorem proof_L1142 : L1142 := by
  intro h m hh hm
  have P := par (h := h) hm
  have hπ := Real.pi_pos
  have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hmu := mul_le_mul_of_nonneg_right h2 P.mu.le
  have := P.sum; have := P.mu; have := P.ph
  have e1 : ∀ k : ℕ, T h m (((k + 1 : ℕ) : ℤ) - 1) = Real.sin ((k : ℝ) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  have e2 : ∀ k : ℕ, T h m (((k + 1 : ℕ) : ℤ) + 1) = Real.sin (((k : ℝ) + 2) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  have e3 : ∀ k : ℕ, T h m ((k + 1 : ℕ) : ℤ) = Real.sin (((k : ℝ) + 1) * th h m + ph h m) := fun k => by unfold T; push_cast; ring_nf
  refine ⟨⟨by unfold Bj; simp, fun j h1 h3 => ?_, fun k hk => ?_⟩, ⟨fun j hj => ?_, by unfold Pj; simp, fun j h1 h3 => ?_, fun h5 h6 k hk => ?_⟩, fun h1 h5 k hk => ?_⟩
  · rw [Bj_eq]
    refine FUSSNP.gs_pos P (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (mul_pos ?_ ?_).le h1 h3
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e1, e2, e3, Bj_eq, Bj_eq, Bj_eq, Bj_eq, Nat.add_sub_cancel]
    exact FUSSNP.ar_rec _ _ k
  · rw [Pj_eq, Pj_eq]; exact FUSSNP.pk_symm P hj
  · rw [Pj_eq]; exact FUSSNP.pk_pos P hh h1 (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [e1, e2, e3, Pj_eq, Pj_eq, Pj_eq, Pj_eq, Nat.add_sub_cancel]
    have a := FUSSNP.pk_rec h (th h m) (ph h m) k
    have b : 0 < 4 * Real.sin (th h m) * Real.sin (ph h m / 2) ^ 2 * (((h : ℝ) / 2 - 1) * Real.sin (th h m) - Real.sin (th h m + ph h m)) := by
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · exact surplus_pos h (h6 rfl)
      · exact FUSSNP.pk_gain P (two_ph hm2) h5
    rw [show k + 1 + 1 = k + 2 from rfl]
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst h1
    rw [e1, e2, e3, Pj_eq, Pj_eq, Pj_eq, Pj_eq, Nat.add_sub_cancel]
    have a := FUSSNP.pk_rec h (th h 1) (ph h 1) k
    have b := surplus_neg h hh h5
    rw [show k + 1 + 1 = k + 2 from rfl]
    linarith

section Vec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
variable (hM : IsIrreducible M)

include hM in
/-- for `m = 1` the matrix `N` is the matrix of the fan of `W` -/
theorem fan_of_nm {N : Matrix B B ℝ} (hN : IsNM χ 1 N) : FANRHO.IsFanMatrix cs χ (om M) N := by
  have hA := (nm_iff cs χ hM le_rfl).1 hN
  have e1 : th χ.order 1 = ang χ := by unfold th ang; push_cast; ring_nf
  have e2 : ph χ.order 1 = ang χ := by rw [ph_one, e1]
  rw [e1, e2] at hA
  intro i t h1 h2
  obtain ⟨X, b, C, h⟩ := hA i t h1 h2
  refine ⟨X, b, C, fun j => ?_⟩
  rw [h j]
  have e : ∀ x : ℕ × B, FUSSNP.tu (ang χ) (ang χ) t x = FANRHO.ta χ t x := fun x => by unfold FUSSNP.tu FANRHO.ta; ring
  unfold FUSSNP.entM FANRHO.ent
  simp only [e]

theorem proof_P1144 : P1144 := by
  intro B W _ _ M _ _ cs hM χ hc m hm h10 h4 N hN
  rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
  swap
  · exact FUSSARM.proof_P1144 B W M cs hM χ hc (h4 hm2) m hm2 N hN
  have hω := om_wt cs
  have hF := fan_of_nm cs χ hM hN
  obtain ⟨h0, hE⟩ := nm_adj cs χ hM hm hN
  have h2 := FANRHO.ord_two cs χ hω hM
  obtain ⟨v, hv, he⟩ := perron cs χ hM
  obtain ⟨st, hs1, hs2⟩ := FANRHO.star_ex cs χ hω hM
  have G := FANRAD.mkDg cs hM hc h2 hv he
  have F := FANRAD.mkNf hω hM hF hv he hs1 hs2 h0
  have hθ := ang_mul χ
  have hψ : (χ.order : ℝ) * (Real.pi / χ.order) = Real.pi := by
    have : (χ.order : ℝ) ≠ 0 := by exact_mod_cast (by omega : χ.order ≠ 0)
    field_simp
  have h20 : 20 < Fintype.card B * χ.order := by have := FANRAD.refl_count cs χ hM; have := h10 rfl; omega
  obtain ⟨y, b, y0, hy, hb⟩ : ∃ (y : B → ℝ) (b : B), (∀ i, 0 ≤ y i) ∧ (∀ i, 2 * y i ≤ ∑ j, N i j * y j) ∧ 2 * y b < ∑ j, N b j * y j := by
    by_cases hB : ∃ b, FANRAD.Big M b
    · exact FANRAD.big_case G F h2 hθ hψ hB h20
    · exact FANRAD.path_case G F h2 hθ hψ (fun b hb => hB ⟨b, hb⟩) h20
  exact make_pos h0 hM.2 hE _ y le_rfl y0 hy ⟨b, hb⟩

end Vec

theorem unitProof_FANMONE : UNIT_FANMONE := ⟨proof_L1139, proof_L1142, proof_P1144⟩

end FANMONE
