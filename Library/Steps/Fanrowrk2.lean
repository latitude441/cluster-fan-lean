/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Fanrowcert

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.all false

namespace FANROWRK2

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO FANROWCERT Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- The number `p(m)`: `2 cos(π/(m+2)) cos(π/m)` for `m` even and `2 (cos(π/(m+2)) + cos(π/m) - 1)` for `m` odd. -/
noncomputable def pm (m : ℕ) : ℝ :=
  if Even m then 2 * Real.cos (Real.pi / ((m : ℝ) + 2)) * Real.cos (Real.pi / m) else 2 * (Real.cos (Real.pi / ((m : ℝ) + 2)) + Real.cos (Real.pi / m) - 1)

/-- a finite irreducible Coxeter group with two nodes and the label `m` of the edge, with any two-colouring `χ`. -/
def UNIT_FANROWRK2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 →
    ∀ m : ℕ, (∀ i j : B, i ≠ j → M i j = m) → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ N : Matrix B B ℝ, IsFanMatrix cs χ ω N →

      (3 ≤ m ∧ χ.order = m) ∧
      (∀ (x b : ℕ × B) (δ : ℕ), O1Pair cs χ ω x b δ ↔ bit χ x.2 = x.1 % 2 ∧ bit χ b.2 = b.1 % 2 ∧ b.1 = x.1 + δ ∧ 3 ≤ δ ∧ δ + 1 ≤ m) ∧
      IsHeight cs ω N (fun _ => 1) ∧
      -- (1) Corollary 6b: `p_12 = p_21 = p(m)`, the second form of `p(m)` for `m` odd, and `p(m) > 1` for `m ≥ 4`
      (∀ P, IsRowMatrix cs χ ω P → ∀ i j, i ≠ j → P i j = pm m) ∧
      (Odd m → pm m = 2 * Real.cos (Real.pi / ((m : ℝ) + 2)) * Real.cos (Real.pi / m) -
        4 * Real.sin (Real.pi / ((m : ℝ) + 2)) * Real.tan (Real.pi / ((m : ℝ) + 2) / 2) * Real.sin (Real.pi / m / 2) ^ 2) ∧
      (4 ≤ m → 1 < pm m) ∧

      (∀ x b : ℕ × B, O1Pair cs χ ω x b 3 → Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0) ∧ Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)) ∧

      ∀ (x b : ℕ × B) (δ : ℕ), O1Pair cs χ ω x b δ →
        (Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0) ↔ 4 * Real.cos (Real.pi / δ) ^ 2 ≤ pm m ^ 2) ∧
        (4 * Real.cos (Real.pi / δ) ^ 2 ≤ pm m ^ 2 → Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0))

end FANROWRK2

namespace FANROWRK2

open F1 F16 F74 F76 FANZETA FANREAL FANPOLY VIII93U FANRHO FANROWCERT Matrix

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section PartE
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

open FANPERRON (Gam)

/-! ## Rank two -/

section Rk
variable (hc : Fintype.card B = 2) {m : ℕ} (hm : ∀ i j : B, i ≠ j → M i j = m)

include hM hc hm in
/-- in rank two there is one place at each time -/
theorem nodes : 3 ≤ m ∧ ∃ a : ℕ → B, (∀ q, bit χ (a q) = q % 2) ∧ (∀ q l, bit χ l = q % 2 → l = a q) := by
  classical
  obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 (show (Finset.univ : Finset B).card = 2 from hc)
  have two : ∀ l, l = i ∨ l = j := fun l => by have := Finset.mem_univ l; rw [hu] at this; simpa using this
  have adj : M i j ≠ 2 := by
    obtain ⟨w⟩ := hM.2.preconnected i j
    cases w with
    | nil => exact absurd rfl hij
    | @cons _ v _ h _ =>
      obtain ⟨h1, h2⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      obtain rfl : v = j := (two v).resolve_left (Ne.symm h1)
      rcases h2 with h2 | h2
      · exact h2
      · rw [M.symmetric]; exact h2
  have hb := bit_adj χ hij adj
  have h4 := F16.Glue.coxeterMatrix_ne_zero cs i j
  have h5 : M i j ≠ 1 := M.off_diagonal i j hij
  refine ⟨by rw [← hm i j hij]; omega, fun q => if bit χ i = q % 2 then i else j, fun q => ?_, fun q l hl => ?_⟩
  · dsimp only; split_ifs with h <;> omega
  · dsimp only
    rcases two l with rfl | rfl
    · rw [if_pos hl]
    · rw [if_neg (by omega)]

include hM hc hm in
/-- the Coxeter number of `I_2(m)` is `m` -/
theorem order_eq : χ.order = m := by
  classical
  obtain ⟨-, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  have h0 : ∀ q, (Finset.univ.filter fun i => χ.colour i = decide (q % 2 = 1)) = {a q} := fun q => by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [col_iff cs χ l q]
    exact ⟨a2 q l, fun h => h ▸ a1 q⟩
  have h1 : ∀ q, cl cs χ q = cs.simple (a q) := fun q => by
    unfold cl Bicolouring.prod
    exact (Finset.noncommProd_congr (h0 q) (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
  have hne : a 1 ≠ a 0 := fun h => by have h2 := a1 1; have h3 := a1 0; rw [h] at h2; omega
  have e : χ.prod true * χ.prod false = cs.simple (a 1) * cs.simple (a 0) := by rw [← h1 1, ← h1 0]; rfl
  unfold Bicolouring.order
  rw [e, F16.Glue.orderOf_simple_mul_simple, hm _ _ hne]

variable {a : ℕ → B} (a1 : ∀ q, bit χ (a q) = q % 2) (a2 : ∀ q l, bit χ l = q % 2 → l = a q)

include a1 a2 in
theorem a_two (q : ℕ) : a (q + 2) = a q := (a2 q _ (by rw [a1]; omega))

include a1 in
theorem a_ne (q : ℕ) : a q ≠ a (q + 1) := fun h => by have h2 := a1 q; have h3 := a1 (q + 1); rw [h] at h2; omega

include hm a1 a2 in
theorem Gam_rk (q : ℕ) : Gam M (a q) (a (q + 1)) = 2 * Real.cos (Real.pi / m) := by
  rw [Gam_def, if_neg (a_ne a1 q), F16.Glue.geometricForm_simpleRoot_simpleRoot, hm _ _ (a_ne a1 q)]; ring

include hω hm a1 a2 in
theorem mesh_rk (q : ℕ) : lv cs χ ω (q + 2, a (q + 2)) = (2 * Real.cos (Real.pi / m)) • lv cs χ ω (q + 1, a (q + 1)) - lv cs χ ω (q, a q) := by
  have h := mesh hω (cs := cs) (χ := χ) (s := q) (i := a q) (a1 q)
  rw [Finset.sum_eq_single (a (q + 1)), Gam_rk hm a1 a2] at h
  · rw [a_two a1 a2, ← h]; abel
  · intro l _ hl
    have h1 := bit_le χ l
    have h2 := a1 q
    by_cases h3 : bit χ l = q % 2
    · rw [Gam_same (h2.trans h3.symm), zero_smul]
    · exact absurd (a2 (q + 1) l (by omega)) hl
  · intro h; exact absurd (Finset.mem_univ _) h

include hω hm a1 a2 in
/-- the vectors of the places in rank two, by sines -/
theorem sine_rk (q n : ℕ) : Real.sin (Real.pi / m) • lv cs χ ω (q + n, a (q + n)) =
    Real.sin (n * (Real.pi / m)) • lv cs χ ω (q + 1, a (q + 1)) - Real.sin (((n : ℝ) - 1) * (Real.pi / m)) • lv cs χ ω (q, a q) := by
  have key : ∀ n : ℕ, (Real.sin (Real.pi / m) • lv cs χ ω (q + n, a (q + n)) =
      Real.sin (n * (Real.pi / m)) • lv cs χ ω (q + 1, a (q + 1)) - Real.sin (((n : ℝ) - 1) * (Real.pi / m)) • lv cs χ ω (q, a q)) ∧
      Real.sin (Real.pi / m) • lv cs χ ω (q + (n + 1), a (q + (n + 1))) =
      Real.sin (((n + 1 : ℕ) : ℝ) * (Real.pi / m)) • lv cs χ ω (q + 1, a (q + 1)) - Real.sin ((((n + 1 : ℕ) : ℝ) - 1) * (Real.pi / m)) • lv cs χ ω (q, a q) := by
    intro n
    induction n with
    | zero => constructor <;> simp [neg_mul, Real.sin_neg]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      set f := Real.pi / m with hf
      have h1 := mesh_rk hω hm a1 a2 (cs := cs) (χ := χ) (q + n)
      rw [show q + (n + 1 + 1) = q + n + 2 by ring, h1, smul_sub, smul_comm, show q + n + 1 = q + (n + 1) by ring, ih.2, ih.1]
      have e1 : Real.sin (((n + 1 + 1 : ℕ) : ℝ) * f) = 2 * Real.cos f * Real.sin (((n + 1 : ℕ) : ℝ) * f) - Real.sin (n * f) := by
        rw [show ((n + 1 + 1 : ℕ) : ℝ) * f = ((n + 1 : ℕ) : ℝ) * f + f by push_cast; ring, show (n : ℝ) * f = ((n + 1 : ℕ) : ℝ) * f - f by push_cast; ring, Real.sin_add, Real.sin_sub]; ring
      have e2 : Real.sin ((((n + 1 + 1 : ℕ) : ℝ) - 1) * f) = 2 * Real.cos f * Real.sin ((((n + 1 : ℕ) : ℝ) - 1) * f) - Real.sin (((n : ℝ) - 1) * f) := by
        rw [show (((n + 1 + 1 : ℕ) : ℝ) - 1) * f = (((n + 1 : ℕ) : ℝ) - 1) * f + f by push_cast; ring, show ((n : ℝ) - 1) * f = (((n + 1 : ℕ) : ℝ) - 1) * f - f by push_cast; ring,
          Real.sin_add, Real.sin_sub]; ring
      rw [e1, e2]; module
  exact (key n).1

theorem sin_f (h3 : 3 ≤ m) : 0 < Real.sin (Real.pi / m) := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast h3
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith)) (div_lt_self Real.pi_pos (by linarith))

include hω hm a1 a2 in
/-- the products in rank two, forward -/
theorem fwd_rk (q n : ℕ) : Real.sin (Real.pi / m) * ⟪rt cs χ (q, a q), lv cs χ ω (q + n, a (q + n))⟫ = -Real.sin (((n : ℝ) - 1) * (Real.pi / m)) := by
  have h := congrArg (fun v => ⟪rt cs χ (q, a q), v⟫) (sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q n)
  simp only [map_sub, map_smul, smul_eq_mul] at h
  rw [h, next_zero hω (a1 q) (a1 (q + 1)), pr_same cs χ hω, if_pos rfl]; ring

include hω hm a1 a2 in
/-- the products in rank two, backward -/
theorem bwd_rk (q n : ℕ) : Real.sin (Real.pi / m) * ⟪rt cs χ (q + n, a (q + n)), lv cs χ ω (q, a q)⟫ = Real.sin (((n : ℝ) + 1) * (Real.pi / m)) := by
  have h := fwd_rk hω hm a1 a2 (cs := cs) (χ := χ) q (n + 2)
  rw [antisym cs χ hω (p := q + n) (q := q) (a1 _) (a1 _), mul_neg]
  rw [← add_assoc, a_two a1 a2] at h
  rw [h, neg_neg]; congr 1; push_cast; ring

theorem pm_gt {m : ℕ} (h : 4 ≤ m) : 1 < pm m := by
  have h' : (4 : ℝ) ≤ m := by exact_mod_cast h
  have c1 : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / ((m : ℝ) + 2)) := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith)) (by linarith [Real.pi_pos]) (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
  have c2 : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / m) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith)) (by linarith [Real.pi_pos]) (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h')
  have s3 : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold pm
  split_ifs
  · nlinarith
  · linarith

theorem pp_congr {t : ℕ} {X : Finset (ℕ × B)} {b b' : ℕ × B → ℝ} (h : ∀ x ∈ X, b x = b' x) (i j : B) : pp cs χ ω t X b i j = pp cs χ ω t X b' i j := by
  unfold pp; rw [Finset.sum_congr rfl fun x hx => by rw [h x hx]]

variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N)

include hω hM hc hm a1 a2 hP in
/-- **the number `p_12 = p_21 = p(m)`** (Corollary 6b), and the sum of the numbers of a row is less than `2` -/
theorem P_rk {s : ℕ} (hs : m ≤ s + 1) : P (a s) (a (s + 1)) = pm m ∧ pm m + ∑ x ∈ (car cs χ ω (s + 1) (a s)).1, rr χ (s + 1) (car cs χ ω (s + 1) (a s)).2 x < 2 := by
  classical
  have h3 := (nodes (cs := cs) (χ := χ) hM hc hm).1
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have hang : ang χ = Real.pi / ((m : ℝ) + 2) := by unfold ang; rw [ho]
  have hang' : ((m : ℝ) + 2) * ang χ = Real.pi := by rw [hang]; field_simp
  have sf := sin_f h3
  set f := Real.pi / m with hf
  have hff : (m : ℝ) * f = Real.pi := by rw [hf]; field_simp
  have hj : a s ≠ a (s + 1) ∧ M (a s) (a (s + 1)) ≠ 2 := ⟨a_ne a1 s, by rw [hm _ _ (a_ne a1 s)]; omega⟩
  have val : ∀ (X : Finset (ℕ × B)) (b : ℕ × B → ℝ), CarrierAt cs χ ω (s + 1) (a s) X b → P (a s) (a (s + 1)) =
      Real.cos (ang χ) * (2 * Real.cos f) - Real.sin (ang χ) * ∑ x ∈ X, b x * Real.cot (ta χ (s + 1) x) * ⟪rt cs χ (s + 1, a (s + 1)), lv cs χ ω x⟫ := fun X b C => by
    obtain ⟨rfl, e2⟩ := (car_spec hω hM (by omega) (a1 s)).2 X b C
    rw [hP (a s) (s + 1) (by omega) (by rw [a1]; omega) (a (s + 1)), ← pp_congr e2]
    unfold pp
    rw [if_pos hj]
    have := Gam_rk hm a1 a2 s
    rw [Gam_def, if_neg hj.1] at this
    rw [this]
  have val2 : ∀ (X : Finset (ℕ × B)) (b : ℕ × B → ℝ), CarrierAt cs χ ω (s + 1) (a s) X b →
      ∑ x ∈ (car cs χ ω (s + 1) (a s)).1, rr χ (s + 1) (car cs χ ω (s + 1) (a s)).2 x = ∑ x ∈ X, Real.sin (ang χ) * b x / Real.sin (ta χ (s + 1) x) := fun X b C => by
    obtain ⟨rfl, e2⟩ := (car_spec hω hM (by omega) (a1 s)).2 X b C
    exact Finset.sum_congr rfl fun x hx => by unfold rr; rw [e2 x hx]
  have ap := ang_pos χ
  have alt : ang χ < f := by rw [hang, hf]; exact div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  have fpi : f < Real.pi := div_lt_self Real.pi_pos (by linarith)
  rcases Nat.even_or_odd' m with ⟨e, he | he⟩
  · -- `m = 2 e`
    have he' : (m : ℝ) = 2 * e := by exact_mod_cast he
    obtain ⟨q, rfl⟩ : ∃ q, s = q + (e - 1) := ⟨s - (e - 1), by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel] at *
    have e1 := sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q d
    have e2 := sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q (d + 2)
    have hdf : ((d : ℝ) + 1) * f = Real.pi / 2 := by push_cast at he'; rw [he'] at hff; linarith
    have C : CarrierAt cs χ ω (q + d + 1) (a (q + d)) {(q, a q)} (fun _ => 2 * Real.sin f) := by
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy hne _ => ?_, fun x _ => by linarith, ?_⟩
      · rw [Finset.mem_singleton.1 hx]; dsimp only; omega
      · rw [Finset.mem_singleton.1 hx]; exact a1 q
      · exact absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hne
      · rw [Finset.sum_singleton, show q + d + 1 - 1 = q + d from rfl, show q + d + 1 + 1 = q + (d + 2) by ring]
        have e3 : a (q + (d + 2)) = a (q + d) := by rw [← add_assoc]; exact a_two a1 a2 _
        rw [e3] at e2
        refine smul_right_injective _ sf.ne' ?_
        show Real.sin f • _ = Real.sin f • _
        rw [smul_sub, e1, e2]
        have k1 : Real.sin ((d : ℝ) * f) = Real.cos f := by rw [show (d : ℝ) * f = Real.pi / 2 - f by linarith, Real.sin_pi_div_two_sub]
        have k2 : Real.sin (((d + 2 : ℕ) : ℝ) * f) = Real.cos f := by rw [show ((d + 2 : ℕ) : ℝ) * f = f + Real.pi / 2 by push_cast; linarith, Real.sin_add_pi_div_two]
        have k3 : Real.sin (((d : ℝ) - 1) * f) = 1 - 2 * Real.sin f ^ 2 := by
          rw [show ((d : ℝ) - 1) * f = Real.pi / 2 - 2 * f by linarith, Real.sin_pi_div_two_sub, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq f]
        have k4 : Real.sin ((((d + 2 : ℕ) : ℝ) - 1) * f) = 1 := by rw [show (((d + 2 : ℕ) : ℝ) - 1) * f = Real.pi / 2 by push_cast; linarith, Real.sin_pi_div_two]
        rw [k1, k2, k3, k4]; module
    have hta : ta χ (q + d + 1) (q, a q) = Real.pi / 2 := by
      unfold ta; push_cast at he' ⊢; rw [he'] at hang'; linarith
    have hp : pm m = Real.cos (ang χ) * (2 * Real.cos f) := by unfold pm; rw [if_pos ⟨d + 1, by omega⟩, ← hang, ← hf]; ring
    constructor
    · rw [val _ _ C, Finset.sum_singleton, hta, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div, mul_zero, zero_mul, mul_zero, sub_zero, hp]
    · rw [val2 _ _ C, Finset.sum_singleton, hta, Real.sin_pi_div_two, div_one, hp]
      have h5 : Real.cos (f - ang χ) < 1 := by
        rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
      rw [Real.cos_sub] at h5; linarith
  · -- `m = 2 e + 1`
    have he' : (m : ℝ) = 2 * e + 1 := by exact_mod_cast he
    obtain ⟨q, rfl⟩ : ∃ q, s = q + e := ⟨s - e, by omega⟩
    have e1 := sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q e
    have e2 := sine_rk hω hm a1 a2 (cs := cs) (χ := χ) q (e + 2)
    obtain ⟨y, hy⟩ : ∃ y, f = 2 * y := ⟨f / 2, by ring⟩
    have hef : (e : ℝ) * f = Real.pi / 2 - y := by rw [he'] at hff; linarith
    have p1 := Real.sin_sq_add_cos_sq y
    have c3 : Real.cos (3 * y) = 4 * Real.cos y ^ 3 - 3 * Real.cos y := Real.cos_three_mul y
    have s2 : Real.sin f = 2 * Real.sin y * Real.cos y := by rw [hy, Real.sin_two_mul]
    have c2 : Real.cos f = 1 - 2 * Real.sin y ^ 2 := by rw [hy, Real.cos_two_mul]; linarith
    have f0 : 0 < f := div_pos Real.pi_pos (by linarith)
    have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have dif : Real.cos y - Real.cos (3 * y) = Real.sin f * (2 * Real.sin y) := by rw [c3, s2]; linear_combination (-4 * Real.cos y) * p1
    have C : CarrierAt cs χ ω (q + e + 1) (a (q + e)) {(q, a q), (q + 1, a (q + 1))} (fun _ => 2 * Real.sin y) := by
      have mem : ∀ x ∈ ({(q, a q), (q + 1, a (q + 1))} : Finset (ℕ × B)), x = (q, a q) ∨ x = (q + 1, a (q + 1)) := fun x hx => by simpa using hx
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y' hy' hne hle => ?_, fun x _ => by linarith, ?_⟩
      · rcases mem x hx with rfl | rfl <;> dsimp only <;> omega
      · rcases mem x hx with rfl | rfl <;> exact a1 _
      · rcases mem x hx with rfl | rfl <;> rcases mem y' hy' with rfl | rfl
        · exact absurd rfl hne
        · exact next_zero hω (a1 q) (a1 (q + 1))
        · dsimp only at hle; omega
        · exact absurd rfl hne
      · rw [Finset.sum_pair (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), show q + e + 1 - 1 = q + e from rfl, show q + e + 1 + 1 = q + (e + 2) by ring]
        have e3 : a (q + (e + 2)) = a (q + e) := by rw [← add_assoc]; exact a_two a1 a2 _
        rw [e3] at e2
        refine smul_right_injective _ sf.ne' ?_
        show Real.sin f • _ = Real.sin f • _
        rw [smul_sub, e1, e2]
        have k1 : Real.sin ((e : ℝ) * f) = Real.cos y := by rw [hef, Real.sin_pi_div_two_sub]
        have k2 : Real.sin (((e + 2 : ℕ) : ℝ) * f) = Real.cos (3 * y) := by rw [show ((e + 2 : ℕ) : ℝ) * f = 3 * y + Real.pi / 2 by push_cast; linarith, Real.sin_add_pi_div_two]
        have k3 : Real.sin (((e : ℝ) - 1) * f) = Real.cos (3 * y) := by rw [show ((e : ℝ) - 1) * f = Real.pi / 2 - 3 * y by linarith, Real.sin_pi_div_two_sub]
        have k4 : Real.sin ((((e + 2 : ℕ) : ℝ) - 1) * f) = Real.cos y := by rw [show (((e + 2 : ℕ) : ℝ) - 1) * f = y + Real.pi / 2 by push_cast; linarith, Real.sin_add_pi_div_two]
        rw [k1, k2, k3, k4, smul_add, smul_smul, smul_smul, ← dif]; module
    obtain ⟨z, hz⟩ : ∃ z, ang χ = 2 * z := ⟨ang χ / 2, by ring⟩
    have ez : (e : ℝ) * ang χ = Real.pi / 2 - 3 * z := by rw [he'] at hang'; linarith
    have hta1 : ta χ (q + e + 1) (q, a q) = z + Real.pi / 2 := by unfold ta; push_cast; linarith
    have hta2 : ta χ (q + e + 1) (q + 1, a (q + 1)) = Real.pi / 2 - z := by unfold ta; push_cast; linarith
    have zpi : 2 * z < Real.pi := by rw [← hz, hang]; exact div_lt_self Real.pi_pos (by linarith)
    have cz : 0 < Real.cos z := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have b1 := bwd_rk hω hm a1 a2 (cs := cs) (χ := χ) q (e + 1)
    have b2 := bwd_rk hω hm a1 a2 (cs := cs) (χ := χ) (q + 1) e
    rw [show q + (e + 1) = q + e + 1 by ring] at b1
    rw [show q + 1 + e = q + e + 1 by ring] at b2
    have k2 : Real.sin ((((e + 1 : ℕ) : ℝ) + 1) * f) = Real.cos (3 * y) := by rw [show (((e + 1 : ℕ) : ℝ) + 1) * f = 3 * y + Real.pi / 2 by push_cast; linarith, Real.sin_add_pi_div_two]
    have k4 : Real.sin (((e : ℝ) + 1) * f) = Real.cos y := by rw [show ((e : ℝ) + 1) * f = y + Real.pi / 2 by linarith, Real.sin_add_pi_div_two]
    rw [← hf, k2] at b1
    rw [← hf, k4] at b2
    have p2 := Real.sin_sq_add_cos_sq z
    have ca : Real.cos (ang χ) = 1 - 2 * Real.sin z ^ 2 := by rw [hz, Real.cos_two_mul]; linarith
    have sa : Real.sin (ang χ) = 2 * Real.sin z * Real.cos z := by rw [hz, Real.sin_two_mul]
    have hp : pm m = 2 * (Real.cos (ang χ) + Real.cos f - 1) := by unfold pm; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨e, he⟩), ← hang, ← hf]
    have hsum : pm m + ∑ x ∈ (car cs χ ω (q + e + 1) (a (q + e))).1, rr χ (q + e + 1) (car cs χ ω (q + e + 1) (a (q + e))).2 x < 2 := by
      rw [val2 _ _ C, Finset.sum_pair (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), hta1, hta2, Real.sin_add_pi_div_two, Real.sin_pi_div_two_sub, hp, ca, c2, sa]
      have q2 : 2 * Real.sin z * Real.cos z * (2 * Real.sin y) / Real.cos z = 4 * Real.sin z * Real.sin y := by field_simp; ring
      rw [q2]
      have h6 : Real.sin z < Real.sin y := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith [mul_pos (sub_pos.2 h6) (sub_pos.2 h6)]
    refine ⟨?_, hsum⟩
    rw [val _ _ C, Finset.sum_pair (fun h => by have := congrArg Prod.fst h; dsimp only at this; omega), hta1, hta2, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    set v1 := ⟪rt cs χ (q + e + 1, a (q + e + 1)), lv cs χ ω (q, a q)⟫
    set v2 := ⟪rt cs χ (q + e + 1, a (q + e + 1)), lv cs χ ω (q + 1, a (q + 1))⟫
    have dv : v2 - v1 = 2 * Real.sin y := by
      have : Real.sin f * (v2 - v1) = Real.sin f * (2 * Real.sin y) := by rw [mul_sub, b1, b2, dif]
      exact mul_left_cancel₀ sf.ne' this
    have q1 : Real.sin (ang χ) * (2 * Real.sin y * (-Real.sin z / Real.cos z) * v1 + 2 * Real.sin y * (Real.sin z / Real.cos z) * v2) = 2 * Real.sin z ^ 2 * (2 * Real.sin y) * (v2 - v1) := by
      rw [sa]; field_simp; ring
    rw [q1, dv, hp, ca, c2]; ring

include hω hM hc hm hP in
/-- `p_ij = p(m)` for the two nodes -/
theorem P_all {i j : B} (hij : i ≠ j) : P i j = pm m := by
  obtain ⟨-, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have e1 := a2 s i h1
  have b1 := bit_le χ i
  have b2 := bit_le χ j
  have hne : bit χ j ≠ s % 2 := fun h => hij (e1.trans (a2 s j h).symm)
  have e2 := a2 (s + 1) j (by omega)
  rw [e1, e2]
  exact (P_rk hω hM hc hm a1 a2 hP (by omega)).1

include hω hM hc hm hN in
/-- in rank two the constant function `1` is a height: `N(W) 1 < 2` -/
theorem height_one : IsHeight cs ω N fun _ => 1 := by
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨-, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  refine ⟨fun _ => one_pos, fun _ _ _ _ => rfl, fun i => ?_⟩
  obtain ⟨s, h1, h2, h3⟩ := first cs χ hM i
  have e1 := a2 s i h1
  have h4 := P_rk hω hM hc hm a1 a2 hP (s := s) (by omega)
  have h5 : (N *ᵥ fun _ => (1 : ℝ)) i = ∑ j, P i j + ∑ x ∈ (car cs χ ω (s + 1) i).1, rr χ (s + 1) (car cs χ ω (s + 1) i).2 x := by
    have : (N *ᵥ fun _ => (1 : ℝ)) i = ∑ j, N i j := by simp [Matrix.mulVec, dotProduct]
    rw [this, Finset.sum_congr rfl fun j _ => N_eq hω hM hP hN h3 h1 j, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_fiberwise _ _ _
  have h6 : ∑ j, P i j = pm m := by
    rw [Finset.sum_eq_single (a (s + 1)), ← h4.1, ← e1]
    · intro l _ hl
      have b1 := bit_le χ l
      exact ((rowfacts hω hM hP h3 h1).2 l).2.2.2.2.1 (by by_contra h6; exact hl (a2 (s + 1) l (by omega)))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h5, h6, e1]
  linarith [h4.2]

end Rk

end PartE

section PartF
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "ϱ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "⟪" u ", " v "⟫" => F16.CoxeterMatrix.geometricForm M u v

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M)

/-! ## Rank two: the exact range of the rows of phase `0` -/

section Rk
variable (hc : Fintype.card B = 2) {m : ℕ} (hm : ∀ i j : B, i ≠ j → M i j = m)
variable {a : ℕ → B} (a1 : ∀ q, bit χ (a q) = q % 2) (a2 : ∀ q l, bit χ l = q % 2 → l = a q)
variable {P N : Matrix B B ℝ} (hP : IsRowMatrix cs χ ω P) (hN : IsFanMatrix cs χ ω N)

/-- the sine arc on `(T, T + δ)` -/
noncomputable def arc (T δ s : ℕ) : ℝ := if T < s ∧ s < T + δ then Real.sin (((s : ℝ) - T) * (Real.pi / δ)) else 0

theorem arc_in {T δ s : ℕ} (hδ : 0 < δ) (h1 : T ≤ s) (h2 : s ≤ T + δ) : arc T δ s = Real.sin (((s : ℝ) - T) * (Real.pi / δ)) := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  unfold arc
  split_ifs with h
  · rfl
  · rcases Nat.lt_or_ge T s with h3 | h3
    · obtain rfl : s = T + δ := by by_contra h4; exact h ⟨h3, by omega⟩
      rw [show (((T + δ : ℕ) : ℝ) - T) * (Real.pi / δ) = Real.pi by push_cast; field_simp; ring, Real.sin_pi]
    · obtain rfl : s = T := by omega
      simp

theorem arc_nonneg (T δ s : ℕ) : 0 ≤ arc T δ s := by
  unfold arc
  split_ifs with h
  · have h1 : (T : ℝ) < s := by exact_mod_cast h.1
    have h2 : (s : ℝ) < T + δ := by exact_mod_cast h.2
    have hδ : (0 : ℝ) < δ := by linarith
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) (div_nonneg Real.pi_pos.le hδ.le)) ?_
    calc ((s : ℝ) - T) * (Real.pi / δ) ≤ δ * (Real.pi / δ) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg Real.pi_pos.le hδ.le)
      _ = Real.pi := by field_simp
  · exact le_rfl

theorem arc_pos {T δ s : ℕ} (h : T < s ∧ s < T + δ) : 0 < arc T δ s := by
  have h1 : (T : ℝ) < s := by exact_mod_cast h.1
  have h2 : (s : ℝ) < T + δ := by exact_mod_cast h.2
  have hδ : (0 : ℝ) < δ := by linarith
  unfold arc
  rw [if_pos h]
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) (div_pos Real.pi_pos hδ)) ?_
  calc ((s : ℝ) - T) * (Real.pi / δ) < δ * (Real.pi / δ) := mul_lt_mul_of_pos_right (by linarith) (div_pos Real.pi_pos hδ)
    _ = Real.pi := by field_simp

/-- the sine arc is an eigenvector of the path -/
theorem arc_eig {T δ s : ℕ} (h1 : T < s + 1) (h2 : s + 1 < T + δ) : arc T δ s + arc T δ (s + 2) = 2 * Real.cos (Real.pi / δ) * arc T δ (s + 1) := by
  have hδ : 0 < δ := by omega
  rw [arc_in hδ (by omega) (by omega), arc_in hδ (by omega) (by omega), arc_in hδ (by omega) (by omega)]
  set g := Real.pi / δ
  rw [show ((s : ℝ) - T) * g = (((s + 1 : ℕ) : ℝ) - T) * g - g by push_cast; ring, show (((s + 2 : ℕ) : ℝ) - T) * g = (((s + 1 : ℕ) : ℝ) - T) * g + g by push_cast; ring, Real.sin_sub, Real.sin_add]
  ring

theorem cos_nn {δ : ℕ} (h : 2 ≤ δ) : 0 ≤ Real.cos (Real.pi / δ) := by
  have h' : (2 : ℝ) ≤ δ := by exact_mod_cast h
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ δ by linarith)]) ?_
  exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos h'

include hω hM hc hm hP in
/-- **Corollary 7**: the sine chain -/
theorem cert_rk {t δ : ℕ} {i j : B} (hδ : 2 ≤ δ) (hi : bit χ i = t % 2) (hj : bit χ j = (t + δ) % 2) (hp : 2 * Real.cos (Real.pi / δ) ≤ pm m) :
    Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + δ, j) 0) := by
  classical
  obtain ⟨h3, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  obtain ⟨T, hT, hpar, hr⟩ := late (cs := cs) (χ := χ) (ω := ω) t i
  have e0 := hr 0 i 0
  rw [add_zero, add_zero] at e0
  rw [e0, hr δ j 0]
  have iT : i = a T := a2 T i (by omega)
  have jT : j = a (T + δ) := a2 (T + δ) j (by omega)
  set f : (ℕ × B) →₀ ℝ := Finsupp.onFinset ((Finset.range (T + δ)) ×ˢ (Finset.univ : Finset B)) (fun z => if z.2 = a z.1 then arc T δ (z.1 + 1) else 0) (fun z hz => by
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_univ _⟩
    by_contra h
    refine hz ?_
    unfold arc
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl) with hf
  have fv : ∀ z, f z = if z.2 = a z.1 then arc T δ (z.1 + 1) else 0 := fun z => rfl
  have fa : ∀ q, f (q, a q) = arc T δ (q + 1) := fun q => by rw [fv, if_pos rfl]
  have fz : ∀ q l, l ≠ a q → f (q, l) = 0 := fun q l h => by rw [fv, if_neg h]
  refine chain hω hM hP f (fun z => ?_) (fun h => ?_) (fun z hz => ?_) (fun q l hl hx hb => ?_)
  · rw [fv]; split_ifs
    · exact arc_nonneg _ _ _
    · exact le_rfl
  · have h1 := fa T
    rw [h, Finsupp.zero_apply] at h1
    exact absurd h1 (arc_pos ⟨by omega, by omega⟩).ne
  · rw [fv] at hz
    by_cases h : z.2 = a z.1
    · refine ⟨by rw [h]; exact a1 _, ?_⟩
      rw [if_pos h] at hz
      unfold arc at hz
      by_contra h1
      exact hz (if_neg (by omega))
    · rw [if_neg h] at hz; exact absurd rfl hz
  · have e := a2 q l hl
    have e2 := a_two a1 a2 q
    rw [Finset.sum_eq_single (a (q + 1)) (fun l' _ h => by rw [fz (q + 1) l' h, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [e, ← e2, fa (q + 2), e2, fa q, fa (q + 1), P_all hω hM hc hm hP (by rw [e] at hl; exact (a_ne a1 q).symm)]
    have n1 : q + 2 ≠ T := fun h => hx (by rw [e, iT, ← h, e2])
    have n2 : q + 2 ≠ T + δ := fun h => hb (by rw [e, jT, ← h, e2])
    rw [show q + 1 + 1 = q + 2 from rfl]
    by_cases h : T < q + 2 ∧ q + 2 < T + δ
    · have h4 := arc_eig (T := T) (δ := δ) (s := q + 1) h.1 h.2
      rw [show q + 1 + 2 = q + 2 + 1 by ring, show q + 1 + 1 = q + 2 from rfl] at h4
      rw [add_comm, h4]
      exact mul_le_mul_of_nonneg_right hp (arc_nonneg _ _ _)
    · have z1 : arc T δ (q + 2 + 1) = 0 := if_neg (by omega)
      have z2 : arc T δ (q + 1) = 0 := if_neg (by omega)
      have z3 : arc T δ (q + 2) = 0 := if_neg h
      rw [z1, z2, z3]; simp

theorem cos_int {f : ℝ} {n : ℤ} {e : ℝ} {m : ℕ} (hm : 0 < m) (hf : (m : ℝ) * f = Real.pi) (h : Real.cos (n * f) = e) (he : e = 1 ∨ e = -1) :
    ∃ g : ℤ, n = g * m ∧ (-1 : ℝ) ^ g = e := by
  have hs : Real.sin (n * f) = 0 := by
    have := Real.sin_sq_add_cos_sq (n * f)
    rw [h] at this
    have h2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [h2] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
  obtain ⟨g, hg⟩ := Real.sin_eq_zero_iff.1 hs
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, mul_zero] at hf; exact Real.pi_pos.ne hf
  refine ⟨g, ?_, ?_⟩
  · have : (n : ℝ) = g * m := by
      refine mul_right_cancel₀ hf0 ?_
      rw [← hg, mul_assoc, hf]
    exact_mod_cast this
  · rw [← h, ← hg, Real.cos_int_mul_pi]

include hω hM hc hm a1 a2 in
/-- equal or opposite vectors of two places in rank two -/
theorem lv_rk {q n : ℕ} {e : ℝ} (he : e = 1 ∨ e = -1) (h : lv cs χ ω (q + n, a (q + n)) = e • lv cs χ ω (q, a q)) : ∃ g : ℤ, (n : ℤ) = g * m ∧ (-1 : ℝ) ^ g = e := by
  have h3 := (nodes (cs := cs) (χ := χ) hM hc hm).1
  have h3' : (3 : ℝ) ≤ m := by exact_mod_cast h3
  have sf := sin_f h3
  set f := Real.pi / m with hf
  have hff : (m : ℝ) * f = Real.pi := by rw [hf]; field_simp
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    refine ⟨0, by simp, ?_⟩
    have h1 := congrArg (fun v => ⟪rt cs χ (q, a q), v⟫) h
    simp only [add_zero, map_smul, smul_eq_mul, pr_same cs χ hω, if_true, mul_one] at h1
    rw [zpow_zero]; exact h1
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have k1 := fwd_rk hω hm a1 a2 (cs := cs) (χ := χ) q (n + 1)
  have k2 := fwd_rk hω hm a1 a2 (cs := cs) (χ := χ) (q + 1) n
  have k3 := bwd_rk hω hm a1 a2 (cs := cs) (χ := χ) q 1
  rw [h, map_smul, pr_same cs χ hω, if_pos rfl, smul_eq_mul, mul_one, ← hf] at k1
  rw [show q + 1 + n = q + (n + 1) by ring, h, map_smul, smul_eq_mul, mul_left_comm, k3, ← hf] at k2
  have x1 : (((n + 1 : ℕ) : ℝ) - 1) * f = n * f := by push_cast; ring
  have x2 : ((n : ℝ) - 1) * f = n * f - f := by ring
  have x3 : (((1 : ℕ) : ℝ) + 1) * f = 2 * f := by push_cast; ring
  rw [x1] at k1
  rw [x2, x3, Real.sin_sub, Real.sin_two_mul] at k2
  have p := Real.sin_sq_add_cos_sq f
  have c1 : Real.cos (((n + 1 : ℕ) : ℤ) * f) = e := by
    rw [show ((((n + 1 : ℕ) : ℤ) : ℝ)) * f = n * f + f by push_cast; ring, Real.cos_add]
    refine mul_left_cancel₀ sf.ne' ?_
    have : Real.sin (n * f) = -(Real.sin f * e) := by linarith
    rw [this] at k2 ⊢
    linear_combination (-Real.cos f) * k2 + e * Real.sin f * p
  exact cos_int (by omega) hff c1 he

include hω hM hc hm a1 a2 in
/-- two equal rays in rank two -/
theorem ray_rk {q q' : ℕ} {n n' : ℤ} (h : zL χ n (lv cs χ ω (q, a q)) = zL χ n' (lv cs χ ω (q', a q'))) :
    ∃ g f : ℤ, (q : ℤ) - q' = g * m ∧ n - n' = f * (m + 2) ∧ (g - f) % 2 = 0 := by
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  have ne : ∀ q, lv cs χ ω (q, a q) ≠ 0 := fun q => rho_ne (cs := cs) (wt_ne hω _)
  obtain ⟨e, he, h1, h2⟩ := zL_eq (ne q) h
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨g, g1, g2⟩ : ∃ g : ℤ, (q : ℤ) - q' = g * m ∧ (-1 : ℝ) ^ g = e := by
    rcases Nat.le_total q' q with h4 | h4
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h4
      obtain ⟨g, g1, g2⟩ := lv_rk hω hM hc hm a1 a2 he h1
      exact ⟨g, by push_cast; linarith, g2⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h4
      have h5 : lv cs χ ω (q + n, a (q + n)) = e • lv cs χ ω (q, a q) := by rw [h1, smul_smul, he2, one_smul]
      obtain ⟨g, g1, g2⟩ := lv_rk hω hM hc hm a1 a2 he h5
      refine ⟨-g, by push_cast; linarith, ?_⟩
      rw [_root_.zpow_neg, g2]; rcases he with rfl | rfl <;> norm_num
  have hang : ((m + 2 : ℕ) : ℝ) * ang χ = Real.pi := by have := ang_mul χ; rw [ho] at this; push_cast; exact this
  obtain ⟨f, f1, f2⟩ := cos_int (n := n - n') (by omega) hang (by push_cast; exact h2) he
  refine ⟨g, f, g1, by rw [f1]; push_cast; ring, ?_⟩
  by_contra hodd
  have h6 : (-1 : ℝ) ^ (g - f) = 1 := by
    rw [_root_.zpow_sub₀ (by norm_num), g2, f2]; rcases he with rfl | rfl <;> norm_num
  have h7 : Odd (g - f) := Int.odd_iff.2 (by omega)
  rw [h7.neg_one_zpow] at h6
  norm_num at h6

/-- the two sine arcs on a circle of length `D` -/
noncomputable def Uc (δ D r : ℕ) : ℝ := if r ≤ δ then arc 0 δ r else arc δ (D - δ) r

theorem Uc_nonneg (δ D r : ℕ) : 0 ≤ Uc δ D r := by unfold Uc; split_ifs <;> exact arc_nonneg _ _ _

/-- the strict inequality of the two arcs at the points `r - 1, r, r + 1` of the circle -/
theorem Uc_strict {δ D : ℕ} (hδ : 2 ≤ δ) (hD : 2 * δ ≤ D) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 2 * Real.cos (Real.pi / δ)) {r : ℕ} (hr : r < D) :
    p * Uc δ D ((r + 1) % D) < Uc δ D r + Uc δ D ((r + 2) % D) := by
  have z0 : Uc δ D 0 = 0 := by unfold Uc; rw [if_pos (Nat.zero_le _)]; exact if_neg (by omega)
  have zδ : Uc δ D δ = 0 := by unfold Uc; rw [if_pos le_rfl]; exact if_neg (by omega)
  have second : ∀ r, δ ≤ r → r ≤ D → Uc δ D (r % D) = arc δ (D - δ) r := fun r h1 h2 => by
    rcases Nat.lt_or_ge r D with h | h
    · rw [Nat.mod_eq_of_lt h]
      rcases Nat.lt_or_ge δ r with h3 | h3
      · unfold Uc; rw [if_neg (by omega)]
      · obtain rfl : r = δ := by omega
        rw [zδ]; exact (if_neg (by omega)).symm
    · obtain rfl : r = D := by omega
      rw [Nat.mod_self, z0]; exact (if_neg (by omega)).symm
  have first' : ∀ r, r ≤ δ → Uc δ D (r % D) = arc 0 δ r := fun r h => by
    rw [Nat.mod_eq_of_lt (by omega)]; unfold Uc; rw [if_pos h]
  have cc : Real.cos (Real.pi / δ) ≤ Real.cos (Real.pi / ((D - δ : ℕ) : ℝ)) := by
    have d1 : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    have d2 : (δ : ℝ) ≤ ((D - δ : ℕ) : ℝ) := by exact_mod_cast (show δ ≤ D - δ by omega)
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith)) (div_le_self Real.pi_pos.le (by linarith)) (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) d2)
  have hr' : Uc δ D r = Uc δ D (r % D) := by rw [Nat.mod_eq_of_lt hr]
  rcases Nat.lt_trichotomy (r + 1) δ with h | h | h
  · rw [hr', first' r (by omega), first' (r + 1) h.le, first' (r + 2) (by omega), arc_eig (by omega) (by omega)]
    exact mul_lt_mul_of_pos_right hp (arc_pos ⟨by omega, by omega⟩)
  · rw [h, Nat.mod_eq_of_lt (show δ < D by omega), zδ, mul_zero]
    have : 0 < Uc δ D r := by rw [hr', first' r (by omega)]; exact arc_pos ⟨by omega, by omega⟩
    linarith [Uc_nonneg δ D ((r + 2) % D)]
  · rcases Nat.lt_or_ge (r + 1) D with h1 | h1
    · rw [hr', second r (by omega) (by omega), second (r + 1) (by omega) (by omega), second (r + 2) (by omega) (by omega), arc_eig (by omega) (by omega)]
      exact mul_lt_mul_of_pos_right (by linarith) (arc_pos ⟨by omega, by omega⟩)
    · obtain rfl : D = r + 1 := by omega
      rw [Nat.mod_self, z0, mul_zero, show r + 2 = 1 + (r + 1) by ring, Nat.add_mod_right, first' 1 (by omega)]
      have : 0 < arc 0 δ 1 := arc_pos ⟨by omega, by omega⟩
      linarith [Uc_nonneg δ (r + 1) r]

theorem lcm_ge {m δ : ℕ} (h3 : 3 ≤ m) (h : δ + 1 ≤ m) : 2 * δ ≤ Nat.lcm m (m + 2) := by
  have D0 : 0 < Nat.lcm m (m + 2) := Nat.lcm_pos (by omega) (by omega)
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left m (m + 2)
  have h5 := Nat.dvd_lcm_right m (m + 2)
  rcases Nat.lt_or_ge k 2 with h6 | h6
  · have h7 : Nat.lcm m (m + 2) ≤ m := by rw [hk]; nlinarith
    have := Nat.le_of_dvd D0 h5
    omega
  · rw [hk]; nlinarith

include hω hM hc hm hP in
/-- **Remark 7a**: a certificate of rows of phase `0` forces `2 cos(π/δ) ≤ p(m)`, for each `δ ≤ D/2`, `D = lcm(m, m+2)` -/
theorem cert_rk_conv {t δ : ℕ} {i j : B} (hδ : 2 ≤ δ) (hδm : 2 * δ ≤ Nat.lcm m (m + 2)) (hi : bit χ i = t % 2) (hj : bit χ j = (t + δ) % 2)
    (hC : Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + δ, j) 0)) : 2 * Real.cos (Real.pi / δ) ≤ pm m := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨h3, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  have p0 : 0 ≤ pm m := by
    obtain ⟨s, h1, h2, h4⟩ := first cs χ hM (a 0)
    rw [← P_all hω hM hc hm hP (a_ne a1 0)]
    exact ((rowfacts hω hM hP h4 h1).2 _).2.2.1
  set D := Nat.lcm m (m + 2) with hD
  have D0 : 0 < D := Nat.lcm_pos (by omega) (by omega)
  have D2 : 2 * δ ≤ D := hδm
  obtain ⟨c, hc0⟩ : ∃ c, (t + c) % D = 0 := ⟨D * (t + 1) - t, by
    have : t ≤ D * (t + 1) := by nlinarith
    rw [Nat.add_sub_cancel' this]; exact Nat.mul_mod_right _ _⟩
  set U : ℕ → ℝ := fun q => Uc δ D ((q + c) % D) with hU
  have U0 : ∀ q, 0 ≤ U q := fun q => Uc_nonneg _ _ _
  have Us : ∀ q, pm m * U (q + 1) < U q + U (q + 2) := fun q => by
    have h5 := Uc_strict hδ D2 p0 hlt (r := (q + c) % D) (Nat.mod_lt _ D0)
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at h5
    rw [hU]; dsimp only
    rw [show q + 1 + c = q + c + 1 by ring, show q + 2 + c = q + c + 2 by ring]
    exact h5
  have Ueq : ∀ q q' : ℕ, ray cs χ ω (q, a q) 0 = ray cs χ ω (q', a q') 0 → U q = U q' := fun q q' h => by
    unfold ray at h
    obtain ⟨g, f, g1, f1, -⟩ := ray_rk hω hM hc hm a1 a2 h
    dsimp only at f1
    have h5 : ((D : ℕ) : ℤ) ∣ (q : ℤ) - q' := by
      rw [hD]
      have h6 : (m : ℤ) ∣ (q : ℤ) - q' := ⟨g, by rw [g1]; ring⟩
      have h7 : ((m + 2 : ℕ) : ℤ) ∣ (q : ℤ) - q' := ⟨f, by push_cast; linarith⟩
      have h8 : m ∣ ((q : ℤ) - q').natAbs := Int.natCast_dvd.1 h6
      have h9 : m + 2 ∣ ((q : ℤ) - q').natAbs := Int.natCast_dvd.1 h7
      exact Int.natCast_dvd.2 (Nat.lcm_dvd h8 h9)
    have h10 : (q' + c) % D = (q + c) % D := by
      have : (q' + c) ≡ (q + c) [MOD D] := (Nat.modEq_iff_dvd.2 (by push_cast; rw [show (q : ℤ) + c - (q' + c) = q - q' by ring]; exact h5))
      exact this
    rw [hU]; dsimp only; rw [h10]
  set u : (B →₀ ℝ) × (B →₀ ℝ) → ℝ := fun w => if H : ∃ q, w = ray cs χ ω (q, a q) 0 then U H.choose else 0 with hu
  have uv : ∀ q, u (ray cs χ ω (q, a q) 0) = U q := fun q => by
    have H : ∃ q', ray cs χ ω (q, a q) 0 = ray cs χ ω (q', a q') 0 := ⟨q, rfl⟩
    rw [hu]; dsimp only
    rw [dif_pos H]
    exact (Ueq _ _ H.choose_spec).symm
  have un : ∀ q, u (ray cs χ ω (q, a q) (0 - 1)) = 0 := fun q => by
    rw [hu]; dsimp only
    refine dif_neg ?_
    rintro ⟨q', h⟩
    unfold ray at h
    obtain ⟨g, f, g1, f1, h5⟩ := ray_rk hω hM hc hm a1 a2 h
    dsimp only at f1
    have h6 : (g - f) * m = 2 * f + 1 := by linarith
    obtain ⟨k, hk⟩ : ∃ k, g - f = 2 * k := ⟨(g - f) / 2, by omega⟩
    rw [hk] at h6
    have : 2 * (k * m) = 2 * f + 1 := by rw [← h6]; ring
    omega
  have ht : t % D < D := Nat.mod_lt _ D0
  refine no_cert u (fun w => ?_) ?_ ?_ (fun ρ hρ hk => ?_) hC
  · rw [hu]; dsimp only; split_ifs
    · exact U0 _
    · exact le_rfl
  · rw [a2 t i hi, uv, hU]; dsimp only
    rw [hc0]; unfold Uc; rw [if_pos (Nat.zero_le _)]; exact if_neg (by omega)
  · rw [a2 (t + δ) j hj, uv, hU]; dsimp only
    rw [show t + δ + c = t + c + δ by ring, Nat.add_mod, hc0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (show δ < D by omega)]
    unfold Uc; rw [if_pos le_rfl]; exact if_neg (by omega)
  · obtain ⟨s, e, hs, his⟩ := isRow_iff hρ
    have hk' : ρ.2.2 = 0 := hk
    have ei := a2 s _ his
    rw [e, hk', ei, pair_row hP u hs (a1 s)]
    have q1 : ∑ l, P (a s) l * u (ray cs χ ω (s + 1, l) 0) = pm m * U (s + 1) := by
      rw [Finset.sum_eq_single (a (s + 1)), uv, P_all hω hM hc hm hP (a_ne a1 s)]
      · intro l _ hl
        have h1 := bit_le χ l
        have h2 : bit χ l = s % 2 := by by_contra h6; exact hl (a2 (s + 1) l (by omega))
        rw [((rowfacts hω hM hP hs (a1 s)).2 l).2.2.2.2.1 h2, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have q2 : ∑ x ∈ (car cs χ ω (s + 1) (a s)).1, rr χ (s + 1) (car cs χ ω (s + 1) (a s)).2 x * u (ray cs χ ω x (0 - 1)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have h1 := (car_spec hω hM hs (a1 s)).1.plc x hx
      have h2 : x = (x.1, a x.1) := Prod.ext rfl (a2 x.1 x.2 h1)
      rw [h2, un, mul_zero]
    rw [q1, q2, uv, show a s = a (s + 2) from (a_two a1 a2 s).symm, uv, sub_zero]
    linarith [Us s]

include hω hM hc hm in

theorem o1_rk (x b : ℕ × B) (δ : ℕ) : O1Pair cs χ ω x b δ ↔ bit χ x.2 = x.1 % 2 ∧ bit χ b.2 = b.1 % 2 ∧ b.1 = x.1 + δ ∧ 3 ≤ δ ∧ δ + 1 ≤ m := by
  have ho := order_eq (cs := cs) (χ := χ) hM hc hm
  obtain ⟨h3, a, a1, a2⟩ := nodes (cs := cs) (χ := χ) hM hc hm
  constructor
  · rintro ⟨h1, h2, h4, h5, h6, -⟩; exact ⟨h1, h2, h4, h5, by omega⟩
  · rintro ⟨h1, h2, h4, h5, h6⟩
    refine ⟨h1, h2, h4, h5, by omega, fun h0 => ?_⟩
    obtain ⟨t, i⟩ := x
    obtain ⟨s, j⟩ := b
    dsimp only at h1 h2 h4
    subst h4
    have k := fwd_rk hω hm a1 a2 (cs := cs) (χ := χ) t δ
    rw [← a2 t i h1, ← a2 (t + δ) j h2, h0, mul_zero] at k
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast h3
    have hd1 : (3 : ℝ) ≤ δ := by exact_mod_cast h5
    have hd2 : (δ : ℝ) + 1 ≤ m := by exact_mod_cast h6
    have hp : 0 < Real.sin (((δ : ℝ) - 1) * (Real.pi / m)) := by
      have h7 : 0 < Real.pi / m := div_pos Real.pi_pos (by linarith)
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) h7) ?_
      calc ((δ : ℝ) - 1) * (Real.pi / m) < m * (Real.pi / m) := mul_lt_mul_of_pos_right (by linarith) h7
        _ = Real.pi := by field_simp
    linarith

include hω hM hc hm hN in
/-- the pairs at the angle `3` in rank two -/
theorem three_rk (x b : ℕ × B) (h : O1Pair cs χ ω x b 3) : Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0) ∧ Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0) := by
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨h1, h2, h4, h5, h6⟩ := (o1_rk hω hM hc hm x b 3).1 h
  obtain ⟨t, i⟩ := x
  obtain ⟨s, j⟩ := b
  dsimp only at h1 h2 h4
  subst h4
  have hij : i ≠ j := fun h => by rw [h] at h1; omega
  have p1 := pm_gt (m := m) (by omega)
  have C := two_rows hω hM hP (t := t) (i := i) (j := j) h1 (by omega) (by rw [P_all hω hM hc hm hP hij, P_all hω hM hc hm hP hij.symm]; nlinarith)
  exact ⟨C, excluded_of_cert hω hM hN C⟩

include hω hM hc hm hN in
/-- the exact range of the rows of phase `0` in rank two -/
theorem range_rk (x b : ℕ × B) (δ : ℕ) (h : O1Pair cs χ ω x b δ) :
    (Cert cs χ ω {0} (ray cs χ ω x 0) (ray cs χ ω b 0) ↔ 4 * Real.cos (Real.pi / δ) ^ 2 ≤ pm m ^ 2) ∧
      (4 * Real.cos (Real.pi / δ) ^ 2 ≤ pm m ^ 2 → Excluded cs χ ω N (ray cs χ ω x 0) (ray cs χ ω b 0)) := by
  obtain ⟨P, hP⟩ := rowMatrix_ex (cs := cs) (χ := χ) hω hM
  obtain ⟨h1, h2, h4, h5, h6⟩ := (o1_rk hω hM hc hm x b δ).1 h
  obtain ⟨t, i⟩ := x
  obtain ⟨s, j⟩ := b
  dsimp only at h1 h2 h4
  subst h4
  have p1 := pm_gt (m := m) (by omega)
  have c0 := cos_nn (δ := δ) (by omega)
  have key : Cert cs χ ω {0} (ray cs χ ω (t, i) 0) (ray cs χ ω (t + δ, j) 0) ↔ 4 * Real.cos (Real.pi / δ) ^ 2 ≤ pm m ^ 2 := by
    constructor
    · intro C
      have := cert_rk_conv hω hM hc hm hP (by omega) (lcm_ge (by omega) h6) h1 h2 C
      nlinarith
    · intro h7
      refine cert_rk hω hM hc hm hP (by omega) h1 h2 ?_
      by_contra h8
      rw [not_le] at h8
      nlinarith
  exact ⟨key, fun h7 => excluded_of_cert hω hM hN (key.2 h7)⟩

end Rk

end PartF

/-- the two forms of `p(m)` for `m` odd -/
theorem pm_odd {m : ℕ} (h : Odd m) : pm m = 2 * Real.cos (Real.pi / ((m : ℝ) + 2)) * Real.cos (Real.pi / m) -
    4 * Real.sin (Real.pi / ((m : ℝ) + 2)) * Real.tan (Real.pi / ((m : ℝ) + 2) / 2) * Real.sin (Real.pi / m / 2) ^ 2 := by
  unfold pm
  rw [if_neg (Nat.not_even_iff_odd.2 h)]
  obtain ⟨y, hy⟩ : ∃ y, Real.pi / ((m : ℝ) + 2) = 2 * y := ⟨Real.pi / ((m : ℝ) + 2) / 2, by ring⟩
  obtain ⟨z, hz⟩ : ∃ z, Real.pi / (m : ℝ) = 2 * z := ⟨Real.pi / (m : ℝ) / 2, by ring⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast h.pos
  have h1 : 0 < Real.pi / ((m : ℝ) + 2) := div_pos Real.pi_pos (by linarith)
  have h2 : Real.pi / ((m : ℝ) + 2) < Real.pi := div_lt_self Real.pi_pos (by linarith)
  have hc : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [hy, hz, show 2 * y / 2 = y by ring, show 2 * z / 2 = z by ring, Real.sin_two_mul, Real.tan_eq_sin_div_cos, Real.cos_two_mul, Real.cos_two_mul]
  have e : 4 * (2 * Real.sin y * Real.cos y) * (Real.sin y / Real.cos y) * Real.sin z ^ 2 = 8 * Real.sin y ^ 2 * Real.sin z ^ 2 := by field_simp; ring
  rw [e, Real.sin_sq, Real.sin_sq]
  ring

theorem unitProof_FANROWRK2 : UNIT_FANROWRK2 := by
  intro B W _ _ M _ _ cs hM hc m hm χ ω hω N hN
  exact ⟨⟨(nodes (cs := cs) (χ := χ) hM hc hm).1, order_eq hM hc hm⟩, o1_rk hω hM hc hm, height_one hω hM hc hm hN, fun P hP i j => P_all hω hM hc hm hP, pm_odd, pm_gt,
    three_rk hω hM hc hm hN, range_rk hω hM hc hm hN⟩

end FANROWRK2
