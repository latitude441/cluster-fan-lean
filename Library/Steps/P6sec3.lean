/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6s2r
public import Library.Steps.P6dom
public import Library.Steps.P6dictc
public import Library.Steps.P6lkgen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6SEC3

open F1 F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `d_a`: `α_k`, `k` white, or `-α_k`, `k` black, and `c_w a`
otherwise. -/
noncomputable def dvec (χ : Bicolouring cs) (a : B →₀ ℝ) : B →₀ ℝ :=
  if SUP1.Terminal χ a then 0 else CoxeterSystem.geometricRepresentation cs (χ.prod false) a

/-- `ε_a`: `-1` for a label of the last two columns, `1` otherwise. -/
noncomputable def eps (χ : Bicolouring cs) (a : B →₀ ℝ) : ℝ := if SUP1.Terminal χ a then -1 else 1

/-- `ν(a, b) = min{(d_a, l_b), (d_b, l_a)}`. -/
noncomputable def nu (χ : Bicolouring cs) (a b : B →₀ ℝ) : ℝ :=
  min (F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b)) (F16.CoxeterMatrix.geometricForm M (dvec χ b) (lpt χ a))

/-- `g` is the vector `g^C_a`: `(g, l_b) = β_a(l_b)` for every `b ∈ C`. -/
def IsG (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a g : B →₀ ℝ) : Prop :=
  ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (lpt χ b) g = beta χ a b

/-- The labels of the columns `0` and `1`: `-α_i` for white `i`, `α_j` for black `j`. -/
noncomputable def first (χ : Bicolouring cs) : Finset (B →₀ ℝ) :=
  Finset.univ.image fun i => if χ.colour i = false then -simpleRoot i else simpleRoot i

/-- The label of the last two columns with `l_a = -ω_k`. -/
noncomputable def last (χ : Bicolouring cs) (k : B) : B →₀ ℝ :=
  if χ.colour k = true then -simpleRoot k else simpleRoot k

variable [Finite W]

/-- Lemma 2.9 (pairing law). -/
def PairingLaw (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ¬ SUP1.Terminal χ a →
    (col χ b ≤ col χ a + 1 → 0 ≤ F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b)) ∧
    (col χ b = col χ a + 1 → F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b) = 0) ∧
    (col χ a + 2 ≤ col χ b → F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b) ≤ 0)) ∧
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b → nu χ a b ≤ 0 ∧ (nu χ a b = 0 ↔ Compat χ a b)

/-- Lemma 3.4 (the vectors `d_a`): for `a` not in the last columns, `d_a = l_a - c' l_a` is a positive root,
`(d_a, l_a) = |d_a|²/2` and `σ_(d_a) l_a = c' l_a = l_(Ra)`, `c' = c_w c_b`. For a label of the last columns `l_(Ra) = -l_a`. -/
def DVectors (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ¬ SUP1.Terminal χ a → dvec χ a ∈ positiveRoots cs ∧
    dvec χ a = lpt χ a - CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a) ∧
    F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ a) = F16.CoxeterMatrix.geometricForm M (dvec χ a) (dvec χ a) / 2 ∧
    reflectIn M (dvec χ a) (lpt χ a) = CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a) ∧
    lpt χ (Rphi χ a) = CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lpt χ a)) ∧
  ∀ a, SUP1.Terminal χ a → lpt χ (Rphi χ a) = -lpt χ a

/-- Lemma 3.5 (`β` without columns). -/
def BetaFormula (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
    beta χ a b = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b) +
      max 0 (-(F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b))) ∧
    (¬ SUP1.Terminal χ a → beta χ a b = max (F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b))
      (F16.CoxeterMatrix.geometricForm M (reflectIn M (dvec χ a) (lpt χ a)) (lpt χ b)))

/-- Corollary 3.6 (the vectors `g^C_a`): wall roots `r b` opposite to the labels `b` of `C` exist, and for every choice of
them `g^C_a = l_a - ∑_(b ∈ C) (min{0, (d_a, l_b)} / (r b, l_b)) r b`. -/
def GFormula (χ : Bicolouring cs) : Prop :=
  ∀ C ∈ clusters χ,
    (∃ r : (B →₀ ℝ) → (B →₀ ℝ), ∀ b ∈ C, r b ∈ positiveRoots cs ∧ F16.CoxeterMatrix.geometricForm M (r b) (lpt χ b) ≠ 0 ∧
      ∀ b' ∈ C, b' ≠ b → F16.CoxeterMatrix.geometricForm M (r b) (lpt χ b') = 0) ∧
    ∀ r : (B →₀ ℝ) → (B →₀ ℝ), (∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (r b) (lpt χ b) ≠ 0 ∧
        ∀ b' ∈ C, b' ≠ b → F16.CoxeterMatrix.geometricForm M (r b) (lpt χ b') = 0) →
      ∀ a ∈ aPos cs, ∀ g, IsG χ C a g →
        g = lpt χ a - ∑ b ∈ C, (min 0 (F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b)) /
          F16.CoxeterMatrix.geometricForm M (r b) (lpt χ b)) • r b

/-- Lemma 3.7 (trivial partner elements). -/
def TrivialPartners (χ : Bicolouring cs) : Prop :=
  (∀ C ∈ clusters χ, ∀ D ∈ clusters χ,
    (Partner χ C D 1 ↔ ∀ a ∈ D, ∀ b ∈ C, 0 ≤ F16.CoxeterMatrix.geometricForm M (dvec χ a) (lpt χ b))) ∧
  (∀ C ∈ clusters χ, Partner χ C C 1) ∧ first χ ∈ clusters χ ∧ ∀ D ∈ clusters χ, Partner χ (first χ) D 1

/-- Lemma 3.10 (rotation) and Corollary 3.11 (rotation of the vectors `g^C_a`). -/
def Rotation (χ : Bicolouring cs) : Prop :=
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, beta χ (Rphi χ a) (Rphi χ b) = eps χ a * eps χ b * beta χ a b) ∧
  ∀ C ∈ clusters χ, C.image (Rphi χ) ∈ clusters χ ∧
    ∃ u : W, (∀ b ∈ C, CoxeterSystem.geometricRepresentation cs u (lpt χ (Rphi χ b)) = eps χ b • lpt χ b) ∧
      ∀ a ∈ aPos cs, ∀ g, IsG χ C a g →
        IsG χ (C.image (Rphi χ)) (Rphi χ a) (eps χ a • CoxeterSystem.geometricRepresentation cs u⁻¹ g)

/-- Identity (G): `(g^C_a, g^C_a') = (l_a, l_a')` for every cluster `C` and all compatible or equal labels `a`, `a'`; and the
coordinate form `(g^C_a, g^C_a') = B_C(a)ᵀ G_C⁻¹ B_C(a')`, `G_C` the Gram matrix of the `l_b`, `b ∈ C`. -/
def GramIdentity (χ : Bicolouring cs) : Prop :=
  ∀ C ∈ clusters χ, ∀ a ∈ aPos cs, ∀ a' ∈ aPos cs, ∀ g g', IsG χ C a g → IsG χ C a' g' →
    ((a = a' ∨ Compat χ a a') →
      F16.CoxeterMatrix.geometricForm M g g' = F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ a')) ∧
    (let Gr : Matrix C C ℝ := Matrix.of fun b b' => F16.CoxeterMatrix.geometricForm M (lpt χ b.1) (lpt χ b'.1)
     IsUnit Gr.det ∧ F16.CoxeterMatrix.geometricForm M g g' =
      dotProduct (fun b : C => beta χ a b.1) (Matrix.mulVec Gr⁻¹ fun b : C => beta χ a' b.1))

/-- Theorem 3.12 (1), (2): with `Θ(C; a, a') = (g^C_a, g^C_a') - (l_a, l_a')`, `Θ(RC; Ra, Ra') = ε_a ε_a' Θ(C; a, a')` for
compatible or equal labels, and `Θ(C; a, a') = f_k [l_a' - g^C_a']_k` for the last label `a` with `l_a = -ω_k` (`f_k = 1/2`
for simple roots of length one). -/
def Theta (χ : Bicolouring cs) : Prop :=
  (∀ C ∈ clusters χ, ∀ a ∈ aPos cs, ∀ a' ∈ aPos cs, (a = a' ∨ Compat χ a a') → ∀ g g' h h', IsG χ C a g → IsG χ C a' g' →
    IsG χ (C.image (Rphi χ)) (Rphi χ a) h → IsG χ (C.image (Rphi χ)) (Rphi χ a') h' →
      F16.CoxeterMatrix.geometricForm M h h' - F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ (Rphi χ a')) =
        eps χ a * eps χ a' * (F16.CoxeterMatrix.geometricForm M g g' - F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ a'))) ∧
  ∀ k : B, (∀ x : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M (lpt χ (last χ k)) x = -(x k / 2)) ∧
    ∀ C ∈ clusters χ, ∀ a' ∈ aPos cs, ∀ g g', IsG χ C (last χ k) g → IsG χ C a' g' →
      F16.CoxeterMatrix.geometricForm M g g' - F16.CoxeterMatrix.geometricForm M (lpt χ (last χ k)) (lpt χ a') =
        (1 / 2) * (lpt χ a' - g') k

/-- if `a'` is not in the last columns and the coefficient of `α_k` in `d_a'` is `0`, then that in `l_a' - g^C_a'` is
`0`, for every cluster `C`. -/
def Base (χ : Bicolouring cs) : Prop :=
  ∀ a' ∈ aPos cs, ¬ SUP1.Terminal χ a' → ∀ k : B, dvec χ a' k = 0 → ∀ C ∈ clusters χ, ∀ g', IsG χ C a' g' →
    (lpt χ a' - g') k = 0

/-- Corollary 3.15: all partner elements exist, and at every wall the vectors `g^C_e`, `e ∈ D`, all stay or are all reflected
in the root of the wall. -/
def PartnersAndFolds (χ : Bicolouring cs) : Prop :=
  (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∃! ρ : W, Partner χ C D ρ) ∧
  (∀ C ∈ clusters χ, ∀ a ∈ aPos cs, ∃! g, IsG χ C a g) ∧
  ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ D ∈ clusters χ, ∀ r : B →₀ ℝ, IsWall χ C C' r →
    ∀ v v' : (B →₀ ℝ) → (B →₀ ℝ), (∀ e ∈ D, IsG χ C e (v e)) → (∀ e ∈ D, IsG χ C' e (v' e)) →
      (∀ e ∈ D, v' e = v e) ∨ (∀ e ∈ D, v' e = reflectIn M r (v e))

end Defs

/-- (Both sides of the equivalences of Proposition 3.9 and Theorem 3.12 (3) hold.) -/
def UNIT_P6SEC3 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ χ : Bicolouring cs,
      PairingLaw χ ∧ DVectors χ ∧ BetaFormula χ ∧ GFormula χ ∧ TrivialPartners χ ∧ Rotation χ ∧ GramIdentity χ ∧ Theta χ ∧
        Base χ ∧ PartnersAndFolds χ

end P6SEC3

namespace HXP6SEC3Aux

open F1 F16 P6V Classical P6SEC3
open private column_data terminal_iff zero_pairing_for_compat compat_of_near wall_at_label cluster_labels extend_face single_wall_pair from Library.Steps.P6dom
open private supportFormula compat_of_equal_beta from Library.Steps.P6lkgen

attribute [local instance] F16.CPFVtx.linearOrder

set_option maxHeartbeats 1000000

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "V" => (B →₀ ℝ)

theorem d_T {a : V} (h : SUP1.Terminal χ a) : dvec χ a = 0 := if_pos h
theorem d_N {a : V} (h : ¬ SUP1.Terminal χ a) : dvec χ a = σ (χ.prod false) a := if_neg h

/-- `(d_a, l_b)` as a pairing with `x_b`. -/
theorem d_pair {a b : V} (h : ¬ SUP1.Terminal χ a) : G (dvec χ a) (lpt χ b) = G (xv χ b) a := by
  rw [d_N h, lpt, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_comm]

theorem not_T_col (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) (h : ¬ SUP1.Terminal χ a) : col χ a < χ.order :=
  Nat.lt_of_not_ge fun h1 => h ((terminal_iff hirr ha).mpr h1)

theorem law1 (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : ¬ SUP1.Terminal χ a) :
    (col χ b ≤ col χ a + 1 → 0 ≤ G (dvec χ a) (lpt χ b)) ∧ (col χ a + 1 ≤ col χ b → G (dvec χ a) (lpt χ b) ≤ 0) := by
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  rw [d_pair h]
  exact HXSUP1Aux.pairing_sign hirr hal hbl (not_T_col hirr ha h) hq

theorem beta_eq (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    beta χ a b = G (lpt χ a) (lpt χ b) + max 0 (-(G (dvec χ a) (lpt χ b))) := by
  rw [supportFormula hirr a ha b hb]
  by_cases h : SUP1.Terminal χ a
  · simp [h, d_T h]
  · rw [if_neg h, d_N h]

theorem compat_symm {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) : Compat χ a b ↔ Compat χ b a :=
  (F49.compat_c1 cs χ).1 a ha b hb

theorem law2_ord (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) : nu χ a b ≤ 0 ∧ (nu χ a b = 0 ↔ Compat χ a b) := by
  have hback : 0 ≤ G (dvec χ b) (lpt χ a) := by
    by_cases h : SUP1.Terminal χ b
    · rw [d_T h, map_zero, LinearMap.zero_apply]
    · exact (law1 hirr hb ha h).1 (by omega)
  have hzero : Compat χ a b → G (dvec χ a) (lpt χ b) = 0 := by
    intro hc
    by_cases h : SUP1.Terminal χ a
    · rw [d_T h, map_zero, LinearMap.zero_apply]
    · rw [d_N h]; exact zero_pairing_for_compat hirr ha hb hle hc
  by_cases hnear : col χ b ≤ col χ a + 1
  · have hc := compat_of_near (χ := χ) hirr ha hb hne hle hnear
    have h0 : nu χ a b = 0 := by
      unfold nu; rw [hzero hc, min_eq_left hback]
    exact ⟨h0.le, fun _ => hc, fun _ => h0⟩
  · have hT : ¬ SUP1.Terminal χ a := fun h => by
      have h1 := (terminal_iff hirr ha).mp h
      have h2 := (column_data (χ := χ) hirr hb).1
      omega
    have hneg := (law1 hirr ha hb hT).2 (by omega)
    have h0 : nu χ a b = G (dvec χ a) (lpt χ b) := min_eq_left (hneg.trans hback)
    rw [h0]
    refine ⟨hneg, fun he => ?_, hzero⟩
    exact compat_of_equal_beta hirr ha hb hne hle (by rw [beta_eq hirr ha hb, he, neg_zero, max_self, add_zero])

theorem nu_symm (a b : V) : nu χ a b = nu χ b a := min_comm _ _

theorem law2 (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b) :
    nu χ a b ≤ 0 ∧ (nu χ a b = 0 ↔ Compat χ a b) := by
  rcases le_total (col χ a) (col χ b) with h | h
  · exact law2_ord hirr ha hb hne h
  · rw [nu_symm, compat_symm ha hb]
    exact law2_ord hirr hb ha hne.symm h

/-! ### Rotation of the vectors `l_a` -/

theorem lpt_neg (a : V) : lpt χ (-a) = -lpt χ a := by
  rw [P6DICTCAux.lpt_eq, P6DICTCAux.lpt_eq, P6DICTCAux.lam_neg]

theorem R_T {a : V} (h : SUP1.Terminal χ a) : Rphi χ a = -a := by
  unfold Rphi
  rcases h with h | h
  · rw [if_pos h]
  · by_cases h' : ∃ i, χ.colour i = false ∧ a = simpleRoot i
    · rw [if_pos h']
    · rw [if_neg h', if_pos h]

theorem l_T {a : V} (h : SUP1.Terminal χ a) : lpt χ (Rphi χ a) = -lpt χ a := by rw [R_T h, lpt_neg]

theorem R_N {a : V} (h : ¬ SUP1.Terminal χ a) : Rphi χ a = σ (χ.prod true * χ.prod false) a := by
  unfold Rphi
  rw [if_neg fun h' => h (Or.inl h'), if_neg fun h' => h (Or.inr h')]

theorem l_N {a : V} (h : ¬ SUP1.Terminal χ a) : lpt χ (Rphi χ a) = σ (χ.prod false * χ.prod true) (lpt χ a) := by
  rw [R_N h, lpt, lpt, F44.Orth.xv_cox, ← F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]

theorem d_diff {a : V} (h : ¬ SUP1.Terminal χ a) : dvec χ a = lpt χ a - lpt χ (Rphi χ a) := by
  have h1 := congrArg (σ (χ.prod false)) (F44.Bridge.xv_sub cs χ a)
  rw [map_sub] at h1
  rw [d_N h, R_N h, lpt, lpt, F44.Orth.xv_cox, h1]

theorem root_unit {r : V} (hr : r ∈ roots cs) : G r r = 1 := by
  obtain ⟨w, i, rfl⟩ := hr
  exact F16.Glue.geometricForm_root_self cs w i

/-! ### The last labels -/

theorem last_T (k : B) : SUP1.Terminal χ (last χ k) := by
  unfold last
  by_cases h : χ.colour k = true
  · rw [if_pos h]; exact Or.inr ⟨k, h, rfl⟩
  · rw [if_neg h]; exact Or.inl ⟨k, by simpa using h, rfl⟩

theorem T_last {a : V} (h : SUP1.Terminal χ a) : ∃ k, a = last χ k := by
  rcases h with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨k, by simp [last, hk]⟩
  · exact ⟨k, by simp [last, hk]⟩

theorem last_mem (k : B) : last χ k ∈ aPos cs := by
  rw [F16.mem_aPos]
  unfold last
  by_cases h : χ.colour k = true
  · rw [if_pos h]; exact Or.inr ⟨k, rfl⟩
  · rw [if_neg h]; exact Or.inl (F26.Glue.simpleRoot_mem_positiveRoots cs k)

theorem pairL (k : B) (x : V) : G (lpt χ (last χ k)) x = -(x k / 2) := by
  have h1 : lpt χ (last χ k) = -TWM.fundW M k := P6DICTCAux.lpt_last k
  have h2 := HXE1Aux.weight_pair cs k x
  unfold E1.formP at h2
  rw [h1, map_neg, LinearMap.neg_apply]
  linarith

theorem pairL' (k : B) (x : V) : G x (lpt χ (last χ k)) = -(x k / 2) := by
  rw [F16.Glue.geometricForm_comm, pairL]

theorem col_first (i : B) : col χ (if χ.colour i = false then -simpleRoot i else simpleRoot i) ≤ 1 := by
  by_cases h : χ.colour i = false
  · rw [if_pos h]
    have h1 : (-simpleRoot i : V) ∈ lev χ 0 := (F44.Bridge.mem_lev_zero χ _).mpr ⟨i, h, rfl⟩
    exact (Nat.sInf_le (s := {j : ℕ | (-simpleRoot i : V) ∈ lev χ j}) h1).trans (Nat.zero_le 1)
  · rw [if_neg h]
    have h1 : (simpleRoot i : V) ∈ lev χ 1 := (F44.Bridge.mem_lev_one χ _).mpr ⟨i, by simpa using h, rfl⟩
    exact Nat.sInf_le (s := {j : ℕ | (simpleRoot i : V) ∈ lev χ j}) h1

theorem first_mem (i : B) : (if χ.colour i = false then -simpleRoot i else simpleRoot i) ∈ aPos cs := by
  rw [F16.mem_aPos]
  by_cases h : χ.colour i = false
  · rw [if_pos h]; exact Or.inr ⟨i, rfl⟩
  · rw [if_neg h]; exact Or.inl (F26.Glue.simpleRoot_mem_positiveRoots cs i)

theorem first_last (i : B) : (if χ.colour i = false then -simpleRoot i else simpleRoot i) = -last χ i := by
  unfold last
  cases h : χ.colour i <;> simp

/-- `d_a` has coefficients `≥ 0`. -/
theorem d_nonneg (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) (k : B) : 0 ≤ dvec χ a k := by
  by_cases h : SUP1.Terminal χ a
  · rw [d_T h]; exact le_rfl
  · have h1 := (law1 hirr ha (first_mem (cs := cs) (χ := χ) k) h).1 ((col_first k).trans (by omega))
    rw [first_last, lpt_neg, map_neg, pairL'] at h1
    linarith

theorem label_root {a : V} (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rcases (F16.mem_aPos cs a).mp ha with h | ⟨i, rfl⟩
  · exact h.1
  · exact (F16.Glue.neg_mem_roots_iff cs _).mpr (F16.Glue.simpleRoot_mem_roots cs i)

theorem act_root {r : V} (w : W) (hr : r ∈ roots cs) : σ w r ∈ roots cs := by
  obtain ⟨u, i, rfl⟩ := hr
  exact ⟨w * u, i, F16.Glue.geometricRepresentation_mul_apply cs w u _⟩

theorem d_pos (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) (h : ¬ SUP1.Terminal χ a) : dvec χ a ∈ positiveRoots cs :=
  ⟨by rw [d_N h]; exact act_root _ (label_root ha), d_nonneg hirr ha⟩

theorem refl_apply {r : V} (hr : r ∈ roots cs) (v : V) : reflectIn M r v = v - (2 * G v r) • r := by
  unfold reflectIn
  rw [root_unit hr, div_one]

theorem isometry (w : W) (x y : V) : G (σ w x) (σ w y) = G x y := F16.Glue.geometricForm_geometricRepresentation cs w x y

theorem dvectors (hirr : IsIrreducible M) : DVectors χ := by
  refine ⟨fun a ha h => ?_, fun a h => l_T h⟩
  have h1 := d_pos hirr ha h
  have h2 := d_diff h
  have h3 := l_N h
  have h4 : G (lpt χ a - dvec χ a) (lpt χ a - dvec χ a) = G (lpt χ a) (lpt χ a) := by
    have : lpt χ a - dvec χ a = σ (χ.prod false * χ.prod true) (lpt χ a) := by rw [h2, h3]; abel
    rw [this, isometry]
  have h5 : G (dvec χ a) (lpt χ a) = G (dvec χ a) (dvec χ a) / 2 := by
    simp only [map_sub, LinearMap.sub_apply] at h4
    rw [F16.Glue.geometricForm_comm (lpt χ a) (dvec χ a)] at h4
    linarith
  refine ⟨h1, by rw [h2, h3], h5, ?_, h3⟩
  rw [refl_apply h1.1, F16.Glue.geometricForm_comm, h5, root_unit h1.1, ← h3, h2]
  norm_num

theorem beta_formula (hirr : IsIrreducible M) : BetaFormula χ := by
  intro a ha b hb
  refine ⟨beta_eq hirr ha hb, fun h => ?_⟩
  have h1 := ((dvectors hirr (χ := χ)).1 a ha h)
  have h2 : reflectIn M (dvec χ a) (lpt χ a) = lpt χ a - dvec χ a := by
    rw [h1.2.2.2.1, h1.2.1]; abel
  rw [beta_eq hirr ha hb, h2, map_sub, LinearMap.sub_apply]
  rcases le_total 0 (G (dvec χ a) (lpt χ b)) with h3 | h3
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-! ### Corollary 3.6 and Lemma 3.7 -/

theorem isG_iff (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) {b : V} (hb : b ∈ C) :
    G (lpt χ b) (lpt χ a - g) = min 0 (G (dvec χ a) (lpt χ b)) := by
  rw [map_sub, hg b hb, beta_eq hirr ha (cluster_labels hC hb), F16.Glue.geometricForm_comm (lpt χ b)]
  rcases le_total 0 (G (dvec χ a) (lpt χ b)) with h3 | h3
  · rw [max_eq_left (by linarith), min_eq_left h3]; ring
  · rw [max_eq_right (by linarith), min_eq_right h3]; ring

theorem g_formula (hirr : IsIrreducible M) : GFormula χ := by
  intro C hC
  constructor
  · have h1 : ∀ b ∈ C, ∃ r : V, r ∈ positiveRoots cs ∧ G r (lpt χ b) ≠ 0 ∧ ∀ b' ∈ C, b' ≠ b → G r (lpt χ b') = 0 := by
      intro b hb
      obtain ⟨D, hD, r, hw, hoff⟩ := wall_at_label hC hb
      refine ⟨r, hw.2.2.1, single_wall_pair hirr hC hw hoff, fun b' hb' hne => ?_⟩
      rw [F16.Glue.geometricForm_comm]
      apply hw.2.2.2
      refine Finset.mem_inter.mpr ⟨hb', ?_⟩
      by_contra hn
      have : b' ∈ C \ D := Finset.mem_sdiff.mpr ⟨hb', hn⟩
      rw [hoff, Finset.mem_singleton] at this
      exact hne this
    choose! r hr using h1
    exact ⟨r, hr⟩
  · intro r hr a ha g hg
    have h2 : lpt χ a - g = ∑ b ∈ C, (min 0 (G (dvec χ a) (lpt χ b)) / G (r b) (lpt χ b)) • r b := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro b hb
      rw [F16.Glue.geometricForm_comm, isG_iff hirr hC ha hg hb, map_sum, LinearMap.sum_apply, Finset.sum_eq_single b]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hr b hb).1]
      · intro b' hb' hne
        rw [map_smul, LinearMap.smul_apply, (hr b' hb').2 b hb (Ne.symm hne), smul_zero]
      · intro hn; exact absurd hb hn
    rw [← h2]; abel

theorem trivial_iff (hirr : IsIrreducible M) {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    Partner χ C D 1 ↔ ∀ a ∈ D, ∀ b ∈ C, 0 ≤ G (dvec χ a) (lpt χ b) := by
  have key : ∀ a ∈ D, ∀ b ∈ C, (G (lpt χ b) (σ 1 (lpt χ a)) = beta χ a b ↔ 0 ≤ G (dvec χ a) (lpt χ b)) := by
    intro a ha b hb
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricForm_comm,
      beta_eq hirr (cluster_labels hD ha) (cluster_labels hC hb), left_eq_add]
    constructor
    · intro h
      have := le_max_right 0 (-(G (dvec χ a) (lpt χ b)))
      linarith
    · intro h; exact max_eq_left (by linarith)
  exact ⟨fun h a ha b hb => (key a ha b hb).mp (h b hb a ha), fun h b hb a ha => (key a ha b hb).mpr (h a ha b hb)⟩

theorem face_compat {C : Finset V} (hC : C ∈ clusters χ) {a b : V} (ha : a ∈ C) (hb : b ∈ C) (h : a ≠ b) : Compat χ a b :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2 a ha b hb h

theorem cluster_of {C : Finset V} (h1 : C ⊆ aPos cs) (h2 : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Compat χ a b)
    (h3 : C.card = Fintype.card B) : C ∈ clusters χ := by
  have hf : C ∈ gammaC χ := (F16.CpfApi.mem_gammaC_iff χ C).mpr ⟨h1, h2⟩
  apply HXP6S3Aux.mem_clusters_iff.mpr
  exact ⟨hf, fun E hE hCE => Finset.eq_of_subset_of_card_le hCE (h3 ▸ (F60.gamma_pure cs χ E hE).1)⟩

theorem last_inj : Function.Injective (last χ) := P6DICTCAux.lastOf_inj

theorem first_cluster (hirr : IsIrreducible M) : first χ ∈ clusters χ := by
  apply cluster_of
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact first_mem i
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hi := col_first (cs := cs) (χ := χ) i
    have hj := col_first (cs := cs) (χ := χ) j
    rcases le_total (col χ (if χ.colour i = false then -simpleRoot i else simpleRoot i))
      (col χ (if χ.colour j = false then -simpleRoot j else simpleRoot j)) with h | h
    · exact compat_of_near hirr (first_mem i) (first_mem j) hne h (by omega)
    · exact (compat_symm (first_mem i) (first_mem j)).mpr (compat_of_near hirr (first_mem j) (first_mem i) hne.symm h (by omega))
  · unfold first
    rw [Finset.card_image_of_injective, Finset.card_univ]
    intro i j h
    change (if χ.colour i = false then -simpleRoot i else simpleRoot i) =
      (if χ.colour j = false then -simpleRoot j else simpleRoot j) at h
    rw [first_last, first_last] at h
    exact last_inj (neg_injective h)

theorem trivial_partners (hirr : IsIrreducible M) : TrivialPartners χ := by
  refine ⟨fun C hC D hD => trivial_iff hirr hC hD, fun C hC => ?_, first_cluster hirr, fun D hD => ?_⟩
  · refine (trivial_iff hirr hC hC).mpr fun a ha b hb => ?_
    have hapos := cluster_labels hC ha
    by_cases hab : a = b
    · subst hab
      by_cases h : SUP1.Terminal χ a
      · rw [d_T h, map_zero, LinearMap.zero_apply]
      · rw [((dvectors hirr (χ := χ)).1 a hapos h).2.2.1, root_unit (d_pos hirr hapos h).1]; norm_num
    · have h1 := ((law2 hirr hapos (cluster_labels hC hb) hab).2).mpr (face_compat hC ha hb hab)
      rw [← h1]; exact min_le_left _ _
  · refine (trivial_iff hirr (first_cluster hirr) hD).mpr fun a ha b hb => ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    rw [first_last, lpt_neg, map_neg, pairL']
    have := d_nonneg (χ := χ) hirr (cluster_labels hD ha) k
    linarith

/-! ### Rotation -/

theorem R_mem (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := (F72.Rot.compat_rot cs hirr χ a ha).1

theorem col_R (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) (h : ¬ SUP1.Terminal χ a) : col χ (Rphi χ a) = col χ a + 2 := by
  have h1 := not_T_col hirr ha h
  exact HXP6S3Aux.col_eq_at_level hirr (by omega) (F72.Prim.Rphi_mem_lev χ (column_data (χ := χ) hirr ha).2)

theorem R_T_not {a : V} (h : SUP1.Terminal χ a) : ¬ SUP1.Terminal χ (Rphi χ a) := by
  intro h'
  obtain ⟨k, rfl⟩ := T_last h
  obtain ⟨j, hj⟩ := T_last h'
  have h1 := congrArg (fun v => G (lpt χ v) (simpleRoot k)) hj
  simp only [l_T h, map_neg, LinearMap.neg_apply, pairL] at h1
  have h2 : (simpleRoot k : V) k = 1 := by simp [simpleRoot]
  have h3 : 0 ≤ (simpleRoot k : V) j := by
    by_cases hkj : j = k
    · subst hkj; rw [h2]; norm_num
    · simp [simpleRoot, Finsupp.single_apply, Ne.symm hkj]
  rw [h2] at h1
  linarith

theorem eps_T {a : V} (h : SUP1.Terminal χ a) : eps χ a = -1 := if_pos h
theorem eps_N {a : V} (h : ¬ SUP1.Terminal χ a) : eps χ a = 1 := if_neg h

theorem beta_rot (hirr : IsIrreducible M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) :
    beta χ (Rphi χ a) (Rphi χ b) = eps χ a * eps χ b * beta χ a b := by
  rw [beta_eq hirr (R_mem hirr ha) (R_mem hirr hb), beta_eq hirr ha hb]
  by_cases Ta : SUP1.Terminal χ a <;> by_cases Tb : SUP1.Terminal χ b
  · -- both last
    have h1 := R_T_not Ta
    obtain ⟨j, rfl⟩ := T_last Tb
    have h2 := d_nonneg (χ := χ) hirr (R_mem (χ := χ) hirr ha) j
    rw [eps_T Ta, eps_T Tb, d_T Ta, l_T Ta, l_T Tb]
    simp only [map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply, pairL' j (dvec χ (Rphi χ a))]
    rw [max_eq_left (by linarith)]
    simp
  · -- `a` last
    obtain ⟨k, rfl⟩ := T_last Ta
    have h1 := R_T_not Ta
    have h2 := d_nonneg (χ := χ) hirr hb k
    have h3 : dvec χ (Rphi χ (last χ k)) = -lpt χ (last χ k) + σ (χ.prod false * χ.prod true) (lpt χ (last χ k)) := by
      rw [d_diff h1, l_N h1, l_T Ta, map_neg]; abel
    have h4 : lpt χ (Rphi χ b) = lpt χ b - dvec χ b := by rw [d_diff Tb]; abel
    have h5 : G (σ (χ.prod false * χ.prod true) (lpt χ (last χ k))) (lpt χ (Rphi χ b)) = G (lpt χ (last χ k)) (lpt χ b) := by
      rw [l_N Tb, isometry]
    have h6 : G (lpt χ (last χ k)) (lpt χ (Rphi χ b)) = G (lpt χ (last χ k)) (lpt χ b) + dvec χ b k / 2 := by
      rw [h4, map_sub, pairL k (dvec χ b)]; ring
    rw [eps_T Ta, eps_N Tb, d_T Ta, h3, l_T Ta]
    simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, map_zero, LinearMap.zero_apply, h5, h6]
    rw [max_eq_right (by linarith)]
    simp only [neg_zero, max_self]; ring
  · -- `b` last
    obtain ⟨j, rfl⟩ := T_last Tb
    have h1 := d_nonneg (χ := χ) hirr (R_mem (χ := χ) hirr ha) j
    have h2 := d_nonneg (χ := χ) hirr ha j
    have h3 : lpt χ (Rphi χ a) = lpt χ a - dvec χ a := by rw [d_diff Ta]; abel
    rw [eps_N Ta, eps_T Tb, l_T Tb]
    simp only [map_neg, pairL' j (dvec χ (Rphi χ a)), pairL' j (dvec χ a), pairL' j (lpt χ a), pairL' j (lpt χ (Rphi χ a))]
    rw [max_eq_left (by linarith), max_eq_right (by linarith), h3, Finsupp.sub_apply]
    ring
  · -- neither
    rw [eps_N Ta, eps_N Tb, one_mul, one_mul]
    have h1 : G (lpt χ (Rphi χ a)) (lpt χ (Rphi χ b)) = G (lpt χ a) (lpt χ b) := by rw [l_N Ta, l_N Tb, isometry]
    rw [h1]
    congr 1
    by_cases TR : SUP1.Terminal χ (Rphi χ a)
    · have h2 := (terminal_iff hirr (R_mem hirr ha)).mp TR
      rw [col_R hirr ha Ta] at h2
      have h3 := not_T_col hirr hb Tb
      have h4 := (law1 hirr ha hb Ta).1 (by omega)
      rw [d_T TR, map_zero, LinearMap.zero_apply, neg_zero, max_self, max_eq_left (by linarith)]
    · have h2 : dvec χ (Rphi χ a) = σ (χ.prod false * χ.prod true) (dvec χ a) := by
        rw [d_diff TR, d_diff Ta, l_N TR, map_sub, ← l_N Ta]
      rw [h2, l_N Tb, isometry]

theorem image_cluster (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) : C.image (Rphi χ) ∈ clusters χ := by
  have hsub := cluster_labels hC
  have hinj : Set.InjOn (Rphi χ) C := (F44.Bridge.rphi_bijOn cs χ).injOn.mono (by exact_mod_cast hsub)
  apply cluster_of
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact R_mem hirr (hsub hb)
  · intro a ha a' ha' hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ha'
    exact (((F72.Rot.compat_rot cs hirr χ b (hsub hb)).2 b' (hsub hb')).1).mp
      (face_compat hC hb hb' fun e => hne (e ▸ rfl))
  · rw [Finset.card_image_of_injOn hinj]
    exact HXP6S3Aux.card_of_mem_clusters hC

/-- The element `u_C`: the rotation maps the facet `(C, 1)` of `X` to a facet `(RC, u_C⁻¹ ...)`. -/
theorem rot_element (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) :
    ∃ z : W, ∀ b ∈ C, σ z (lpt χ (Rphi χ b)) = eps χ b • lpt χ b := by
  have hface : cfacet χ C (1 : W) ∈ cpf cs χ := P6DIHLINK.cpf_iff.mpr ⟨C, (P6DIHLINK.cluster_iff.mp hC).1, 1, rfl⟩
  have hverts := F16.cpf_face_subset_verts cs χ _ hface
  have hL := F72.Rot.levelsL1_of cs hirr χ
  have hSR := P6DIHLINK.fx_aut (χ := χ) hirr F16.Refl.SR
  have hS := P6DIHLINK.fx_aut (χ := χ) hirr F16.Refl.S
  have h1 : (cfacet χ C (1 : W)).image (Fx χ F16.Refl.SR) ∈ cpf cs χ := (hSR.1.2 _ hverts).mp hface
  have h2 : ((cfacet χ C (1 : W)).image (Fx χ F16.Refl.SR)).image (Fx χ F16.Refl.S) ∈ cpf cs χ :=
    (hS.1.2 _ (F16.cpf_face_subset_verts cs χ _ h1)).mp h1
  obtain ⟨E, _, z, hz⟩ := P6DIHLINK.cpf_iff.mp h2
  refine ⟨z, fun b hb => ?_⟩
  have hv : vtx χ (1 : W) b ∈ cfacet χ C (1 : W) := Finset.mem_image_of_mem _ hb
  have hvv := hverts hv
  have h3 := hL
  have hR := (F44.RLift.rlift cs χ hL _ hvv).1
  have h4 : Fx χ F16.Refl.S (Fx χ F16.Refl.SR (vtx χ (1 : W) b)) = Rx χ (vtx χ (1 : W) b) := by
    have h5 : Rx χ (vtx χ (1 : W) b) ∈ verts (cpf cs χ) := by
      rw [F18.OptApi.mem_verts_iff_singleton]
      have hb' := cluster_labels hC hb
      refine P6DIHLINK.cpf_iff.mpr ⟨{Rphi χ b}, ?_, chooseU χ b (vtx χ (1 : W) b).pt * kappa χ b * (χ.prod false)⁻¹, ?_⟩
      · refine (F16.CpfApi.mem_gammaC_iff χ _).mpr ⟨fun x hx => (Finset.mem_singleton.mp hx) ▸ R_mem hirr hb', ?_⟩
        intro x hx y hy hxy
        exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
      · rw [cfacet, Finset.image_singleton]
        congr 1
        unfold vtx Rx lpt
        congr 1
        rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
    exact hS.2 _ h5
  have h7 : Rx χ (vtx χ (1 : W) b) ∈ cfacet χ E z := by
    rw [hz, ← h4]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp h7
  rw [hR] at he
  have h8 : e = Rphi χ b := congrArg CPFVtx.root he
  have h9 := congrArg CPFVtx.pt he
  subst h8
  change σ z (lpt χ (Rphi χ b)) = _ at h9
  rw [h9]
  have h10 : (vtx χ (1 : W) b).pt = lpt χ b := F16.Glue.geometricRepresentation_one_apply cs _
  by_cases h : SUP1.Terminal χ b
  · rw [eps_T h, neg_one_smul, ← h10]
    exact if_pos h
  · rw [eps_N h, one_smul, ← h10]
    exact if_neg h

theorem isG_unique (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g g' : V} (hg : IsG χ C a g)
    (hg' : IsG χ C a g') : g = g' := by
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [F16.Glue.geometricForm_comm g, F16.Glue.geometricForm_comm g', hg b hb, hg' b hb]

theorem adjoint (w : W) (x y : V) : G x (σ w⁻¹ y) = G (σ w x) y := by
  conv_lhs => rw [← isometry (cs := cs) w x (σ w⁻¹ y), F16.Glue.geometricRepresentation_apply_inv_apply]

theorem eps_sq (a : V) : eps χ a * eps χ a = 1 := by unfold eps; split_ifs <;> norm_num

theorem rotation (hirr : IsIrreducible M) : Rotation χ := by
  refine ⟨fun a ha b hb => beta_rot hirr ha hb, fun C hC => ⟨image_cluster hirr hC, ?_⟩⟩
  obtain ⟨u, hu⟩ := rot_element hirr hC
  refine ⟨u, hu, fun a ha g hg => ?_⟩
  intro c hc
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  rw [beta_rot hirr ha (cluster_labels hC hb), map_smul, smul_eq_mul, adjoint, hu b hb, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hg b hb]
  ring

theorem in_cluster {S : Finset V} (h1 : S ⊆ aPos cs) (h2 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Compat χ a b) :
    ∃ D ∈ clusters χ, S ⊆ D := extend_face ((F16.CpfApi.mem_gammaC_iff χ S).mpr ⟨h1, h2⟩)

theorem pair_cluster {a a' : V} (ha : a ∈ aPos cs) (ha' : a' ∈ aPos cs) (h : a = a' ∨ Compat χ a a') :
    ∃ D ∈ clusters χ, a ∈ D ∧ a' ∈ D := by
  obtain ⟨D, hD, hS⟩ := in_cluster (χ := χ) (S := {a, a'}) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · rw [Finset.mem_singleton.mp hx]; exact ha') (by
      intro x hx y hy hxy
      have hsym := compat_symm (χ := χ) ha ha'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h.resolve_left hxy
      · exact hsym.mp (h.resolve_left hxy.symm)
      · exact absurd rfl hxy)
  exact ⟨D, hD, hS (Finset.mem_insert_self _ _), hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

theorem gram_inv (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a a' g g' : V} (ha : a ∈ aPos cs)
    (ha' : a' ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ C a' g') (h : a = a' ∨ Compat χ a a') :
    G g g' = G (lpt χ a) (lpt χ a') := by
  obtain ⟨D, hD, h1, h2⟩ := pair_cluster ha ha' h
  obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
  rw [isG_unique hirr hC hg (g' := σ ρ (lpt χ a)) (fun b hb => hρ b hb a h1),
    isG_unique hirr hC hg' (g' := σ ρ (lpt χ a')) (fun b hb => hρ b hb a' h2), isometry]

theorem gram_coord (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a a' g g' : V}
    (hg : IsG χ C a g) (hg' : IsG χ C a' g') :
    let Gr : Matrix C C ℝ := Matrix.of fun b b' => G (lpt χ b.1) (lpt χ b'.1)
    IsUnit Gr.det ∧ G g g' = dotProduct (fun b : C => beta χ a b.1) (Matrix.mulVec Gr⁻¹ fun b : C => beta χ a' b.1) := by
  intro Gr
  have hker : ∀ x : C → ℝ, Matrix.mulVec Gr x = 0 → x = 0 := by
    intro x hx
    let v : V := ∑ b : C, x b • lpt χ b.1
    have hv : v = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro b hb
      rw [map_zero, LinearMap.zero_apply, F16.Glue.geometricForm_comm, map_sum]
      have := congrFun hx ⟨b, hb⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have hli := HXP6JUAux.lpt_linearIndependent_of_face hirr (HXP6S3Aux.mem_clusters_iff.mp hC).1
    exact funext fun b => (Fintype.linearIndependent_iff.mp hli) x hv b
  have hdet : IsUnit Gr.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hx0 (hker x hx)
  refine ⟨hdet, ?_⟩
  let y : C → ℝ := Matrix.mulVec Gr⁻¹ fun b : C => beta χ a' b.1
  have hy : Matrix.mulVec Gr y = fun b : C => beta χ a' b.1 := by
    show Matrix.mulVec Gr (Matrix.mulVec Gr⁻¹ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hg'' : g' = ∑ b : C, y b • lpt χ b.1 := by
    refine isG_unique hirr hC hg' ?_
    intro b hb
    have := congrFun hy ⟨b, hb⟩
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hg'', map_sum]
  show _ = ∑ b : C, beta χ a b.1 * y b
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, F16.Glue.geometricForm_comm, hg b.1 b.2, mul_comm]

theorem gram_identity (hirr : IsIrreducible M) : GramIdentity χ :=
  fun _ hC _ ha _ ha' _ _ hg hg' => ⟨gram_inv hirr hC ha ha' hg hg', gram_coord hirr hC hg hg'⟩

theorem isG_last (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (h : SUP1.Terminal χ a) (hg : IsG χ C a g) : g = lpt χ a := by
  refine isG_unique hirr hC hg fun b hb => ?_
  rw [beta_eq hirr ha (cluster_labels hC hb), d_T h, map_zero, LinearMap.zero_apply, neg_zero, max_self, add_zero,
    F16.Glue.geometricForm_comm]

theorem theta (hirr : IsIrreducible M) : Theta χ := by
  refine ⟨fun C hC a ha a' ha' h g g' q q' hg hg' hq hq' => ?_, fun k => ⟨pairL k, fun C hC a' ha' g g' hg hg' => ?_⟩⟩
  · have h1 := gram_inv hirr hC ha ha' hg hg' h
    have h2 := gram_inv hirr (image_cluster hirr hC) (R_mem hirr ha) (R_mem hirr ha') hq hq' (by
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (((F72.Rot.compat_rot cs hirr χ a ha).2 a' ha').1.mp h))
    rw [h1, h2, sub_self, sub_self, mul_zero]
  · rw [isG_last hirr hC (last_mem k) (last_T k) hg, ← map_sub, pairL, Finsupp.sub_apply, Finsupp.sub_apply]
    ring

theorem base (hirr : IsIrreducible M) : Base χ := by
  intro a' ha' hT k hk C hC g' hg'
  have hne : last χ k ≠ a' := fun e => hT (e ▸ last_T k)
  have hc : Compat χ (last χ k) a' := by
    refine ((law2 hirr (last_mem k) ha' hne).2).mp ?_
    unfold nu
    rw [d_T (last_T k), map_zero, LinearMap.zero_apply, pairL', hk]
    norm_num
  obtain ⟨g, hg⟩ : ∃ g, IsG χ C (last χ k) g := by
    refine ⟨lpt χ (last χ k), fun b hb => ?_⟩
    rw [beta_eq hirr (last_mem k) (cluster_labels hC hb), d_T (last_T k), map_zero, LinearMap.zero_apply, neg_zero, max_self,
      add_zero, F16.Glue.geometricForm_comm]
  have h1 := ((theta hirr (χ := χ)).2 k).2 C hC a' ha' g g' hg hg'
  rw [gram_inv hirr hC (last_mem k) ha' hg hg' (Or.inr hc), sub_self] at h1
  linarith

theorem partners_folds (hirr : IsIrreducible M) : PartnersAndFolds χ := by
  refine ⟨fun C hC D hD => ?_, fun C hC a ha => ?_, fun C hC C' hC' D hD r hw v v' hv hv' => ?_⟩
  · obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
    exact ⟨ρ, hρ, fun ρ' h' => HXP6JUAux.partner_unique hirr hC hD h' hρ⟩
  · obtain ⟨D, hD, haD, _⟩ := pair_cluster (χ := χ) ha ha (Or.inl rfl)
    obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
    exact ⟨σ ρ (lpt χ a), fun b hb => hρ b hb a haD, fun g' hg' => isG_unique hirr hC hg' fun b hb => hρ b hb a haD⟩
  · exact HXP6S2Aux.fold_solutions_of_gramLabel hirr (HXP6S2Aux.gramLabel_of_compatible hirr) hC hC' hD hw hv hv'

theorem law1_full (hirr : IsIrreducible M) : PairingLaw χ :=
  ⟨fun _ ha _ hb h => ⟨(law1 hirr ha hb h).1, fun e => le_antisymm ((law1 hirr ha hb h).2 (by omega))
      ((law1 hirr ha hb h).1 (by omega)), fun e => (law1 hirr ha hb h).2 (by omega)⟩,
    fun _ ha _ hb hne => law2 hirr ha hb hne⟩

end HXP6SEC3Aux

theorem P6SEC3.unitProof_P6SEC3 : P6SEC3.UNIT_P6SEC3 := by
  intro B W _ M _ _ cs hirr χ
  exact ⟨HXP6SEC3Aux.law1_full hirr, HXP6SEC3Aux.dvectors hirr, HXP6SEC3Aux.beta_formula hirr, HXP6SEC3Aux.g_formula hirr,
    HXP6SEC3Aux.trivial_partners hirr, HXP6SEC3Aux.rotation hirr, HXP6SEC3Aux.gram_identity hirr, HXP6SEC3Aux.theta hirr,
    HXP6SEC3Aux.base hirr, HXP6SEC3Aux.partners_folds hirr⟩
