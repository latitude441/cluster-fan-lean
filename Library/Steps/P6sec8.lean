/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P6lkgen
public import Library.Steps.P6pre
public import Library.Steps.P6sqi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6SEC8

open F1 F16 P6V P6DOM Classical

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The label `a` stands before the label `b` in the list `L`. -/
def Before (L : List (B →₀ ℝ)) (a b : B →₀ ℝ) : Prop := ∃ L₁ L₂, L = L₁ ++ b :: L₂ ∧ a ∈ L₁

/-- `L` lists the labels (the almost positive roots) by column, and in each column in any fixed way; `ν a = i(a)` is the node
of the chain of `a`: it has the colour of the column of `a`, and `l_a = u_p ω_{i(a)}` for `p = col(a)`. -/
structure LabelOrder (χ : Bicolouring cs) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) : Prop where
  nodup : L.Nodup
  mem : ∀ a, a ∈ L ↔ a ∈ aPos cs
  sorted : L.Pairwise (fun a b => col χ a ≤ col χ b)
  colour : ∀ a ∈ aPos cs, χ.colour (ν a) = decide (col χ a % 2 = 1)
  node : ∀ a ∈ aPos cs, lpt χ a = CoxeterSystem.geometricRepresentation cs (P6PRE.Pw χ (col χ a)) (P6PRE.fw M (ν a))

/-- `U^C_a`: the product, in the order of the word `Q`, of the letters outside `C` at the places up to `a`, the place of `a`
included; the letter at the place of `x` is `s_{i(x)}`. -/
noncomputable def U (cs : CoxeterSystem M W) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : W :=
  ((L.filter (fun x => decide (x ∉ C ∧ (Before L x a ∨ x = a)))).map (fun x => cs.simple (ν x))).prod

/-- The weight function `y^C_a = U^C_a ω_{i(a)}`. -/
noncomputable def y (cs : CoxeterSystem M W) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (U cs ν L C a) (P6PRE.fw M (ν a))

/-- The root function `q^C_x = U^C_x α_{i(x)}`. -/
noncomputable def q (cs : CoxeterSystem M W) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (x : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (U cs ν L C x) (simpleRoot (ν x))

/-- The vector `g^C_a`: the vector with `(l_b, g) = β_a(l_b)` for every `b ∈ C`. -/
noncomputable def gv (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : B →₀ ℝ := Classical.epsilon (IsG χ C a)

/-- `C = E ∪ {x}` and `C' = E ∪ {x'}` are adjacent clusters. -/
def Adj (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (x x' : B →₀ ℝ) : Prop :=
  C ∈ clusters χ ∧ C' ∈ clusters χ ∧ x ∈ C ∧ x ∉ C' ∧ x' ∈ C' ∧ x' ∉ C ∧ ∀ b, b ≠ x → b ≠ x' → (b ∈ C ↔ b ∈ C')

/-- The arrow `C → C'`: `C = E ∪ {x}` and `C' = E ∪ {x'}` are adjacent with `x` before `x'`. -/
def Arrow (χ : Bicolouring cs) (L : List (B →₀ ℝ)) (C C' : Finset (B →₀ ℝ)) : Prop :=
  ∃ x x', Adj χ C C' x x' ∧ Before L x x'

/-- `C ≤ C'`: equality or a chain of arrows. -/
def Le (χ : Bicolouring cs) (L : List (B →₀ ℝ)) : Finset (B →₀ ℝ) → Finset (B →₀ ℝ) → Prop := Relation.ReflTransGen (Arrow χ L)

/-- `Ω(C)`: the labels `x ∈ C` whose flip is an arrow `C → C'`. -/
noncomputable def Om (χ : Bicolouring cs) (L : List (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C.filter (fun x => ∃ C' x', Adj χ C C' x x' ∧ Before L x x')

/-- `D` covers the vector `v` (for the fixed cluster `C₀`): `Ω(C₀) ⊆ D`, and in `v = ∑_{a ∈ D} t_a g^{C₀}_a` the coefficient
is negative on `(D ∩ C₀) \ Ω` and positive on `D \ C₀`. -/
def Covers (χ : Bicolouring cs) (L : List (B →₀ ℝ)) (C₀ D : Finset (B →₀ ℝ)) (v : B →₀ ℝ) : Prop :=
  D ∈ clusters χ ∧ Om χ L C₀ ⊆ D ∧ ∃ t : (B →₀ ℝ) → ℝ, v = ∑ a ∈ D, t a • gv χ C₀ a ∧
    (∀ a ∈ D, a ∈ C₀ → a ∉ Om χ L C₀ → t a < 0) ∧ (∀ a ∈ D, a ∉ C₀ → 0 < t a)

/-- `p(C) = ∑_a g^C_a`, the sum over all labels. -/
noncomputable def pp (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : B →₀ ℝ := ∑ a ∈ aPos cs, gv χ C a

/-- `s(b) = ∑_a β_a(l_b)`, the sum over all labels. -/
noncomputable def ss (χ : Bicolouring cs) (b : B →₀ ℝ) : ℝ := ∑ a ∈ aPos cs, beta χ a b

/-- Lemma 8.4 (flips). -/
def L84 (χ : Bicolouring cs) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) : Prop :=
  ∀ C C' x x', Adj χ C C' x x' → Before L x x' →
    (q cs ν L C x ∈ positiveRoots cs ∧ q cs ν L C' x' = -q cs ν L C x ∧
      ∀ b ∈ C, b ≠ x → q cs ν L C' b = q cs ν L C b ∨ q cs ν L C' b = reflectIn M (q cs ν L C x) (q cs ν L C b)) ∧
    ((∀ a ∈ aPos cs, (a = x ∨ (Before L x a ∧ Before L a x')) → y cs ν L C' a = reflectIn M (q cs ν L C x) (y cs ν L C a)) ∧
      ∀ a ∈ aPos cs, ¬ (a = x ∨ (Before L x a ∧ Before L a x')) → y cs ν L C' a = y cs ν L C a) ∧
    ((∀ a ∈ aPos cs, Before L x a → Before L a x' → 0 ≤ F16.CoxeterMatrix.geometricForm M (q cs ν L C x) (y cs ν L C a)) ∧
      0 < F16.CoxeterMatrix.geometricForm M (q cs ν L C x) (y cs ν L C x) ∧
      F16.CoxeterMatrix.geometricForm M (q cs ν L C x) (y cs ν L C x') < 0)

/-- Lemma 8.5 (the vectors `g^C_a` as prefix products); the third clause says that `q^C_x` or `-q^C_x` is the positive root of
the wall of `C` opposite to `x`, that is, the one positive root orthogonal to every `l_b`, `b ∈ C`, `b ≠ x`. -/
def L85 (χ : Bicolouring cs) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) : Prop :=
  ∀ C ∈ clusters χ,
    ((∀ b ∈ C, y cs ν L C b = lpt χ b) ∧
      (∀ x ∈ C, ∀ b ∈ C, x ≠ b → F16.CoxeterMatrix.geometricForm M (q cs ν L C x) (lpt χ b) = 0) ∧
      ∀ x ∈ C, ∃ r ∈ positiveRoots cs, (q cs ν L C x = r ∨ -q cs ν L C x = r) ∧
        (∀ r' ∈ positiveRoots cs, (∀ b ∈ C, b ≠ x → F16.CoxeterMatrix.geometricForm M r' (lpt χ b) = 0) ↔ r' = r) ∧
        ∃ C' x', Adj χ C C' x x' ∧ IsWall χ C C' r) ∧
    ∀ a ∈ aPos cs, gv χ C a = y cs ν L C a

/-- Corollary 8.8 (monotone vectors and convexity). -/
def L88 (χ : Bicolouring cs) (ν : (B →₀ ℝ) → B) (L : List (B →₀ ℝ)) : Prop :=
  (∀ C C', Arrow χ L C C' → ∀ a ∈ aPos cs, ∀ i, gv χ C' a i ≤ gv χ C a i) ∧
  (∀ C ∈ clusters χ, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, F16.CoxeterMatrix.geometricForm M (gv χ C a) (lpt χ b) ≤ beta χ a b) ∧
  ((∀ C ∈ clusters χ, ∀ b ∈ aPos cs, (b ∈ C → F16.CoxeterMatrix.geometricForm M (pp χ C) (lpt χ b) = ss χ b) ∧
      (b ∉ C → F16.CoxeterMatrix.geometricForm M (pp χ C) (lpt χ b) < ss χ b)) ∧
    ∀ C C' x x', Adj χ C C' x x' → Before L x x' →
      q cs ν L C x ∈ positiveRoots cs ∧ IsWall χ C C' (q cs ν L C x) ∧ ∃ t : ℝ, 0 < t ∧ pp χ C - pp χ C' = t • q cs ν L C x)

/-- Lemma 8.10 (bounds). -/
def L810 (χ : Bicolouring cs) : Prop :=
  ∀ C ∈ clusters χ,
    (∀ a ∈ aPos cs, (χ.order ≤ col χ a → gv χ C a = lpt χ a) ∧
      (¬ χ.order ≤ col χ a → ∀ i, lpt χ (Rphi χ a) i ≤ gv χ C a i ∧ gv χ C a i ≤ lpt χ a i)) ∧
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, a ≠ b →
      F16.CoxeterMatrix.geometricForm M (lpt χ a) (lpt χ b) ≤ F16.CoxeterMatrix.geometricForm M (gv χ C a) (gv χ C b)) ∧
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, col χ a + 2 ≤ col χ b →
      F16.CoxeterMatrix.geometricForm M (gv χ C a) (gv χ C b) ≤ F16.CoxeterMatrix.geometricForm M (lpt χ (Rphi χ a)) (lpt χ b)

/-- Lemma 8.11. -/
def L811 (χ : Bicolouring cs) (L : List (B →₀ ℝ)) : Prop :=
  ∀ C ∈ clusters χ, ∀ E ∈ clusters χ, (∀ k ∈ Om χ L E, gv χ C k = lpt χ k) →
    (Partner χ C E 1 ∧ ∀ ρ : W, Partner χ C E ρ → ρ = 1) ∧ Le χ L C E

/-- Proposition 8.12 (dominance). -/
def L812 (χ : Bicolouring cs) (L : List (B →₀ ℝ)) : Prop :=
  ∀ C₀ ∈ clusters χ, ∀ a ∈ aPos cs, a ∉ C₀ → insert a (Om χ L C₀) ∈ gammaC χ →
    ∀ x : (B →₀ ℝ) → ℝ, gv χ C₀ a = ∑ b ∈ C₀, x b • lpt χ b →
      (∀ k ∈ Om χ L C₀, 0 ≤ x k) ∧ gv χ C₀ a ≠ lpt χ a ∧
      ∀ C ∈ clusters χ, ∀ i, (lpt χ a - gv χ C a) i ≤
        (lpt χ a - gv χ C₀ a + ∑ k ∈ Om χ L C₀, x k • (lpt χ k - gv χ C k)) i

/-- Lemma 8.15, with the parity count of its proof: the number of the clusters that cover `u θ` is odd, so it is not zero. -/
def L815 (χ : Bicolouring cs) (L : List (B →₀ ℝ)) : Prop :=
  ∀ C₀ ∈ clusters χ, ∀ θ : B →₀ ℝ, (∀ i, 0 < F16.CoxeterMatrix.geometricForm M θ (simpleRoot i)) → ∀ u : W,
    (∃ D, Covers χ L C₀ D (CoxeterSystem.geometricRepresentation cs u θ)) ∧
    Odd ((clusters χ).filter (fun D => Covers χ L C₀ D (CoxeterSystem.geometricRepresentation cs u θ))).card

end Defs

/-- The seven statements of Section 8, for every finite irreducible Coxeter system, either colouring and every admissible order
of the labels. -/
def UNIT_P6SEC8 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs, (∃ ν L, LabelOrder χ ν L) ∧
      (∀ C ∈ clusters χ, ∀ a ∈ aPos cs, IsG χ C a (gv χ C a) ∧ ∀ g, IsG χ C a g → g = gv χ C a) ∧
      ∀ ν L, LabelOrder χ ν L →
        L84 χ ν L ∧ L85 χ ν L ∧ L88 χ ν L ∧ L810 χ ∧ L811 χ L ∧ L812 χ L ∧ L815 χ L

end P6SEC8

namespace HXP6SEC8Aux

set_option linter.all false

open F1 F16 P6V P6DOM Classical P6SEC8
open private fw_pairing doubled_fw fw_injective col_spec lpt_posRoot lpt_injective position_of_label Uw_bridge from Library.Steps.P6pre
open private retainedRoot retainedRoot_after_level retainedRoot_on_cluster retainedRoot_mem_roots keptWord_isReduced positiveRoot_of_reduced_prefix not_positive_neg simpleRoot_positive from Library.Steps.P6sqi
open private cluster_labels g_unique exists_g wall_at_label exchange_labels single_wall_pair cluster_expansion from Library.Steps.P6dom

set_option linter.unusedSectionVars false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => B →₀ ℝ
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-! ### Lists -/

theorem before_iff {L P Q : List V} {b : V} (hn : L.Nodup) (h : L = P ++ b :: Q) (a : V) : Before L a b ↔ a ∈ P := by
  constructor
  · rintro ⟨P', Q', h', ha⟩
    rw [h] at h' hn
    have hb := List.nodup_append.mp hn
    have h1 : b ∉ P := fun hh => hb.2.2 b hh b (by simp) rfl
    have h2 : b ∉ Q := (List.nodup_cons.mp hb.2.1).1
    have := (List.append_cons_inj_of_notMem (z₁ := Q) (z₂ := Q') h1 h2).mp h'
    rw [this.1]; exact ha
  · exact fun ha => ⟨P, Q, h, ha⟩

theorem filter_step {α : Type} (f : α → ℕ) (p : α → Prop) (k : ℕ) : ∀ L : List α, L.Pairwise (fun a b => f a ≤ f b) →
    L.filter (fun x => decide (p x ∧ f x < k + 1)) =
      L.filter (fun x => decide (p x ∧ f x < k)) ++ L.filter (fun x => decide (p x ∧ f x = k))
  | [], _ => rfl
  | a :: L, h => by
    have h' := List.pairwise_cons.mp h
    have ih := filter_step f p k L h'.2
    by_cases hp : p a
    · rcases lt_trichotomy (f a) k with hk | hk | hk
      · rw [List.filter_cons_of_pos (by simp [hp]; omega), List.filter_cons_of_pos (by simp [hp, hk]),
          List.filter_cons_of_neg (by simp [hk.ne]), ih, List.cons_append]
      · have hz : L.filter (fun x => decide (p x ∧ f x < k)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := h'.1 x hx
          simp only [decide_eq_true_eq, not_and]
          intro _; omega
        rw [List.filter_cons_of_pos (by simp [hp, hk]), List.filter_cons_of_neg (by simp [hk]),
          List.filter_cons_of_pos (by simp [hp, hk]), ih, hz, List.nil_append, List.nil_append]
      · rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_neg (by simp; omega), ih]
    · rw [List.filter_cons_of_neg (by simp [hp]), List.filter_cons_of_neg (by simp [hp]),
        List.filter_cons_of_neg (by simp [hp]), ih]

/-! ### The word outside a cluster -/

/-- The product of the letters outside `C` along a list of labels. -/
noncomputable def pr (cs : CoxeterSystem M W) (ν : V → B) (C : Finset V) (S : List V) : W :=
  cs.wordProd ((S.filter (fun x => decide (x ∉ C))).map ν)

theorem pr_append (ν : V → B) (C : Finset V) (S T : List V) : pr cs ν C (S ++ T) = pr cs ν C S * pr cs ν C T := by
  simp [pr, List.filter_append, cs.wordProd_append]

theorem pr_in (ν : V → B) {C : Finset V} {x : V} (h : x ∈ C) : pr cs ν C [x] = 1 := by simp [pr, h]

theorem pr_out (ν : V → B) {C : Finset V} {x : V} (h : x ∉ C) : pr cs ν C [x] = cs.simple (ν x) := by simp [pr, h]

theorem kept_congr {C C' : Finset V} {S : List V} (h : ∀ x ∈ S, x ∈ C ↔ x ∈ C') :
    S.filter (fun x => decide (x ∉ C)) = S.filter (fun x => decide (x ∉ C')) :=
  List.filter_congr fun x hx => by simp [h x hx]

theorem U_split {ν : V → B} {L P Q : List V} {a : V} (hn : L.Nodup) (h : L = P ++ a :: Q) (C : Finset V) :
    U cs ν L C a = pr cs ν C (P ++ [a]) := by
  have hf : L.filter (fun x => decide (x ∉ C ∧ (Before L x a ∨ x = a))) = (P ++ [a]).filter (fun x => decide (x ∉ C)) := by
    have hb := before_iff hn h
    simp only [hb]
    rw [h] at hn ⊢
    have hn' := List.nodup_append.mp hn
    have hq : Q.filter (fun x => decide (x ∉ C ∧ (x ∈ P ∨ x = a))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simp only [decide_eq_true_eq, not_and, not_or]
      intro _
      exact ⟨fun hp => hn'.2.2 x hp x (by simp [hx]) rfl, fun he => (List.nodup_cons.mp hn'.2.1).1 (he ▸ hx)⟩
    have hP : P.filter (fun x => decide (x ∉ C ∧ (x ∈ P ∨ x = a))) = P.filter (fun x => decide (x ∉ C)) :=
      List.filter_congr fun x hx => by simp [hx]
    rw [List.filter_append, List.filter_append, List.filter_cons, hq, hP]
    congr 1
    by_cases ha : a ∈ C <;> simp [ha]
  unfold U pr CoxeterSystem.wordProd
  rw [hf, List.map_map]
  rfl

theorem order_exists (hirr : IsIrreducible M) (χ : Bicolouring cs) : ∃ ν L, LabelOrder χ ν L := by
  have hB : Nonempty B := by
    by_contra h
    exact hirr.1.elim fun i => h ⟨i⟩
  have h (a : V) : ∃ i : B, a ∈ aPos cs → χ.colour i = decide (col χ a % 2 = 1) ∧ lpt χ a = σ (P6PRE.Pw χ (col χ a)) (P6PRE.fw M i) := by
    by_cases ha : a ∈ aPos cs
    · obtain ⟨i, h1, _, h2⟩ := position_of_label (χ := χ) hirr ha
      exact ⟨i, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨Classical.choice hB, fun h => (ha h).elim⟩
  choose ν hν using h
  let L := (aPos cs).toList.mergeSort (fun a b => decide (col χ a ≤ col χ b))
  have hp : L.Perm (aPos cs).toList := List.mergeSort_perm _ _
  refine ⟨ν, L, hp.nodup_iff.mpr (Finset.nodup_toList _), fun a => by rw [hp.mem_iff, Finset.mem_toList], ?_,
    fun a ha => (hν a ha).1, fun a ha => (hν a ha).2⟩
  have := List.pairwise_mergeSort (le := fun a b : V => decide (col χ a ≤ col χ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (aPos cs).toList
  exact this.imp (fun h => by simpa using h)

section Word

variable {ν : (B →₀ ℝ) → B} {L : List (B →₀ ℝ)}

theorem label_pos (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {a : V} (ha : a ∈ aPos cs) :
    a = HXT84.posRoot cs χ (col χ a) (ν a) := by
  obtain ⟨i, _, h2, h3⟩ := position_of_label (χ := χ) hirr ha
  have := fw_injective cs (Glue.geometricRepresentation_apply_injective cs _ ((hL.node a ha).symm.trans h3))
  rw [this]; exact h2

theorem column_perm (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) (C : Finset V) {k : ℕ} (hk : k ≤ χ.order + 1) :
    ((L.filter (fun x => decide (x ∉ C ∧ col χ x = k))).map ν).Perm (HXT84.keptLetters cs χ C k) := by
  have hn2 : (HXT84.keptLetters cs χ C k).Nodup := (Finset.nodup_toList _).filter _
  have hn1 : ((L.filter (fun x => decide (x ∉ C ∧ col χ x = k))).map ν).Nodup := by
    apply List.Nodup.map_on _ (hL.nodup.filter _)
    intro a ha b hb he
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    rw [label_pos hirr hL ((hL.mem a).mp ha.1), label_pos hirr hL ((hL.mem b).mp hb.1), ha.2.2, hb.2.2, he]
  apply (List.perm_ext_iff_of_nodup hn1 hn2).mpr
  intro i
  simp only [HXT84.keptLetters, List.mem_filter, decide_eq_true_eq, HXT84.mem_blockLetters, List.mem_map]
  constructor
  · rintro ⟨x, ⟨hx, hxC, hxk⟩, rfl⟩
    have hx' := (hL.mem x).mp hx
    refine ⟨hxk ▸ hL.colour x hx', ?_⟩
    rw [← hxk, ← label_pos hirr hL hx']; exact hxC
  · rintro ⟨hi, hC⟩
    have hlev := (HXT84.lev_iff_posRoot cs hirr χ hk _).mpr ⟨i, hi, rfl⟩
    have hc := HXP6S3Aux.col_eq_at_level hirr hk hlev
    have ha : HXT84.posRoot cs χ k i ∈ aPos cs := (F72.Rot.levelsL1_of cs hirr χ).1 k hk hlev
    refine ⟨_, ⟨(hL.mem _).mpr ha, hC, hc⟩, ?_⟩
    have := label_pos hirr hL ha
    rw [hc] at this
    exact (HXT84.posRoot_injective cs χ k this).symm

theorem word_below (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) (C : Finset V) : ∀ {k : ℕ}, k ≤ χ.order + 2 →
    cs.wordProd ((L.filter (fun x => decide (x ∉ C ∧ col χ x < k))).map ν) = HXT84.keptProd cs χ C 0 k ∧
    ((L.filter (fun x => decide (x ∉ C ∧ col χ x < k))).map ν).length = (HXT84.keptWord cs χ C 0 k).length
  | 0, _ => by simp [HXT84.keptProd, HXT84.keptWord]
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := word_below hirr hL C (show k ≤ χ.order + 2 by omega)
    have hp := column_perm hirr hL C (show k ≤ χ.order + 1 by omega)
    have hw : cs.wordProd ((L.filter (fun x => decide (x ∉ C ∧ col χ x = k))).map ν) = cs.wordProd (HXT84.keptLetters cs χ C k) := by
      have hc : ((HXT84.keptLetters cs χ C k).map cs.simple).Pairwise Commute := by
        apply List.pairwise_map.mpr
        apply List.pairwise_of_forall_mem_list
        intro i hi j hj
        exact HXT84.block_comm cs χ k i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1
      exact ((hp.symm.map cs.simple).prod_eq' hc).symm
    have hs : L.filter (fun x => decide (x ∉ C ∧ col χ x < k + 1)) =
        L.filter (fun x => decide (x ∉ C ∧ col χ x < k)) ++ L.filter (fun x => decide (x ∉ C ∧ col χ x = k)) := by
      convert filter_step (col χ) (fun x => x ∉ C) k L hL.sorted
    have hword : HXT84.keptWord cs χ C 0 (k + 1) = HXT84.keptWord cs χ C 0 k ++ HXT84.keptLetters cs χ C k := by
      simp [HXT84.keptWord, List.range'_1_concat]
    constructor
    · rw [hs, List.map_append, cs.wordProd_append, h1, hw, HXT84.keptProd_succ cs χ C 0 k (Nat.zero_le _)]
    · rw [hs, List.map_append, List.length_append, h2, hp.length_eq, hword, List.length_append]

theorem word_all (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) (C : Finset V) :
    L.filter (fun x => decide (x ∉ C)) = L.filter (fun x => decide (x ∉ C ∧ col χ x < χ.order + 2)) :=
  List.filter_congr fun x hx => by
    have := (col_spec (χ := χ) hirr ((hL.mem x).mp hx)).1
    simp [show col χ x < χ.order + 2 by omega]

theorem word_reduced (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) :
    cs.IsReduced ((L.filter (fun x => decide (x ∉ C))).map ν) := by
  obtain ⟨h1, h2⟩ := word_below hirr hL C le_rfl
  have hr := (keptWord_isReduced hirr hC).eq
  rw [word_all hirr hL C]
  unfold CoxeterSystem.IsReduced
  rw [h1, h2]
  exact hr

theorem word_longest (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) :
    pr cs ν C L = F16.longest cs Set.univ := by
  obtain ⟨h1, -⟩ := word_below hirr hL C le_rfl
  unfold pr
  rw [word_all hirr hL C, h1]
  have := (F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89 F81.hx103
    F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122 F81.hx123
    F81.hx124 B W M cs hirr χ C (HXP6S3Aux.mem_clusters_iff.mp hC)).2
  rw [← F81.PlugBru.keptWord_eq84] at this
  exact this

/-- The other letters of the column of `a` fix a vector that they fix one by one. -/
theorem U_column (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) (C : Finset V) {a v : V} (ha : a ∈ aPos cs)
    (hv : ∀ j, χ.colour j = χ.colour (ν a) → j ≠ ν a → σ (cs.simple j) v = v) :
    σ (U cs ν L C a) v = σ (HXT84.keptProd cs χ C 0 (col χ a + 1)) v := by
  obtain ⟨P, Q, h⟩ := List.append_of_mem ((hL.mem a).mpr ha)
  have hs := hL.sorted
  have hn := hL.nodup
  rw [U_split hn h]
  rw [h] at hs hn
  have hs' := List.pairwise_append.mp hs
  have hs'' := List.pairwise_cons.mp hs'.2.1
  rw [← (word_below hirr hL C (show col χ a + 1 ≤ χ.order + 2 by have := (col_spec (χ := χ) hirr ha).1; omega)).1]
  have he : L.filter (fun x => decide (x ∉ C ∧ col χ x < col χ a + 1)) =
      (P ++ [a]).filter (fun x => decide (x ∉ C)) ++ Q.filter (fun x => decide (x ∉ C ∧ col χ x < col χ a + 1)) := by
    rw [h, show P ++ a :: Q = (P ++ [a]) ++ Q by simp, List.filter_append]
    congr 1
    apply List.filter_congr
    intro x hx
    have hx' : col χ x ≤ col χ a := by
      rcases List.mem_append.mp hx with h | h
      · exact hs'.2.2 x h a (by simp)
      · rw [List.mem_singleton.mp h]
    simp [show col χ x < col χ a + 1 by omega]
  rw [he, List.map_append, cs.wordProd_append, Glue.geometricRepresentation_mul_apply]
  unfold pr
  congr 1
  symm
  apply F44.JvS.list_prod_fix
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  have hxa : x ∈ aPos cs := (hL.mem x).mp (by rw [h]; simp [hx.1])
  have hc : col χ x = col χ a := by have := hs''.1 x hx.1; omega
  apply hv
  · rw [hL.colour x hxa, hL.colour a ha, hc]
  · intro he
    have h1 := label_pos hirr hL hxa
    rw [hc, he, ← label_pos hirr hL ha] at h1
    exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (h1 ▸ hx.1)

theorem y_isG (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) :
    IsG χ C a (y cs ν L C a) := by
  have h := HXP6PREAux.retained_tests hirr hC ha (hL.node a ha)
  rw [Uw_bridge hirr C (by have := (col_spec (χ := χ) hirr ha).1; omega)] at h
  unfold y
  rw [U_column hirr hL C ha]
  · exact h
  · intro j _ hj
    rw [Glue.geometricRepresentation_simple_apply, Glue.geometricForm_comm (M := M) (simpleRoot j), fw_pairing cs, ite_eq_right hj]
    simp

theorem q_eq (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {x : V} (hx : x ∈ C) :
    q cs ν L C x = retainedRoot (χ := χ) C x := by
  have ha := cluster_labels hC hx
  obtain ⟨h1, h2⟩ := col_spec (χ := χ) hirr ha
  rw [retainedRoot_after_level hirr C h1 h2 (hL.colour x ha) (label_pos hirr hL ha), ite_eq_left hx, one_smul]
  apply U_column hirr hL C ha
  intro j hj hne
  rw [Glue.geometricRepresentation_simple_apply, Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne hj]
  simp

theorem gv_spec (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) : IsG χ C a (gv χ C a) :=
  Classical.epsilon_spec (exists_g hirr hC ha)

theorem gv_eq (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs) (h : IsG χ C a g) :
    g = gv χ C a := g_unique hirr hC h (gv_spec hirr hC ha)

theorem gv_y (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) :
    gv χ C a = y cs ν L C a := (gv_eq hirr hC ha (y_isG hirr hL hC ha)).symm

end Word

end HXP6SEC8Aux

namespace HXP6SEC8Aux

section Part2

set_option linter.all false

open F1 F16 P6V P6DOM Classical P6SEC8
open private fw_pairing doubled_fw fw_injective col_spec from Library.Steps.P6pre
open private retainedRoot retainedRoot_on_cluster retainedRoot_mem_roots positiveRoot_of_reduced_prefix not_positive_neg simpleRoot_positive from Library.Steps.P6sqi
open private cluster_labels g_unique exists_g wall_at_label exchange_labels single_wall_pair cluster_expansion from Library.Steps.P6dom
open private g_eq_label_of_mem from Library.Steps.P6lkgen

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => B →₀ ℝ
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ν : (B →₀ ℝ) → B} {L : List (B →₀ ℝ)}

theorem fw_form (cs : CoxeterSystem M W) (v : V) (i : B) : G v (P6PRE.fw M i) = v i / 2 := by
  have h := F44.Orth.form_weight (doubled_fw cs) v i
  rw [map_smul, smul_eq_mul] at h
  linarith

theorem form_root {r : V} (h : r ∈ roots cs) : G r r = 1 := by
  obtain ⟨w, i, rfl⟩ := h
  rw [Glue.geometricForm_geometricRepresentation]
  exact Glue.geometricForm_simpleRoot_self i

theorem reflect_root {r : V} (h : r ∈ roots cs) (v : V) : reflectIn M r v = v - (2 * G r v) • r := by
  unfold reflectIn
  rw [form_root h, div_one, Glue.geometricForm_comm v]

/-- The root before a letter of a reduced word, read backwards. -/
theorem suffix_pos {i : B} {S T : List B} (h : cs.IsReduced (i :: (S ++ T))) :
    σ (cs.wordProd S)⁻¹ (simpleRoot i) ∈ positiveRoots cs := by
  have h1 : cs.IsReduced (i :: S) := by
    have := h.take (S.length + 1)
    simpa [List.take_succ_cons, List.take_left] using this
  refine ⟨⟨_, i, rfl⟩, Glue.nonneg_of_length_lt cs _ _ ?_⟩
  have h2 : cs.length ((cs.wordProd S)⁻¹ * cs.simple i) = S.length + 1 := by
    rw [← cs.length_inv, mul_inv_rev, inv_inv, cs.inv_simple, ← cs.wordProd_cons, h1.eq, List.length_cons]
  rw [h2, cs.length_inv]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le S)

/-- The data of a flip read from the word. -/
theorem flip_word (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C C' : Finset V} {x x' : V}
    (hA : Adj χ C C' x x') (hB : Before L x x') :
    ∃ P Q R : List V, L = P ++ x :: (Q ++ x' :: R) ∧ L.Nodup ∧
      (∀ a ∈ P, a ≠ x ∧ a ≠ x') ∧ (∀ a ∈ Q, a ≠ x ∧ a ≠ x') ∧ (∀ a ∈ R, a ≠ x ∧ a ≠ x') ∧
      pr cs ν C Q * cs.simple (ν x') = cs.simple (ν x) * pr cs ν C Q ∧
      σ (pr cs ν C P) (simpleRoot (ν x)) ∈ positiveRoots cs ∧
      σ (pr cs ν C Q) (simpleRoot (ν x')) = simpleRoot (ν x) ∧
      (∀ S T, Q = S ++ T → σ (pr cs ν C S)⁻¹ (simpleRoot (ν x)) ∈ positiveRoots cs) := by
  obtain ⟨hC, hC', hxC, hxC', hx'C', hx'C, hE⟩ := hA
  obtain ⟨P', R, h, hx⟩ := hB
  obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
  have h : L = P ++ x :: (Q ++ x' :: R) := by rw [h]; simp
  have hn := hL.nodup
  have hP : ∀ a ∈ P, a ≠ x ∧ a ≠ x' := by
    intro a ha
    rw [h] at hn
    have := (List.nodup_append.mp hn).2.2 a ha
    exact ⟨this x (by simp), this x' (by simp)⟩
  have hQ : ∀ a ∈ Q, a ≠ x ∧ a ≠ x' := by
    intro a ha
    rw [h] at hn
    have h1 := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
    exact ⟨fun he => h1.1 (by simp [← he, ha]), (List.nodup_append.mp h1.2).2.2 a ha x' (by simp)⟩
  have hR : ∀ a ∈ R, a ≠ x ∧ a ≠ x' := by
    intro a ha
    rw [h] at hn
    have h1 := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
    exact ⟨fun he => h1.1 (by simp [← he, ha]), fun he => (List.nodup_cons.mp (List.nodup_append.mp h1.2).2.1).1 (he ▸ ha)⟩
  have hc (S : List V) (hS : ∀ a ∈ S, a ≠ x ∧ a ≠ x') :
      S.filter (fun a => decide (a ∉ C')) = S.filter (fun a => decide (a ∉ C)) :=
    (kept_congr fun a ha => hE a (hS a ha).1 (hS a ha).2).symm
  let k (S : List V) : List B := (S.filter (fun a => decide (a ∉ C))).map ν
  have hw : (L.filter (fun a => decide (a ∉ C))).map ν = k P ++ (k Q ++ ν x' :: k R) := by
    rw [h, List.filter_append, List.filter_cons_of_neg (by simp [hxC]), List.filter_append, List.filter_cons_of_pos (by simp [hx'C])]
    simp only [List.map_append, List.map_cons, k]
  have hw' : (L.filter (fun a => decide (a ∉ C'))).map ν = k P ++ (ν x :: (k Q ++ k R)) := by
    rw [h, List.filter_append, List.filter_cons_of_pos (by simp [hxC']), List.filter_append, List.filter_cons_of_neg (by simp [hx'C']),
      hc P hP, hc Q hQ, hc R hR]
    simp only [List.map_append, List.map_cons, k]
  have hr := word_reduced hirr hL hC
  have hr' := word_reduced hirr hL hC'
  have hl := (word_longest hirr hL hC).trans (word_longest hirr hL hC').symm
  unfold pr at hl
  rw [hw] at hr hl
  rw [hw'] at hr' hl
  simp only [cs.wordProd_append, cs.wordProd_cons] at hl
  have hl1 := mul_left_cancel hl
  rw [← mul_assoc, ← mul_assoc] at hl1
  have hrel : cs.wordProd (k Q) * cs.simple (ν x') = cs.simple (ν x) * cs.wordProd (k Q) := mul_right_cancel hl1
  have hrQ : cs.IsReduced ((k Q ++ [ν x']) ++ k R) := by
    have := hr.drop (k P).length
    rw [List.drop_left] at this
    simpa using this
  have hrQ' : cs.IsReduced (ν x :: (k Q ++ k R)) := by
    have := hr'.drop (k P).length
    rw [List.drop_left] at this
    exact this
  refine ⟨P, Q, R, h, hn, hP, hQ, hR, hrel, ?_, ?_, ?_⟩
  · apply positiveRoot_of_reduced_prefix (R := k Q ++ k R)
    simpa [k] using hr'
  · have hp : σ (cs.wordProd (k Q)) (simpleRoot (ν x')) ∈ positiveRoots cs := positiveRoot_of_reduced_prefix hrQ
    by_contra hne
    have h1 := F73.RootApi.simple_apply_mem_positiveRoots cs hp (ν x) hne
    rw [← Glue.geometricRepresentation_mul_apply, ← hrel, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_simple_simpleRoot, map_neg] at h1
    exact not_positive_neg hp h1
  · rintro S T rfl
    apply suffix_pos (T := (k T ++ k R))
    simpa [k, List.filter_append] using hrQ'

/-- What the prefix products do at a flip. -/
theorem U_flip (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C C' : Finset V} {x x' : V}
    (hA : Adj χ C C' x x') (hB : Before L x x') :
    q cs ν L C x ∈ positiveRoots cs ∧ q cs ν L C' x' = -q cs ν L C x ∧
    (∀ a ∈ aPos cs, (a = x ∨ (Before L x a ∧ Before L a x')) → ∀ v, σ (U cs ν L C' a) v = reflectIn M (q cs ν L C x) (σ (U cs ν L C a) v)) ∧
    (∀ a ∈ aPos cs, ¬ (a = x ∨ (Before L x a ∧ Before L a x')) → U cs ν L C' a = U cs ν L C a) ∧
    (∀ a ∈ aPos cs, Before L x a → Before L a x' → 0 ≤ G (q cs ν L C x) (y cs ν L C a)) ∧
    0 < G (q cs ν L C x) (y cs ν L C x) ∧ G (q cs ν L C x) (y cs ν L C x') < 0 := by
  obtain ⟨P, Q, R, h, hn, hP, hQ, hR, hrel, hpos, hroot, hsuf⟩ := flip_word hirr hL hA hB
  obtain ⟨hC, hC', hxC, hxC', hx'C', hx'C, hE⟩ := hA
  have hc (S : List V) (hS : ∀ a ∈ S, a ≠ x ∧ a ≠ x') : pr cs ν C' S = pr cs ν C S := by
    unfold pr; rw [kept_congr fun a ha => (hE a (hS a ha).1 (hS a ha).2).symm]
  have hUx (D : Finset V) : U cs ν L D x = pr cs ν D P * pr cs ν D [x] := by rw [U_split hn h, pr_append]
  have hUx' (D : Finset V) : U cs ν L D x' = pr cs ν D P * pr cs ν D [x] * pr cs ν D Q * pr cs ν D [x'] := by
    rw [U_split hn (P := P ++ x :: Q) (Q := R) (by rw [h]; simp), show (P ++ x :: Q) ++ [x'] = P ++ [x] ++ Q ++ [x'] by simp,
      pr_append, pr_append, pr_append]
  have hq : q cs ν L C x = σ (pr cs ν C P) (simpleRoot (ν x)) := by
    unfold q; rw [hUx, pr_in ν hxC, mul_one]
  have hqr : q cs ν L C x ∈ positiveRoots cs := hq ▸ hpos
  have hrefl (w : W) (v : V) : σ (pr cs ν C P * cs.simple (ν x) * w) v = reflectIn M (q cs ν L C x) (σ (pr cs ν C P * w) v) := by
    rw [reflect_root hqr.1, hq, ← Glue.geometricRepresentation_conj_apply, ← Glue.geometricRepresentation_mul_apply]
    congr 2; group
  have hbx (a : V) : Before L a x ↔ a ∈ P := before_iff hn h a
  have hbx' (a : V) : Before L a x' ↔ a ∈ P ++ x :: Q := before_iff hn (P := P ++ x :: Q) (Q := R) (by rw [h]; simp) a
  have hmid (S T : List V) (a : V) (hs : Q = S ++ a :: T) (D : Finset V) :
      U cs ν L D a = pr cs ν D P * pr cs ν D [x] * pr cs ν D (S ++ [a]) := by
    rw [U_split hn (P := P ++ x :: S) (Q := T ++ x' :: R) (by rw [h, hs]; simp), show (P ++ x :: S) ++ [a] = P ++ [x] ++ (S ++ [a]) by simp,
      pr_append, pr_append]
  have hposn (a : V) (ha : a ∈ aPos cs) : a ∈ P ∨ a = x ∨ a ∈ Q ∨ a = x' ∨ a ∈ R := by
    have := (hL.mem a).mpr ha
    rw [h] at this
    simpa using this
  have hnotP (a : V) (ha : a ∈ P) : ¬ Before L x a := by
    obtain ⟨S, T, rfl⟩ := List.append_of_mem ha
    rw [before_iff hn (P := S) (Q := T ++ x :: (Q ++ x' :: R)) (by rw [h]; simp)]
    exact fun hh => (hP x (by simp [hh])).1 rfl
  have hnotR (a : V) (ha : a ∈ R) : ¬ Before L a x' := by
    rw [hbx']
    intro hh
    rw [h, show P ++ x :: (Q ++ x' :: R) = (P ++ x :: Q) ++ (x' :: R) by simp] at hn
    exact (List.nodup_append.mp hn).2.2 a hh a (by simp [ha]) rfl
  have hinQ (a : V) (ha : a ∈ aPos cs) (h1 : Before L x a) (h2 : Before L a x') : a ∈ Q := by
    rcases hposn a ha with h3 | h3 | h3 | h3 | h3
    · exact (hnotP a h3 h1).elim
    · rw [h3, hbx] at h1; exact ((hP x h1).1 rfl).elim
    · exact h3
    · rw [h3, hbx'] at h2
      have : x' ≠ x := fun he => hx'C (he ▸ hxC)
      simp only [List.mem_append, List.mem_cons, this, false_or] at h2
      rcases h2 with h2 | h2
      · exact ((hP _ h2).2 rfl).elim
      · exact ((hQ _ h2).2 rfl).elim
    · exact (hnotR a h3 h2).elim
  have hxx' : x' ≠ x := fun he => hx'C (he ▸ hxC)
  refine ⟨hqr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold q
    rw [hUx' C', pr_out ν hxC', pr_in ν hx'C', mul_one, hc P hP, hc Q hQ, Glue.geometricRepresentation_mul_apply, hroot,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_simple_simpleRoot, map_neg, hUx C, pr_in ν hxC, mul_one]
  · intro a ha hm v
    rcases hm with rfl | ⟨h1, h2⟩
    · rw [hUx, hUx, hc P hP, pr_in ν hxC, pr_out ν hxC']
      simpa using hrefl 1 v
    · obtain ⟨S, T, hs⟩ := List.append_of_mem (hinQ a ha h1 h2)
      rw [hmid S T a hs, hmid S T a hs, hc P hP, pr_in ν hxC, pr_out ν hxC', mul_one,
        hc (S ++ [a]) (fun b hb => hQ b (by rw [hs]; simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hb ⊢; tauto))]
      exact hrefl _ v
  · intro a ha hm
    push_neg at hm
    rcases hposn a ha with h3 | h3 | h3 | h3 | h3
    · obtain ⟨S, T, hs⟩ := List.append_of_mem h3
      rw [U_split hn (P := S) (Q := T ++ x :: (Q ++ x' :: R)) (by rw [h, hs]; simp), U_split hn (P := S) (Q := T ++ x :: (Q ++ x' :: R)) (by rw [h, hs]; simp)]
      exact hc _ (fun b hb => hP b (by rw [hs]; simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hb ⊢; tauto))
    · exact (hm.1 h3).elim
    · exfalso
      obtain ⟨S, T, hs⟩ := List.append_of_mem h3
      exact hm.2 ((before_iff hn (P := P ++ x :: S) (Q := T ++ x' :: R) (by rw [h, hs]; simp) x).mpr (by simp)) ((hbx' a).mpr (by simp [h3]))
    · rw [h3, hUx', hUx', hc P hP, hc Q hQ, pr_in ν hxC, pr_out ν hxC', pr_in ν hx'C', pr_out ν hx'C, mul_one, mul_one,
        mul_assoc, ← hrel, mul_assoc]
    · obtain ⟨S, T, hs⟩ := List.append_of_mem h3
      have hu (D : Finset V) : U cs ν L D a = pr cs ν D P * pr cs ν D [x] * pr cs ν D Q * pr cs ν D [x'] * pr cs ν D (S ++ [a]) := by
        rw [U_split hn (P := P ++ x :: (Q ++ x' :: S)) (Q := T) (by rw [h, hs]; simp),
          show (P ++ x :: (Q ++ x' :: S)) ++ [a] = P ++ [x] ++ Q ++ [x'] ++ (S ++ [a]) by simp, pr_append, pr_append, pr_append, pr_append]
      rw [hu, hu, hc P hP, hc Q hQ, pr_in ν hxC, pr_out ν hxC', pr_in ν hx'C', pr_out ν hx'C, mul_one, mul_one,
        hc (S ++ [a]) (fun b hb => hR b (by rw [hs]; simp only [List.mem_append, List.mem_singleton, List.mem_cons] at hb ⊢; tauto))]
      congr 1
      rw [mul_assoc, ← hrel, mul_assoc]
  · intro a ha h1 h2
    obtain ⟨S, T, hs⟩ := List.append_of_mem (hinQ a ha h1 h2)
    have hp := hsuf (S ++ [a]) T (by rw [hs]; simp)
    unfold y
    rw [hq, hmid S T a hs, pr_in ν hxC, mul_one, Glue.geometricRepresentation_mul_apply, Glue.geometricForm_geometricRepresentation]
    have := Glue.geometricForm_geometricRepresentation cs (pr cs ν C (S ++ [a])) (σ (pr cs ν C (S ++ [a]))⁻¹ (simpleRoot (ν x))) (P6PRE.fw M (ν a))
    rw [Glue.geometricRepresentation_apply_inv_apply] at this
    rw [this, fw_form cs]
    exact div_nonneg (hp.2 _) (by norm_num)
  · unfold y
    rw [hq, hUx, pr_in ν hxC, mul_one, Glue.geometricForm_geometricRepresentation, fw_form cs]
    simp [simpleRoot]
  · unfold y
    rw [hq, hUx', pr_in ν hxC, pr_out ν hx'C, mul_one, mul_assoc, Glue.geometricRepresentation_mul_apply,
      Glue.geometricForm_geometricRepresentation, hrel, Glue.geometricRepresentation_mul_apply]
    have h1 := Glue.geometricForm_geometricRepresentation cs (cs.simple (ν x)) (simpleRoot (ν x)) (σ (pr cs ν C Q) (P6PRE.fw M (ν x')))
    rw [Glue.geometricRepresentation_simple_simpleRoot, map_neg, LinearMap.neg_apply] at h1
    have h2 := Glue.geometricForm_geometricRepresentation cs (pr cs ν C Q) (simpleRoot (ν x')) (P6PRE.fw M (ν x'))
    rw [hroot, fw_form cs] at h2
    have h3 : (simpleRoot (ν x') : V) (ν x') = 1 := by simp [simpleRoot]
    rw [h3] at h2
    linarith

theorem flips (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L84 χ ν L := by
  intro C C' x x' hA hB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := U_flip hirr hL hA hB
  refine ⟨⟨h1, h2, fun b hb hbx => ?_⟩, ⟨fun a ha hm => h3 a ha hm _, fun a ha hm => ?_⟩, h5, h6, h7⟩
  · have hb' := cluster_labels hA.1 hb
    by_cases hm : b = x ∨ (Before L x b ∧ Before L b x')
    · exact Or.inr (h3 b hb' hm _)
    · left; unfold q; rw [h4 b hb' hm]
  · unfold y; rw [h4 a ha hm]

end Part2

end HXP6SEC8Aux

namespace HXP6SEC8Aux

section Part3

set_option linter.all false

open F1 F16 P6V P6DOM Classical P6SEC8 P6LF
open private retainedRoot retainedRoot_on_cluster retainedRoot_mem_roots not_positive_neg from Library.Steps.P6sqi
open private cluster_labels g_unique exists_g wall_at_label exchange_labels single_wall_pair cluster_expansion terminal_iff terminal_weight compat_of_near column_data from Library.Steps.P6dom
open private g_eq_label_of_mem support_pairing mono_g_flip compat_of_equal_beta g_le_label gram_lower coordinateBounds gramBounds partner_eq_one_of_fixed_K order dominance_coefficients base_drop dominanceStatement covered_at_negative_base from Library.Steps.P6lkgen
open private SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand SheetCharts.recover exists_sheetCharts signedCoord coveredCharts covered_parity_across exists_orbit_with_negative_coordinates from Library.Steps.P6lfh34a

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => B →₀ ℝ
local notation "G" => F16.CoxeterMatrix.geometricForm M
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ν : (B →₀ ℝ) → B} {L : List (B →₀ ℝ)}

/-! ### Walls -/

theorem adj_of_wall {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {r k : V} (hw : IsWall χ C D r)
    (hkC : k ∈ C) (hkD : k ∉ D) : C \ D = {k} ∧ ∃ x', Adj χ C D k x' := by
  have h1 := Finset.card_sdiff_add_card_inter C D
  have h2 := hw.2.1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have hk : k ∈ C \ D := Finset.mem_sdiff.mpr ⟨hkC, hkD⟩
  rw [ha, Finset.mem_singleton] at hk
  subst hk
  obtain ⟨b, hb, _⟩ := exchange_labels hC hD hw ha
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  refine ⟨ha, b, hC, hD, hkC, hkD, hb'.1, hb'.2, fun c hc hcb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hn
    exact hc (Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨h, hn⟩))
  · by_contra hn
    exact hcb (Finset.mem_singleton.mp (hb ▸ Finset.mem_sdiff.mpr ⟨h, hn⟩))

theorem adj_sdiff {C D : Finset V} {x x' : V} (hA : Adj χ C D x x') : C \ D = {x} := by
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := hA
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨h6, h7⟩
    by_contra hne
    exact h7 ((h5 a hne (fun he => h4 (he ▸ h6))).mp h6)
  · rintro rfl; exact ⟨h1, h2⟩

theorem adj_symm {C D : Finset V} {x x' : V} (hA : Adj χ C D x x') : Adj χ D C x' x :=
  ⟨hA.2.1, hA.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.1, hA.2.2.2.1, fun b h1 h2 => (hA.2.2.2.2.2.2 b h2 h1).symm⟩

theorem q_pair (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {x b : V} (hx : x ∈ C) (hb : b ∈ C) :
    G (q cs ν L C x) (lpt χ b) = if x = b then 1 / 2 else 0 := by
  rw [q_eq hirr hL hC hx]; exact retainedRoot_on_cluster hirr hC hx hb

theorem q_root (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {x : V} (hx : x ∈ C) :
    q cs ν L C x ∈ roots cs := by
  rw [q_eq hirr hL hC hx]; exact retainedRoot_mem_roots C (cluster_labels hC hx)

theorem wall_root (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C : Finset V} (hC : C ∈ clusters χ) {x : V} (hx : x ∈ C)
    {r : V} (hr : r ∈ roots cs) (h : ∀ b ∈ C, b ≠ x → G r (lpt χ b) = 0) : r = q cs ν L C x ∨ r = -q cs ν L C x := by
  let t := 2 * G r (lpt χ x)
  have he : r = t • q cs ν L C x := by
    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
    intro b hb
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, q_pair hirr hL hC hx hb]
    by_cases hxb : x = b
    · subst hxb; simp only [ite_true, t]; ring
    · rw [h b hb (Ne.symm hxb), ite_eq_right hxb, mul_zero]
  have h1 := form_root hr
  rw [he, map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, form_root (q_root hirr hL hC hx)] at h1
  have : t = 1 ∨ t = -1 := by
    have : (t - 1) * (t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · left; rw [he, h, one_smul]
  · right; rw [he, h, neg_one_smul]

theorem isWall_q (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C D : Finset V} {x x' r : V} (hA : Adj χ C D x x')
    (hr : r ∈ positiveRoots cs) (h : r = q cs ν L C x ∨ r = -q cs ν L C x) : IsWall χ C D r := by
  have hs := adj_sdiff hA
  have hc := Finset.card_sdiff_add_card_inter C D
  rw [hs, Finset.card_singleton] at hc
  refine ⟨fun he => hA.2.2.2.1 (he ▸ hA.2.2.1), by omega, hr, fun b hb => ?_⟩
  obtain ⟨hbC, hbD⟩ := Finset.mem_inter.mp hb
  have hn : x ≠ b := fun he => hA.2.2.2.1 (he ▸ hbD)
  have := q_pair hirr hL hA.1 hA.2.2.1 hbC
  rw [ite_eq_right hn] at this
  rw [Glue.geometricForm_comm]
  rcases h with rfl | rfl
  · exact this
  · rw [map_neg, LinearMap.neg_apply, this, neg_zero]

theorem before_or (hL : LabelOrder χ ν L) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b) : Before L a b ∨ Before L b a := by
  obtain ⟨P, Q, h⟩ := List.append_of_mem ((hL.mem b).mpr hb)
  have ha' := (hL.mem a).mpr ha
  rw [h] at ha'
  rcases List.mem_append.mp ha' with h1 | h1
  · exact Or.inl ⟨P, Q, h, h1⟩
  · rcases List.mem_cons.mp h1 with h1 | h1
    · exact (hne h1).elim
    · obtain ⟨S, T, rfl⟩ := List.append_of_mem h1
      exact Or.inr ⟨P ++ b :: S, T, by rw [h]; simp, by simp⟩

/-- The orientation of a wall read from the order of the labels. -/
theorem before_of_pos (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C D : Finset V} {x x' r : V} (hA : Adj χ C D x x')
    (hw : IsWall χ C D r) (hp : 0 < G r (lpt χ x)) : Before L x x' := by
  have hxC := hA.2.2.1
  have hx'D := hA.2.2.2.2.1
  rcases before_or hL (cluster_labels hA.1 hxC) (cluster_labels hA.2.1 hx'D) (fun he => hA.2.2.2.1 (he ▸ hx'D)) with h | h
  · exact h
  exfalso
  have hA' := adj_symm hA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := U_flip hirr hL hA' h
  -- the later label keeps its vector
  have hn : ¬ (x = x' ∨ (Before L x' x ∧ Before L x x)) := by
    rintro (he | ⟨-, he⟩)
    · exact hA.2.2.2.1 (he ▸ hx'D)
    · obtain ⟨P, Q, h8, h9⟩ := he
      have hn := hL.nodup
      rw [h8] at hn
      exact (List.nodup_append.mp hn).2.2 x h9 x (by simp) rfl
  have h8 : y cs ν L D x = lpt χ x := by
    have h9 : y cs ν L C x = y cs ν L D x := by unfold y; rw [h4 x (cluster_labels hA.1 hxC) hn]
    rw [← h9]
    exact g_eq_label_of_mem hirr hA.1 hxC (y_isG hirr hL hA.1 (cluster_labels hA.1 hxC))
  rw [h8] at h7
  have hr : r = q cs ν L D x' ∨ r = -q cs ν L D x' := by
    apply wall_root hirr hL hA.2.1 hx'D hw.2.2.1.1
    intro b hb hbx
    rw [Glue.geometricForm_comm]
    have hbx' : b ≠ x := fun he => hA.2.2.2.1 (he ▸ hb)
    exact hw.2.2.2 b (Finset.mem_inter.mpr ⟨(hA.2.2.2.2.2.2 b hbx' hbx).mpr hb, hb⟩)
  rcases hr with hr | hr
  · rw [hr] at hp; linarith
  · exact not_positive_neg h1 (hr ▸ hw.2.2.1)

theorem flip_of_before (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C D : Finset V} {x x' : V} (hA : Adj χ C D x x')
    (hB : Before L x x') : IsWall χ C D (q cs ν L C x) ∧ flipLT χ C D := by
  have hq := (U_flip hirr hL hA hB).1
  have hw := isWall_q hirr hL hA hq (Or.inl rfl)
  refine ⟨hw, _, hw, fun a ha => ?_⟩
  rw [adj_sdiff hA, Finset.mem_singleton] at ha
  rw [ha, q_pair hirr hL hA.1 hA.2.2.1 hA.2.2.1, ite_eq_left rfl]
  norm_num

theorem arrow_iff (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C D : Finset V} :
    Arrow χ L C D ↔ C ∈ clusters χ ∧ D ∈ clusters χ ∧ flipLT χ C D := by
  constructor
  · rintro ⟨x, x', hA, hB⟩
    exact ⟨hA.1, hA.2.1, (flip_of_before hirr hL hA hB).2⟩
  · rintro ⟨hC, hD, r, hw, hp⟩
    have h1 := Finset.card_sdiff_add_card_inter C D
    have h2 := hw.2.1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
    have ha' : a ∈ C \ D := ha ▸ Finset.mem_singleton_self a
    obtain ⟨_, x', hA⟩ := adj_of_wall hC hD hw (Finset.mem_sdiff.mp ha').1 (Finset.mem_sdiff.mp ha').2
    exact ⟨a, x', hA, before_of_pos hirr hL hA hw (hp a ha')⟩

theorem Om_eq (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) (C : Finset V) (hC : C ∈ clusters χ) : Om χ L C = Kset χ C := by
  ext k
  unfold Om Kset
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hk
  constructor
  · rintro ⟨D, x', hA, hB⟩
    obtain ⟨hw, -⟩ := flip_of_before hirr hL hA hB
    refine ⟨D, hA.2.1, _, hw, hA.2.2.2.1, ?_⟩
    rw [q_pair hirr hL hC hk hk, ite_eq_left rfl]; norm_num
  · rintro ⟨D, hD, r, hw, hkD, hp⟩
    obtain ⟨_, x', hA⟩ := adj_of_wall hC hD hw hk hkD
    exact ⟨D, x', hA, before_of_pos hirr hL hA hw hp⟩

theorem prefixes (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L85 χ ν L := by
  intro C hC
  refine ⟨⟨fun b hb => g_eq_label_of_mem hirr hC hb (y_isG hirr hL hC (cluster_labels hC hb)), fun x hx b hb hne => ?_, fun x hx => ?_⟩,
    fun a ha => gv_y hirr hL hC ha⟩
  · rw [q_pair hirr hL hC hx hb, ite_eq_right hne]
  · obtain ⟨r, hr, hq⟩ : ∃ r ∈ positiveRoots cs, q cs ν L C x = r ∨ -q cs ν L C x = r := by
      rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs (q_root hirr hL hC hx) with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    refine ⟨r, hr, hq, fun r' hr' => ⟨fun h => ?_, ?_⟩, ?_⟩
    · rcases wall_root hirr hL hC hx hr'.1 h with h1 | h1 <;> rcases hq with h2 | h2
      · rw [h1, h2]
      · exfalso; rw [← h2, ← h1] at hr; exact not_positive_neg hr' hr
      · exfalso; rw [h1, h2] at hr'; exact not_positive_neg hr hr'
      · rw [h1, h2]
    · rintro rfl b hb hbx
      have := q_pair hirr hL hC hx hb
      rw [ite_eq_right (Ne.symm hbx)] at this
      rcases hq with rfl | rfl
      · exact this
      · rw [map_neg, LinearMap.neg_apply, this, neg_zero]
    · obtain ⟨D, hD, r', hw, hoff⟩ := wall_at_label hC hx
      have hx' := Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self x)
      obtain ⟨_, x', hA⟩ := adj_of_wall hC hD hw hx'.1 hx'.2
      exact ⟨D, x', hA, isWall_q hirr hL hA hr (hq.imp Eq.symm Eq.symm)⟩

/-! ### Monotone vectors -/

theorem g_label (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) : gv χ C a = lpt χ a :=
  g_eq_label_of_mem hirr hC ha (gv_spec hirr hC (cluster_labels hC ha))

theorem g_partner (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) :
    ∃ w : W, σ w (lpt χ a) = gv χ C a := by
  obtain ⟨D, hD, haD⟩ : ∃ D ∈ clusters χ, a ∈ D := by
    obtain ⟨D, hD, h⟩ := HXP6SQIAux.extend_face_to_cluster (F44.Vert.singleton_mem_gammaC cs χ ha)
    exact ⟨D, hD, h (Finset.mem_singleton_self a)⟩
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
  exact ⟨w, gv_eq hirr hC ha (fun b hb => hw b hb a haD)⟩

/-- A label that keeps all its values lies in the cluster. -/
theorem mem_of_equal (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {b : V} (hb : b ∈ aPos cs)
    (h : ∀ a ∈ aPos cs, G (gv χ C a) (lpt χ b) = beta χ a b) : b ∈ C := by
  have hself : gv χ C b = lpt χ b := by
    obtain ⟨w, hw⟩ := g_partner hirr hC hb
    have h1 := h b hb
    rw [show beta χ b b = G (lpt χ b) (lpt χ b) by unfold beta; rw [ite_eq_right (by omega)]] at h1
    have h2 := Glue.geometricForm_geometricRepresentation cs w (lpt χ b) (lpt χ b)
    rw [hw] at h2
    by_contra hne
    have h3 := Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne)
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, h2, h1, Glue.geometricForm_comm (lpt χ b) (gv χ C b), h1] at h3
    linarith
  by_contra hbC
  have hface : insert b C ∈ gammaC χ := by
    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
    have hCf := (F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1
    have hcomp (a : V) (ha : a ∈ C) : Compat χ a b ∧ Compat χ b a := by
      have ha' := cluster_labels hC ha
      have hne : a ≠ b := fun he => hbC (he ▸ ha)
      have hsym := (F49.compat_c1 cs χ).1
      rcases le_total (col χ a) (col χ b) with hle | hle
      · have := compat_of_equal_beta hirr ha' hb hne hle (by rw [← h a ha', g_label hirr hC ha])
        exact ⟨this, (hsym a ha' b hb).mp this⟩
      · have := compat_of_equal_beta hirr hb ha' hne.symm hle (by
          rw [← gv_spec hirr hC hb a ha, hself, Glue.geometricForm_comm])
        exact ⟨(hsym b hb a ha').mp this, this⟩
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      · exact hCf.1 hx
    · intro x hx z hz hne
      rcases Finset.mem_insert.mp hx with h1 | h1 <;> rcases Finset.mem_insert.mp hz with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; exact (hcomp z h2).2
      · rw [h2]; exact (hcomp x h1).1
      · exact hCf.2 x h1 z h2 hne
  obtain ⟨D, hD, hs⟩ := HXP6SQIAux.extend_face_to_cluster hface
  have := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hbC, HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hD] at this
  omega

theorem monotone (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L88 χ ν L := by
  refine ⟨fun C C' hA a ha i => ?_, fun C hC a ha b hb => support_pairing hirr hC ha hb (gv_spec hirr hC ha), ⟨fun C hC b hb => ?_, ?_⟩⟩
  · obtain ⟨hC, hC', hf⟩ := (arrow_iff hirr hL).mp hA
    exact mono_g_flip hirr hC hC' hf ha (gv_spec hirr hC ha) (gv_spec hirr hC' ha) i
  · have hsum : G (pp χ C) (lpt χ b) = ∑ a ∈ aPos cs, G (gv χ C a) (lpt χ b) := by
      unfold pp; rw [map_sum, LinearMap.sum_apply]
    have hle : ∀ a ∈ aPos cs, G (gv χ C a) (lpt χ b) ≤ beta χ a b := fun a ha => support_pairing hirr hC ha hb (gv_spec hirr hC ha)
    rw [hsum]
    unfold ss
    refine ⟨fun hbC => Finset.sum_congr rfl fun a ha => ?_, fun hbC => ?_⟩
    · rw [Glue.geometricForm_comm]; exact gv_spec hirr hC ha b hbC
    · apply Finset.sum_lt_sum hle
      by_contra! hn
      exact hbC (mem_of_equal hirr hC hb fun a ha => le_antisymm (hle a ha) (hn a ha))
  · intro C C' x x' hA hB
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := U_flip hirr hL hA hB
    refine ⟨h1, (flip_of_before hirr hL hA hB).1, ?_⟩
    let κ (a : V) : ℝ := if a = x ∨ (Before L x a ∧ Before L a x') then 2 * G (q cs ν L C x) (y cs ν L C a) else 0
    have hd (a : V) (ha : a ∈ aPos cs) : gv χ C a - gv χ C' a = κ a • q cs ν L C x := by
      rw [gv_y hirr hL hA.1 ha, gv_y hirr hL hA.2.1 ha]
      by_cases hm : a = x ∨ (Before L x a ∧ Before L a x')
      · have h8 : y cs ν L C' a = reflectIn M (q cs ν L C x) (y cs ν L C a) := h3 a ha hm _
        rw [h8, reflect_root h1.1, show κ a = 2 * G (q cs ν L C x) (y cs ν L C a) from ite_eq_left hm]
        abel
      · have h8 : y cs ν L C' a = y cs ν L C a := by unfold y; rw [h4 a ha hm]
        rw [h8, show κ a = 0 from ite_eq_right hm, zero_smul, sub_self]
    have hx := cluster_labels hA.1 hA.2.2.1
    refine ⟨∑ a ∈ aPos cs, κ a, Finset.sum_pos' (fun a ha => ?_) ⟨x, hx, ?_⟩, ?_⟩
    · by_cases hm : a = x ∨ (Before L x a ∧ Before L a x')
      · rw [show κ a = 2 * G (q cs ν L C x) (y cs ν L C a) from ite_eq_left hm]
        rcases hm with rfl | hm
        · linarith
        · have := h5 a ha hm.1 hm.2; linarith
      · rw [show κ a = 0 from ite_eq_right hm]
    · rw [show κ x = 2 * G (q cs ν L C x) (y cs ν L C x) from ite_eq_left (Or.inl rfl)]; linarith
    · unfold pp
      rw [← Finset.sum_sub_distrib, Finset.sum_smul]
      exact Finset.sum_congr rfl hd

/-! ### Bounds, order, dominance -/

theorem g_last (hirr : IsIrreducible M) {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) (h : χ.order ≤ col χ a) :
    gv χ C a = lpt χ a := by
  symm
  apply gv_eq hirr hC ha
  intro b hb
  have := (column_data (χ := χ) hirr (cluster_labels hC hb)).1
  unfold beta
  rw [ite_eq_right (by omega), Glue.geometricForm_comm]

theorem bounds (hirr : IsIrreducible M) (χ : Bicolouring cs) : L810 χ := by
  intro C hC
  have h1 : ∀ a ∈ aPos cs, ¬ χ.order ≤ col χ a → ∀ i, lpt χ (Rphi χ a) i ≤ gv χ C a i ∧ gv χ C a i ≤ lpt χ a i := by
    intro a ha h i
    have ht := (terminal_iff (χ := χ) hirr ha).not.mpr h
    have := coordinateBounds hirr C hC a ha (fun hw => ht (Or.inl hw)) (fun hb => ht (Or.inr hb)) _ (gv_spec hirr hC ha) i
    simp only [Finsupp.sub_apply] at this
    constructor <;> linarith [this.1, this.2]
  refine ⟨fun a ha => ⟨g_last hirr hC ha, h1 a ha⟩, fun a ha b hb hne => gram_lower hirr hC ha hb hne (gv_spec hirr hC ha) (gv_spec hirr hC hb),
    fun a ha b hb hgap => ?_⟩
  have hbc := (column_data (χ := χ) hirr hb).1
  by_cases hlast : χ.order ≤ col χ b
  · obtain ⟨i, hi⟩ := terminal_weight ((terminal_iff (χ := χ) hirr hb).mpr hlast)
    rw [g_last hirr hC hb hlast, hi, hi]
    have := (h1 a ha (by omega) i).1
    linarith
  · exact (gramBounds hirr C hC a ha b hb hgap (by omega) _ _ (gv_spec hirr hC ha) (gv_spec hirr hC hb)).2

theorem keep (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L811 χ L := by
  intro C hC E hE hk
  rw [Om_eq hirr hL E hE] at hk
  have hfix : ∀ k ∈ Kset χ E, ∀ g : V, IsG χ C k g → lpt χ k - g = 0 := fun k hkE g hg => by
    rw [gv_eq hirr hC (cluster_labels hE (Finset.mem_filter.mp hkE).1) hg, hk k hkE, sub_self]
  have hu : ∀ ρ : W, Partner χ C E ρ → ρ = 1 := fun ρ hρ => partner_eq_one_of_fixed_K hirr hC hE hρ hfix
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hE
  refine ⟨⟨hu w hw ▸ hw, hu⟩, ?_⟩
  have hmono : ∀ {X Y : Finset V}, (X ∈ clusters χ ∧ Y ∈ clusters χ ∧ flipLT χ X Y) → Arrow χ L X Y := (arrow_iff hirr hL).mpr
  rcases order hirr E hE C hC hfix with rfl | h
  · exact Relation.ReflTransGen.refl
  · exact Relation.TransGen.to_reflTransGen (Relation.TransGen.mono (fun _ _ => hmono) _ _ h)

theorem dominance (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L812 χ L := by
  intro C₀ hC₀ a ha hnot hac x hx
  rw [Om_eq hirr hL C₀ hC₀] at hac ⊢
  have hg := gv_spec hirr hC₀ ha
  have hcoeff := dominance_coefficients hirr hC₀ ha hac hg x hx
  refine ⟨hcoeff, ?_, fun C hC i => ?_⟩
  · obtain ⟨D, hD, hs⟩ := HXP6SQIAux.extend_face_to_cluster hac
    obtain ⟨j, hj⟩ := base_drop hirr hC₀ hD (hs (Finset.mem_insert_self a _)) hnot hg x hx hcoeff
    intro he
    rw [he] at hj
    exact lt_irrefl _ hj
  · obtain ⟨n, _, hn, hdom⟩ := dominanceStatement hirr C₀ hC₀ a ha hnot hac
    have hkA (k : V) (hk : k ∈ Kset χ C₀) : k ∈ aPos cs := cluster_labels hC₀ (Finset.mem_filter.mp hk).1
    have h1 := hdom C hC _ _ (gv_spec hirr hC ha) hg (gv χ C) (fun k hk => gv_spec hirr hC (hkA k hk)) i
    refine h1.trans ?_
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro k hk
    rw [Finsupp.smul_apply, smul_eq_mul]
    apply mul_le_mul_of_nonneg_right (hn _ hg x hx k hk)
    rw [Finsupp.sub_apply]
    exact sub_nonneg.mpr (g_le_label hirr hC (hkA k hk) (gv_spec hirr hC (hkA k hk)) i)

/-! ### Covering clusters -/

theorem covers_iff (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) {C₀ : Finset V} (hC₀ : C₀ ∈ clusters χ) (A : SheetCharts χ C₀) (v : V) :
    (clusters χ).filter (fun D => Covers χ L C₀ D v) = coveredCharts A v := by
  ext D
  change _ ↔ D ∈ (clusters χ).filter _
  rw [Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hD
  unfold Covers
  rw [Om_eq hirr hL C₀ hC₀]
  have hg (a : V) (ha : a ∈ D) : σ (SheetCharts.partner A D) (lpt χ a) = gv χ C₀ a :=
    gv_eq hirr hC₀ (cluster_labels hD ha) (fun b hb => SheetCharts.paired A D hD b hb a ha)
  have hK : Kset χ C₀ ⊆ C₀ := Finset.filter_subset _ _
  constructor
  · rintro ⟨-, hs, t, ht, h1, h2⟩
    refine ⟨hs, fun a ha => ?_⟩
    obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
    have hr := SheetCharts.recover A D hD v t (ht.trans (Finset.sum_congr rfl fun b hb => by rw [hg b hb])) a haD
    unfold signedCoord
    by_cases ha0 : a ∈ C₀
    · rw [ite_eq_left ha0, hr]; linarith [h1 a haD ha0 haK]
    · rw [ite_eq_right ha0, hr]; exact h2 a haD ha0
  · rintro ⟨hs, h⟩
    refine ⟨hD, hs, SheetCharts.coord A D v, (SheetCharts.expand A D hD v).trans (Finset.sum_congr rfl fun b hb => by rw [hg b hb]), ?_, ?_⟩
    · intro a haD ha0 haK
      have := h a (Finset.mem_sdiff.mpr ⟨haD, haK⟩)
      unfold signedCoord at this
      rw [ite_eq_left ha0] at this
      linarith
    · intro a haD ha0
      have := h a (Finset.mem_sdiff.mpr ⟨haD, fun hk => ha0 (hK hk)⟩)
      unfold signedCoord at this
      rwa [ite_eq_right ha0] at this

theorem covers (hirr : IsIrreducible M) (hL : LabelOrder χ ν L) : L815 χ L := by
  intro C₀ hC₀ θ hθ u
  obtain ⟨A⟩ := exists_sheetCharts hirr hC₀
  obtain ⟨u₀, hu₀⟩ := exists_orbit_with_negative_coordinates hirr hC₀ A hθ
  have hpar : ∀ w : W, (coveredCharts A (σ w θ)).card % 2 = (coveredCharts A (σ (1 : W) θ)).card % 2 := by
    intro w
    apply cs.simple_induction_right (p := fun w => (coveredCharts A (σ w θ)).card % 2 = (coveredCharts A (σ (1 : W) θ)).card % 2)
    · rfl
    · intro w i h
      exact (covered_parity_across hirr hC₀ A hθ w i).symm.trans h
  have hodd := (hpar u).trans (hpar u₀).symm
  rw [covered_at_negative_base hirr hC₀ A hu₀, Finset.card_singleton, ← covers_iff hirr hL hC₀ A] at hodd
  have ho : Odd ((clusters χ).filter (fun D => Covers χ L C₀ D (σ u θ))).card := Nat.odd_iff.mpr hodd
  obtain ⟨D, hD⟩ := Finset.card_pos.mp ho.pos
  exact ⟨⟨D, (Finset.mem_filter.mp hD).2⟩, ho⟩

end Part3

end HXP6SEC8Aux

open HXP6SEC8Aux in
/-- The seven statements of Section 8 of the earlier paper on twisted integral duality, for every finite irreducible Coxeter system. -/
theorem P6SEC8.unitProof_P6SEC8 : P6SEC8.UNIT_P6SEC8 := by
  intro B W _ M _ _ cs hirr χ
  refine ⟨order_exists hirr χ, fun C hC a ha => ⟨gv_spec hirr hC ha, fun g hg => gv_eq hirr hC ha hg⟩, fun ν L hL => ?_⟩
  exact ⟨flips hirr hL, prefixes hirr hL, monotone hirr hL, bounds hirr χ, keep hirr hL, dominance hirr hL, covers hirr hL⟩
