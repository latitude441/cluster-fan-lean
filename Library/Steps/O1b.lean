/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1fc1p

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1F1

open F1 F16 FUSS P1OF

section Sanity

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- LEX is irreflexive on increasing lists (used for `lexLt`). -/
theorem lex_irrefl_nat (l : List ℕ) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h
    cases h with
    | cons h => exact ih h
    | rel h => exact lt_irrefl a h

/-- (LEX) No cluster comes before itself. -/
theorem lexLt_irrefl (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : ¬ lexLt ρ C C :=
  lex_irrefl_nat _

/-- (positions) `pos(-α_i) = 0` for a white node `i` (the class `K`). -/
theorem pos_negK [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m k : ℕ) (i : B)
    (hi : χ.colour i = false) : pos χ m (-simpleRoot i, k) = 0 := by
  unfold pos
  rw [if_pos ⟨i, hi, rfl⟩]

/-- (order of the labels) an order of the labels by position never puts a label of larger position first. -/
theorem labOrd_pos_le [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {ρ : (B →₀ ℝ) × ℕ → ℕ} (h : IsLabOrd cs χ m ρ) {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m)
    (hb : b ∈ labelsM cs m) (hab : ρ a < ρ b) : pos χ m a ≤ pos χ m b :=
  not_lt.mp fun h' => lt_asymm hab (h.2 b hb a ha h')

/-- (wall root) when a positive root orthogonal to the other vectors exists, `wallR` is one. -/
theorem wallR_spec {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α)
    (h : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (y a) = 0) :
    wallR cs y C k ∈ positiveRoots cs ∧
      ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs y C k) (y a) = 0 :=
  Classical.epsilon_spec h

/-- (sign) `e_C(k)` is `1` or `-1`. -/
theorem wallSign_cases {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) :
    wallSign cs y C k = 1 ∨ wallSign cs y C k = -1 := by
  unfold wallSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

open Classical in
/-- (`D(C)`) `D(C) ⊆ C`. -/
theorem Dset_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : Dset χ m ρ C ⊆ C := by
  intro x hx
  unfold Dset at hx
  exact (Finset.mem_filter.mp hx).1

open Classical in
/-- (`T(C, z)`) `T(C, z) ⊆ C`. -/
theorem Tset_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Tset cs χ m ρ C z ⊆ C := by
  intro x hx
  unfold Tset at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Dset_sub χ m ρ C h
  · exact (Finset.mem_filter.mp h).1

open Classical in
/-- (faces `[f, z]`) `[f, z]` has as many vertices as `f` has labels. -/
theorem pf_card {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    (pf χ f z).card = f.card := by
  have hinj : Function.Injective (fun a : (B →₀ ℝ) × ℕ =>
      (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B)) := by
    intro a b h
    simp only [FussVtx.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  unfold pf
  convert Finset.card_image_of_injective f hinj

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

/-- (the swapped colouring) the colouring with the two classes exchanged, the paper's `(K, J)`. -/
def swapC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in

theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

/-- (the listing) the first facet of a listing in the order of Theorem 5.1 (A) has an element of least length. -/
theorem paperList_first_len [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {ρ : (B →₀ ℝ) × ℕ → ℕ} {N : ℕ} {Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)} {zs : ℕ → W}
    (h : IsPaperList cs χ m ρ N Cs zs) (j : ℕ) (hj : j < N) : cs.length (zs 0) ≤ cs.length (zs j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact le_rfl
  · exact (h.2.2.2 0 j hpos hj).1

/-- (`Π(f)`) `Π(f) ⊆ Φ⁺(f)`. -/
theorem PiF_sub (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) :
    PiF cs χ f ⊆ PhiP cs χ f := fun _ hr => hr.1

/-- (first cluster) the first cluster over `f` contains `f`. -/
theorem IsFirst_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C f : Finset ((B →₀ ℝ) × ℕ)) (h : IsFirst χ m ρ C f) : f ⊆ C := h.2.1

end Sanity

end P1F1
