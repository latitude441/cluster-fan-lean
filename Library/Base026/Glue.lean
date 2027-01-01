/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base026.Basic
public import Library.Base019.Main
public import Library.Base016.Main
public import Library.Base009.Main
public import Library.Base009.Glue
public import Library.Base008.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F26

namespace Glue

open Real

section Bridges

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem geometricForm_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F16.CoxeterMatrix.geometricForm M := rfl

theorem geometricReflection_eq_F16 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricReflection M = F16.CoxeterMatrix.geometricReflection M := rfl

theorem geometricRepresentation_eq_F16 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F16.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F16 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F16.parabolic cs J := rfl

theorem longest_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F16.longest cs K := rfl

theorem opp_eq_F16 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F16.opp cs K := rfl

theorem coxeterGraph_eq_F16 (M : CoxeterMatrix B) : coxeterGraph M = F16.coxeterGraph M := rfl

theorem simpleRoot_eq_F16 (i : B) : simpleRoot i = F16.simpleRoot i := rfl

theorem roots_eq_F16 (cs : CoxeterSystem M W) : roots cs = F16.roots cs := rfl

theorem isNonneg_iff_F16 (v : B →₀ ℝ) : IsNonneg v ↔ F16.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F16 (cs : CoxeterSystem M W) : positiveRoots cs = F16.positiveRoots cs := rfl

theorem isIrreducible_iff_F16 (M : CoxeterMatrix B) : IsIrreducible M ↔ F16.IsIrreducible M := Iff.rfl

theorem geometricForm_eq_F19 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F19.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F19 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F19.CoxeterSystem.geometricRepresentation cs := rfl

theorem coxeterGraph_eq_F19 (M : CoxeterMatrix B) : coxeterGraph M = F19.coxeterGraph M := rfl

theorem simpleRoot_eq_F19 (i : B) : simpleRoot i = F19.simpleRoot i := rfl

theorem roots_eq_F19 (cs : CoxeterSystem M W) : roots cs = F19.roots cs := rfl

theorem isNonneg_iff_F19 (v : B →₀ ℝ) : IsNonneg v ↔ F19.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F19 (cs : CoxeterSystem M W) : positiveRoots cs = F19.positiveRoots cs := rfl

theorem epsForm_eq_F19 [Fintype B] (c : B → Bool) : epsForm c = F19.epsForm c := rfl

theorem geometricForm_eq_F9 (M : CoxeterMatrix B) :
    CoxeterMatrix.geometricForm M = F9.CoxeterMatrix.geometricForm M := rfl

theorem geometricRepresentation_eq_F9 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F9.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_F8 (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F8.CoxeterSystem.geometricRepresentation cs := rfl

theorem geometricRepresentation_eq_port (cs : CoxeterSystem M W) :
    CoxeterSystem.geometricRepresentation cs = F2.CoxGeom.CoxeterSystem.geometricRepresentation cs := rfl

theorem parabolic_eq_F9 (cs : CoxeterSystem M W) (J : Set B) : parabolic cs J = F9.parabolic cs J := rfl

theorem longest_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : longest cs K = F9.longest cs K := rfl

theorem opp_eq_F9 (cs : CoxeterSystem M W) (K : Set B) : opp cs K = F9.opp cs K := rfl

theorem coxeterGraph_eq_F9 (M : CoxeterMatrix B) : coxeterGraph M = F9.coxeterGraph M := rfl

theorem simpleRoot_eq_F9 (i : B) : simpleRoot i = F9.simpleRoot i := rfl

theorem roots_eq_F9 (cs : CoxeterSystem M W) : roots cs = F9.roots cs := rfl

theorem isNonneg_iff_F9 (v : B →₀ ℝ) : IsNonneg v ↔ F9.IsNonneg v := Iff.rfl

theorem positiveRoots_eq_F9 (cs : CoxeterSystem M W) : positiveRoots cs = F9.positiveRoots cs := rfl

theorem isIrreducible_iff_F9 (M : CoxeterMatrix B) : IsIrreducible M ↔ F9.IsIrreducible M := Iff.rfl

/-- Membership in `Φ⁺`, unfolded. -/
theorem mem_positiveRoots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    β ∈ positiveRoots cs ↔ β ∈ roots cs ∧ ∀ i, 0 ≤ β i := Iff.rfl

/-- `σ(w) α_i` is a root (by definition of `roots`). -/
theorem apply_simpleRoot_mem_roots (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs w (simpleRoot i) ∈ roots cs := ⟨w, i, rfl⟩

def toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨χ.colour, χ.comm⟩

/-- ... and back. -/
def ofF9 {cs : CoxeterSystem M W} (χ : F9.Bicolouring cs) : Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem ofF9_toF9 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ofF9 (toF9 χ) = χ := rfl

theorem toF9_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) : (toF9 χ).colour = χ.colour := rfl

def toF16 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F16.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem prod_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF9 χ).prod b := rfl

theorem order_eq_F9 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF9 χ).order := rfl

theorem prod_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b = (toF16 χ).prod b := rfl

theorem order_eq_F16 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    χ.order = (toF16 χ).order := rfl

end Bridges

section NonRfl

/-- A `Finset.noncommProd` is the `List.prod` of the images of `toList` (`Multiset.noncommProd_coe`). -/
theorem noncommProd_eq_prod_toList {α β : Type*} [Monoid β] (s : Finset α) (f : α → β) (comm) :
    s.noncommProd f comm = (s.toList.map f).prod := by
  have key : ∀ (m : Multiset β) (h : {x | x ∈ m}.Pairwise Commute), m = ↑(s.toList.map f) →
      m.noncommProd h = (s.toList.map f).prod := by
    intro m h e
    subst e
    exact Multiset.noncommProd_coe _ _
  exact key _ _ (by rw [← Finset.coe_toList s]; rfl)

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem hc {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    ∀ i j, i ≠ j → χ.colour i = χ.colour j → M i j = 2 :=
  fun _ _ hij h => F9.Glue.coxeterMatrix_eq_two_of_colour_eq (toF9 χ) hij h

/-- Distinct simple roots of one colour are orthogonal: `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 :=
  F9.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq (toF9 χ) hij h

/-- A `Bicolouring` is a proper 2-colouring of the Coxeter graph. -/
theorem colour_ne_of_adj {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (h : (coxeterGraph M).Adj i j) : χ.colour i ≠ χ.colour j :=
  F9.Glue.colour_ne_of_adj (toF9 χ) h

theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e * χ.prod e = 1 :=
  F9.Bic.prod_mul_self' cs (toF9 χ) e

theorem prod_apply [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = e),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F9.Bic.prod_apply' cs (toF9 χ) e v

end NonRfl

section NonRflType

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `χ.prod e = cs.wordProd (classList χ e)`. -/
theorem prod_eq_wordProd_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    χ.prod e = cs.wordProd (classList χ e) := by
  unfold Bicolouring.prod classList
  exact noncommProd_eq_prod_toList _ _ _

theorem prod_eq_tElt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    χ.prod e = F19.tElt cs χ.colour e :=
  prod_eq_wordProd_classList χ e

theorem tauC_eq_tau [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) :
    tauC χ e = F19.tau cs χ.colour e := by
  funext a
  unfold tauC F19.tau
  rw [prod_eq_tElt cs χ e]
  rfl

theorem fzDC_eq_fzD [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    fzDC χ = F19.fzD cs χ.colour := by
  funext a b
  unfold fzDC F19.fzD
  rw [tauC_eq_tau cs χ true]
  rfl

open Classical in

theorem coe_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) :
    (↑(aPos cs) : Set (B →₀ ℝ)) = F19.aprRoots cs := by
  let _ : Fintype W := Fintype.ofFinite W
  ext β
  constructor
  · intro h
    have h' : β ∈ aPos cs := h
    unfold aPos at h'
    rcases Finset.mem_union.mp h' with h1 | h2
    · obtain ⟨hi, hnn⟩ := Finset.mem_filter.mp h1
      obtain ⟨⟨w, i⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact Or.inl ⟨⟨w, i, rfl⟩, hnn⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hnn⟩ | ⟨i, rfl⟩)
    · show _ ∈ aPos cs
      unfold aPos
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (w, i)), hnn⟩)
    · show _ ∈ aPos cs
      unfold aPos
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem mem_aprRoots_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {β : B →₀ ℝ}
    (h : β ∈ aPos cs) : β ∈ F19.aprRoots cs := by
  rw [← coe_aPos cs]
  exact Finset.mem_coe.2 h

end NonRflType

/-! ## 3. Class lists and alternating words -/

section Words

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (i : B) :
    i ∈ classList χ e ↔ χ.colour i = e := by
  unfold classList
  rw [Finset.mem_toList, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem nodup_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).Nodup :=
  Finset.nodup_toList _

theorem length_classList [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    (classList χ e).length = (Finset.univ.filter (fun i => χ.colour i = e)).card :=
  Finset.length_toList _

theorem awList_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) :
    awList χ e 0 = [] := rfl

theorem awList_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    awList χ e (k + 1) = classList χ e ++ awList χ (!e) k := rfl

/-- The product of the alternating word: `wordProd (awList χ e k) = c_e c_{!e} c_e ⋯` (`k` factors). -/
theorem wordProd_awList [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool) (k : ℕ) :
    cs.wordProd (awList χ e k) = F9.altProd (χ.prod e) (χ.prod (!e)) k := by
  induction k generalizing e with
  | zero => rw [awList_zero, CoxeterSystem.wordProd_nil]; rfl
  | succ k ih =>
    rw [awList_succ, CoxeterSystem.wordProd_append, ih (!e), Bool.not_not, ← prod_eq_wordProd_classList]
    rfl

end Words

section Restated

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `B` is symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M u v = CoxeterMatrix.geometricForm M v u :=
  F19.Glue.geometricForm_comm (M := M) u v

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) :=
  F19.Glue.geometricForm_simpleRoot_simpleRoot (M := M) i j

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F19.Glue.geometricForm_simpleRoot_self (M := M) i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_apply cs i v

/-- `σ (s i) α_i = -α_i`. -/
theorem geometricRepresentation_simple_simpleRoot (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
  F19.Glue.geometricRepresentation_simple_simpleRoot cs i

/-- (I) `σ` preserves `B`. -/
theorem geometricForm_geometricRepresentation (cs : CoxeterSystem M W) (w : W) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs w u)
        (CoxeterSystem.geometricRepresentation cs w v) =
      CoxeterMatrix.geometricForm M u v :=
  F19.Glue.geometricForm_geometricRepresentation cs w u v

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F19.Glue.geometricRepresentation_mul_apply cs w w' v

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v :=
  F19.Glue.geometricRepresentation_one_apply cs v

theorem geometricRepresentation_inv_apply_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w⁻¹ (CoxeterSystem.geometricRepresentation cs w v) = v :=
  F19.Glue.geometricRepresentation_inv_apply_apply cs w v

theorem geometricRepresentation_apply_inv_apply (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w⁻¹ v) = v :=
  F19.Glue.geometricRepresentation_apply_inv_apply cs w v

/-- `σ (w s_i) α_i = -σ w α_i`. -/
theorem geometricRepresentation_mul_simple_simpleRoot (cs : CoxeterSystem M W) (w : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (w * cs.simple i) (simpleRoot i) =
      -CoxeterSystem.geometricRepresentation cs w (simpleRoot i) :=
  F19.Glue.geometricRepresentation_mul_simple_simpleRoot cs w i

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F19.Glue.simpleRoot_apply_self i

theorem simpleRoot_apply_of_ne {i l : B} (h : l ≠ i) : simpleRoot i l = 0 := F19.Glue.simpleRoot_apply_of_ne h

theorem simpleRoot_ne_zero (i : B) : simpleRoot i ≠ 0 := F19.Glue.simpleRoot_ne_zero i

theorem simpleRoot_mem_roots (cs : CoxeterSystem M W) (i : B) : simpleRoot i ∈ roots cs :=
  F19.Glue.simpleRoot_mem_roots cs i

/-- `0` is not a root. -/
theorem root_ne_zero (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) : β ≠ 0 :=
  F19.Glue.root_ne_zero cs hβ

/-- `W` permutes the roots. -/
theorem geometricRepresentation_mem_roots (cs : CoxeterSystem M W) (w : W) {β : B →₀ ℝ}
    (hβ : β ∈ roots cs) : CoxeterSystem.geometricRepresentation cs w β ∈ roots cs :=
  F19.Glue.geometricRepresentation_mem_roots cs w hβ

/-- every Coxeter system. -/
theorem root_nonneg_or_nonpos (cs : CoxeterSystem M W) :
    ∀ β ∈ roots cs, (IsNonneg β ∨ ∀ i, β i ≤ 0) ∧ ¬ (IsNonneg β ∧ ∀ i, β i ≤ 0) :=
  F19.Glue.root_nonneg_or_nonpos cs

theorem neg_mem_roots_iff (cs : CoxeterSystem M W) (β : B →₀ ℝ) :
    -β ∈ roots cs ↔ β ∈ roots cs :=
  F19.Glue.neg_mem_roots_iff cs β

/-- every Coxeter system: `ℓ(w) < ℓ(w s_i)` gives `σ(w) α_i ≥ 0`. -/
theorem nonneg_of_length_lt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length w < cs.length (w * cs.simple i)) :
    IsNonneg (CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) :=
  F8.nonneg_of_length_lt cs w i h

/-- every Coxeter system: `ℓ(w s_i) < ℓ(w)` gives `σ(w) α_i ≤ 0`. -/
theorem nonpos_of_length_gt (cs : CoxeterSystem M W) (w : W) (i : B)
    (h : cs.length (w * cs.simple i) < cs.length w) :
    ∀ l, CoxeterSystem.geometricRepresentation cs w (simpleRoot i) l ≤ 0 :=
  F8.nonpos_of_length_gt cs w i h

/-- (SP) `σ(s_i)` maps `Φ⁺ \ {α_i}` into `Φ⁺ \ {α_i}`. -/
theorem simple_apply_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) {β : B →₀ ℝ}
    (hβ : β ∈ positiveRoots cs) (hne : β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) β ∈ positiveRoots cs ∧
      CoxeterSystem.geometricRepresentation cs (cs.simple i) β ≠ simpleRoot i :=
  F19.Glue.simple_apply_mem_positiveRoots cs i hβ hne

theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F19.Glue.simpleRoot_mem_positiveRoots cs i

theorem mem_positiveRoots_of_pos (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : 0 < β i) : β ∈ positiveRoots cs :=
  F19.Glue.mem_positiveRoots_of_pos cs hβ hi

theorem neg_mem_positiveRoots_of_neg (cs : CoxeterSystem M W) {β : B →₀ ℝ} (hβ : β ∈ roots cs) {i : B}
    (hi : β i < 0) : -β ∈ positiveRoots cs :=
  F19.Glue.neg_mem_positiveRoots_of_neg cs hβ hi

theorem form_eq_sum (v x : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M v x =
      ∑ k ∈ v.support, v k * CoxeterMatrix.geometricForm M (simpleRoot k) x :=
  F19.Glue.form_eq_sum (M := M) v x

/-- for finite `W`, `B(v, v) > 0` for `v ≠ 0`. -/
theorem geometricForm_pos [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ≠ 0) :
    0 < CoxeterMatrix.geometricForm M v v :=
  F19.Glue.geometricForm_pos cs v hv

/-- for finite `W` every entry of `M` is `≠ 0`. -/
theorem coxeterMatrix_ne_zero [Finite W] (cs : CoxeterSystem M W) (i j : B) : M i j ≠ 0 :=
  F19.Glue.coxeterMatrix_ne_zero cs i j

/-- `σ(w)` maps a point of the open chamber into the open chamber only for `w = 1`. -/
theorem eq_one_of_mem_openChamber [Finite W] (cs : CoxeterSystem M W) {x : B →₀ ℝ} {w : W}
    (hx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i) x)
    (hwx : ∀ i, 0 < CoxeterMatrix.geometricForm M (simpleRoot i)
      (CoxeterSystem.geometricRepresentation cs w x)) : w = 1 :=
  F19.Glue.eq_one_of_mem_openChamber cs hx hwx

theorem positiveRoots_finite [Finite W] (cs : CoxeterSystem M W) : (positiveRoots cs).Finite :=
  F19.Supp.positiveRoots_finite cs

/-- `N(w) = {β ∈ Φ⁺ : -/
theorem inversionSet_finite_ncard (cs : CoxeterSystem M W) (w : W) :
    {β | β ∈ positiveRoots cs ∧ ∀ i, CoxeterSystem.geometricRepresentation cs w⁻¹ β i ≤ 0}.Finite ∧
      {β | β ∈ positiveRoots cs ∧ ∀ i, CoxeterSystem.geometricRepresentation cs w⁻¹ β i ≤ 0}.ncard =
        cs.length w :=
  F8.inversionRoots_finite_ncard cs w

/-- `w₀ = longest cs Set.univ` is the longest element: -/
theorem length_longest_mul_simple [Finite W] (cs : CoxeterSystem M W) (i : B) :
    cs.length (longest cs Set.univ * cs.simple i) < cs.length (longest cs Set.univ) :=
  (F9.Glue.isLongest_longest cs).2 i (Set.mem_univ i)

theorem longest_inv [Finite W] (cs : CoxeterSystem M W) : (longest cs Set.univ)⁻¹ = longest cs Set.univ :=
  F9.Glue.longest_inv cs

/-- `σ(w₀) Φ⁺ = Φ⁻` and `σ(w₀)` maps simple roots to negative simple roots. -/
theorem longest_roots_univ [Finite W] (cs : CoxeterSystem M W) :
    (fun β => CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) β) '' positiveRoots cs =
        {β | β ∈ roots cs ∧ ∀ i, β i ≤ 0} ∧
      ∀ i : B, ∃ j : B,
        CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) (simpleRoot i) = -simpleRoot j :=
  F9.Glue.longest_roots_univ cs

/-- for finite irreducible `W` both alternating products of
`h = χ.order` factors are `w₀`. -/
theorem altProd_order_eq_longest [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) :
    F9.altProd (χ.prod true) (χ.prod false) χ.order = longest cs Set.univ ∧
      F9.altProd (χ.prod false) (χ.prod true) χ.order = longest cs Set.univ :=
  F9.lemmaAW_word cs hirr (toF9 χ)

/-- `σ(s_j) α_i = α_i` for `j ≠ i` of the same colour. -/
theorem simple_apply_simpleRoot_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : j ≠ i) (h : χ.colour j = χ.colour i) :
    CoxeterSystem.geometricRepresentation cs (cs.simple j) (simpleRoot i) = simpleRoot i := by
  rw [geometricRepresentation_simple_apply, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij h, mul_zero,
    zero_smul, sub_zero]

/-- `σ(c_e) α_i = -α_i` for `i` of colour `e` (`prod_apply`; the other simple roots of colour `e` are
orthogonal to `α_i`). -/
theorem prod_apply_simpleRoot_of_colour_eq [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot i) = -simpleRoot i := by
  rw [prod_apply, Finset.sum_eq_single i]
  · rw [geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro j hj hji
    rw [geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji ((Finset.mem_filter.mp hj).2.trans hi.symm), mul_zero,
      zero_smul]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h

end Restated

/-! ## 5. Alternating products of two involutions -/

section AltProd

/-- The inverse of an alternating product of two involutions: `(x y x ⋯)⁻¹ = ⋯ x y x` (`k` factors), i.e. -/
theorem altProd_inv {G : Type*} [Group G] (x y : G) (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) :
    (F9.altProd x y k)⁻¹ = F9.altProd (if Even k then y else x) (if Even k then x else y) k := by
  induction k generalizing x y with
  | zero => exact inv_one
  | succ k ih =>
    show (x * F9.altProd y x k)⁻¹ = _
    rw [mul_inv_rev, ih y x hy hx, inv_eq_of_mul_eq_one_right hx]
    rcases Nat.even_or_odd k with hk | hk
    · have h1 : ¬ Even (k + 1) := fun h => (Nat.even_add_one.mp h) hk
      rw [if_pos hk, if_pos hk, if_neg h1, if_neg h1, F9.Word.altProd_succ_right, if_pos hk]
    · have h0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      have h1 : Even (k + 1) := Nat.even_add_one.mpr h0
      rw [if_neg h0, if_neg h0, if_pos h1, if_pos h1, F9.Word.altProd_succ_right, if_neg h0]

end AltProd

end Glue

end F26
