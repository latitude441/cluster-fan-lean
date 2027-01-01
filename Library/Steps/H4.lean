/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.C2
public import Library.Steps.R0
public import Library.Steps.H1
public import Library.Steps.W3
public import Library.Steps.F2a
public import Library.Steps.G4
public import Library.Steps.E3a
public import Library.Steps.G1
public import Library.Steps.G2
public import Library.Steps.E1

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace H4

open F26

/-- and part (d): the closed half-space of the rotated class `d` with the sign `s`:
`HJ χ d s = {y : 0 ≤ s (α_j, y) for all j of class d}`.  For `d = e`, `s = 1` it is `H_J = {y : (α_j, y) ≥ 0 for j ∈ J}`;
for `d = !e`, `s = -1` it is `H_(J') = {y : (α_i, y) ≤ 0 for i ∈ J'}` of part (d). -/
def HJ {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (d : Bool) (s : ℝ) : Set (B →₀ ℝ) :=
  {y | ∀ j : B, χ.colour j = d → 0 ≤ s * E1.formP M (simpleRoot j) y}

/-- the interior `H°`: all the inequalities of `HJ χ d s` strict. -/
def HJo {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (d : Bool) (s : ℝ) : Set (B →₀ ℝ) :=
  {y | ∀ j : B, χ.colour j = d → 0 < s * E1.formP M (simpleRoot j) y}

/-- `c_d y = σ(χ.prod d) y`, the product of the reflections of class `d` acting on `V` by the geometric representation:
`c_J` for `d = e`, `c_(J')` (written `cK` in the paper) for `d = !e`. -/
noncomputable def c {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (d : Bool) (y : B →₀ ℝ) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (χ.prod d) y

/-- the label map of the rotated class `d`: `b` if `b = -α_j` with `j` of class `d`, `c_(!d) b` otherwise.
For `d = e` it is the map `F` of the paper, for `d = !e` the map `F'`. -/
noncomputable def FL {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (d : Bool) (b : B →₀ ℝ) : B →₀ ℝ :=
  open Classical in
  if ∃ j : B, χ.colour j = d ∧ b = -simpleRoot j then b else c χ (!d) b

/-- `α_J = {α_j : j of class d}` (for `d = e`; `α_(J')` for `d = !e`). -/
def alphaD {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (d : Bool) : Set (B →₀ ℝ) :=
  {β | ∃ j : B, χ.colour j = d ∧ β = simpleRoot j}

/-- `J'` = the class `!e`).  Parts (a) to (c) are stated for the rotated class `d` with
the sign `s`: `d = e`, `s = 1` gives (a) to (c) of the paper (`J`, `c_J`, `F`, `H_J`), and `d = !e`, `s = -1` gives part
(d), their mirror images (`J'`, `cK = c_(J')`, `F'`, `H_(J') = {y : (α_i, y) ≤ 0 for i ∈ J'}`).  All other objects are those
of the pair with `J` = the class `e`: (γ, q) < 0}`; `F S` is the image `S.image (FL χ d)`; `-c_d y` is `-c χ d y`. -/
def UNIT_H4 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (e d : Bool) (s : ℝ), (d = e ∧ s = 1 ∨ d = !e ∧ s = -1) →
    -- (a)
    (fun y => -c χ d y) '' HJ χ d s = HJ χ d s ∧
    (fun y => -c χ d y) '' HJo χ d s = HJo χ d s ∧
    (∀ y ∈ HJ χ d s, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      (open Classical in G4.IsCarrier χ e (-c χ d y) (S.image (FL χ d))) ∧
      (open Classical in G3.PhiS χ e (S.image (FL χ d))) = c χ d '' G3.PhiS χ e S) ∧
    (∀ y ∈ HJo χ d s, G5.Ro χ e y ∩ alphaD χ d = ∅ ∧ G5.Ro χ e (-c χ d y) = c χ d '' G5.Ro χ e y) ∧
    -- (b)
    (∀ N Y N₁ : Set (B →₀ ℝ), C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
      C1.IsCoClosed cs N₁ → N₁ \ alphaD χ d = c χ d '' (N \ alphaD χ d) → (Y ∩ HJo χ d s).Nonempty →
      ∃ Y₁ : Set (B →₀ ℝ), C2.IsPiece χ e N₁ Y₁ ∧
        (∀ y ∈ Y ∩ HJo χ d s, -c χ d y ∈ Y₁) ∧
        (∀ y ∈ C2.Cl Y ∩ HJ χ d s, y ∈ C2.Cl (Y ∩ HJo χ d s) → -c χ d y ∈ C2.Cl Y₁) ∧
        (∀ y ∈ C2.Cl Y ∩ HJo χ d s, ∀ γ : B →₀ ℝ, C2.IsGeneric χ e γ y →
          C2.IsGeneric χ e (c χ d γ) (-c χ d y) ∧ -c χ d y ∈ C2.Cl Y₁ ∧
          (γ ∈ C2.NPlus χ e N Y → c χ d γ ∈ C2.NMinus χ e N₁ Y₁) ∧
          (γ ∈ C2.NMinus χ e N Y → c χ d γ ∈ C2.NPlus χ e N₁ Y₁) ∧
          (γ ∈ C2.NZero χ e N Y → c χ d γ ∈ C2.NZero χ e N₁ Y₁))) ∧
    -- (c)
    (∀ N : Set (B →₀ ℝ), C1.IsCoClosed cs N → C1.IsCoClosed cs (c χ d '' (N \ alphaD χ d) ∪ alphaD χ d)) ∧
    (∀ q : B →₀ ℝ, C1.IsCoClosed cs (R0.NQ cs (c χ d q)) ∧
      R0.NQ cs (c χ d q) \ alphaD χ d = c χ d '' (R0.NQ cs q \ alphaD χ d) ∧
      ∀ j : B, χ.colour j = d → (simpleRoot j ∈ R0.NQ cs (c χ d q) ↔ 0 < E1.formP M (simpleRoot j) q))

end H4

namespace HXH4Aux

open F26

section Core

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem fP_add_r (x y z : B →₀ ℝ) : E1.formP M x (y + z) = E1.formP M x y + E1.formP M x z := by
  unfold E1.formP; rw [map_add]; ring

theorem fP_neg_r (x y : B →₀ ℝ) : E1.formP M x (-y) = -E1.formP M x y := by
  unfold E1.formP; rw [map_neg]; ring

theorem fP_smul_r (x : B →₀ ℝ) (a : ℝ) (y : B →₀ ℝ) : E1.formP M x (a • y) = a * E1.formP M x y := by
  unfold E1.formP; rw [map_smul, smul_eq_mul]; ring

theorem c_sq (χ : Bicolouring cs) (d : Bool) (y : B →₀ ℝ) : H4.c χ d (H4.c χ d y) = y := by
  unfold H4.c
  rw [← F16.Glue.geometricRepresentation_mul_apply, F26.Glue.prod_mul_self cs χ d,
    F16.Glue.geometricRepresentation_one_apply]

theorem c_add (χ : Bicolouring cs) (d : Bool) (x y : B →₀ ℝ) :
    H4.c χ d (x + y) = H4.c χ d x + H4.c χ d y := by
  unfold H4.c; exact map_add _ _ _

theorem c_neg (χ : Bicolouring cs) (d : Bool) (x : B →₀ ℝ) : H4.c χ d (-x) = -H4.c χ d x := by
  unfold H4.c; exact map_neg _ _

theorem c_smul (χ : Bicolouring cs) (d : Bool) (a : ℝ) (x : B →₀ ℝ) :
    H4.c χ d (a • x) = a • H4.c χ d x := by
  unfold H4.c; exact map_smul _ _ _

theorem fc (χ : Bicolouring cs) (d : Bool) (u y : B →₀ ℝ) :
    E1.formP M (H4.c χ d u) y = E1.formP M u (H4.c χ d y) :=
  HXE1Aux.form_inv cs (χ.prod d) (F26.Glue.prod_mul_self cs χ d) u y

theorem fc2 (χ : Bicolouring cs) (d : Bool) (u y : B →₀ ℝ) :
    E1.formP M (H4.c χ d u) (H4.c χ d y) = E1.formP M u y := by
  rw [fc, c_sq]

theorem c_simple (χ : Bicolouring cs) (d : Bool) (j : B) (hj : χ.colour j = d) :
    H4.c χ d (simpleRoot j) = -simpleRoot j := by
  classical
  have h : H4.c χ d (simpleRoot j) = simpleRoot j - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = d),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) • simpleRoot i :=
    F26.Glue.prod_apply cs χ d (simpleRoot j)
  rw [h, Finset.sum_eq_single j]
  · have h1 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) = 1 :=
      F16.Glue.geometricForm_simpleRoot_self j
    rw [h1]
    ext k
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_neg, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  · intro i hi hne
    have hi' := (Finset.mem_filter.1 hi).2
    rw [show F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 from
      F26.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne (by rw [hi', hj])]
    simp
  · intro hnot
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hnot

theorem f_f (χ : Bicolouring cs) (d : Bool) (y : B →₀ ℝ) : -H4.c χ d (-H4.c χ d y) = y := by
  rw [c_neg, neg_neg, c_sq]

theorem pair_f (χ : Bicolouring cs) (d : Bool) (j : B) (hj : χ.colour j = d) (y : B →₀ ℝ) :
    E1.formP M (simpleRoot j) (-H4.c χ d y) = E1.formP M (simpleRoot j) y := by
  rw [fP_neg_r, ← fc χ d, c_simple χ d j hj, HXE1Aux.formP_neg, neg_neg]

theorem img_eq (χ : Bicolouring cs) (d : Bool) (P : Set (B →₀ ℝ)) (hP : ∀ y ∈ P, -H4.c χ d y ∈ P) :
    (fun y => -H4.c χ d y) '' P = P := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hP y hy
  · intro hz
    exact ⟨-H4.c χ d z, hP z hz, f_f χ d z⟩

theorem HJ_img (χ : Bicolouring cs) (d : Bool) (s : ℝ) :
    (fun y => -H4.c χ d y) '' H4.HJ χ d s = H4.HJ χ d s := by
  apply img_eq
  intro y hy j hj
  rw [pair_f χ d j hj]
  exact hy j hj

theorem HJo_img (χ : Bicolouring cs) (d : Bool) (s : ℝ) :
    (fun y => -H4.c χ d y) '' H4.HJo χ d s = H4.HJo χ d s := by
  apply img_eq
  intro y hy j hj
  rw [pair_f χ d j hj]
  exact hy j hj

/-- the coordinate `i` of `c(-α_i)` for `i` of the other colour is `-1`. -/
theorem c_neg_simple_coord (χ : Bicolouring cs) (d : Bool) (i : B) (hi : χ.colour i ≠ d) :
    (H4.c χ d (-simpleRoot i)) i = -1 := by
  classical
  have h : H4.c χ d (-simpleRoot i) = -simpleRoot i - ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = d),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (-simpleRoot i)) • simpleRoot l :=
    F26.Glue.prod_apply cs χ d (-simpleRoot i)
  rw [h, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  have h0 : ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = d),
      ((2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (-simpleRoot i)) • simpleRoot l) i = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hl' := (Finset.mem_filter.1 hl).2
    have hne : l ≠ i := fun h => hi (h ▸ hl')
    simp [simpleRoot, Finsupp.single_apply, hne]
  rw [h0]
  simp [simpleRoot]

/-- `c_d` maps a positive root outside `α_d` to a positive root. -/
theorem pos_c (χ : Bicolouring cs) (d : Bool) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs)
    (hn : γ ∉ H4.alphaD χ d) : H4.c χ d γ ∈ positiveRoots cs := by
  classical
  have ha : γ ∈ F16.aPos cs := (F16.CpfApi.mem_aPos cs γ).2 (Or.inl hγ)
  have hnt : ¬ ∃ i : B, (Glue.toF16 χ).colour i ≠ d ∧ γ = -F16.simpleRoot i := by
    rintro ⟨i, _, hi⟩
    have := hγ.2 i
    rw [hi] at this
    simp [F16.simpleRoot] at this
    linarith
  have h1 : F49.tauC (Glue.toF16 χ) d γ = H4.c χ d γ := by
    unfold F49.tauC H4.c
    rw [if_neg hnt]
    rfl
  have h2 := HXE3AAux.tau_mem (Glue.toF16 χ) d ha
  rw [h1] at h2
  rcases (F16.CpfApi.mem_aPos cs _).1 h2 with h | ⟨i, hi⟩
  · exact h
  · exfalso
    have hg : γ = H4.c χ d (-simpleRoot i) := by
      have := congrArg (H4.c χ d) hi
      rw [c_sq] at this
      exact this
    by_cases hc : χ.colour i = d
    · apply hn
      refine ⟨i, hc, ?_⟩
      rw [hg, c_neg, c_simple χ d i hc, neg_neg]
    · have := hγ.2 i
      rw [hg, c_neg_simple_coord χ d i hc] at this
      linarith

/-- `FL χ d` is `tauC (!d)`. -/
theorem FL_eq (χ : Bicolouring cs) (d : Bool) (b : B →₀ ℝ) :
    H4.FL χ d b = F49.tauC (Glue.toF16 χ) (!d) b := by
  have h := HXE3AAux.flab_eq (Glue.toF16 χ) d b
  unfold H4.FL
  exact h

theorem FL_FL (χ : Bicolouring cs) (d : Bool) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) :
    H4.FL χ d (H4.FL χ d b) = b := by
  rw [FL_eq, FL_eq]
  exact (F49.BaseApi.tau_eq16 cs (Glue.toF16 χ)).2.2.2 (!d) b hb

theorem FL_mem (χ : Bicolouring cs) (d : Bool) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs) :
    H4.FL χ d b ∈ F16.aPos cs := by
  rw [FL_eq]; exact HXE3AAux.tau_mem (Glue.toF16 χ) (!d) hb

theorem lam_FL (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) {b : B →₀ ℝ} (hb : b ∈ F16.aPos cs)
    (hnb : ¬ ∃ j : B, χ.colour j = d ∧ b = -simpleRoot j) :
    E1.lamP (Glue.toF16 χ) e (H4.FL χ d b) = -H4.c χ d (E1.lamP (Glue.toF16 χ) e b) := by
  rcases hd with h | h
  · subst h
    have h6 := (W3.unitProof_W3 B W M cs (Glue.toF16 χ) d).2.2.2.2.2.1 b hb hnb
    exact h6
  · subst h
    have h7 := (W3.unitProof_W3 B W M cs (Glue.toF16 χ) e).2.2.2.2.2.2.1 b hb hnb
    cases e <;> exact h7

open Classical in
theorem carrier_FL (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ))
    (hS : G4.IsCarrier χ e y S) (hnf : ∀ b ∈ S, ¬ ∃ j : B, χ.colour j = d ∧ b = -simpleRoot j) :
    G4.IsCarrier χ e (-H4.c χ d y) (S.image (H4.FL χ d)) := by
  obtain ⟨hSg, t, ht, hy⟩ := hS
  have hSg' := hSg
  rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at hSg'
  obtain ⟨hSa, hSc⟩ := hSg'
  have hinj : ∀ x ∈ S, ∀ x' ∈ S, H4.FL χ d x = H4.FL χ d x' → x = x' := by
    intro x hx x' hx' h
    rw [← FL_FL χ d (hSa hx), h, FL_FL χ d (hSa hx')]
  refine ⟨?_, fun b' => t (H4.FL χ d b'), ?_, ?_⟩
  · rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      exact FL_mem χ d (hSa hb)
    · intro a ha b hb hab
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_image.1 hb
      have hne : a0 ≠ b0 := fun h => hab (by rw [h])
      rw [FL_eq, FL_eq]
      exact (HXE3AAux.tau_compat (Glue.toF16 χ) (!d) (hSa ha0) (hSa hb0)).2 (hSc a0 ha0 b0 hb0 hne)
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    dsimp only
    rw [FL_FL χ d (hSa hb)]
    exact ht b hb
  · rw [hy]
    have hc : H4.c χ d (∑ b ∈ S, t b • E1.lamP (Glue.toF16 χ) e b) =
        ∑ b ∈ S, t b • H4.c χ d (E1.lamP (Glue.toF16 χ) e b) := by
      unfold H4.c
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]
    rw [hc, ← Finset.sum_neg_distrib, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun b hb => ?_
    dsimp only
    rw [FL_FL χ d (hSa hb), lam_FL χ e d hd (hSa hb) (hnf b hb), smul_neg]

theorem roots_c (χ : Bicolouring cs) (d : Bool) (γ : B →₀ ℝ) : γ ∈ roots cs ↔ H4.c χ d γ ∈ roots cs := by
  constructor
  · intro h
    exact F26.Glue.geometricRepresentation_mem_roots cs (χ.prod d) h
  · intro h
    have h2 : H4.c χ d (H4.c χ d γ) ∈ roots cs :=
      F26.Glue.geometricRepresentation_mem_roots cs (χ.prod d) h
    rwa [c_sq] at h2

theorem phi_FL (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (S : Finset (B →₀ ℝ))
    (hSa : ∀ b ∈ S, b ∈ F16.aPos cs) (hnf : ∀ b ∈ S, ¬ ∃ j : B, χ.colour j = d ∧ b = -simpleRoot j)
    (γ : B →₀ ℝ) :
    (open Classical in γ ∈ G3.PhiS χ e (S.image (H4.FL χ d))) ↔ H4.c χ d γ ∈ G3.PhiS χ e S := by
  classical
  unfold G3.PhiS
  simp only [Set.mem_setOf_eq]
  rw [roots_c χ d γ]
  apply and_congr_right
  intro _
  have himg : ∀ P : (B →₀ ℝ) → Prop, (∀ b' ∈ S.image (H4.FL χ d), P b') ↔ ∀ b ∈ S, P (H4.FL χ d b) := by
    intro P
    constructor
    · intro h b hb
      exact h _ (Finset.mem_image_of_mem _ hb)
    · intro h b' hb'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      exact h b hb
  rw [himg (fun b' => E1.formP M γ (E1.lamP (Glue.toF16 χ) e b') = 0)]
  constructor
  · intro h b hb
    have := h b hb
    rw [lam_FL χ e d hd (hSa b hb) (hnf b hb), fP_neg_r, ← fc χ d] at this
    simpa using this
  · intro h b hb
    rw [lam_FL χ e d hd (hSa b hb) (hnf b hb), fP_neg_r, ← fc χ d, h b hb]
    simp

theorem simple_pos (j : B) : simpleRoot j ∈ positiveRoots cs := by
  refine ⟨?_, fun i => ?_⟩
  · have := F26.Glue.apply_simpleRoot_mem_roots cs 1 j
    rwa [F26.Glue.geometricRepresentation_one_apply] at this
  · by_cases h : j = i <;> simp [simpleRoot, Finsupp.single_apply, h]

end Core

end HXH4Aux

namespace HXH4Aux

open F26

section PartA

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem carrier_exists (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) : ∃ S, G4.IsCarrier χ e y S := by
  obtain ⟨S, hS, t, ht, hy⟩ := (F2A.unitProof_F2A B W M cs (Glue.toF16 χ) e).1 y
  exact ⟨S, hS, t, ht, hy⟩

theorem ro_iff (χ : Bicolouring cs) (e : Bool) (y : B →₀ ℝ) (S : Finset (B →₀ ℝ)) (hS : G4.IsCarrier χ e y S)
    (γ : B →₀ ℝ) : γ ∈ G5.Ro χ e y ↔ γ ∈ positiveRoots cs ∧ γ ∈ G3.PhiS χ e S := by
  constructor
  · rintro ⟨hγ, hw⟩
    exact ⟨hγ, ((G4.unitProof_G4 B W M cs χ e γ hγ).1 y S hS).2 hw⟩
  · rintro ⟨hγ, hp⟩
    exact ⟨hγ, ((G4.unitProof_G4 B W M cs χ e γ hγ).1 y S hS).1 hp⟩

/-- for `y ∈ H_J` the face `S(y)` has no fixed label. -/
theorem no_fixed (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ) (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1))
    (y : B →₀ ℝ) (hy : y ∈ H4.HJ χ d s) (S : Finset (B →₀ ℝ)) (hS : G4.IsCarrier χ e y S) :
    ∀ b ∈ S, ¬ ∃ j : B, χ.colour j = d ∧ b = -simpleRoot j := by
  rintro b hb ⟨j, hj, rfl⟩
  have H := H1.unitProof_H1 B W M cs χ e y S hS
  have hyj := hy j hj
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    have := ((H.1 j hj).1).2 hb
    linarith
  · subst h1; subst h2
    have := ((H.2 j hj).1).2 hb
    linarith

theorem ro_no_alpha (χ : Bicolouring cs) (e d : Bool) (s : ℝ) (y : B →₀ ℝ) (hy : y ∈ H4.HJo χ d s) :
    G5.Ro χ e y ∩ H4.alphaD χ d = ∅ := by
  ext γ
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨_, hw, _⟩ ⟨j, hj, rfl⟩
  have := hy j hj
  rw [hw] at this
  simp at this

theorem ro_f (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ)
    (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1)) (y : B →₀ ℝ) (hy : y ∈ H4.HJo χ d s) :
    G5.Ro χ e (-H4.c χ d y) = H4.c χ d '' G5.Ro χ e y := by
  classical
  obtain ⟨S, hS⟩ := carrier_exists χ e y
  have hyJ : y ∈ H4.HJ χ d s := fun j hj => (hy j hj).le
  have hnf := no_fixed χ e d hd s hs y hyJ S hS
  have hS' := carrier_FL χ e d hd y S hS hnf
  have hSa : ∀ b ∈ S, b ∈ F16.aPos cs := by
    have := hS.1
    rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at this
    exact fun b hb => this.1 hb
  have hfy : (-H4.c χ d y) ∈ H4.HJo χ d s := by
    have := HJo_img χ d s
    rw [← this]; exact ⟨y, hy, rfl⟩
  have h1 := ro_no_alpha χ e d s y hy
  have h2 := ro_no_alpha χ e d s _ hfy
  ext γ
  constructor
  · intro hγ
    have hγ' := (ro_iff χ e _ _ hS' γ).1 hγ
    have hna : γ ∉ H4.alphaD χ d := fun h => by
      have : γ ∈ G5.Ro χ e (-H4.c χ d y) ∩ H4.alphaD χ d := ⟨hγ, h⟩
      rw [h2] at this; exact this
    have hpos := pos_c χ d hγ'.1 hna
    have hph := (phi_FL χ e d hd S hSa hnf γ).1 hγ'.2
    refine ⟨H4.c χ d γ, (ro_iff χ e y S hS _).2 ⟨hpos, hph⟩, c_sq χ d γ⟩
  · rintro ⟨δ, hδ, rfl⟩
    have hδ' := (ro_iff χ e y S hS δ).1 hδ
    have hna : δ ∉ H4.alphaD χ d := fun h => by
      have : δ ∈ G5.Ro χ e y ∩ H4.alphaD χ d := ⟨hδ, h⟩
      rw [h1] at this; exact this
    have hpos := pos_c χ d hδ'.1 hna
    refine (ro_iff χ e _ _ hS' _).2 ⟨hpos, ?_⟩
    rw [phi_FL χ e d hd S hSa hnf, c_sq]
    exact hδ'.2

theorem h4_part_a (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ)
    (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1)) :
    (fun y => -H4.c χ d y) '' H4.HJ χ d s = H4.HJ χ d s ∧
    (fun y => -H4.c χ d y) '' H4.HJo χ d s = H4.HJo χ d s ∧
    (∀ y ∈ H4.HJ χ d s, ∀ S : Finset (B →₀ ℝ), G4.IsCarrier χ e y S →
      (open Classical in G4.IsCarrier χ e (-H4.c χ d y) (S.image (H4.FL χ d))) ∧
      (open Classical in G3.PhiS χ e (S.image (H4.FL χ d))) = H4.c χ d '' G3.PhiS χ e S) ∧
    (∀ y ∈ H4.HJo χ d s, G5.Ro χ e y ∩ H4.alphaD χ d = ∅ ∧
      G5.Ro χ e (-H4.c χ d y) = H4.c χ d '' G5.Ro χ e y) := by
  classical
  refine ⟨HJ_img χ d s, HJo_img χ d s, ?_, ?_⟩
  · intro y hy S hS
    have hnf := no_fixed χ e d hd s hs y hy S hS
    have hSa : ∀ b ∈ S, b ∈ F16.aPos cs := by
      have := hS.1
      rw [F16.gammaC, Finset.mem_filter, Finset.mem_powerset] at this
      exact fun b hb => this.1 hb
    refine ⟨carrier_FL χ e d hd y S hS hnf, ?_⟩
    ext γ
    constructor
    · intro hγ
      have := (phi_FL χ e d hd S hSa hnf γ).1 hγ
      exact ⟨H4.c χ d γ, this, c_sq χ d γ⟩
    · rintro ⟨δ, hδ, rfl⟩
      rw [phi_FL χ e d hd S hSa hnf, c_sq]
      exact hδ
  · intro y hy
    exact ⟨ro_no_alpha χ e d s y hy, ro_f χ e d hd s hs y hy⟩

end PartA

end HXH4Aux

namespace HXH4Aux

open F26

section Topo

variable {B : Type} [Fintype B]

theorem lin_cont (L : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (y : B →₀ ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : B →₀ ℝ, (∀ i, |z i - y i| < δ) → ∀ i, |L z i - L y i| < ε := by
  classical
  let e : (B →₀ ℝ) ≃ₗ[ℝ] (B → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  let T : (B → ℝ) →ₗ[ℝ] (B → ℝ) :=
    (e : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ)) ∘ₗ L ∘ₗ (e.symm : (B → ℝ) →ₗ[ℝ] (B →₀ ℝ))
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hTe : ∀ z, T (e z) = e (L z) := by
    intro z
    show e (L (e.symm (e z))) = e (L z)
    rw [e.symm_apply_apply]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hT (e y) ε hε
  refine ⟨δ, hδ, fun z hz i => ?_⟩
  have hd : dist (e z) (e y) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j
    rw [Real.dist_eq]
    exact hz j
  have h1 := hball (e z) hd
  rw [hTe, hTe, dist_pi_lt_iff hε] at h1
  have h := h1 i
  rw [Real.dist_eq] at h
  exact h

theorem fun_open (φ : B → (B →₀ ℝ) →ₗ[ℝ] ℝ) (P : B → Prop) (y : B →₀ ℝ) (hy : ∀ j, P j → 0 < φ j y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : B →₀ ℝ, (∀ i, |z i - y i| < δ) → ∀ j, P j → 0 < φ j z := by
  classical
  let e : (B →₀ ℝ) ≃ₗ[ℝ] (B → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ B
  have hc : ∀ j, Continuous (fun u : B → ℝ => φ j (e.symm u)) := fun j =>
    LinearMap.continuous_of_finiteDimensional ((φ j) ∘ₗ (e.symm : (B → ℝ) →ₗ[ℝ] (B →₀ ℝ)))
  have ho : IsOpen {u : B → ℝ | ∀ j, P j → 0 < φ j (e.symm u)} := by
    have hset : {u : B → ℝ | ∀ j, P j → 0 < φ j (e.symm u)} = ⋂ j, {u : B → ℝ | P j → 0 < φ j (e.symm u)} := by
      ext u; simp
    rw [hset]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hp : P j
    · simp only [hp, true_imp_iff]
      exact isOpen_lt continuous_const (hc j)
    · simp [hp]
  have hmem : e y ∈ {u : B → ℝ | ∀ j, P j → 0 < φ j (e.symm u)} := by
    intro j hj
    simpa using hy j hj
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho (e y) hmem
  refine ⟨δ, hδ, fun z hz j hj => ?_⟩
  have hzb : e z ∈ Metric.ball (e y) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact hz i
  have h := hb hzb j hj
  simpa using h

end Topo

section PartB

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem c_not_alpha (χ : Bicolouring cs) (d : Bool) {γ : B →₀ ℝ} (hγ : γ ∈ positiveRoots cs) :
    H4.c χ d γ ∉ H4.alphaD χ d := by
  rintro ⟨j, hj, h⟩
  have h2 : γ = -simpleRoot j := by
    have := congrArg (H4.c χ d) h
    rw [c_sq, c_simple χ d j hj] at this
    exact this
  have := hγ.2 j
  rw [h2] at this
  simp [simpleRoot] at this
  linarith

/-- the linear map `y ↦ -c_d y`. -/
noncomputable def fL (χ : Bicolouring cs) (d : Bool) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun y := -H4.c χ d y
  map_add' x y := by rw [c_add, neg_add]
  map_smul' a x := by rw [c_smul, smul_neg]; rfl

theorem HJo_open (χ : Bicolouring cs) (d : Bool) (s : ℝ) (y : B →₀ ℝ) (hy : y ∈ H4.HJo χ d s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : B →₀ ℝ, (∀ i, |z i - y i| < δ) → z ∈ H4.HJo χ d s := by
  have key : ∀ (j : B) (z : B →₀ ℝ), s * E1.formP M (simpleRoot j) z =
      ((2 * s) • F16.CoxeterMatrix.geometricForm M (simpleRoot j)) z := by
    intro j z
    unfold E1.formP
    rw [LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨δ, hδ, h⟩ := fun_open (fun j => (2 * s) • F16.CoxeterMatrix.geometricForm M (simpleRoot j))
    (fun j => χ.colour j = d) y (by
      intro j hj
      rw [← key]
      exact hy j hj)
  refine ⟨δ, hδ, fun z hz j hj => ?_⟩
  rw [key]
  exact h z hz j hj

theorem on_iff (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ)
    (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1)) (N N₁ : Set (B →₀ ℝ))
    (hN : C1.IsCoClosed cs N) (hN₁ : C1.IsCoClosed cs N₁)
    (hrel : N₁ \ H4.alphaD χ d = H4.c χ d '' (N \ H4.alphaD χ d)) (y : B →₀ ℝ) (hy : y ∈ H4.HJo χ d s) :
    (-H4.c χ d y ∈ C1.ON χ e N₁) ↔ y ∈ C1.ON χ e N := by
  have hfy : (-H4.c χ d y) ∈ H4.HJo χ d s := by
    have := HJo_img χ d s
    rw [← this]; exact ⟨y, hy, rfl⟩
  have hro := ro_f χ e d hd s hs y hy
  have h1 := ro_no_alpha χ e d s y hy
  have h2 := ro_no_alpha χ e d s _ hfy
  unfold C1.ON
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨δ, hδN, hw⟩
    have hδR : δ ∈ G5.Ro χ e (-H4.c χ d y) := ⟨hN₁.1 hδN, hw⟩
    have hna : δ ∉ H4.alphaD χ d := fun h => by
      have : δ ∈ G5.Ro χ e (-H4.c χ d y) ∩ H4.alphaD χ d := ⟨hδR, h⟩
      rw [h2] at this; exact this
    have hmem : δ ∈ N₁ \ H4.alphaD χ d := ⟨hδN, hna⟩
    rw [hrel] at hmem
    obtain ⟨γ', ⟨hγ'N, _⟩, hγ'⟩ := hmem
    rw [hro] at hδR
    obtain ⟨γ, hγR, hγδ⟩ := hδR
    have : γ = γ' := by
      have e1 := congrArg (H4.c χ d) (hγδ.trans hγ'.symm)
      rw [c_sq, c_sq] at e1
      exact e1
    subst this
    exact ⟨γ, hγ'N, hγR.2⟩
  · rintro ⟨γ, hγN, hw⟩
    have hγR : γ ∈ G5.Ro χ e y := ⟨hN.1 hγN, hw⟩
    have hna : γ ∉ H4.alphaD χ d := fun h => by
      have : γ ∈ G5.Ro χ e y ∩ H4.alphaD χ d := ⟨hγR, h⟩
      rw [h1] at this; exact this
    have hmem : H4.c χ d γ ∈ N₁ \ H4.alphaD χ d := by
      rw [hrel]; exact ⟨γ, ⟨hγN, hna⟩, rfl⟩
    have hR : H4.c χ d γ ∈ G5.Ro χ e (-H4.c χ d y) := by
      rw [hro]; exact ⟨γ, hγR, rfl⟩
    exact ⟨H4.c χ d γ, hmem.1, hR.2⟩

theorem not_on_of_mem_piece (χ : Bicolouring cs) (e : Bool) (N Y : Set (B →₀ ℝ)) (hY : C2.IsPiece χ e N Y)
    (y : B →₀ ℝ) (hy : y ∈ Y) : y ∉ C1.ON χ e N := by
  obtain ⟨x, hx, hYeq⟩ := hY
  rw [hYeq] at hy
  have h1 := connectedComponentIn_subset _ _ hy
  obtain ⟨z, hz, hzeq⟩ := h1
  have : z = y := DFunLike.coe_injective hzeq
  rw [this] at hz
  exact hz

theorem piece_exists (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ)
    (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1)) (N N₁ Y : Set (B →₀ ℝ))
    (hN : C1.IsCoClosed cs N) (hN₁ : C1.IsCoClosed cs N₁)
    (hrel : N₁ \ H4.alphaD χ d = H4.c χ d '' (N \ H4.alphaD χ d)) (hY : C2.IsPiece χ e N Y)
    (hne : (Y ∩ H4.HJo χ d s).Nonempty) :
    ∃ Y₁ : Set (B →₀ ℝ), C2.IsPiece χ e N₁ Y₁ ∧ ∀ y ∈ Y ∩ H4.HJo χ d s, -H4.c χ d y ∈ Y₁ := by
  obtain ⟨y0, hy0Y, hy0H⟩ := hne
  have hY' := hY
  obtain ⟨x, hx, hYeq⟩ := hY'
  have hnO : ∀ y ∈ Y ∩ H4.HJo χ d s, -H4.c χ d y ∉ C1.ON χ e N₁ := by
    intro y hy hon
    exact not_on_of_mem_piece χ e N Y hY y hy.1 ((on_iff χ e d hd s hs N N₁ hN hN₁ hrel y hy.2).1 hon)
  let K1 : Set (B → ℝ) := connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N₁)ᶜ)
    ((-H4.c χ d y0 : B →₀ ℝ) : B → ℝ)
  refine ⟨{w | (w : B → ℝ) ∈ K1}, ⟨-H4.c χ d y0, hnO y0 ⟨hy0Y, hy0H⟩, rfl⟩, ?_⟩
  -- the convex set
  let K : Set (B → ℝ) := connectedComponentIn ((fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N)ᶜ) (x : B → ℝ)
  have hKconv : Convex ℝ K := (C1.unitProof_C1 B W M cs χ e N hN x hx).2
  have hYmem : ∀ w : B →₀ ℝ, w ∈ Y ↔ (w : B → ℝ) ∈ K := by
    intro w; rw [hYeq]; rfl
  have hmix : ∀ y1 ∈ Y ∩ H4.HJo χ d s, ∀ y2 ∈ Y ∩ H4.HJo χ d s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • y1 + b • y2 ∈ Y ∩ H4.HJo χ d s := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    constructor
    · have h1 := (hYmem y1).1 hy1.1
      have h2 := (hYmem y2).1 hy2.1
      rw [hYmem, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul]
      exact hKconv h1 h2 ha hb hab
    · intro j hj
      have p1 := hy1.2 j hj
      have p2 := hy2.2 j hj
      rw [fP_add_r, fP_smul_r, fP_smul_r]
      have hm := lt_min p1 p2
      nlinarith [mul_nonneg ha (sub_nonneg.2 (min_le_left (s * E1.formP M (simpleRoot j) y1)
        (s * E1.formP M (simpleRoot j) y2))), mul_nonneg hb (sub_nonneg.2 (min_le_right
        (s * E1.formP M (simpleRoot j) y1) (s * E1.formP M (simpleRoot j) y2)))]
  let S' : Set (B → ℝ) := (fun z : B →₀ ℝ => (z : B → ℝ)) '' ((fun y => -H4.c χ d y) '' (Y ∩ H4.HJo χ d s))
  have hSconv : Convex ℝ S' := by
    intro u hu v hv a b ha hb hab
    obtain ⟨w1, ⟨y1, hy1, rfl⟩, rfl⟩ := hu
    obtain ⟨w2, ⟨y2, hy2, rfl⟩, rfl⟩ := hv
    refine ⟨-H4.c χ d (a • y1 + b • y2), ⟨a • y1 + b • y2, hmix y1 hy1 y2 hy2 a b ha hb hab, rfl⟩, ?_⟩
    have : -H4.c χ d (a • y1 + b • y2) = a • (-H4.c χ d y1) + b • (-H4.c χ d y2) := by
      rw [c_add, c_smul, c_smul, neg_add, smul_neg, smul_neg]
    rw [this]
    funext i
    simp
  have hSF : S' ⊆ (fun z : B →₀ ℝ => (z : B → ℝ)) '' (C1.ON χ e N₁)ᶜ := by
    rintro _ ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨-H4.c χ d y, hnO y hy, rfl⟩
  have hx0 : ((-H4.c χ d y0 : B →₀ ℝ) : B → ℝ) ∈ S' := ⟨-H4.c χ d y0, ⟨y0, ⟨hy0Y, hy0H⟩, rfl⟩, rfl⟩
  have hsub := (hSconv.isPreconnected).subset_connectedComponentIn hx0 hSF
  intro y hy
  exact hsub ⟨-H4.c χ d y, ⟨y, hy, rfl⟩, rfl⟩

theorem limit_claim (χ : Bicolouring cs) (d : Bool) (P Y₁ : Set (B →₀ ℝ))
    (hsub : ∀ y ∈ P, -H4.c χ d y ∈ Y₁) : ∀ y ∈ C2.Cl P, -H4.c χ d y ∈ C2.Cl Y₁ := by
  intro y hy ε hε
  obtain ⟨δ, hδ, hcont⟩ := lin_cont (fL χ d) y ε hε
  obtain ⟨z, hz, hzclose⟩ := hy δ hδ
  refine ⟨-H4.c χ d z, hsub z hz, fun i => ?_⟩
  exact hcont z hzclose i

theorem cl_inter (χ : Bicolouring cs) (d : Bool) (s : ℝ) (Y : Set (B →₀ ℝ)) (y : B →₀ ℝ) (hy : y ∈ C2.Cl Y)
    (hH : y ∈ H4.HJo χ d s) : y ∈ C2.Cl (Y ∩ H4.HJo χ d s) := by
  obtain ⟨δ, hδ, hopen⟩ := HJo_open χ d s y hH
  intro ε hε
  obtain ⟨z, hz, hzc⟩ := hy (min ε δ) (lt_min hε hδ)
  refine ⟨z, ⟨hz, hopen z fun i => lt_of_lt_of_le (hzc i) (min_le_right _ _)⟩, fun i => ?_⟩
  exact lt_of_lt_of_le (hzc i) (min_le_left _ _)

end PartB

end HXH4Aux

namespace HXH4Aux

open F26

section PartB2

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem part_b (χ : Bicolouring cs) (e d : Bool) (hd : d = e ∨ d = !e) (s : ℝ)
    (hs : (d = e ∧ s = 1) ∨ (d = !e ∧ s = -1)) :
    ∀ N Y N₁ : Set (B →₀ ℝ), C1.IsCoClosed cs N → C2.IsPiece χ e N Y →
      C1.IsCoClosed cs N₁ → N₁ \ H4.alphaD χ d = H4.c χ d '' (N \ H4.alphaD χ d) →
      (Y ∩ H4.HJo χ d s).Nonempty →
      ∃ Y₁ : Set (B →₀ ℝ), C2.IsPiece χ e N₁ Y₁ ∧
        (∀ y ∈ Y ∩ H4.HJo χ d s, -H4.c χ d y ∈ Y₁) ∧
        (∀ y ∈ C2.Cl Y ∩ H4.HJ χ d s, y ∈ C2.Cl (Y ∩ H4.HJo χ d s) → -H4.c χ d y ∈ C2.Cl Y₁) ∧
        (∀ y ∈ C2.Cl Y ∩ H4.HJo χ d s, ∀ γ : B →₀ ℝ, C2.IsGeneric χ e γ y →
          C2.IsGeneric χ e (H4.c χ d γ) (-H4.c χ d y) ∧ -H4.c χ d y ∈ C2.Cl Y₁ ∧
          (γ ∈ C2.NPlus χ e N Y → H4.c χ d γ ∈ C2.NMinus χ e N₁ Y₁) ∧
          (γ ∈ C2.NMinus χ e N Y → H4.c χ d γ ∈ C2.NPlus χ e N₁ Y₁) ∧
          (γ ∈ C2.NZero χ e N Y → H4.c χ d γ ∈ C2.NZero χ e N₁ Y₁)) := by
  intro N Y N₁ hN hY hN₁ hrel hne
  obtain ⟨Y₁, hY₁, hsub⟩ := piece_exists χ e d hd s hs N N₁ Y hN hN₁ hrel hY hne
  refine ⟨Y₁, hY₁, hsub, ?_, ?_⟩
  · intro y hy hlim
    exact limit_claim χ d _ Y₁ hsub y hlim
  · intro y hy γ hgen
    have hyH : y ∈ H4.HJo χ d s := hy.2
    have hlim : y ∈ C2.Cl (Y ∩ H4.HJo χ d s) := cl_inter χ d s Y y hy.1 hyH
    have hfyCl : -H4.c χ d y ∈ C2.Cl Y₁ := limit_claim χ d _ Y₁ hsub y hlim
    have hro := ro_f χ e d hd s hs y hyH
    have hgen2 : G5.Ro χ e (-H4.c χ d y) = {H4.c χ d γ} := by
      rw [hro]
      have : G5.Ro χ e y = {γ} := hgen
      rw [this, Set.image_singleton]
    have hgen' : C2.IsGeneric χ e (H4.c χ d γ) (-H4.c χ d y) := hgen2
    have hγR : γ ∈ G5.Ro χ e y := by
      have : G5.Ro χ e y = {γ} := hgen
      rw [this]; exact Set.mem_singleton _
    have hγpos : γ ∈ positiveRoots cs := hγR.1
    have hγna : γ ∉ H4.alphaD χ d := fun h => by
      have : γ ∈ G5.Ro χ e y ∩ H4.alphaD χ d := ⟨hγR, h⟩
      rw [ro_no_alpha χ e d s y hyH] at this; exact this
    have hcγ : H4.c χ d γ ∈ N₁ ↔ γ ∈ N := by
      constructor
      · intro h
        have hmem : H4.c χ d γ ∈ N₁ \ H4.alphaD χ d := ⟨h, c_not_alpha χ d hγpos⟩
        rw [hrel] at hmem
        obtain ⟨γ', ⟨hγ'N, _⟩, hγ'⟩ := hmem
        have : γ' = γ := by
          have e1 := congrArg (H4.c χ d) hγ'
          rw [c_sq, c_sq] at e1
          exact e1
        rw [← this]; exact hγ'N
      · intro h
        have hmem : H4.c χ d γ ∈ N₁ \ H4.alphaD χ d := by
          rw [hrel]; exact ⟨γ, ⟨h, hγna⟩, rfl⟩
        exact hmem.1
    obtain ⟨_, _, _, _, _, _, b5, hc, _⟩ := C2.unitProof_C2 B W M cs χ e N₁ Y₁ hN₁ hY₁
    obtain ⟨z0, hz0Y, hz0H⟩ := hne
    have hrel0 : E1.formP M (H4.c χ d γ) (-H4.c χ d z0) = -E1.formP M γ z0 := by
      rw [fP_neg_r, fc2]
    have hz0Y₁ : -H4.c χ d z0 ∈ Y₁ := hsub z0 ⟨hz0Y, hz0H⟩
    refine ⟨hgen', hfyCl, ?_, ?_, ?_⟩
    · rintro ⟨hγN, _, hpos⟩
      have hcN := hcγ.2 hγN
      obtain ⟨_, ⟨s1, hs1, hsg, _⟩, _⟩ := hc (H4.c χ d γ) hcN (-H4.c χ d y) hfyCl hgen'
      have h0 := hsg _ hz0Y₁
      rw [hrel0] at h0
      have hp := hpos z0 hz0Y
      have hs1' : s1 = -1 := by
        rcases hs1 with h | h
        · exfalso; rw [h] at h0; linarith
        · exact h
      refine ⟨hcN, ⟨-H4.c χ d y, hfyCl, hgen'⟩, fun z hz => ?_⟩
      have := hsg z hz
      rw [hs1'] at this
      linarith
    · rintro ⟨hγN, _, hneg⟩
      have hcN := hcγ.2 hγN
      obtain ⟨_, ⟨s1, hs1, hsg, _⟩, _⟩ := hc (H4.c χ d γ) hcN (-H4.c χ d y) hfyCl hgen'
      have h0 := hsg _ hz0Y₁
      rw [hrel0] at h0
      have hp := hneg z0 hz0Y
      have hs1' : s1 = 1 := by
        rcases hs1 with h | h
        · exact h
        · exfalso; rw [h] at h0; linarith
      refine ⟨hcN, ⟨-H4.c χ d y, hfyCl, hgen'⟩, fun z hz => ?_⟩
      have := hsg z hz
      rw [hs1'] at this
      linarith
    · rintro ⟨hγp, hγN, _⟩
      have hfyY : -H4.c χ d y ∈ Y₁ := by
        by_contra hnot
        have hon := b5 _ hfyCl hnot
        have hon' := (on_iff χ e d hd s hs N N₁ hN hN₁ hrel y hyH).1 hon
        unfold C1.ON at hon'
        simp only [Set.mem_iUnion, exists_prop] at hon'
        obtain ⟨γ', hγ'N, hw⟩ := hon'
        have hγ'R : γ' ∈ G5.Ro χ e y := ⟨hN.1 hγ'N, hw⟩
        have : G5.Ro χ e y = {γ} := hgen
        rw [this] at hγ'R
        rw [Set.mem_singleton_iff.1 hγ'R] at hγ'N
        exact hγN hγ'N
      have hcR : H4.c χ d γ ∈ G5.Ro χ e (-H4.c χ d y) := by
        rw [hgen2]; exact Set.mem_singleton _
      exact ⟨pos_c χ d hγp hγna, fun h => hγN (hcγ.1 h), -H4.c χ d y, hfyY, hcR.2⟩

end PartB2

section PartC

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem fP_add_l (x y z : B →₀ ℝ) : E1.formP M (x + y) z = E1.formP M x z + E1.formP M y z := by
  unfold E1.formP; rw [map_add, LinearMap.add_apply]; ring

theorem fP_smul_l (a : ℝ) (x z : B →₀ ℝ) : E1.formP M (a • x) z = a * E1.formP M x z := by
  unfold E1.formP; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem nq_coclosed (χ : Bicolouring cs) (e : Bool) (q : B →₀ ℝ) : C1.IsCoClosed cs (R0.NQ cs q) := by
  refine ⟨fun γ h => h.1, ?_⟩
  intro Ψ γ hΨ hγN hnb
  obtain ⟨β1, β2, hne, hbas, _⟩ := G1.unitProof_G1 B W M cs χ e Ψ hΨ ⟨γ, hnb⟩
  have h1 : G1.IsBasic cs Ψ β1 := (hbas β1).2 (Or.inl rfl)
  have h2 : G1.IsBasic cs Ψ β2 := (hbas β2).2 (Or.inr rfl)
  obtain ⟨a, a', ha, ha', hγeq⟩ := HXG2Aux.rank2 hΨ hnb h1 h2 (Ne.symm hne)
  have hform : E1.formP M γ q = a * E1.formP M β1 q + a' * E1.formP M β2 q := by
    rw [hγeq, fP_add_l, fP_smul_l, fP_smul_l]
  have hlt : E1.formP M γ q < 0 := hγN.2
  by_cases hq1 : E1.formP M β1 q < 0
  · exact ⟨β1, h1, h1.2.1, hq1⟩
  · refine ⟨β2, h2, h2.2.1, ?_⟩
    by_contra hq2
    push_neg at hq1 hq2
    nlinarith [mul_nonneg ha.le hq1, mul_nonneg ha' hq2]

theorem part_c2 (χ : Bicolouring cs) (e d : Bool) (q : B →₀ ℝ) :
    C1.IsCoClosed cs (R0.NQ cs (H4.c χ d q)) ∧
      R0.NQ cs (H4.c χ d q) \ H4.alphaD χ d = H4.c χ d '' (R0.NQ cs q \ H4.alphaD χ d) ∧
      ∀ j : B, χ.colour j = d → (simpleRoot j ∈ R0.NQ cs (H4.c χ d q) ↔ 0 < E1.formP M (simpleRoot j) q) := by
  refine ⟨nq_coclosed χ e _, ?_, ?_⟩
  · ext γ
    constructor
    · rintro ⟨⟨hpos, hneg⟩, hna⟩
      refine ⟨H4.c χ d γ, ⟨⟨pos_c χ d hpos hna, ?_⟩, c_not_alpha χ d hpos⟩, c_sq χ d γ⟩
      rw [fc]; exact hneg
    · rintro ⟨δ, ⟨⟨hpos, hneg⟩, hna⟩, rfl⟩
      refine ⟨⟨pos_c χ d hpos hna, ?_⟩, c_not_alpha χ d hpos⟩
      rw [fc2]; exact hneg
  · intro j hj
    constructor
    · rintro ⟨_, h⟩
      rw [← fc, c_simple χ d j hj, HXE1Aux.formP_neg] at h
      linarith
    · intro h
      refine ⟨simple_pos j, ?_⟩
      rw [← fc, c_simple χ d j hj, HXE1Aux.formP_neg]
      linarith

end PartC

end HXH4Aux

namespace HXH4Aux

open F26

section PartC1

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem simple_basic (Ψ : Set (B →₀ ℝ)) (hΨ : G1.IsPlane (cs := cs) Ψ) (j : B) (hj : simpleRoot j ∈ Ψ) :
    G1.IsBasic cs Ψ (simpleRoot j) := by
  classical
  obtain ⟨U, _, _, hΨeq⟩ := hΨ
  have hroot : ∀ β ∈ Ψ, β ∈ roots cs := by
    intro β hβ
    rw [hΨeq] at hβ
    exact hβ.1
  refine ⟨hj, simple_pos j, ?_⟩
  rintro ⟨T, cf, hT, hsum⟩
  have hcoord : ∀ k, simpleRoot j k = ∑ β ∈ T, cf β * β k := by
    intro k
    conv_lhs => rw [hsum]
    simp [Finsupp.finsetSum_apply]
  have hnn : ∀ k, ∀ β ∈ T, 0 ≤ cf β * β k := fun k β hβ =>
    mul_nonneg (hT β hβ).2.2.2 ((hT β hβ).2.1.2 k)
  have hk : ∀ k, k ≠ j → ∀ β ∈ T, cf β * β k = 0 := by
    intro k hk
    have h0 : ∑ β ∈ T, cf β * β k = 0 := by
      rw [← hcoord k]
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hk]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun β hβ => hnn k β hβ)).1 h0
  have h1 : ∑ β ∈ T, cf β * β j = 1 := by
    rw [← hcoord j]; simp [simpleRoot]
  obtain ⟨β, hβT, hβne⟩ : ∃ β ∈ T, cf β * β j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero hcon] at h1
    norm_num at h1
  have hcf : cf β ≠ 0 := fun h => hβne (by rw [h]; ring)
  have hβj : β j ≠ 0 := fun h => hβne (by rw [h]; ring)
  have hβeq : β = β j • simpleRoot j := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [simpleRoot]
    · have := hk k hkj β hβT
      have hz : β k = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hcf
        · exact h
      simp [simpleRoot, Finsupp.single_apply, Ne.symm hkj, hz]
  have hself := HXG1Aux.root_self (hroot β (hT β hβT).1)
  rw [hβeq] at hself
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hself
  have hsq : CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot j) = 1 :=
    F16.Glue.geometricForm_simpleRoot_self j
  rw [hsq] at hself
  have hge : 0 ≤ β j := (hT β hβT).2.1.2 j
  have hone : β j = 1 := by nlinarith
  apply (hT β hβT).2.2.1
  rw [hβeq, hone, one_smul]

theorem plane_c (χ : Bicolouring cs) (d : Bool) (Ψ₁ : Set (B →₀ ℝ)) (h : G1.IsPlane (cs := cs) Ψ₁) :
    ∃ Ψ : Set (B →₀ ℝ), G1.IsPlane (cs := cs) Ψ ∧ (∀ x, x ∈ Ψ ↔ H4.c χ d x ∈ Ψ₁) ∧
      (∀ j, χ.colour j = d → simpleRoot j ∈ Ψ → simpleRoot j ∈ Ψ₁) := by
  obtain ⟨U, hU2, ⟨α, hα, β, hβ, hαU, hβU, hli⟩, hΨ⟩ := h
  let cL : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := F16.CoxeterSystem.geometricRepresentation cs (χ.prod d)
  have hcL : ∀ x, cL x = H4.c χ d x := fun x => rfl
  have hinj : Function.Injective cL := by
    intro x y hxy
    have := congrArg (H4.c χ d) hxy
    rw [hcL, hcL, c_sq, c_sq] at this
    exact this
  have hmemiff : ∀ x, x ∈ {x | x ∈ roots cs ∧ x ∈ U.map cL} ↔ H4.c χ d x ∈ Ψ₁ := by
    intro x
    rw [hΨ]
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hr, u, hu, hux⟩
      refine ⟨(roots_c χ d x).1 hr, ?_⟩
      have : H4.c χ d x = u := by
        rw [← hux, hcL, c_sq]
      rw [this]; exact hu
    · rintro ⟨hr, hU⟩
      exact ⟨(roots_c χ d x).2 hr, H4.c χ d x, hU, by rw [hcL, c_sq]⟩
  refine ⟨{x | x ∈ roots cs ∧ x ∈ U.map cL}, ⟨U.map cL, ?_, ⟨H4.c χ d α, (roots_c χ d α).1 hα,
    H4.c χ d β, (roots_c χ d β).1 hβ, ⟨α, hαU, rfl⟩, ⟨β, hβU, rfl⟩, ?_⟩, rfl⟩, hmemiff, ?_⟩
  · exact ((Submodule.equivMapOfInjective cL hinj U).finrank_eq).symm.trans hU2
  · have := hli.map' cL (LinearMap.ker_eq_bot.2 hinj)
    convert this using 1
    funext i
    fin_cases i <;> rfl
  · intro j hj hjΨ
    have h1 := (hmemiff _).1 hjΨ
    rw [c_simple χ d j hj] at h1
    rw [hΨ] at h1 ⊢
    obtain ⟨hr, hU⟩ := h1
    refine ⟨?_, ?_⟩
    · have := (roots_c χ d _).1 hr
      rw [c_neg, c_simple χ d j hj, neg_neg] at this
      exact this
    · have := U.neg_mem hU
      rwa [neg_neg] at this

theorem TB (χ : Bicolouring cs) (d : Bool) (Ψ Ψ' : Set (B →₀ ℝ)) (h : ∀ x, x ∈ Ψ' ↔ H4.c χ d x ∈ Ψ)
    (hno : ∀ x ∈ Ψ, x ∉ H4.alphaD χ d) (hno' : ∀ x ∈ Ψ', x ∉ H4.alphaD χ d) {β : B →₀ ℝ}
    (hb : G1.IsBasic cs Ψ β) : G1.IsBasic cs Ψ' (H4.c χ d β) := by
  classical
  obtain ⟨hβΨ, hβpos, hnd⟩ := hb
  refine ⟨(h _).2 (by rw [c_sq]; exact hβΨ), pos_c χ d hβpos (hno β hβΨ), ?_⟩
  rintro ⟨T, cf, hT, hsum⟩
  apply hnd
  have hinj : ∀ x ∈ T, ∀ y ∈ T, H4.c χ d x = H4.c χ d y → x = y := by
    intro x _ y _ hxy
    have := congrArg (H4.c χ d) hxy
    rwa [c_sq, c_sq] at this
  refine ⟨T.image (H4.c χ d), fun x => cf (H4.c χ d x), ?_, ?_⟩
  · intro x hx
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := hT b' hb'
    refine ⟨(h b').1 h1, pos_c χ d h2 (hno' b' h1), ?_, ?_⟩
    · intro hxe
      apply h3
      have := congrArg (H4.c χ d) hxe
      rwa [c_sq] at this
    · dsimp only
      rw [c_sq]; exact h4
  · have e1 : β = H4.c χ d (∑ b' ∈ T, cf b' • b') := by rw [← hsum, c_sq]
    have hc : H4.c χ d (∑ b' ∈ T, cf b' • b') = ∑ b' ∈ T, cf b' • H4.c χ d b' := by
      unfold H4.c
      rw [map_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_smul]
    rw [e1, hc, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun b' _ => ?_
    dsimp only
    rw [c_sq]

theorem N1_coclosed (χ : Bicolouring cs) (d : Bool) (N : Set (B →₀ ℝ)) (hN : C1.IsCoClosed cs N) :
    C1.IsCoClosed cs (H4.c χ d '' (N \ H4.alphaD χ d) ∪ H4.alphaD χ d) := by
  refine ⟨?_, ?_⟩
  · rintro γ (⟨δ, ⟨hδN, hδn⟩, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact pos_c χ d (hN.1 hδN) hδn
    · exact simple_pos j
  · intro Ψ₁ γ₁ hΨ₁ hγ₁N hnb₁
    rcases hγ₁N with ⟨γ, ⟨hγN, hγn⟩, rfl⟩ | ⟨j, hj, rfl⟩
    · by_cases hα : ∃ j, χ.colour j = d ∧ simpleRoot j ∈ Ψ₁
      · obtain ⟨j, hj, hjΨ⟩ := hα
        exact ⟨simpleRoot j, simple_basic Ψ₁ hΨ₁ j hjΨ, Or.inr ⟨j, hj, rfl⟩⟩
      · push_neg at hα
        obtain ⟨Ψ, hΨ, hΨiff, hΨα⟩ := plane_c χ d Ψ₁ hΨ₁
        have hno : ∀ x ∈ Ψ, x ∉ H4.alphaD χ d := by
          rintro x hx ⟨j, hj, rfl⟩
          exact hα j hj (hΨα j hj hx)
        have hno' : ∀ x ∈ Ψ₁, x ∉ H4.alphaD χ d := by
          rintro x hx ⟨j, hj, rfl⟩
          exact hα j hj hx
        have hiff : ∀ x, x ∈ Ψ₁ ↔ H4.c χ d x ∈ Ψ := by
          intro x
          rw [hΨiff, c_sq]
        have hγΨ : γ ∈ Ψ := (hΨiff γ).2 hnb₁.1
        have hnbΨ : G1.IsNonBasic cs Ψ γ :=
          ⟨hγΨ, hN.1 hγN, fun hb => hnb₁.2.2 (TB χ d Ψ Ψ₁ hiff hno hno' hb)⟩
        obtain ⟨β, hβb, hβN⟩ := hN.2 Ψ γ hΨ hγN hnbΨ
        exact ⟨H4.c χ d β, TB χ d Ψ Ψ₁ hiff hno hno' hβb,
          Or.inl ⟨β, ⟨hβN, hno β hβb.1⟩, rfl⟩⟩
    · exfalso
      exact hnb₁.2.2 (simple_basic Ψ₁ hΨ₁ j hnb₁.1)

end PartC1

end HXH4Aux

theorem H4.unitProof_H4 : H4.UNIT_H4 := by
  intro B W _ M _ _ cs χ e d s hds
  have hd : d = e ∨ d = !e := hds.imp (fun h => h.1) (fun h => h.1)
  have hA := HXH4Aux.h4_part_a χ e d hd s hds
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, HXH4Aux.part_b χ e d hd s hds,
    fun N hN => HXH4Aux.N1_coclosed χ d N hN, fun q => HXH4Aux.part_c2 χ e d q⟩
