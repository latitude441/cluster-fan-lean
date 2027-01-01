/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1l41
public import Library.Steps.P1l21s
public import Library.Steps.P1l42
public import Library.Steps.P1l22
public import Library.Steps.P1l43s
public import Library.Steps.W2
public import Library.StepsTwo.P2t1a
public import Library.Steps.P1l24e
public import Library.Steps.P1l24w
public import Library.Steps.P1r25s
public import Library.Steps.P1m6
public import Library.Steps.P1lbrx

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P1SEC2

open F1 F16 FUSS P1OF

/-- both colourings have the same set of labels `labelsM cs m`; `J` is the class of
colour `true`; `λ' ` is `lamL` of the exchanged colouring. -/
def LEM21 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      -- `H` is a bijection of the labels
      Set.BijOn (P1T51B.H χ m) ↑(labelsM cs m) ↑(labelsM cs m) ∧
      -- it preserves compatibility in both directions
      (∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, a ≠ b →
        (CompatP (P1T51B.swapC χ) m (P1T51B.H χ m a) (P1T51B.H χ m b) ↔ CompatP χ m a b)) ∧
      -- it lowers positive positions by one, and sends position `0` to `m h + 1`
      (∀ a ∈ labelsM cs m, 1 ≤ pos χ m a → pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = pos χ m a - 1) ∧
      (∀ a ∈ labelsM cs m, pos χ m a = 0 → pos (P1T51B.swapC χ) m (P1T51B.H χ m a) = m * χ.order + 1) ∧
      -- equation (5), with signs that depend on the label and the colouring only, and are `1` on the ordinary labels
      ∃ ε : (B →₀ ℝ) × ℕ → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
        (∀ a ∈ labelsM cs m, a.1 ∈ positiveRoots cs → (¬ ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) → ε a = 1) ∧
        ∀ f ∈ gammaP χ m, ∀ a ∈ f, lamL (P1T51B.swapC χ) (P1T51B.H χ m a) =
          ε a • CoxeterSystem.geometricRepresentation cs (P1R25.xiFace cs χ f) (lamL χ a)

def LEM22 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      -- the criterion
      (∀ a ∈ positiveRoots cs, ∀ b ∈ positiveRoots cs, ∀ k l : ℕ, 1 ≤ k → k ≤ m → 1 ≤ l → l ≤ m → (a, k) ≠ (b, l) →
        (k < l → (CompatP χ m (a, k) (b, l) ↔ P1L42.E χ a b = 0)) ∧
        (k = l → (CompatP χ m (a, k) (b, l) ↔ 0 ≤ P1L42.E χ a b ∧ 0 ≤ P1L42.E χ b a))) ∧
      -- the link of `-α_i`
      (letI := Classical.decEq ((B →₀ ℝ) × ℕ)
       ∀ (i : B) (f : Finset ((B →₀ ℝ) × ℕ)), (-simpleRoot i, 1) ∉ f →
        (insert (-simpleRoot i, 1) f ∈ gammaP χ m ↔
          ∃ g ∈ gammaP (P1L22.resCol16 χ {k | k ≠ i}) m, f = g.image (P1L22.linkEmb {k | k ≠ i}))) ∧
      -- pure of dimension `n - 1`: every maximal face has `n` labels, and every face lies in a cluster
      (∀ f ∈ gammaP χ m, (∀ g ∈ gammaP χ m, f ⊆ g → g = f) → f.card = Fintype.card B) ∧
      (∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C) ∧
      -- every ridge lies in exactly `m + 1` clusters
      (∀ f ∈ gammaP χ m, f.card + 1 = Fintype.card B → {C | IsCl χ m C ∧ f ⊆ C}.ncard = m + 1)

/-- `X_f = span {λ(a) : a ∈ f}`. -/
noncomputable def XF {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) : Submodule ℝ (B →₀ ℝ) :=
  Submodule.span ℝ (lamL χ '' (↑f : Set ((B →₀ ℝ) × ℕ)))

/-- **Lemma 2.3 of the earlier paper on shellings (wall roots), whole.**  `W_f = W_{X_f}` is the pointwise stabiliser of `X_f`; it is the
reflection group of the root subsystem `Φ(f) = Φ ∩ X_f^⊥`. -/
def LEM23 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      -- the vectors of a face are independent
      (∀ f ∈ gammaP χ m, LinearIndependent ℝ (fun a : f => lamL χ a.1)) ∧
      -- the wall root exists and is unique among the positive roots, and it is `wallR`
      (∀ C, IsCl χ m C → ∀ a ∈ C,
        (∃! g : B →₀ ℝ, g ∈ positiveRoots cs ∧
          (∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M g (lamL χ b) = 0) ∧
          F16.CoxeterMatrix.geometricForm M g (lamL χ a) ≠ 0) ∧
        ∀ g : B →₀ ℝ, g ∈ positiveRoots cs → (∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M g (lamL χ b) = 0) →
          g = wallR cs (lamL χ) C a) ∧
      -- `X_f` is a flat of dimension `|f|`
      (∀ f ∈ gammaP χ m, Module.finrank ℝ (XF χ f) = f.card ∧
        ∀ x : B →₀ ℝ, x ∈ XF χ f ↔ ∀ r ∈ roots cs, (∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0) →
          F16.CoxeterMatrix.geometricForm M r x = 0) ∧
      -- `Φ(f) = Φ ∩ X_f^⊥` has rank `n - |f|`
      (∀ f ∈ gammaP χ m, Module.finrank ℝ (Submodule.span ℝ
          {r : B →₀ ℝ | r ∈ roots cs ∧ ∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0}) =
        Fintype.card B - f.card) ∧
      -- its reflection group is `W_f = W_{X_f}`, the pointwise stabiliser of `X_f`
      (∀ f ∈ gammaP χ m, ∀ g : W,
        (g ∈ P1C53B.WF cs χ f ↔ ∀ y ∈ XF χ f, CoxeterSystem.geometricRepresentation cs g y = y) ∧
        (g ∈ P1C53B.WF cs χ f ↔ g ∈ Subgroup.closure {t : W | ∃ r ∈ roots cs,
          (∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0) ∧ IsRootReflection cs r t}))

/-- `w ≤ γ` in the absolute order: `ℓ_T(w) + ℓ_T(w⁻¹ γ) = ℓ_T(γ)`, `γ = c_K c_J`. -/
def InNC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) :
    Prop :=
  F9.reflLength cs w + F9.reflLength cs (w⁻¹ * P1L61.gam χ) = F9.reflLength cs (P1L61.gam χ)

/-- The reflection product `p` of a face in the definition of the parking complex by Douvropoulos and Josuat-Vergès (Definitions 2.14 to
2.18): noncrossing, of reflection length `|f|`, with fixed space the orthogonal complement of the roots of `f`. -/
def IsDJVProduct {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (p : W) : Prop :=
  InNC cs χ p ∧ F9.reflLength cs p = f.card ∧
    ∀ x : B →₀ ℝ, x ∈ PRINTBR.fixSp cs p ↔ ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M a.1 x = 0

/-- The coset `w W_f`, as a set. -/
noncomputable def cos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (w : W) : Set W :=
  (fun g => w * g) '' (↑(P1C53B.WF cs χ f) : Set W)

open Classical in
/--  `W(f)` is the pointwise stabiliser of `Fix(c_K p c_J)` for the product `p` of Definitions 2.14 to 2.18.  A face
of the parking complex of cosets is a pair (`w W_f`, `f`), ordered by inclusion of `f` and reverse inclusion of cosets. -/
def LEM24 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      -- `Fix(γ u(f)⁻¹) = span {x(a) : a ∈ f}`, and `u(C) = γ` for a cluster
      (∀ f ∈ gammaP χ m, PRINTBR.fixSp cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) =
        Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ)))) ∧
      (∀ C, IsCl χ m C → P1L61.uf cs ρ C = P1L61.gam χ) ∧
      -- `W(f) = W_f`: the product `p` exists, it is `u(f)`, and its stabiliser is `W_f`
      (∀ f ∈ gammaP χ m, IsDJVProduct cs χ f (P1L61.uf cs ρ f) ∧
        ∀ p : W, IsDJVProduct cs χ f p → p = P1L61.uf cs ρ f ∧
          ∀ g : W, g ∈ P1C53B.WF cs χ f ↔
            ∀ x ∈ PRINTBR.fixSp cs (χ.prod false * p * χ.prod true), CoxeterSystem.geometricRepresentation cs g x = x) ∧
      -- the map (6) is onto the faces, well defined and injective, and an isomorphism of posets
      (∀ S, S ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ w : W, S = pf χ f w) ∧
      (∀ f ∈ gammaP χ m, ∀ g ∈ gammaP χ m, ∀ w w' : W,
        (pf χ f w = pf χ g w' ↔ f = g ∧ cos cs χ f w = cos cs χ g w') ∧
        (pf χ f w ⊆ pf χ g w' ↔ f ⊆ g ∧ cos cs χ g w' ⊆ cos cs χ f w)) ∧
      -- it is equivariant for the left action, and restricts to the positive parts
      (∀ f ∈ gammaP χ m, ∀ v w : W, (pf χ f w).image (P1BLK.actVtx cs v) = pf χ f (v * w) ∧
        cos cs χ f (v * w) = (fun g => v * g) '' cos cs χ f w) ∧
      (∀ S, S ∈ P1T51B.cpfPos cs χ m ↔ ∃ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ ∃ w : W, S = pf χ f w)

/-- Lemmas 2.1, 2.2, 2.3 and 2.4 of the earlier paper on shellings. -/
def UNIT_P1SEC2 : Prop := LEM21 ∧ LEM22 ∧ LEM23 ∧ LEM24

end P1SEC2

namespace HXP1SEC2Aux

open F1 F16 FUSS P1OF P1SEC2

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem memf {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

theorem memi {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := @Finset.mem_image α β inst f s b

theorem face_iff {χ : Bicolouring cs} {m : ℕ} {f : Finset ((B →₀ ℝ) × ℕ)} :
    f ∈ gammaP χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b := by
  unfold gammaP
  rw [memf, Finset.mem_powerset]

theorem face_sub {χ : Bicolouring cs} {m : ℕ} {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) : f ⊆ labelsM cs m :=
  (face_iff.mp hf).1

theorem single_face {χ : Bicolouring cs} {m : ℕ} {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) : {a} ∈ gammaP χ m := by
  refine face_iff.mpr ⟨Finset.singleton_subset_iff.mpr ha, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem mem_cpfL {χ : Bicolouring cs} {m : ℕ} {S : Finset (FussVtx B)} :
    S ∈ cpfL cs χ m ↔ ∃ f ∈ gammaP χ m, ∃ w : W, S = pf χ f w := by
  let _ : Fintype W := Fintype.ofFinite W
  unfold cpfL
  rw [memi]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (Finset.mem_product.mp hp).1, p.2, rfl⟩
  · rintro ⟨f, hf, w, rfl⟩
    exact ⟨(f, w), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, rfl⟩

theorem mem_cpfPos {χ : Bicolouring cs} {m : ℕ} {S : Finset (FussVtx B)} :
    S ∈ P1T51B.cpfPos cs χ m ↔ ∃ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ ∃ w : W, S = pf χ f w := by
  let _ : Fintype W := Fintype.ofFinite W
  unfold P1T51B.cpfPos
  rw [memi]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := memf.mp (Finset.mem_product.mp hp).1
    exact ⟨p.1, h.1, h.2, p.2, rfl⟩
  · rintro ⟨f, hf, h, w, rfl⟩
    exact ⟨(f, w), Finset.mem_product.mpr ⟨memf.mpr ⟨hf, h⟩, Finset.mem_univ _⟩, rfl⟩

theorem mem_pf {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} {z : W} {v : FussVtx B} :
    v ∈ pf χ f z ↔ ∃ a ∈ f, (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) = v := by
  unfold pf
  rw [memi]

/-- The half-step is injective on the labels, from the bijection on the faces of the point models. -/
theorem half_inj (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) : Set.InjOn (P1T51B.H χ m) ↑(labelsM cs m) := by
  classical
  intro a ha b hb hab
  obtain ⟨-, -, -, -, -, -, -, -, h2, h3, -⟩ := P1R25S.unitProof_P1R25S B W M cs χ m hm
  have ha' := single_face (χ := χ) (Finset.mem_coe.mp ha)
  have hb' := single_face (χ := χ) (Finset.mem_coe.mp hb)
  have e1 := h2 {a} (P1R25.xiFace cs χ {a})⁻¹ ha'
  have e2 := h2 {b} (P1R25.xiFace cs χ {b})⁻¹ hb'
  rw [inv_mul_cancel] at e1 e2
  have e3 : Finset.image (P1T51B.H χ m) {a} = Finset.image (P1T51B.H χ m) {b} := by
    rw [Finset.image_singleton, Finset.image_singleton, hab]
  rw [e3] at e1
  have := h3.injOn (Finset.mem_coe.mpr (mem_cpfL.mpr ⟨_, ha', _, rfl⟩)) (Finset.mem_coe.mpr (mem_cpfL.mpr ⟨_, hb', _, rfl⟩))
    (e1.trans e2.symm)
  have hv : (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs (P1R25.xiFace cs χ {a})⁻¹ (lamL χ a)⟩ : FussVtx B) ∈
      pf χ {a} (P1R25.xiFace cs χ {a})⁻¹ := mem_pf.mpr ⟨a, Finset.mem_singleton_self a, rfl⟩
  rw [this] at hv
  obtain ⟨c, hc, h⟩ := mem_pf.mp hv
  rw [Finset.mem_singleton] at hc
  subst hc
  have h := FussVtx.mk.inj h
  exact (Prod.ext h.1 h.2.1).symm

theorem act_mul (v w : W) (x : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs (v * w) x =
    CoxeterSystem.geometricRepresentation cs v (CoxeterSystem.geometricRepresentation cs w x) :=
  F9.Glue.geometricRepresentation_mul_apply cs v w x

theorem prod_sq (χ : Bicolouring cs) (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b

theorem act_prod_sq (χ : Bicolouring cs) (b : Bool) (x : B →₀ ℝ) : CoxeterSystem.geometricRepresentation cs (χ.prod b)
    (CoxeterSystem.geometricRepresentation cs (χ.prod b) x) = x := by
  rw [← act_mul, prod_sq]
  exact F9.Glue.geometricRepresentation_one_apply cs x

/-- A label order exists. -/
theorem exists_ord (χ : Bicolouring cs) (m : ℕ) : ∃ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ := by
  classical
  let e := (labelsM cs m).equivFin
  let N := (labelsM cs m).card
  refine ⟨fun a => if h : a ∈ labelsM cs m then pos χ m a * N + (e ⟨a, h⟩ : ℕ) else 0, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    simp only [ha', hb', dite_eq_left] at hab
    have h1 : (e ⟨a, ha'⟩ : ℕ) < N := (e ⟨a, ha'⟩).2
    have h2 : (e ⟨b, hb'⟩ : ℕ) < N := (e ⟨b, hb'⟩).2
    have h3 : (e ⟨a, ha'⟩ : ℕ) = (e ⟨b, hb'⟩ : ℕ) := by
      have := congrArg (· % N) hab
      simpa [Nat.mul_add_mod', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    exact congrArg Subtype.val (e.injective (Fin.ext h3))
  · intro a ha b hb hab
    simp only [ha, hb, dite_eq_left]
    have h1 : (e ⟨a, ha⟩ : ℕ) < N := (e ⟨a, ha⟩).2
    have h2 : (pos χ m a + 1) * N ≤ pos χ m b * N := Nat.mul_le_mul_right N hab
    nlinarith

theorem indep (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)}
    (hf : f ∈ gammaP χ m) : LinearIndependent ℝ (fun a : f => lamL χ a.1) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_ord (cs := cs) χ m
  have h := HXP1L61Aux.independent_of_ordered_pairing cs χ m ρ hρ f hf (HXP1L61Aux.face_pairing cs hirr χ m hm ρ hρ hf)
  exact LinearIndependent.of_comp (CoxeterSystem.geometricRepresentation cs (χ.prod false)) h

theorem finrank_X (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)}
    (hf : f ∈ gammaP χ m) : Module.finrank ℝ (XF χ f) = f.card := by
  classical
  have h := finrank_span_eq_card (indep (cs := cs) hirr χ m hm hf)
  rw [Fintype.card_coe] at h
  rw [← h]
  have e : lamL χ '' (↑f : Set ((B →₀ ℝ) × ℕ)) = Set.range (fun a : f => lamL χ a.1) := by
    ext x
    simp
  unfold XF
  rw [e]

theorem perp_iff {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} (r : B →₀ ℝ) :
    (∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0) ↔
      ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h y hy
    have : XF χ f ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm M r) := by
      unfold XF
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      exact h a ha
    exact this hy

theorem fix_iff {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} (g : W) :
    (∀ y ∈ XF χ f, CoxeterSystem.geometricRepresentation cs g y = y) ↔
      ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs g (lamL χ a) = lamL χ a := by
  constructor
  · intro h a ha
    exact h _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro h y hy
    have : XF χ f ≤ LinearMap.ker (CoxeterSystem.geometricRepresentation cs g - LinearMap.id) := by
      unfold XF
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      rw [h a ha, sub_self]
    have h' := this hy
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h'

theorem mem_WF {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} (g : W) :
    g ∈ P1C53B.WF cs χ f ↔ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs g (lamL χ a) = lamL χ a := by
  let _ : Fintype W := Fintype.ofFinite W
  unfold P1C53B.WF
  rw [memf]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Two positive roots orthogonal to the vectors of `C ∖ {a}` are equal. -/
theorem wall_unique (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {C : Finset ((B →₀ ℝ) × ℕ)}
    (hC : IsCl χ m C) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ C) {g : B →₀ ℝ} (hg : g ∈ positiveRoots cs)
    (hp : ∀ b ∈ C, b ≠ a → F16.CoxeterMatrix.geometricForm M g (lamL χ b) = 0) : g = wallR cs (lamL χ) C a := by
  classical
  obtain ⟨w1, w2, w3⟩ := P1MIN2.l44_proved B W M cs hirr χ m hm C hC a ha
  set r := wallR cs (lamL χ) C a with hr
  let G := F16.CoxeterMatrix.geometricForm M
  have hspan : XF χ C = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_X hirr χ m hm hC.1, hC.2, Module.finrank_finsupp_self]
  let c : ℝ := G g (lamL χ a) / G r (lamL χ a)
  have hz : g - c • r = 0 := by
    apply CosetBridge.form_eq_zero cs
    have hk : ∀ y ∈ XF χ C, G (g - c • r) y = 0 := by
      rw [perp_iff]
      intro b hb
      by_cases hba : b = a
      · subst hba
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c, G]
        field_simp
        simp
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hp b hb hba, w2 b hb hba]
        simp
    exact hk _ (by rw [hspan]; trivial)
  have hgc : g = c • r := sub_eq_zero.mp hz
  have n1 : G g g = 1 := CosetBridge.root_norm (cs := cs) hg.1
  have n2 : G r r = 1 := CosetBridge.root_norm (cs := cs) w1.1
  have hc2 : c * c = 1 := by
    have h := n1
    rw [hgc] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [n2] at h
    linarith
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have hr0 : r = 0 := by
      ext i
      have h1 := hg.2 i
      have h2 := w1.2 i
      rw [hgc] at h1
      simp only [Finsupp.smul_apply, smul_eq_mul] at h1
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      nlinarith
    rw [hr0] at n2
    simp at n2
  have hc1 : c = 1 := by nlinarith
  rw [hgc, hc1, one_smul]

theorem lem21 : LEM21 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  obtain ⟨p1, p2, p3, p4⟩ := P1L41.unitProof_P1L41 B W M cs hirr χ m hm
  obtain ⟨s1, s2, s3, -⟩ := P1R25S.unitProof_P1R25S B W M cs χ m hm
  have hmaps : Set.MapsTo (P1T51B.H χ m) ↑(labelsM cs m) ↑(labelsM cs m) := fun a ha => p1 a ha
  have hinj := half_inj (cs := cs) χ m hm
  refine ⟨⟨hmaps, hinj, ?_⟩, p4, p2, p3, P1R25S.eps21 χ, s1, ?_, s3⟩
  · exact Finset.surjOn_of_injOn_of_card_le _ (fun a ha => hmaps ha) hinj le_rfl
  · intro a ha hpos hj
    refine s2 a ha ?_ hj
    rintro ⟨i, hi⟩
    have h1 := hpos.2 i
    rw [hi] at h1
    simp [simpleRoot] at h1
    linarith

theorem lem22 : LEM22 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  have hcl := P1MIN4.lem43b_proved B W M cs hirr χ m hm
  obtain ⟨r1, r2⟩ := P1L43S.unitProof_P1L43S B W M cs hirr χ m hm
  refine ⟨P1L42.unitProof_P1L42 B W M cs hirr χ m hm, ?_, ?_, hcl, ?_⟩
  · intro i f hif
    have h := P1L22.unitProof_P1L22 B W M cs hirr χ m hm i f (by convert hif)
    convert h
  · intro f hf hmax
    obtain ⟨C, hC, hfC⟩ := hcl f hf
    rw [← hmax C hC.1 hfC, hC.2]
  · intro f hf hc
    rw [← r2 f hf hc, ← Set.ncard_coe_finset]
    congr 1
    ext C
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨h.1.1, h⟩, fun h => h.2⟩

/-- `X_f = c_K (span x(f))` is the fixed space of an element of `W`. -/
theorem XF_eq_fix (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) (x : B →₀ ℝ) :
    x ∈ XF χ f ↔ CoxeterSystem.geometricRepresentation cs (χ.prod false) x ∈
      PRINTBR.fixSp cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) := by
  rw [P1L24E.unitProof_P1L24E B W M cs hirr χ m hm ρ hρ f hf]
  have e : Submodule.span ℝ ((fun a => P1L61.xv χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ))) =
      (XF χ f).map (CoxeterSystem.geometricRepresentation cs (χ.prod false)) := by
    unfold XF
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [e]
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨y, hy, hyx⟩
    have := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod false)) hyx
    rw [act_prod_sq, act_prod_sq] at this
    exact this ▸ hy

theorem mem_fixSp (w : W) (x : B →₀ ℝ) : x ∈ PRINTBR.fixSp cs w ↔ CoxeterSystem.geometricRepresentation cs w x = x := by
  unfold PRINTBR.fixSp
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- `X_f` is a flat: it is cut out by the roots orthogonal to it. -/
theorem flat (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)}
    (hf : f ∈ gammaP χ m) (x : B →₀ ℝ) : x ∈ XF χ f ↔ ∀ r ∈ roots cs,
      (∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0) → F16.CoxeterMatrix.geometricForm M r x = 0 := by
  classical
  refine ⟨fun hx r _ h => h x hx, fun h => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_ord (cs := cs) χ m
  set g := χ.prod false * (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹) * χ.prod false with hg
  have hX : ∀ y, y ∈ XF χ f ↔ y ∈ PRINTBR.fixSp cs g := by
    intro y
    have e : CoxeterSystem.geometricRepresentation cs g y = CoxeterSystem.geometricRepresentation cs (χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (P1L61.gam χ * (P1L61.uf cs ρ f)⁻¹)
          (CoxeterSystem.geometricRepresentation cs (χ.prod false) y)) := by
      rw [hg, act_mul, act_mul]
    rw [XF_eq_fix hirr χ m hm hρ hf, mem_fixSp, mem_fixSp, e]
    constructor
    · intro h
      rw [h, act_prod_sq]
    · intro h
      have := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod false)) h
      rwa [act_prod_sq] at this
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨A, hA, hAX⟩ := HXP2T1AAux.HXP2CSAux.isFlat_fixSp cs g
  rw [hX, hAX]
  simp only [Submodule.mem_iInf]
  intro t ht
  obtain ⟨r, hr, hrt⟩ := F48.RootApi.exists_root_of_isReflection cs (hA t ht)
  have hfixt : ∀ y, y ∈ PRINTBR.fixSp cs t ↔ F16.CoxeterMatrix.geometricForm M r y = 0 := by
    intro y
    rw [mem_fixSp, ← hrt, F48.RootApi.rootRefl_apply cs hr]
    constructor
    · intro h
      rcases smul_eq_zero.mp (sub_eq_self.mp h) with h | h
      · linarith
      · have h1 := F48.RootApi.geometricForm_root_self cs hr
        rw [h] at h1
        simp at h1
    · intro h
      rw [h]
      simp
  rw [hfixt]
  refine h r hr fun y hy => ?_
  rw [← hfixt]
  have h2 := (hX y).mp hy
  rw [hAX] at h2
  simp only [Submodule.mem_iInf] at h2
  exact h2 t ht

theorem lem23 : LEM23 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm
  refine ⟨fun f hf => indep hirr χ m hm hf, ?_, fun f hf => ⟨finrank_X hirr χ m hm hf, flat hirr χ m hm hf⟩, ?_, ?_⟩
  · intro C hC a ha
    obtain ⟨w1, w2, w3⟩ := P1MIN2.l44_proved B W M cs hirr χ m hm C hC a ha
    refine ⟨⟨_, ⟨w1, w2, w3⟩, ?_⟩, ?_⟩
    · rintro g ⟨g1, g2, -⟩
      exact wall_unique hirr χ m hm hC ha g1 g2
    · intro g g1 g2
      exact wall_unique hirr χ m hm hC ha g1 g2
  · intro f hf
    set S := Submodule.span ℝ {r : B →₀ ℝ | r ∈ roots cs ∧ ∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0} with hS
    have hsymm : (F16.CoxeterMatrix.geometricForm M).IsSymm := CosetBridge.form_symm
    have hX : (F16.CoxeterMatrix.geometricForm M).orthogonal S = XF χ f := by
      ext x
      rw [LinearMap.BilinForm.mem_orthogonal_iff, flat hirr χ m hm hf]
      constructor
      · intro h r hr hr'
        exact h r (Submodule.subset_span ⟨hr, hr'⟩)
      · intro h n hn
        have : S ≤ LinearMap.ker ((F16.CoxeterMatrix.geometricForm M).flip x) := by
          rw [hS, Submodule.span_le]
          rintro r ⟨hr, hr'⟩
          exact h r hr hr'
        exact this hn
    have h1 := LinearMap.BilinForm.finrank_orthogonal (CosetBridge.form_nondegenerate cs) S
    have h1' : Module.finrank ℝ ((F16.CoxeterMatrix.geometricForm M).orthogonal S) =
        Module.finrank ℝ (B →₀ ℝ) - Module.finrank ℝ S := h1
    rw [hX, finrank_X hirr χ m hm hf, Module.finrank_finsupp_self] at h1'
    have h2 := Submodule.finrank_le S
    rw [Module.finrank_finsupp_self] at h2
    omega
  · intro f hf g
    refine ⟨by rw [mem_WF, fix_iff], ?_⟩
    have h := (W2.unitProof_W2 B W M cs).2 (↑(XF χ f) : Set (B →₀ ℝ)) g
    rw [mem_WF, ← fix_iff]
    refine h.trans ?_
    have e : {t : W | ∃ γ ∈ roots cs, IsRootReflection cs γ t ∧ ∀ x ∈ (↑(XF χ f) : Set (B →₀ ℝ)), W2.formP M γ x = 0} =
        {t : W | ∃ r ∈ roots cs, (∀ y ∈ XF χ f, F16.CoxeterMatrix.geometricForm M r y = 0) ∧ IsRootReflection cs r t} := by
      ext t
      constructor
      · rintro ⟨r, hr, ht, h⟩
        refine ⟨r, hr, fun y hy => ?_, ht⟩
        have := h y hy
        unfold W2.formP at this
        linarith
      · rintro ⟨r, hr, h, ht⟩
        refine ⟨r, hr, ht, fun y hy => ?_⟩
        unfold W2.formP
        rw [h y hy]
        simp
    rw [e]

/-- The colouring in the convention of `CosetBridge` (colour `false` = `J`). -/
def flip9 (χ : Bicolouring cs) : F9.Bicolouring cs := ⟨fun i => !χ.colour i, fun i j h => χ.comm i j (by simpa using h)⟩

theorem flip9_prod (χ : Bicolouring cs) (b : Bool) : (flip9 χ).prod b = χ.prod (!b) := by
  classical
  unfold F16.Bicolouring.prod F9.Bicolouring.prod
  exact Finset.noncommProd_congr (by ext i; simp [flip9, Bool.not_eq_eq_eq_not]) (fun _ _ => rfl) _

theorem gam9 (χ : Bicolouring cs) : CosetBridge.gamma (flip9 χ) = P1L61.gam χ := by
  change (flip9 χ).prod true * (flip9 χ).prod false = _
  rw [flip9_prod, flip9_prod]
  rfl

theorem nc9 {χ : Bicolouring cs} {w : W} (h : InNC cs χ w) : CosetBridge.noncrossing (flip9 χ) w := by
  unfold CosetBridge.noncrossing
  rw [gam9]
  exact h

theorem u_product (hirr : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    IsDJVProduct cs χ f (P1L61.uf cs ρ f) := by
  classical
  set u := P1L61.uf cs ρ f with hu
  set g := P1L61.gam χ * u⁻¹ with hg
  have hfix : Module.finrank ℝ (PRINTBR.fixSp cs g) = f.card := by
    rw [← finrank_X hirr χ m hm hf]
    have e : PRINTBR.fixSp cs g = (XF χ f).map (CoxeterSystem.geometricRepresentation cs (χ.prod false)) := by
      rw [hg, hu, P1L24E.unitProof_P1L24E B W M cs hirr χ m hm ρ hρ f hf]
      unfold XF
      rw [Submodule.map_span, Set.image_image]
      rfl
    rw [e]
    refine (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ?_ _)).symm
    intro x y hxy
    have := congrArg (CoxeterSystem.geometricRepresentation cs (χ.prod false)) hxy
    rwa [act_prod_sq, act_prod_sq] at this
  have hcg : F48.reflLength cs g + Module.finrank ℝ (PRINTBR.fixSp cs g) = Fintype.card B :=
    F48.RlApi.reflLength_add_finrank_ker cs g
  have hcu : F48.reflLength cs u + Module.finrank ℝ (PRINTBR.fixSp cs u) = Fintype.card B :=
    F48.RlApi.reflLength_add_finrank_ker cs u
  have hcox : F48.reflLength cs (P1L61.gam χ) = Fintype.card B := by
    have h := F48.Ncc.reflLength_cox cs (P1T51B.swapC χ)
    rw [HXP1T51BAux.Half.swap_prod, HXP1T51BAux.Half.swap_prod] at h
    simpa [P1L61.gam] using h
  have htri : F48.reflLength cs (P1L61.gam χ) ≤ F48.reflLength cs g + F48.reflLength cs u := by
    have h := F48.RlApi.reflLength_mul_le cs g u
    simpa [g] using h
  have hroot : ∀ a ∈ f, a.1 ∈ roots cs := fun a ha => HXP1L24EAux.label_root cs (face_sub hf ha)
  set l := f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)) with hl
  have hlmem : ∀ a, a ∈ l ↔ a ∈ f := fun a => (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList
  have hul : F48.reflLength cs u ≤ f.card := by
    have h := F48.RlApi.reflLength_le_length cs (l.map (fun a => rootRefl cs a.1)) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
      exact F48.RootApi.isReflection_rootRefl cs (hroot a ((hlmem a).mp ha)))
    simpa [u, P1L61.uf, l, List.length_mergeSort] using h
  have hlu : F48.reflLength cs u = f.card := by omega
  have hconj : F48.reflLength cs (u⁻¹ * P1L61.gam χ) = F48.reflLength cs g := by
    have h := F48.RlApi.reflLength_conj cs u⁻¹ g
    rw [← h]
    congr 1
    rw [hg]
    group
  refine ⟨?_, hlu, ?_⟩
  · change F48.reflLength cs u + F48.reflLength cs (u⁻¹ * P1L61.gam χ) = F48.reflLength cs (P1L61.gam χ)
    omega
  · -- the fixed space of `u(f)` is the orthogonal complement of the roots of `f`
    let R := Submodule.span ℝ ((fun a : (B →₀ ℝ) × ℕ => a.1) '' (↑f : Set ((B →₀ ℝ) × ℕ)))
    let G := F16.CoxeterMatrix.geometricForm M
    have hmemR : ∀ x, x ∈ G.orthogonal R ↔ ∀ a ∈ f, G a.1 x = 0 := by
      intro x
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      constructor
      · intro h a ha
        exact h a.1 (Submodule.subset_span ⟨a, ha, rfl⟩)
      · intro h n hn
        have : R ≤ LinearMap.ker (G.flip x) := by
          rw [Submodule.span_le]
          rintro _ ⟨a, ha, rfl⟩
          exact h a ha
        exact this hn
    have hle : G.orthogonal R ≤ PRINTBR.fixSp cs u := by
      intro x hx
      have hx' := (hmemR x).mp hx
      rw [mem_fixSp]
      have H : ∀ l' : List ((B →₀ ℝ) × ℕ), (∀ a ∈ l', a ∈ f) →
          CoxeterSystem.geometricRepresentation cs (l'.map fun a => rootRefl cs a.1).prod x = x := by
        intro l'
        induction l' with
        | nil => intro _; exact F9.Glue.geometricRepresentation_one_apply cs x
        | cons a l' ih =>
          intro h
          rw [List.map_cons, List.prod_cons, act_mul, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
            F48.RootApi.rootRefl_apply cs (hroot a (h a List.mem_cons_self)), hx' a (h a List.mem_cons_self)]
          simp
      exact H l fun a ha => (hlmem a).mp ha
    have hR : Module.finrank ℝ R ≤ f.card := by
      have := finrank_span_finset_le_card (R := ℝ) (f.image fun a : (B →₀ ℝ) × ℕ => a.1)
      rw [Set.finrank, Finset.coe_image] at this
      exact this.trans Finset.card_image_le
    have hsymm : G.IsSymm := CosetBridge.form_symm
    have h1 : Module.finrank ℝ (G.orthogonal R) = Module.finrank ℝ (B →₀ ℝ) - Module.finrank ℝ R :=
      LinearMap.BilinForm.finrank_orthogonal (CosetBridge.form_nondegenerate cs) R
    rw [Module.finrank_finsupp_self] at h1
    have heq : G.orthogonal R = PRINTBR.fixSp cs u := by
      apply Submodule.eq_of_le_of_finrank_le hle
      omega
    intro x
    rw [← heq]
    exact hmemR x

theorem one_mem_WF {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} : (1 : W) ∈ P1C53B.WF cs χ f := by
  rw [mem_WF]
  intro a _
  exact F9.Glue.geometricRepresentation_one_apply cs _

theorem mul_mem_WF {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} {v w : W} (hv : v ∈ P1C53B.WF cs χ f)
    (hw : w ∈ P1C53B.WF cs χ f) : v * w ∈ P1C53B.WF cs χ f := by
  rw [mem_WF] at hv hw ⊢
  intro a ha
  rw [act_mul, hw a ha, hv a ha]

theorem inv_mem_WF {χ : Bicolouring cs} {f : Finset ((B →₀ ℝ) × ℕ)} {v : W} (hv : v ∈ P1C53B.WF cs χ f) :
    v⁻¹ ∈ P1C53B.WF cs χ f := by
  rw [mem_WF] at hv ⊢
  intro a ha
  have h := congrArg (CoxeterSystem.geometricRepresentation cs v⁻¹) (hv a ha)
  rw [← act_mul, inv_mul_cancel] at h
  rw [← h]
  exact F9.Glue.geometricRepresentation_one_apply cs _

theorem cos_sub {χ : Bicolouring cs} {f g : Finset ((B →₀ ℝ) × ℕ)} (hfg : f ⊆ g) (w w' : W) :
    cos cs χ g w' ⊆ cos cs χ f w ↔ w⁻¹ * w' ∈ P1C53B.WF cs χ f := by
  have hW : ∀ v ∈ P1C53B.WF cs χ g, v ∈ P1C53B.WF cs χ f := by
    intro v hv
    rw [mem_WF] at hv ⊢
    exact fun a ha => hv a (hfg ha)
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := h ⟨1, Finset.mem_coe.mpr one_mem_WF, mul_one w'⟩
    have : w⁻¹ * w' = v := by
      rw [← e]
      group
    rw [this]
    exact Finset.mem_coe.mp hv
  · rintro h _ ⟨v, hv, rfl⟩
    refine ⟨w⁻¹ * w' * v, Finset.mem_coe.mpr (mul_mem_WF h (hW v (Finset.mem_coe.mp hv))), ?_⟩
    dsimp only
    group

theorem lem24 : LEM24 := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ
  have hfix := P1L24E.unitProof_P1L24E B W M cs hirr χ m hm ρ hρ
  have hrep := P1L24W.unitProof_P1L24W B W M cs χ
  have hsub : ∀ (f g : Finset ((B →₀ ℝ) × ℕ)) (w w' : W),
      pf χ f w ⊆ pf χ g w' ↔ f ⊆ g ∧ cos cs χ g w' ⊆ cos cs χ f w := by
    intro f g w w'
    rw [(hrep f g w w').2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (cos_sub h1 w w').mpr h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (cos_sub h1 w w').mp h2⟩
  refine ⟨hfix, fun C hC => (P1L61.unitProof_P1L61 B W M cs hirr χ m hm ρ hρ C hC.1).2 hC, ?_, fun S => mem_cpfL, ?_, ?_,
    fun S => mem_cpfPos⟩
  · intro f hf
    have hu := u_product hirr χ m hm hρ hf
    refine ⟨hu, fun p hp => ?_⟩
    have hpu : p = P1L61.uf cs ρ f := by
      apply CosetBridge.noncrossing_eq_of_Fix (flip9 χ) (nc9 hp.1) (nc9 hu.1)
      change PRINTBR.fixSp cs p = PRINTBR.fixSp cs (P1L61.uf cs ρ f)
      ext x
      rw [hp.2.2, hu.2.2]
    refine ⟨hpu, fun g => ?_⟩
    rw [hpu, mem_WF, ← fix_iff]
    have hX : ∀ y, y ∈ PRINTBR.fixSp cs (χ.prod false * P1L61.uf cs ρ f * χ.prod true) ↔ y ∈ XF χ f := by
      intro y
      rw [XF_eq_fix hirr χ m hm hρ hf, ← gam9]
      have h := CosetBridge.parking_fix_iff (flip9 χ) (P1L61.uf cs ρ f) y
      change y ∈ PRINTBR.fixSp cs ((flip9 χ).prod true * P1L61.uf cs ρ f * (flip9 χ).prod false) ↔
        CoxeterSystem.geometricRepresentation cs ((flip9 χ).prod true) y ∈
          PRINTBR.fixSp cs (CosetBridge.gamma (flip9 χ) * (P1L61.uf cs ρ f)⁻¹) at h
      rw [flip9_prod, flip9_prod] at h
      exact h
    exact ⟨fun h y hy => h y ((hX y).mp hy), fun h y hy => h y ((hX y).mpr hy)⟩
  · intro f _ g _ w w'
    refine ⟨?_, hsub f g w w'⟩
    constructor
    · intro h
      obtain ⟨a1, a2⟩ := (hsub f g w w').mp h.subset
      obtain ⟨b1, b2⟩ := (hsub g f w' w).mp h.symm.subset
      exact ⟨Finset.Subset.antisymm a1 b1, Set.Subset.antisymm b2 a2⟩
    · rintro ⟨h1, h2⟩
      exact Finset.Subset.antisymm ((hsub f g w w').mpr ⟨h1.subset, h2.symm.subset⟩)
        ((hsub g f w' w).mpr ⟨h1.symm.subset, h2.subset⟩)
  · intro f _ v w
    constructor
    · ext x
      rw [memi, mem_pf]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha, rfl⟩ := mem_pf.mp hy
        exact ⟨a, ha, by simp only [P1BLK.actVtx, act_mul]⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, mem_pf.mpr ⟨a, ha, rfl⟩, by simp only [P1BLK.actVtx, act_mul]⟩
    · unfold cos
      rw [Set.image_image]
      simp only [mul_assoc]

end Gen

end HXP1SEC2Aux

/-- Lemmas 2.1 to 2.4 of the earlier paper on shellings. -/
theorem P1SEC2.unitProof_P1SEC2 : P1SEC2.UNIT_P1SEC2 :=
  ⟨HXP1SEC2Aux.lem21, HXP1SEC2Aux.lem22, HXP1SEC2Aux.lem23, HXP1SEC2Aux.lem24⟩
