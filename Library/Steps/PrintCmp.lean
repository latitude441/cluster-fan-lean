/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P1sec2
public import Library.Steps.Rem1
public import Library.Steps.Fanone
public import Library.StepsTwo.P2int

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The complex of Douvropoulos and Josuat-Vergès

Source: "Cluster parking functions and the doubled cluster fan", Section 10.1, part "The complexes".
The definitions of this file are those of T. Douvropoulos and M. Josuat-Vergès, *Cluster parking functions*, arXiv:2402.03052v2, Definitions 2.14, 2.15, 2.18 and 3.1 and
Proposition 2.17. The set `Π_•` of that paper is the set of the simple roots of the class `I_0` (colour `false`), and `Π_◦` is that of the class `I_1` (colour `true`).
-/

namespace PRINTCMP

open F1 F16 FUSS P1OF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

section Defs
variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- Definition 2.14: the rotation of the coloured almost positive roots, `c = c_• c_◦`. `(α, i) ↦ (α, i + 1)` for a positive root and `i < m`; `(α, i) ↦ (-α, 1)` if `α ∈ -Π_•`,
or if `α ∈ Π_◦` and `i = m`; `(α, i) ↦ (c α, 1)` in all other cases. -/
noncomputable def rotD (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if a.1 ∈ positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1)
  else if (∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i) ∨ (∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) then (-a.1, 1)
  else (cs.geometricRepresentation (χ.prod false * χ.prod true) a.1, 1)

/-- Definition 2.15: the two properties of the relation `∥` on the coloured almost positive roots `labelsM cs m`. -/
def IsComp (χ : Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) : Prop :=
  (∀ i, ∀ b ∈ labelsM cs m, C (-simpleRoot i, 1) b ↔ b.1 i = 0) ∧ ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, C a b ↔ C (rotD χ m a) (rotD χ m b)

/-- Definition 2.15: the faces of `Δ^(m)`, the flag complex of the relation. -/
def IsDel (cs : CoxeterSystem M W) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) (f : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → C a b

/-- Proposition 2.17: `p` is a product, in some order, of the reflections in the roots of `f`, it is noncrossing (`p ≤ c` in the absolute order), and the factorization is
reduced. -/
def IsPi (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (p : W) : Prop :=
  P1SEC2.InNC cs χ p ∧ ∃ l : List ((B →₀ ℝ) × ℕ), l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ f) ∧ p = (l.map fun a => rootRefl cs a.1).prod ∧ F9.reflLength cs p = l.length

/-- `W_π̄` for `π̄ = c_• π c_◦` (Definition 2.18): the elements of `W` that fix the fixed space of `π̄` pointwise. -/
def Wbar (χ : Bicolouring cs) (p : W) : Set W :=
  {w | ∀ x ∈ PRINTBR.fixSp cs (χ.prod false * p * χ.prod true), cs.geometricRepresentation w x = x}

/-- Definition 3.1: the elements `(w W_f̄, f)` of the poset of `m`-cluster parking functions. -/
def FacesD (χ : Bicolouring cs) (m : ℕ) (C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop) : Set (Set W × Finset ((B →₀ ℝ) × ℕ)) :=
  {x | IsDel cs m C x.2 ∧ ∃ p, IsPi χ x.2 p ∧ ∃ w : W, x.1 = (fun g => w * g) '' Wbar χ p}

/-- Definition 3.1: the order, `f' ⊆ f` and `w W_f̄ ⊆ w' W_f̄'`. -/
def LeD (x' x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Prop := x'.2 ⊆ x.2 ∧ x.1 ⊆ x'.1

/-- Definition 3.1: the left action of `W`. -/
def actD (u : W) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Set W × Finset ((B →₀ ℝ) × ℕ) := ((fun g => u * g) '' x.1, x.2)

end Defs

/-- **Section 10.1 of the print, the complexes, for every `m ≥ 1`.**

Statement. Let `W` be a finite irreducible Coxeter group with the classes `I_0`, `I_1`, let `m ≥ 1`, and take the simple roots of `I_0` as `Π_•` and those of `I_1` as `Π_◦`.
(1) There is a relation `∥` with the two properties of Definition 2.15, and all such relations agree on the `m`-labels; it is the compatibility of this paper.
Let `f` run through the sets of pairwise compatible `m`-labels.
(2) There is exactly one element `π_f` as in Proposition 2.17. For `f̄ = c_0 π_f c_1`, the group `W_f̄` consists of the elements of `W` that fix all `λ_b`, `b ∈ f`.
(3) There is a map `Φ` on the pairs with `Φ(g W_f̄, f) = {(b, g λ_b) : b ∈ f}` for all `g`, `f`. It is a bijection from the pairs `(g W_f̄, f)` of Definition 3.1 onto the faces of
`CPF^(m)(W)`, it keeps the inclusions in both directions, and it commutes with `W`.
(4) For `m = 1` the faces of `CPF^(1)(W)` are those of `CPF(W)`, with the colour 1 added to the labels.

Hand proof (the printed one). (1) The rotation of Definition 2.14 is that of the labels here, case by case. Each orbit of the rotation contains a label `(-α_i, 1)`; so the two
properties fix the relation. (2) Let `q` be the product of the reflections of the labels of `f` in the order of their positions. It is noncrossing and has the length `|f|`; this gives
the existence. If a product of `k` reflections has the reflection length `k`, a vector is fixed by it if and only if it is fixed by each factor. So the fixed space of each `π_f` is the
orthogonal complement of the roots of `f`, and an element below the Coxeter element is determined by its fixed space. This gives the uniqueness. The fixed space of `f̄` is spanned by
the `λ_b`, `b ∈ f`. (3) So `g W_f̄ = g' W_f̄` if and only if `g λ_b = g' λ_b` for all `b ∈ f`. Hence the map is well defined and injective. It is onto by the definition of the faces.
If `f' ⊆ f`, then `g W_f̄ ⊆ g' W_f̄'` if and only if `g⁻¹ g'` fixes `λ_b` for `b ∈ f'`; this is the inclusion of the faces. It commutes with `W` by its formula.

Fidelity. All definitions on the side of the cited paper are written in this file as they are printed there: the rotation (2.14), the relation by its two properties (2.15), the element
`π_f` as a reduced noncrossing product in some order (2.17), `f̄ = c_• π_f c_◦` (2.18), and the pairs, the order and the action (3.1). `W_π` is the set of the `w` that fix `V^π`
pointwise (Section 2.3 there). The order of the pairs is that of the faces: a smaller label set and a larger coset. The faces of `CPF^(m)(W)` are those of this library (`P1OF.cpfL`): the
sets `{(b, g λ_b)}`. The maps `R` and `S` of [JosuatVerges2026] for `m = 1` are in other files (`P4r61`, `Fljoinw`). -/
def UNIT_PRINTCMP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ((∃ C, IsComp χ m C) ∧ ∀ C, IsComp χ m C → ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, C a b ↔ CompatP χ m a b) ∧
    ∀ C, IsComp χ m C →
      (∀ f, IsDel cs m C f → (∃! p, IsPi χ f p) ∧ ∀ p, IsPi χ f p → ∀ w : W, w ∈ Wbar χ p ↔ ∀ b ∈ f, cs.geometricRepresentation w (lamL χ b) = lamL χ b) ∧
      (∃ Φ : Set W × Finset ((B →₀ ℝ) × ℕ) → Finset (FussVtx B),
        (∀ f, IsDel cs m C f → ∀ p, IsPi χ f p → ∀ g : W, ∀ v, v ∈ Φ ((fun x => g * x) '' Wbar χ p, f) ↔ ∃ b ∈ f, v = ⟨b.1, b.2, cs.geometricRepresentation g (lamL χ b)⟩) ∧
        Set.BijOn Φ (FacesD χ m C) (↑(cpfL cs χ m) : Set (Finset (FussVtx B))) ∧
        (∀ x ∈ FacesD χ m C, ∀ y ∈ FacesD χ m C, Φ x ⊆ Φ y ↔ LeD x y) ∧
        ∀ u : W, ∀ x ∈ FacesD χ m C, actD u x ∈ FacesD χ m C ∧ ∀ v, v ∈ Φ x ↔ P1BLK.actVtx cs u v ∈ Φ (actD u x)) ∧
      (m = 1 → ∀ s : Finset (CPFVtx B), s ∈ cpf cs χ ↔ ∃ t ∈ cpfL cs χ m, ∀ v, v ∈ t ↔ ∃ u ∈ s, v = ⟨u.root, 1, u.pt⟩)

section
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)

theorem rotD_eq (a : (B →₀ ℝ) × ℕ) : rotD χ m a = rotP χ m a := by
  unfold rotD rotP RP
  by_cases h : a.1 ∈ positiveRoots cs ∧ a.2 < m
  · rw [ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h1 : ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j
  · rw [ite_eq_left (Or.inr h1), ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i
  · rw [ite_eq_left (Or.inl h2), ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right (not_or.2 ⟨h2, h1⟩)]

theorem isRefl {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ⊆ labelsM cs m) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) : cs.IsReflection (rootRefl cs a.1) :=
  F48.RootApi.isReflection_rootRefl cs (HXP1L24EAux.label_root cs (hf ha))

theorem fix_root {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ⊆ labelsM cs m) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ f) (x : B →₀ ℝ) :
    x ∈ PRINTBR.fixSp cs (rootRefl cs a.1) ↔ F16.CoxeterMatrix.geometricForm M a.1 x = 0 := by
  have hr := HXP1L24EAux.label_root cs (hf ha)
  rw [HXP1SEC2Aux.mem_fixSp, F48.RootApi.rootRefl_apply cs hr]
  constructor
  · intro h
    have h1 : (2 * F16.CoxeterMatrix.geometricForm M a.1 x) • a.1 = 0 := by
      have := sub_eq_self.1 h; exact this
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · have h3 := F48.RootApi.geometricForm_root_self cs hr
      rw [h2, map_zero] at h3
      exact absurd h3 (by simp)
  · intro h; rw [h]; simp

/-- a vector is fixed by `π_f` if and only if it is orthogonal to the roots of `f` -/
theorem isPi_djv {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ⊆ labelsM cs m) {p : W} (hp : IsPi χ f p) : P1SEC2.IsDJVProduct cs χ f p := by
  classical
  obtain ⟨h0, l, hl, hlf, h1, h2⟩ := hp
  have hc : l.length = f.card := by
    rw [← List.toFinset_card_of_nodup hl]; congr 1; ext a; rw [List.mem_toFinset, hlf]
  refine ⟨h0, h2.trans hc, fun x => ?_⟩
  have h3 := HXP2INTAux.mem_fixSp_prod_iff_of_reduced cs (l.map fun a => rootRefl cs a.1) (fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact isRefl m hf ((hlf a).1 ha)) (by rw [← h1, List.length_map]; exact h2) x
  rw [h1, h3]
  constructor
  · intro h a ha
    exact (fix_root m hf ha x).1 (h _ (List.mem_map.2 ⟨a, (hlf a).2 ha, rfl⟩))
  · intro h t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact (fix_root m hf ((hlf a).1 ha) x).2 (h a ((hlf a).1 ha))

theorem iter {C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop} (hC : IsComp χ m C) (hr : ∀ a ∈ labelsM cs m, rotP χ m a ∈ labelsM cs m) (n : ℕ) :
    ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, C a b ↔ C ((rotP χ m)^[n] a) ((rotP χ m)^[n] b) := by
  induction n with
  | zero => exact fun _ _ _ _ => Iff.rfl
  | succ n ih =>
    intro a ha b hb
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih _ (hr a ha) _ (hr b hb), ← rotD_eq, ← rotD_eq]
    exact hC.2 a ha b hb

/-- (1): the relation of Definition 2.15 -/
theorem comp1 (hM : IsIrreducible M) (hm : 1 ≤ m) : IsComp χ m (CompatP χ m) ∧ ∀ C, IsComp χ m C → ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, C a b ↔ CompatP χ m a b := by
  obtain ⟨h1, h2, h3, h4⟩ := HXREM1Aux.uniqC B W M cs χ m hM hm
  have hn : ∀ i : B, ¬ (-(simpleRoot i : B →₀ ℝ)) i = 0 := fun i => by unfold simpleRoot; simp
  have hs : ∀ a, ¬ CompatP χ m a a := by
    rintro a ⟨n, i, e1, e2⟩
    rw [e1] at e2; exact hn i e2
  refine ⟨⟨fun i b hb => ?_, fun a ha b hb => by rw [rotD_eq, rotD_eq]; exact (h2 a ha b hb).symm⟩, fun C hC a ha b hb => ?_⟩
  · by_cases h : b = (-simpleRoot i, 1)
    · subst h; exact ⟨fun h => absurd h (hs _), fun h => absurd h (hn i)⟩
    · exact h3 i b hb h
  · by_cases h : a = b
    · subst h
      obtain ⟨-, n, i, e⟩ := h1 a ha
      refine ⟨fun h5 => ?_, fun h5 => absurd h5 (hs a)⟩
      rw [iter χ m hC (fun a ha => (h1 a ha).1) n a ha a ha, e] at h5
      have hl : ((-simpleRoot i, 1) : (B →₀ ℝ) × ℕ) ∈ labelsM cs m := by
        rw [← e]
        have : ∀ n : ℕ, (rotP χ m)^[n] a ∈ labelsM cs m := fun n => by
          induction n with
          | zero => exact ha
          | succ n ih => rw [Function.iterate_succ_apply']; exact (h1 _ ih).1
        exact this n
      exact absurd ((hC.1 i _ hl).1 h5) (hn i)
    · exact h4 C (fun a ha b hb => by rw [← rotD_eq, ← rotD_eq]; exact (hC.2 a ha b hb).symm) (fun i b hb _ => hC.1 i b hb) a ha b hb h

theorem del_iff (hM : IsIrreducible M) (hm : 1 ≤ m) {C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop} (hC : IsComp χ m C) (f : Finset ((B →₀ ℝ) × ℕ)) :
    IsDel cs m C f ↔ f ∈ gammaP χ m := by
  rw [HXP1SEC2Aux.face_iff]
  refine and_congr_right fun hf => forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun _ => ?_
  exact (comp1 χ m hM hm).2 C hC a (hf ha) b (hf hb)

/-- (2): the element `π_f` and its group -/
theorem pi1 (hM : IsIrreducible M) (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) :
    (∃! p, IsPi χ f p) ∧ ∀ p, IsPi χ f p → Wbar χ p = ↑(P1C53B.WF cs χ f) := by
  classical
  obtain ⟨ρ, hρ⟩ := HXP1SEC2Aux.exists_ord (cs := cs) χ m
  obtain ⟨-, -, h3, -⟩ := HXP1SEC2Aux.lem24 B W M cs hM χ m hm ρ hρ
  obtain ⟨h4, h5⟩ := h3 f hf
  have hs := HXP1SEC2Aux.face_sub hf
  refine ⟨⟨P1L61.uf cs ρ f, ⟨h4.1, f.toList.mergeSort (fun a b => decide (ρ a ≤ ρ b)), ?_, fun a => ?_, rfl, ?_⟩, fun p hp => (h5 p (isPi_djv χ m hs hp)).1⟩, fun p hp => ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.2 f.nodup_toList
  · exact (List.mergeSort_perm _ _).mem_iff.trans Finset.mem_toList
  · rw [h4.2.1, List.length_mergeSort, Finset.length_toList]
  · ext w
    exact ((h5 p (isPi_djv χ m hs hp)).2 w).symm

open Classical in
/-- the map on the pairs -/
noncomputable def Phi (x : Set W × Finset ((B →₀ ℝ) × ℕ)) : Finset (FussVtx B) := if h : ∃ w, x.1 = P1SEC2.cos cs χ x.2 w then pf χ x.2 h.choose else ∅

theorem Phi_cos (hM : IsIrreducible M) (hm : 1 ≤ m) {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ∈ gammaP χ m) (w : W) : Phi χ (P1SEC2.cos cs χ f w, f) = pf χ f w := by
  classical
  obtain ⟨ρ, hρ⟩ := HXP1SEC2Aux.exists_ord (cs := cs) χ m
  have h := ((HXP1SEC2Aux.lem24 B W M cs hM χ m hm ρ hρ).2.2.2.2.1 f hf f hf)
  have hx : ∃ w', P1SEC2.cos cs χ f w = P1SEC2.cos cs χ f w' := ⟨w, rfl⟩
  unfold Phi
  rw [dite_eq_left hx]
  exact (h _ _).1.2 ⟨rfl, hx.choose_spec.symm⟩

theorem faces1 (hM : IsIrreducible M) (hm : 1 ≤ m) {C : (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop} (hC : IsComp χ m C) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) :
    x ∈ FacesD χ m C ↔ x.2 ∈ gammaP χ m ∧ ∃ w, x = (P1SEC2.cos cs χ x.2 w, x.2) := by
  constructor
  · rintro ⟨h1, p, h2, w, h3⟩
    have hf := (del_iff χ m hM hm hC _).1 h1
    refine ⟨hf, w, Prod.ext ?_ rfl⟩
    rw [h3, (pi1 χ m hM hm hf).2 p h2]; rfl
  · rintro ⟨hf, w, h⟩
    obtain ⟨p, hp, -⟩ := (pi1 χ m hM hm hf).1
    refine ⟨(del_iff χ m hM hm hC _).2 hf, p, hp, w, ?_⟩
    rw [(pi1 χ m hM hm hf).2 p hp]; exact congrArg Prod.fst h

end

theorem unitProof_PRINTCMP : UNIT_PRINTCMP := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm
  refine ⟨⟨⟨_, (comp1 χ m hM hm).1⟩, (comp1 χ m hM hm).2⟩, fun C hC => ⟨fun f hf => ?_, ⟨Phi χ, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · have hf' := (del_iff χ m hM hm hC f).1 hf
    obtain ⟨h1, h2⟩ := pi1 χ m hM hm hf'
    refine ⟨h1, fun p hp w => ?_⟩
    rw [h2 p hp]; exact HXP1SEC2Aux.mem_WF w
  · intro f hf p hp g v
    have hf' := (del_iff χ m hM hm hC f).1 hf
    rw [(pi1 χ m hM hm hf').2 p hp]
    change v ∈ Phi χ (P1SEC2.cos cs χ f g, f) ↔ _
    rw [Phi_cos χ m hM hm hf', HXP1SEC2Aux.mem_pf]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩
  · intro x hx
    obtain ⟨hf, w, h⟩ := (faces1 χ m hM hm hC x).1 hx
    rw [h, Phi_cos χ m hM hm hf]
    exact Finset.mem_coe.2 (HXP1SEC2Aux.mem_cpfL.2 ⟨_, hf, w, rfl⟩)
  · intro x hx y hy h
    obtain ⟨hf, w, hxe⟩ := (faces1 χ m hM hm hC x).1 hx
    obtain ⟨hg, w', hye⟩ := (faces1 χ m hM hm hC y).1 hy
    obtain ⟨ρ, hρ⟩ := HXP1SEC2Aux.exists_ord (cs := cs) χ m
    have h1 : pf χ x.2 w = pf χ y.2 w' := by
      rw [← Phi_cos χ m hM hm hf, ← Phi_cos χ m hM hm hg, ← hxe, ← hye]; exact h
    obtain ⟨e1, e2⟩ := ((HXP1SEC2Aux.lem24 B W M cs hM χ m hm ρ hρ).2.2.2.2.1 _ hf _ hg w w').1.1 h1
    rw [hxe, hye, e2, e1]
  · intro s hs
    obtain ⟨f, hf, w, rfl⟩ := HXP1SEC2Aux.mem_cpfL.1 (Finset.mem_coe.1 hs)
    exact ⟨(P1SEC2.cos cs χ f w, f), (faces1 χ m hM hm hC _).2 ⟨hf, w, rfl⟩, Phi_cos χ m hM hm hf w⟩
  · intro x hx y hy
    obtain ⟨hf, w, hxe⟩ := (faces1 χ m hM hm hC x).1 hx
    obtain ⟨hg, w', hye⟩ := (faces1 χ m hM hm hC y).1 hy
    obtain ⟨ρ, hρ⟩ := HXP1SEC2Aux.exists_ord (cs := cs) χ m
    have h1 := ((HXP1SEC2Aux.lem24 B W M cs hM χ m hm ρ hρ).2.2.2.2.1 _ hf _ hg w w').2
    rw [← Phi_cos χ m hM hm hf, ← Phi_cos χ m hM hm hg, ← hxe, ← hye] at h1
    rw [h1]
    unfold LeD
    rw [show x.1 = P1SEC2.cos cs χ x.2 w from congrArg Prod.fst hxe, show y.1 = P1SEC2.cos cs χ y.2 w' from congrArg Prod.fst hye]
  · intro u x hx
    obtain ⟨hf, w, hxe⟩ := (faces1 χ m hM hm hC x).1 hx
    obtain ⟨ρ, hρ⟩ := HXP1SEC2Aux.exists_ord (cs := cs) χ m
    obtain ⟨e1, e2⟩ := (HXP1SEC2Aux.lem24 B W M cs hM χ m hm ρ hρ).2.2.2.2.2.1 _ hf u w
    have h1 : actD u x = (P1SEC2.cos cs χ x.2 (u * w), x.2) := by
      unfold actD
      rw [e2, show x.1 = P1SEC2.cos cs χ x.2 w from congrArg Prod.fst hxe]
    refine ⟨(faces1 χ m hM hm hC _).2 ⟨hf, u * w, h1⟩, fun v => ?_⟩
    rw [h1, Phi_cos χ m hM hm hf, hxe, Phi_cos χ m hM hm hf, ← e1]
    constructor
    · exact fun h => Finset.mem_image_of_mem _ h
    · intro h
      obtain ⟨v', hv', h'⟩ := Finset.mem_image.1 h
      have : v' = v := by
        obtain ⟨r, c, y⟩ := v; obtain ⟨r', c', y'⟩ := v'
        obtain ⟨g1, g2, g3⟩ := FussVtx.mk.inj h'
        have g4 : y' = y := F16.Glue.geometricRepresentation_apply_injective cs u g3
        dsimp only at g1 g2
        rw [g1, g2, g4]
      rwa [← this]
  · rintro rfl s
    rw [FANONE.face_one cs χ hM s]
    constructor
    · intro h
      refine ⟨_, h, fun v => ?_⟩
      rw [HXP1SEC2Aux.memi]
      exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩
    · rintro ⟨t, ht, h⟩
      convert ht
      ext v
      rw [HXP1SEC2Aux.memi, h]
      exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨u, hu, e.symm⟩⟩

end PRINTCMP
