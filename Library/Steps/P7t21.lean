/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Cap11cx
public import Library.Steps.Cap12b
public import Library.Steps.Cap12bo
public import Library.Steps.Cap12c
public import Library.Steps.Cap12cw
public import Library.Steps.P1l22
public import Library.Steps.P1l41
public import Library.Steps.P1l21s
public import Library.Steps.P1l42
public import Library.Steps.P1l61

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P7T21

open F1 F16

/-- Theorem 2.1 and Theorem A (a1) of the earlier paper on parabolic geometry and homology: for every finite irreducible Coxeter system, bicolouring, `m ≥ 1`, label order `ρ` and set `f` of labels, with `γ = c_{J'} c_J`:
(i) `f` is a face of `Δ^(m)` iff the roots of `f` listed in the order of `ρ` form an E-triangular sequence; (ii) `f` is a face iff `E(a, b) = 0` for all `a` before `b` in `f`. -/
def UNIT_P7T21 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
      ∀ (ρ : (B →₀ ℝ) × ℕ → ℕ), P1OF.IsLabOrd cs χ m ρ →
        ∀ (γ : W), γ = χ.prod false * χ.prod true →
          ∀ (f : Finset ((B →₀ ℝ) × ℕ)), f ⊆ FUSS.labelsM cs m →
            ((f ∈ P1OF.gammaP χ m ↔
                ∃ b : Fin f.card → (B →₀ ℝ) × ℕ, StrictMono (fun i => ρ (b i)) ∧ Set.range b = (f : Set ((B →₀ ℝ) × ℕ)) ∧
                  ∀ i j : Fin f.card, i < j → CAP11CX.Eform cs γ (b i).1 (b j).1 = 0) ∧
             (f ∈ P1OF.gammaP χ m ↔
                ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b → CAP11CX.Eform cs γ a.1 b.1 = 0))

end P7T21

namespace HXP7T21Aux

open F1 F16 FUSS P1OF
open HXP1L61Aux (colour_difference)
open HXP1L61Aux.Coded (P1L61_E paper_vector paper_order slice_certificate ordered_slice_nonpos
  E_walk E_first E_second neg_E E_neg side walk)

private theorem orderedEnumeration {A : Type} (f : Finset A) (ρ : A → ℕ)
    (hρ : Set.InjOn ρ (f : Set A)) :
    ∃ b : Fin f.card → A, StrictMono (fun i => ρ (b i)) ∧ Set.range b = (f : Set A) := by
  classical
  let e : f ↪ ℕ := ⟨fun a => ρ a, fun a b h => Subtype.ext (hρ a.property b.property h)⟩
  let ranks := f.attach.map e
  have hcard : ranks.card = f.card := by simp [ranks]
  let o := ranks.orderEmbOfFin hcard
  have preimage (i : Fin f.card) : ∃ a : f, ρ a = o i := by
    obtain ⟨a, _, h⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem ranks hcard i)
    exact ⟨a, h⟩
  choose b hb using preimage
  refine ⟨fun i => (b i : A), ?_, ?_⟩
  · intro i j hij
    change ρ (b i) < ρ (b j)
    rw [hb, hb]
    exact o.strictMono hij
  · ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (b i).property
    · intro ha
      have hr : ρ a ∈ ranks := Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩
      have ho : ρ a ∈ Set.range o := by
        change ρ a ∈ Set.range (ranks.orderEmbOfFin hcard)
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨i, hi⟩ := ho
      exact ⟨i, hρ (b i).property ha ((hb i).trans hi)⟩

section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "Q[" hir "]" => F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hir

omit [DecidableEq B] in
/-- The signed fundamental weights give the inverse displacement for the adjoint action. -/
private theorem wall_eq_paper (x y : B →₀ ℝ) :
    CAP11CX.Eform cs (χ.prod false * χ.prod true) x y = P1L42.E χ x y := by
  let σ := CoxeterSystem.geometricRepresentation cs
  let s := σ (χ.prod false)
  let t := σ (χ.prod true)
  let A : Module.End ℝ (B →₀ ℝ) := LinearMap.id - σ (χ.prod false * χ.prod true)
  let G := CoxeterMatrix.geometricForm M
  have ht (v : B →₀ ℝ) : t (t v) = v := by
    change (σ (χ.prod true) * σ (χ.prod true)) v = v
    rw [← map_mul, HXP1L41Aux.prod_mul_self, map_one, Module.End.one_apply]
  have hA (v : B →₀ ℝ) : A v = v - s (t v) := by
    change v - σ (χ.prod false * χ.prod true) v = _
    rw [map_mul, Module.End.mul_apply]
  have hD (v : B →₀ ℝ) : s (TWU.lamV χ v) - t (TWU.lamV χ v) = v :=
    colour_difference cs χ v
  have hsurj : Function.Surjective A := by
    intro v
    refine ⟨-t (TWU.lamV χ v), ?_⟩
    rw [hA, map_neg t, ht, map_neg s, neg_sub_neg, hD]
  have hunit : IsUnit A :=
    (Module.End.isUnit_iff A).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  obtain ⟨u, rfl⟩ := hsurj x
  change G ((Ring.inverse A * A) u) y = G (A u) (s (TWU.lamV χ y))
  rw [Ring.inverse_mul_cancel A hunit, Module.End.one_apply, hA]
  let v := TWU.lamV χ y
  have hs' : G (s (t u)) (s v) = G (t u) v :=
    F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) (t u) v
  have ht' : G (t u) v = G u (t v) := by
    have h : G (t u) (t (t v)) = G u (t v) :=
      F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true) u (t v)
    rwa [ht] at h
  change G u y = G (u - s (t u)) (s v)
  calc
    G u y = G u (s v - t v) := by rw [show s v - t v = y from hD y]
    _ = G (u - s (t u)) (s v) := by simp only [map_sub, LinearMap.sub_apply, hs', ht']

private theorem paper_eq_coded (hir : IsIrreducible M) (x y : B →₀ ℝ) :
    P1L42.E χ x y = P1L61_E Q[hir] true x y := by
  let Q := Q[hir]
  have hχ : P1F1.swapC Q.chi = χ := HXP1L61Aux.P1MKB.swap_twice χ
  have hv := paper_vector Q (y, 1)
  change P1L61.xv (P1F1.swapC Q.chi) (y, 1) = _ at hv
  rw [hχ] at hv
  change CoxeterMatrix.geometricForm M x (P1L61.xv χ (y, 1)) =
    CoxeterMatrix.geometricForm M x
      (HXP1L61Aux.Coded.P1L61_col Q true (HXP1L61Aux.Coded.P1L61_L Q true y))
  rw [hv]

private theorem slice_bounds (hir : IsIrreducible M) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    1 ≤ sliceOf χ x ∧ sliceOf χ x ≤ χ.order := by
  let Q := Q[hir]
  have hχ : P1F1.swapC Q.chi = χ := HXP1L61Aux.P1MKB.swap_twice χ
  obtain ⟨k, hs, hk, _⟩ := slice_certificate Q hx
  change sliceOf (P1F1.swapC Q.chi) x = k + 1 at hs
  have ho := paper_order Q
  change (P1F1.swapC Q.chi).order = Q.chi.order at ho
  rw [hχ] at hs ho
  omega

private theorem slice_signs (hir : IsIrreducible M) {x y : B →₀ ℝ}
    (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs) (hne : x ≠ y)
    (hpos : sliceOf χ x ≤ sliceOf χ y) : P1L42.E χ x y ≤ 0 ∧ 0 ≤ P1L42.E χ y x := by
  let Q := Q[hir]
  have hχ : P1F1.swapC Q.chi = χ := HXP1L61Aux.P1MKB.swap_twice χ
  have hs : sliceOf (P1F1.swapC Q.chi) x ≤ sliceOf (P1F1.swapC Q.chi) y := by
    rwa [hχ]
  rw [paper_eq_coded cs χ hir, paper_eq_coded cs χ hir]
  refine ⟨ordered_slice_nonpos Q hx hy hne hs, ?_⟩
  obtain ⟨k, hk, _, _, i, hi, hxi⟩ := slice_certificate Q hx
  obtain ⟨l, hl, _, hpositive, _⟩ := slice_certificate Q hy
  change sliceOf (P1F1.swapC Q.chi) x = k + 1 at hk
  change sliceOf (P1F1.swapC Q.chi) y = l + 1 at hl
  have hp := hpositive k (by omega)
  have hside : Q.chi.colour i ≠ !(side false k) := by
    rw [hi]
    cases side false k <;> decide
  have he := E_walk Q false y x k
  change P1L61_E Q (!(side false k)) (walk Q false y k) (walk Q false x k) =
    P1L61_E Q true y x at he
  rw [← he, hxi, E_first Q hside]
  exact div_nonneg (hp.2 i) (by norm_num)

private theorem neg_white (hir : IsIrreducible M) (i : B) (hi : χ.colour i = false) (x : B →₀ ℝ) :
    P1L42.E χ (-simpleRoot i) x = -(x i / 2) := by
  let Q := Q[hir]
  have hi' : Q.chi.colour i = true := by
    change (!χ.colour i) = true
    simp [hi]
  rw [paper_eq_coded cs χ hir, neg_E, E_second Q hi']

private theorem neg_black (hir : IsIrreducible M) (i : B) (hi : χ.colour i = true) (x : B →₀ ℝ) :
    P1L42.E χ x (-simpleRoot i) = -(x i / 2) := by
  let Q := Q[hir]
  have hi' : Q.chi.colour i ≠ true := by
    change (!χ.colour i) ≠ true
    simp [hi]
  rw [paper_eq_coded cs χ hir, E_neg, E_first Q hi']

private theorem compat_symm (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) (hne : a ≠ b) :
    CompatP χ m a b ↔ CompatP χ m b a := by
  let Q := Q[hir]
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.compat_swap,
    HXP1L43AAux.criterion_irr Q m hm ha hb hne, HXP1L43AAux.criterion_irr Q m hm hb ha hne.symm]
  unfold HXP1L43AAux.related
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
    exact ⟨h₂, h₁, fun h => ⟨(h₃ h.symm).2, (h₃ h.symm).1⟩⟩

private theorem compat_neg (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    (i : B) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (hne : a ≠ (-simpleRoot i, 1)) :
    CompatP χ m (-simpleRoot i, 1) a ↔ a.1 i = 0 := by
  rw [HXP1L43AAux.compat_swap]
  exact HXP1L43AAux.neg_criterion Q[hir] m hm i ha hne

private theorem positive_pos_bounds (hir : IsIrreducible M) (m : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    (k - 1) * χ.order < pos χ m (x, k) ∧ pos χ m (x, k) ≤ k * χ.order := by
  obtain ⟨hlo, hhi⟩ := slice_bounds cs χ hir hx
  have h : k * χ.order = (k - 1) * χ.order + χ.order := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [HXP1L41Aux.pos_pos χ m hx.2 k, h]
  omega

private theorem ordered_positive (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {x y : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hy : y ∈ positiveRoots cs)
    {k l : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hl : 1 ≤ l) (hlm : l ≤ m)
    (hne : (x, k) ≠ (y, l)) (hpos : pos χ m (x, k) ≤ pos χ m (y, l)) :
    CompatP χ m (x, k) (y, l) ↔ P1L42.E χ x y = 0 := by
  have hxB := positive_pos_bounds cs χ hir m hk hx
  have hyB := positive_pos_bounds cs χ hir m hl hy
  have hkl : k ≤ l := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right χ.order (show l ≤ k - 1 by omega)
    omega
  have hc := P1L42.unitProof_P1L42 B W M cs hir χ m hm x hx y hy k l hk hkm hl hlm hne
  rcases hkl.lt_or_eq with hlt | rfl
  · exact hc.1 hlt
  · have hs : sliceOf χ x ≤ sliceOf χ y := by
      simpa only [HXP1L41Aux.pos_pos χ m hx.2 k, HXP1L41Aux.pos_pos χ m hy.2 k,
        Nat.add_le_add_iff_right] using hpos
    have he := slice_signs cs χ hir hx hy (fun h => hne (by rw [h])) hs
    exact ⟨fun h => le_antisymm he.1 ((hc.2 rfl).mp h).1,
      fun h => (hc.2 rfl).mpr ⟨by rw [h], he.2⟩⟩

private theorem label_cases (hir : IsIrreducible M) {m : ℕ} {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) :
    (∃ i, χ.colour i = false ∧ a = (-simpleRoot i, 1) ∧ pos χ m a = 0) ∨
    (a.1 ∈ positiveRoots cs ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ 0 < pos χ m a ∧ pos χ m a ≤ m * χ.order) ∨
    (∃ i, χ.colour i = true ∧ a = (-simpleRoot i, 1) ∧ pos χ m a = m * χ.order + 1) := by
  obtain ⟨x, k⟩ := a
  obtain ⟨hk, hkm, hx | ⟨⟨i, rfl⟩, rfl⟩⟩ := (HXP1L41Aux.label_iff (cs := cs) m x k).mp ha
  · obtain ⟨hlo, hhi⟩ := positive_pos_bounds cs χ hir m hk hx
    exact Or.inr (Or.inl ⟨hx, hk, hkm, by omega, hhi.trans (Nat.mul_le_mul_right _ hkm)⟩)
  · cases hi : χ.colour i with
    | false => exact Or.inl ⟨i, hi, rfl, by simp [HXP1L41Aux.pos_neg, hi]⟩
    | true => exact Or.inr (Or.inr ⟨i, hi, rfl, by simp [HXP1L41Aux.pos_neg, hi]⟩)

private theorem ordered_compat (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m)
    (hne : a ≠ b) (hpos : pos χ m a ≤ pos χ m b) :
    CompatP χ m a b ↔ P1L42.E χ a.1 b.1 = 0 := by
  have right_boundary (i : B) (hi : χ.colour i = true) (he : b = (-simpleRoot i, 1)) :
      CompatP χ m a b ↔ P1L42.E χ a.1 b.1 = 0 := by
    subst b
    rw [compat_symm cs χ hir hm ha hb hne, compat_neg cs χ hir hm i ha hne, neg_black cs χ hir i hi]
    constructor <;> intro h <;> linarith
  rcases label_cases cs χ hir ha with ⟨i, hi, rfl, _⟩ | ⟨hxa, hka, hkma, hlo, hhi⟩ | ⟨i, hi, he, htop⟩
  · rw [compat_neg cs χ hir hm i hb hne.symm, neg_white cs χ hir i hi]
    constructor <;> intro h <;> linarith
  · rcases label_cases cs χ hir hb with ⟨j, hj, hbe, hzero⟩ | ⟨hxb, hkb, hkmb, _, _⟩ | ⟨j, hj, hbe, _⟩
    · omega
    · exact ordered_positive cs χ hir hm hxa hxb hka hkma hkb hkmb hne hpos
    · exact right_boundary j hj hbe
  · rcases label_cases cs χ hir hb with ⟨j, hj, hbe, hzero⟩ | ⟨hxb, hkb, hkmb, _, hhi⟩ | ⟨j, hj, hbe, _⟩
    · omega
    · omega
    · exact right_boundary j hj hbe

theorem face_iff_wall (hir : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {f : Finset ((B →₀ ℝ) × ℕ)} (hf : f ⊆ labelsM cs m) :
    f ∈ gammaP χ m ↔ ∀ a ∈ f, ∀ b ∈ f, ρ a < ρ b →
      CAP11CX.Eform cs (χ.prod false * χ.prod true) a.1 b.1 = 0 := by
  classical
  have pair {a b : (B →₀ ℝ) × ℕ} (ha : a ∈ f) (hb : b ∈ f) (hlt : ρ a < ρ b) :
      CompatP χ m a b ↔ CAP11CX.Eform cs (χ.prod false * χ.prod true) a.1 b.1 = 0 := by
    rw [wall_eq_paper cs χ]
    exact ordered_compat cs χ hir hm (hf ha) (hf hb) (fun h => hlt.ne (congrArg ρ h))
      (le_of_not_gt fun h => hlt.asymm (hρ.2 b (hf hb) a (hf ha) h))
  unfold gammaP
  rw [HXP1L61Aux.P1MKB.mem_filter_any']
  constructor
  · rintro ⟨_, h⟩ a ha b hb hlt
    exact (pair ha hb hlt).mp (h a ha b hb (fun he => hlt.ne (congrArg ρ he)))
  · intro h
    refine ⟨Finset.mem_powerset.mpr hf, fun a ha b hb hne => ?_⟩
    rcases lt_or_gt_of_ne (fun he => hne (hρ.1 (hf ha) (hf hb) he) : ρ a ≠ ρ b) with hlt | hgt
    · exact (pair ha hb hlt).mpr (h a ha b hb hlt)
    · exact (compat_symm cs χ hir hm (hf ha) (hf hb) hne).mpr ((pair hb ha hgt).mpr (h b hb a ha hgt))

end Coxeter

end HXP7T21Aux

theorem P7T21.unitProof_P7T21 : P7T21.UNIT_P7T21 := by
  intro B W _ _ M _ _ cs hir χ m hm ρ hρ γ hγ f hf
  subst γ
  have hface := HXP7T21Aux.face_iff_wall cs χ hir hm hρ hf
  refine ⟨?_, hface⟩
  constructor
  · intro h
    obtain ⟨b, hmono, hrange⟩ := HXP7T21Aux.orderedEnumeration f ρ
      (fun _ ha _ hb he => hρ.1 (hf ha) (hf hb) he)
    have hmem (i : Fin f.card) : b i ∈ f := by
      change b i ∈ (f : Set ((B →₀ ℝ) × ℕ))
      rw [← hrange]
      exact ⟨i, rfl⟩
    exact ⟨b, hmono, hrange, fun i j hij => hface.mp h (b i) (hmem i) (b j) (hmem j) (hmono hij)⟩
  · rintro ⟨b, hmono, hrange, he⟩
    apply hface.mpr
    intro a ha c hc hac
    obtain ⟨i, rfl⟩ : a ∈ Set.range b := by rwa [hrange]
    obtain ⟨j, rfl⟩ : c ∈ Set.range b := by rwa [hrange]
    exact he i j (lt_of_not_ge fun h => hac.not_ge (hmono.monotone h))
