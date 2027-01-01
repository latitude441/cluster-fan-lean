/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Base044.OptApi
public import Library.Base048.Main
public import Library.Base049.MainOpt
public import Library.Base028.SwapXOpt
public import Library.Base039.SxSign

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Printed

open F16
open scoped BigOperators

noncomputable section

abbrev Vector (B : Type) := B →₀ ℝ

local notation "σ" => F16.CoxeterSystem.geometricRepresentation
local notation "gram" => F16.CoxeterMatrix.geometricForm

section Definitions

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def fixed {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V) :
    Submodule ℝ V :=
  LinearMap.ker (A - LinearMap.id)

def opposite {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs :=
  F28.GlueOpt.toF16 (F28.Bicolouring.swap ⟨χ.colour, χ.comm⟩)

/- The imported geometric form has root norm squared 1. The paper's inner
   product is twice this form. -/
def labelPoint [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (b : Vector B) : Vector B :=
  σ cs (χ.prod false) (xv χ b)

def fbar [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (Vector B)) : W :=
  χ.prod true * F48.jvProd χ f * χ.prod false

def fbarSubgroup [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (Vector B)) : Subgroup W where
  carrier := {u | ∀ x ∈ fixed (σ cs (fbar χ f)), σ cs u x = x}
  one_mem' := fun x _ => F16.Glue.geometricRepresentation_one_apply cs x
  mul_mem' := by
    intro u v hu hv x hx
    rw [F16.Glue.geometricRepresentation_mul_apply, hv x hx, hu x hx]
  inv_mem' := by
    intro u hu x hx
    have h := F16.Glue.geometricRepresentation_inv_apply_apply cs u x
    rwa [hu x hx] at h

def leftCoset (H : Subgroup W) (w : W) : Set W := {u | w⁻¹ * u ∈ H}

/-- Douvropoulos and Josuat-Vergès, at m = 1. The second coordinate has the reverse order. -/
def DJFace [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :=
  {p : Finset (Vector B) × (Set W)ᵒᵈ //
    p.1 ∈ gammaC χ ∧ ∃ w : W, p.2 = leftCoset (fbarSubgroup χ p.1) w}

instance [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    PartialOrder (DJFace χ) := inferInstanceAs (PartialOrder
      {p : Finset (Vector B) × (Set W)ᵒᵈ //
        p.1 ∈ gammaC χ ∧ ∃ w : W, p.2 = leftCoset (fbarSubgroup χ p.1) w})

def djFace [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (f : Finset (Vector B)) (hf : f ∈ gammaC χ) (w : W) : DJFace χ :=
  ⟨(f, leftCoset (fbarSubgroup χ f) w), hf, w, rfl⟩

/-- The vertex set of the printed face [f, w]. -/
def pointsFace [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (Vector B)) (w : W) : Finset (CPFVtx B) := by
  classical
  exact f.image fun b => ⟨b, σ cs w (labelPoint χ b)⟩

abbrev CPFFace [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :=
  {s : Finset (CPFVtx B) // s ∈ cpf cs χ}

def negatePoint (v : CPFVtx B) : CPFVtx B := ⟨v.root, -v.pt⟩

def imageFace (t : CPFVtx B → CPFVtx B) (s : Finset (CPFVtx B)) :
    Finset (CPFVtx B) := by
  classical
  exact s.image t

def residual (cs : CoxeterSystem M W) (w : W) : Set (Vector B) :=
  {b | b ∈ roots cs ∧
    (∀ x ∈ fixed (σ cs w), gram M b x = 0) ∧
    (∀ x ∈ fixed (-σ cs w), gram M b x = 0)}

def residualPositive (cs : CoxeterSystem M W) (w : W) : Set (Vector B) :=
  {b | b ∈ residual cs w ∧ IsNonneg b}

/-- The positive roots on the extreme rays of the positive residual root cone. -/
def residualSimple (cs : CoxeterSystem M W) (w : W) : Set (Vector B) :=
  {b | b ∈ residualPositive cs w ∧
    ¬ ∃ (s : Finset (Vector B)) (a : Vector B → ℝ),
      (∀ v ∈ s, v ∈ residualPositive cs w ∧ v ≠ b ∧ 0 ≤ a v) ∧
      b = ∑ v ∈ s, a v • v}

def residualGraph (cs : CoxeterSystem M W) (w : W) :
    SimpleGraph (residualSimple cs w) where
  Adj a b := a ≠ b ∧ gram M a.val b.val ≠ 0
  symm := by
    constructor
    intro a b h
    exact ⟨Ne.symm h.1, by simpa only [F16.Glue.geometricForm_comm (M := M) b.val a.val] using h.2⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

def rootFinset [Fintype B] [Finite W] (cs : CoxeterSystem M W) : Finset (Vector B) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  exact (Finset.univ : Finset (W × B)).image fun p => σ cs p.1 (simpleRoot p.2)

def residualComponents [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    Finset (Finset (Vector B)) := by
  classical
  exact (rootFinset cs).powerset.filter fun C =>
    ∃ a : residualSimple cs w, ∀ x : Vector B,
      x ∈ C ↔ ∃ b : residualSimple cs w, b.val = x ∧ (residualGraph cs w).Reachable a b

abbrev ArmVertex (length : Fin 3 → ℕ) := Unit ⊕ (Σ arm : Fin 3, Fin (length arm))

def armAdjacent {length : Fin 3 → ℕ} : ArmVertex length → ArmVertex length → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr b => b.2.val = 0
  | .inr a, .inl _ => a.2.val = 0
  | .inr a, .inr b => a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

def threeOddArms (M : CoxeterMatrix B) (C : Finset (Vector B)) : Prop :=
  ∃ (length : Fin 3 → ℕ) (e : ArmVertex length ≃ {b // b ∈ C}),
    (∀ i, Odd (length i)) ∧
    ∀ a b, armAdjacent a b ↔ e a ≠ e b ∧ gram M (e a).val (e b).val ≠ 0

def actsInComponent (cs : CoxeterSystem M W) (w : W) (C : Finset (Vector B)) : Prop :=
  ∃ g ∈ Subgroup.closure (rootRefl cs '' (C : Set (Vector B))),
    ∀ x ∈ Submodule.span ℝ (C : Set (Vector B)), σ cs w x = σ cs g x

def ambientBranch [Fintype B] (M : CoxeterMatrix B) (C : Finset (Vector B)) (i : B) : Prop := by
  classical
  exact (Finset.univ.filter ((coxeterGraph M).Adj i)).card = 3 ∧
    ∃ b ∈ C, ∃ j, b j ≠ 0 ∧ (coxeterGraph M).Reachable i j

/-- Each pair records one odd branch component and the branch node of its ambient component. -/
def oddBranches [Fintype B] [Finite W] (cs : CoxeterSystem M W) (w : W) :
    Finset (Finset (Vector B) × B) := by
  classical
  exact ((residualComponents cs w) ×ˢ Finset.univ).filter fun p =>
    threeOddArms M p.1 ∧ actsInComponent cs w p.1 ∧ ambientBranch M p.1 p.2

def corr [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : ℚ :=
  ∑ p ∈ oddBranches cs w, if χ.colour p.2 then -2 else 2

def imbalance [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℚ :=
  ((Finset.univ.filter fun i => χ.colour i = true).card : ℚ) -
    ((Finset.univ.filter fun i => χ.colour i = false).card : ℚ)

def d₂ (cs : CoxeterSystem M W) (w : W) : ℚ :=
  Module.finrank ℝ (fixed (σ cs (w * w)))

def eta [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : ℚ :=
  imbalance χ - corr cs χ w

def r [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : ℚ :=
  ((Module.finrank ℝ (fixed (σ cs w)) : ℚ) +
    (Module.finrank ℝ (fixed (-σ cs w)) : ℚ) + imbalance χ - corr cs χ w) / 2

end Definitions

/-- Appendix A.1 and the printed rank identity following Corollary 8.4. -/
def Statement : Prop :=
  (∀ (B W : Type) [Fintype B] [Group W] [Finite W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ χ : Bicolouring cs,
      ∃ (e : DJFace χ ≃o CPFFace cs χ) (e' : DJFace χ ≃o CPFFace cs (opposite χ)),
        (∀ f (hf : f ∈ gammaC χ) w, (e (djFace f hf w)).val = pointsFace χ f w) ∧
        (∀ x, (e' x).val = imageFace negatePoint (e x).val) ∧
        (∀ f (hf : f ∈ gammaC χ) u w,
          (e (djFace f hf (u * w))).val = imageFace (act cs u) (e (djFace f hf w)).val ∧
          (e' (djFace f hf (u * w))).val = imageFace (act cs u) (e' (djFace f hf w)).val)) ∧
  (∀ (B W : Type) [Fintype B] [Group W] [Finite W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W),
    r cs χ w = (d₂ cs w + eta cs χ w) / 2 ∧
    r cs (opposite χ) w = (d₂ cs w - eta cs χ w) / 2 ∧
    r cs χ w + r cs (opposite χ) w = d₂ cs w)

section FixedSpaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem mem_fixed (A : Module.End ℝ V) (x : V) : x ∈ fixed A ↔ A x = x := by
  simp [fixed, LinearMap.mem_ker, sub_eq_zero]

private theorem mem_fixed_neg (A : Module.End ℝ V) (x : V) :
    x ∈ fixed (-A) ↔ A x = -x := by
  rw [mem_fixed, LinearMap.neg_apply]
  constructor <;> intro h <;> simpa only [neg_neg] using congrArg (fun a : V => -a) h

theorem fixed_square (A : Module.End ℝ V) :
    fixed A ⊔ fixed (-A) = fixed (A * A) := by
  apply le_antisymm
  · apply sup_le
    · intro x hx
      have hx' := (mem_fixed A x).1 hx
      apply (mem_fixed (A * A) x).2
      change A (A x) = x
      simp only [hx']
    · intro x hx
      have hx' := (mem_fixed_neg A x).1 hx
      apply (mem_fixed (A * A) x).2
      change A (A x) = x
      calc
        A (A x) = A (-x) := congrArg A hx'
        _ = x := by rw [map_neg, hx', neg_neg]
  · intro x hx
    have hx' : A (A x) = x := (mem_fixed (A * A) x).1 hx
    let y : V := (1 / 2 : ℝ) • (x + A x)
    let z : V := (1 / 2 : ℝ) • (x - A x)
    have hy : y ∈ fixed A := by
      apply (mem_fixed A y).2
      simp only [y, map_smul, map_add, hx', add_comm (A x) x]
    have hz : z ∈ fixed (-A) := by
      apply (mem_fixed_neg A z).2
      simp only [z, map_smul, map_sub, hx', ← smul_neg]
      congr 1
      abel
    exact Submodule.mem_sup.mpr ⟨y, hy, z, hz, by dsimp [y, z]; module⟩

private theorem fixed_inf_neg (A : Module.End ℝ V) :
    fixed A ⊓ fixed (-A) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have ha := (mem_fixed A x).1 hx.1
  have hb := (mem_fixed_neg A x).1 hx.2
  have hzero : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    calc
      x + x = x + -x := congrArg (x + ·) (ha.symm.trans hb)
      _ = 0 := add_neg_cancel x
  have hx0 : x = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  rw [hx0]
  exact Submodule.zero_mem _

theorem finrank_fixed_square [FiniteDimensional ℝ V] (A : Module.End ℝ V) :
    Module.finrank ℝ (fixed (A * A)) =
      Module.finrank ℝ (fixed A) + Module.finrank ℝ (fixed (-A)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fixed A) (fixed (-A))
  rw [fixed_square, fixed_inf_neg, finrank_bot, add_zero] at h
  exact h

end FixedSpaces

section Coxeter

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

omit [Finite W] in
private theorem opposite_prod (b : Bool) :
    (opposite χ).prod b = χ.prod (!b) :=
  F28.SwapXOpt.swap_prod (⟨χ.colour, χ.comm⟩ : F28.Bicolouring cs) b

private theorem corr_opposite (w : W) : corr cs (opposite χ) w = -corr cs χ w := by
  unfold corr
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change (if !χ.colour p.2 then (-2 : ℚ) else 2) =
    -(if χ.colour p.2 then (-2 : ℚ) else 2)
  cases χ.colour p.2 <;> norm_num

omit [Finite W] in
private theorem imbalance_opposite : imbalance (opposite χ) = -imbalance χ := by
  have filter_eq (b : Bool) :
      (Finset.univ.filter fun i => (opposite χ).colour i = b) =
        (Finset.univ.filter fun i => χ.colour i = !b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((!χ.colour i) = b) ↔ χ.colour i = !b
    cases b <;> cases χ.colour i <;> simp
  unfold imbalance
  rw [filter_eq, filter_eq]
  simp only [Bool.not_true, Bool.not_false]
  ring

theorem twoRanks (w : W) :
    r cs χ w = (d₂ cs w + eta cs χ w) / 2 ∧
    r cs (opposite χ) w = (d₂ cs w - eta cs χ w) / 2 ∧
    r cs χ w + r cs (opposite χ) w = d₂ cs w := by
  have h : Module.finrank ℝ (fixed (σ cs (w * w))) =
      Module.finrank ℝ (fixed (σ cs w)) + Module.finrank ℝ (fixed (-σ cs w)) := by
    rw [map_mul]
    exact finrank_fixed_square (σ cs w)
  have hQ : d₂ cs w =
      (Module.finrank ℝ (fixed (σ cs w)) : ℚ) + (Module.finrank ℝ (fixed (-σ cs w)) : ℚ) := by
    unfold d₂
    exact_mod_cast h
  unfold r eta
  rw [corr_opposite, imbalance_opposite, hQ]
  exact ⟨by ring, by ring, by ring⟩

private theorem labelPoint_opposite (b : Vector B) :
    labelPoint (opposite χ) b = -labelPoint χ b := by
  have h : xv (opposite χ) b = -σ cs (χ.prod true * χ.prod false) (xv χ b) :=
    F28.SwapXOpt.swap_xv cs (⟨χ.colour, χ.comm⟩ : F28.Bicolouring cs) b
  unfold labelPoint
  rw [opposite_prod, Bool.not_false, h, map_neg,
    F16.Glue.geometricRepresentation_mul_apply, F39.SxSign.prod_apply_prod_apply]

/-- Pairing with the simple roots gives the signed fundamental-weight coordinates. -/
theorem labelPoint_pairing (b : Vector B) (i : B) :
    2 * gram M (simpleRoot i) (labelPoint χ b) =
      if χ.colour i then b i else -b i := by
  have h : σ cs (χ.prod false) (labelPoint χ b) -
      σ cs (χ.prod true) (labelPoint χ b) = b := by
    unfold labelPoint
    rw [F39.SxSign.prod_apply_prod_apply, ← F16.Glue.geometricRepresentation_mul_apply]
    exact F39.SxSign.xv_spec cs χ b
  have hi := congrArg (fun x : Vector B => x i) h
  change (σ cs (χ.prod false) (labelPoint χ b) -
    σ cs (χ.prod true) (labelPoint χ b)) i = b i at hi
  rw [Finsupp.sub_apply, F48.EdgeAux.prod_apply_coord, F48.EdgeAux.prod_apply_coord] at hi
  cases hc : χ.colour i <;> simp [hc] at hi ⊢ <;> linarith

private theorem mem_gamma_opposite (f : Finset (Vector B)) :
    f ∈ gammaC (opposite χ) ↔ f ∈ gammaC χ := by
  rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
  have h : ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat (opposite χ) a b ↔ Compat χ a b :=
    F49.compat_swap cs χ (opposite χ) (fun _ => rfl)
  constructor <;> rintro ⟨hs, hpair⟩ <;> refine ⟨hs, ?_⟩
  · exact fun a ha b hb hn => (h a (hs ha) b (hs hb)).1 (hpair a ha b hb hn)
  · exact fun a ha b hb hn => (h a (hs ha) b (hs hb)).2 (hpair a ha b hb hn)

private theorem jvProduct_spec (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) :
    f ⊆ aPos cs ∧ F48.absLe cs (F48.jvProd χ f) (χ.prod true * χ.prod false) ∧
      F48.reflLength cs (F48.jvProd χ f) = f.card := by
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  have hC1 : F48.CompatC1 χ := F49.compat_c1 cs χ
  apply (F48.Gamma.mem_gammaJV χ f).1
  rw [F48.gammaJV_eq cs hirr χ hL hC1]
  exact hf

omit [Fintype B] [Finite W] in
private theorem mem_fixed_relative (p c : W) (x : Vector B) :
    x ∈ fixed (σ cs (p⁻¹ * c)) ↔ σ cs p x = σ cs c x := by
  rw [mem_fixed, F16.Glue.geometricRepresentation_mul_apply]
  constructor
  · intro h
    have h' := congrArg (σ cs p) h
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h'
    exact h'.symm
  · intro h
    rw [← h, F16.Glue.geometricRepresentation_inv_apply_apply]

omit [Fintype B] [Finite W] in
private theorem reflectionWord (l : List (Vector B)) (hroot : ∀ a ∈ l, a ∈ roots cs) :
    ∀ t ∈ l.map (rootRefl cs), cs.IsReflection t := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact F48.RootApi.isReflection_rootRefl cs (hroot a ha)

private theorem relative_pairings (l : List (Vector B)) (hroot : ∀ a ∈ l, a ∈ roots cs)
    (habs : F48.absLe cs (l.map (rootRefl cs)).prod (χ.prod true * χ.prod false))
    (hred : F48.reflLength cs (l.map (rootRefl cs)).prod = l.length) :
    l.Pairwise (fun a b => gram M (xv χ a) b = 0) := by
  apply List.pairwise_iff_forall_sublist.mpr
  intro a b hs
  have ha := hroot a (hs.subset (by simp))
  have hb := hroot b (hs.subset (by simp))
  have hlen : F48.reflLength cs (l.map (rootRefl cs)).prod =
      (l.map (rootRefl cs)).length := by simpa using hred
  obtain ⟨h₂, h₂abs⟩ := F48.Subw.subword cs _ _ (reflectionWord cs l hroot) hlen
    (hs.map (rootRefl cs))
  have hlen₂ : F48.reflLength cs (rootRefl cs a * rootRefl cs b) = 2 := by
    simpa using h₂
  have hNC : F48.absLe cs (rootRefl cs a * rootRefl cs b) (χ.prod true * χ.prod false) := by
    simpa using F48.RlApi.absLe_trans cs h₂abs habs
  have hne : b ≠ a := by
    intro h
    rw [h, F48.RootApi.rootRefl_mul_self cs ha, F48.RlApi.reflLength_one] at hlen₂
    omega
  have hneg : b ≠ -a := by
    intro h
    rw [h, F48.RootApi.rootRefl_neg cs ha, F48.RootApi.rootRefl_mul_self cs ha,
      F48.RlApi.reflLength_one] at hlen₂
    omega
  exact (F48.ec cs χ b a hb ha hne hneg).1 hNC

omit [Fintype B] [Finite W] in
private theorem range_list_points (l : List (Vector B)) (f : Finset (Vector B))
    (hmem : ∀ a, a ∈ l ↔ a ∈ f) (point : Vector B → Vector B) :
    (Set.range fun i : Fin l.length => point l[i]) = point '' (f : Set (Vector B)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨l[i], (hmem _).1 (List.getElem_mem i.isLt), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ((hmem a).2 ha)
    exact ⟨⟨i, hi⟩, congrArg point hia⟩

private theorem fixed_relative_product (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) :
    fixed (σ cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) =
      Submodule.span ℝ (xv χ '' (f : Set (Vector B))) := by
  classical
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨hsub, hnc, hred⟩ := jvProduct_spec cs χ hirr hf
  let l := F48.JvList.jvList χ f
  have hmem (a : Vector B) : a ∈ l ↔ a ∈ f := F48.JvList.mem_jvList cs χ hL hsub a
  have hlen : l.length = f.card := F48.JvList.length_jvList cs χ hL hsub
  have hroot : ∀ a ∈ l, a ∈ roots cs :=
    fun a ha => F48.RootApi.mem_roots_of_mem_aPos cs (hsub ((hmem a).1 ha))
  have hprod : F48.jvProd χ f = (l.map (rootRefl cs)).prod :=
    F48.JvList.jvProd_eq cs χ f
  have hpair := relative_pairings cs χ l hroot (hprod ▸ hnc) (by rw [← hprod, hred, hlen])
  have hfix := F48.Bw39.fix_xv cs χ l hroot hpair
  have hle : Submodule.span ℝ (xv χ '' (f : Set (Vector B))) ≤
        fixed (σ cs ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))) := by
    apply Submodule.span_le.mpr
    rintro x ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, mem_fixed_relative, hprod]
    exact hfix b ((hmem b).2 hb)
  have hrange := range_list_points l f hmem (xv χ)
  have hdim := finrank_span_eq_card (F48.Bw39.linearIndependent_xv cs χ l hroot hpair)
  rw [hrange, Fintype.card_fin, hlen] at hdim
  have hcoxdim := (F48.ncc cs χ).1
  have hq := F48.RlApi.reflLength_add_finrank_ker cs
    ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false))
  change _ + Module.finrank ℝ (fixed (σ cs
    ((F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)))) = _ at hq
  unfold F48.absLe at hnc
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  omega

private theorem fixed_prefix_sup (p : W)
    (hp : F48.absLe cs p (χ.prod true * χ.prod false)) :
    fixed (σ cs p) ⊔ fixed (σ cs (p⁻¹ * (χ.prod true * χ.prod false))) = ⊤ := by
  have hinf : fixed (σ cs p) ⊓ fixed (σ cs (p⁻¹ * (χ.prod true * χ.prod false))) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h1 := (mem_fixed (σ cs p) x).1 hx.1
    have h2 := (mem_fixed_relative cs p (χ.prod true * χ.prod false) x).1 hx.2
    rw [F16.Glue.lemma0_fix cs χ x (h2.symm.trans h1)]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (fixed (σ cs p))
    (fixed (σ cs (p⁻¹ * (χ.prod true * χ.prod false))))
  rw [hinf, finrank_bot, add_zero] at h
  have hp₁ := F48.RlApi.reflLength_add_finrank_ker cs p
  have hp₂ := F48.RlApi.reflLength_add_finrank_ker cs (p⁻¹ * (χ.prod true * χ.prod false))
  change _ + Module.finrank ℝ (fixed (σ cs p)) = _ at hp₁
  change _ + Module.finrank ℝ (fixed (σ cs (p⁻¹ * (χ.prod true * χ.prod false)))) = _ at hp₂
  have hn := (F48.ncc cs χ).1
  unfold F48.absLe at hp
  apply Submodule.eq_top_of_finrank_eq
  rw [h, Module.finrank_finsupp_self]
  omega

/-- The decreasing-level word gives the unique reduced noncrossing product of the roots in the face. -/
theorem djProduct_independent (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) (l : List (Vector B)) (hl : l.Perm (F48.JvList.jvList χ f))
    (habs : F48.absLe cs (l.map (rootRefl cs)).prod (χ.prod true * χ.prod false))
    (hred : F48.reflLength cs (l.map (rootRefl cs)).prod = l.length) :
    (l.map (rootRefl cs)).prod = F48.jvProd χ f := by
  let c := χ.prod true * χ.prod false
  let p := F48.jvProd χ f
  let lp := F48.JvList.jvList χ f
  have hL : F48.LevelsL1 χ := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨hsub, hpnc, hpred⟩ := jvProduct_spec cs χ hirr hf
  have hmem (a : Vector B) : a ∈ lp ↔ a ∈ f := F48.JvList.mem_jvList cs χ hL hsub a
  have hroot (a : Vector B) (ha : a ∈ lp) : a ∈ roots cs :=
    F48.RootApi.mem_roots_of_mem_aPos cs (hsub ((hmem a).1 ha))
  have hlroot (a : Vector B) (ha : a ∈ l) : a ∈ roots cs := hroot a (hl.mem_iff.1 ha)
  have hprod : (lp.map (rootRefl cs)).prod = p := (F48.JvList.jvProd_eq cs χ f).symm
  have hplen : F48.reflLength cs (lp.map (rootRefl cs)).prod =
      (lp.map (rootRefl cs)).length := by
    rw [hprod, List.length_map]
    exact hpred.trans (F48.JvList.length_jvList cs χ hL hsub).symm
  have hon_fixed (x : Vector B) (hx : x ∈ fixed (σ cs p)) :
      σ cs (l.map (rootRefl cs)).prod x = x := by
    apply F48.Bw39.prod_fix_of_perp cs l hlroot x
    intro a ha
    have hap : a ∈ lp := hl.mem_iff.1 ha
    have hs : [a].Sublist lp := List.singleton_sublist.2 hap
    have hT := (F48.Subw.subword cs _ _ (reflectionWord cs lp hroot) hplen
      (hs.map (rootRefl cs))).2
    have haN : F48.absLe cs (rootRefl cs a) p := by simpa [hprod] using hT
    have hmove := (F48.Ao2.ao2 cs a (hroot a hap) p).1 haN
    exact (F48.Ao2.mem_range_iff_perp cs p a).1 hmove x ((mem_fixed _ _).1 hx)
  have hon_relative (x : Vector B) (hx : x ∈ fixed (σ cs (p⁻¹ * c))) :
      σ cs (l.map (rootRefl cs)).prod x = σ cs c x := by
    have hx' : x ∈ Submodule.span ℝ (xv χ '' (f : Set (Vector B))) := by
      rw [← fixed_relative_product cs χ hirr hf]
      exact hx
    rw [← range_list_points l f (fun a => hl.mem_iff.trans (hmem a)) (xv χ)] at hx'
    exact F48.Bw39.fix_of_pairwise cs χ l hlroot (relative_pairings cs χ l hlroot habs hred) x hx'
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  have hx : x ∈ fixed (σ cs p) ⊔ fixed (σ cs (p⁻¹ * c)) := by
    rw [fixed_prefix_sup cs χ p hpnc]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  change σ cs (l.map (rootRefl cs)).prod (y + z) = σ cs p (y + z)
  calc
    _ = y + σ cs c z := by rw [map_add, hon_fixed y hy, hon_relative z hz]
    _ = _ := by rw [map_add, (mem_fixed (σ cs p) y).1 hy, (mem_fixed_relative cs p c z).1 hz]

omit [Fintype B] [Finite W] in
private theorem fixed_inverse_conjugate (g q : W) :
    fixed (σ cs (g * q⁻¹ * g⁻¹)) = (fixed (σ cs q)).map (σ cs g) := by
  have hact (x : Vector B) : σ cs (g * q⁻¹ * g⁻¹) (σ cs g x) =
      σ cs g (σ cs q⁻¹ x) := by
    simp only [← F16.Glue.geometricRepresentation_mul_apply]
    rw [show g * q⁻¹ * g⁻¹ * g = g * q⁻¹ by group]
  have hinv (x : Vector B) : σ cs q⁻¹ x = x ↔ σ cs q x = x := by
    constructor
    · intro h
      have hx := F16.Glue.geometricRepresentation_apply_inv_apply cs q x
      rwa [h] at hx
    · intro h
      have hx := F16.Glue.geometricRepresentation_inv_apply_apply cs q x
      rwa [h] at hx
  ext v
  constructor
  · intro hv
    let x := σ cs g⁻¹ v
    have hx : σ cs g x = v := F16.Glue.geometricRepresentation_apply_inv_apply cs g v
    refine Submodule.mem_map.2 ⟨x, (mem_fixed _ _).2 ((hinv x).1 ?_), hx⟩
    apply F16.Glue.geometricRepresentation_apply_injective cs g
    rw [← hact, hx]
    exact (mem_fixed _ _).1 hv
  · intro hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hv
    apply (mem_fixed _ _).2
    rw [hact, (hinv x).2 ((mem_fixed _ _).1 hx)]

private theorem fixed_fbar (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) :
    fixed (σ cs (fbar χ f)) = Submodule.span ℝ (labelPoint χ '' (f : Set (Vector B))) := by
  let q := (F48.jvProd χ f)⁻¹ * (χ.prod true * χ.prod false)
  have inv_prod (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := by
    calc
      (χ.prod b)⁻¹ = (χ.prod b)⁻¹ * (χ.prod b * χ.prod b) := by
        rw [F39.SxSign.prod_mul_self, mul_one]
      _ = χ.prod b := by group
  have hbar : fbar χ f = χ.prod false * q⁻¹ * (χ.prod false)⁻¹ := by
    unfold fbar q
    simp only [mul_inv_rev, inv_inv]
    rw [show χ.prod false * ((χ.prod false)⁻¹ * (χ.prod true)⁻¹ * F48.jvProd χ f) =
      (χ.prod true)⁻¹ * F48.jvProd χ f by group]
    rw [inv_prod true, inv_prod false]
  rw [hbar, fixed_inverse_conjugate cs, fixed_relative_product cs χ hirr hf,
    Submodule.map_span, Set.image_image]
  rfl

private theorem mem_fbarSubgroup (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) (u : W) :
    u ∈ fbarSubgroup χ f ↔ ∀ b ∈ f, σ cs u (labelPoint χ b) = labelPoint χ b := by
  change (∀ x ∈ fixed (σ cs (fbar χ f)), σ cs u x = x) ↔ _
  rw [fixed_fbar cs χ hirr hf]
  constructor
  · intro h b hb
    exact h _ (Submodule.subset_span ⟨b, hb, rfl⟩)
  · intro h
    have hle : Submodule.span ℝ (labelPoint χ '' (f : Set (Vector B))) ≤ fixed (σ cs u) := by
      apply Submodule.span_le.mpr
      rintro x ⟨b, hb, rfl⟩
      exact (mem_fixed _ _).2 (h b hb)
    exact fun x hx => (mem_fixed _ _).1 (hle hx)

private theorem mem_leftCoset (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) (w u : W) :
    u ∈ leftCoset (fbarSubgroup χ f) w ↔
      ∀ b ∈ f, σ cs u (labelPoint χ b) = σ cs w (labelPoint χ b) := by
  change w⁻¹ * u ∈ fbarSubgroup χ f ↔ _
  rw [mem_fbarSubgroup cs χ hirr hf]
  constructor
  · intro h b hb
    have ht := congrArg (σ cs w) (h b hb)
    rw [← F16.Glue.geometricRepresentation_mul_apply,
      show w * (w⁻¹ * u) = u by group] at ht
    exact ht
  · intro h b hb
    rw [F16.Glue.geometricRepresentation_mul_apply, h b hb]
    exact F16.Glue.geometricRepresentation_inv_apply_apply cs _ _

omit [Finite W] in
private theorem pointsFace_subset {f f' : Finset (Vector B)} {w w' : W} :
    pointsFace χ f w ⊆ pointsFace χ f' w' ↔
      f ⊆ f' ∧ ∀ b ∈ f, σ cs w (labelPoint χ b) = σ cs w' (labelPoint χ b) := by
  classical
  unfold pointsFace
  constructor
  · intro h
    have claim (b : Vector B) (hb : b ∈ f) :
        b ∈ f' ∧ σ cs w (labelPoint χ b) = σ cs w' (labelPoint χ b) := by
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (h (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
      have hab : a = b := congrArg CPFVtx.root he
      subst a
      exact ⟨ha, (congrArg CPFVtx.pt he).symm⟩
    exact ⟨fun b hb => (claim b hb).1, fun b hb => (claim b hb).2⟩
  · rintro ⟨hsub, h⟩ v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨b, hsub hb, by rw [h b hb]⟩

private theorem mem_cpf_points (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ w : W, s = pointsFace χ f w := by
  classical
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, w, hw⟩
    refine ⟨f, hf, w * χ.prod false, ?_⟩
    ext v
    rw [hw v]
    simp only [pointsFace, Finset.mem_image, labelPoint, F16.Glue.geometricRepresentation_mul_apply,
      F39.SxSign.prod_apply_prod_apply]
  · rintro ⟨f, hf, w, rfl⟩
    refine ⟨f, hf, w * χ.prod false, fun v => ?_⟩
    simp only [pointsFace, Finset.mem_image, labelPoint, F16.Glue.geometricRepresentation_mul_apply]

private theorem dj_order (hirr : IsIrreducible M) {f f' : Finset (Vector B)}
    (hf : f ∈ gammaC χ) (hf' : f' ∈ gammaC χ) (w w' : W) :
    djFace f hf w ≤ djFace f' hf' w' ↔ pointsFace χ f w ⊆ pointsFace χ f' w' := by
  change (f ⊆ f' ∧ leftCoset (fbarSubgroup χ f') w' ⊆ leftCoset (fbarSubgroup χ f) w) ↔ _
  rw [pointsFace_subset cs χ]
  constructor
  · rintro ⟨hsub, hcoset⟩
    have hw' : w' ∈ leftCoset (fbarSubgroup χ f') w' := by
      change w'⁻¹ * w' ∈ fbarSubgroup χ f'
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    exact ⟨hsub, fun b hb => ((mem_leftCoset cs χ hirr hf w w').1 (hcoset hw') b hb).symm⟩
  · rintro ⟨hsub, hpoints⟩
    refine ⟨hsub, fun u hu => (mem_leftCoset cs χ hirr hf w u).2 ?_⟩
    exact fun b hb => ((mem_leftCoset cs χ hirr hf' w' u).1 hu b (hsub hb)).trans (hpoints b hb).symm

private def representative (x : DJFace χ) : W := Classical.choose x.property.2

private theorem djFace_representative (x : DJFace χ) :
    djFace x.val.1 x.property.1 (representative cs χ x) = x := by
  apply Subtype.ext
  exact Prod.ext rfl (Classical.choose_spec x.property.2).symm

private def toCPF (x : DJFace χ) : CPFFace cs χ :=
  ⟨pointsFace χ x.val.1 (representative cs χ x),
    (mem_cpf_points cs χ _).2 ⟨x.val.1, x.property.1, representative cs χ x, rfl⟩⟩

private theorem toCPF_le (hirr : IsIrreducible M) (x y : DJFace χ) :
    toCPF cs χ x ≤ toCPF cs χ y ↔ x ≤ y := by
  change pointsFace χ x.val.1 (representative cs χ x) ⊆
    pointsFace χ y.val.1 (representative cs χ y) ↔ x ≤ y
  rw [← dj_order cs χ hirr x.property.1 y.property.1,
    djFace_representative cs χ, djFace_representative cs χ]

private theorem toCPF_djFace (hirr : IsIrreducible M) {f : Finset (Vector B)}
    (hf : f ∈ gammaC χ) (w : W) : (toCPF cs χ (djFace f hf w)).val = pointsFace χ f w := by
  let x := djFace f hf w
  have hx : djFace f hf (representative cs χ x) = djFace f hf w := djFace_representative cs χ x
  apply Finset.Subset.antisymm
  · exact (dj_order cs χ hirr hf hf _ _).1 hx.le
  · exact (dj_order cs χ hirr hf hf _ _).1 hx.ge

private def cpfIso (hirr : IsIrreducible M) : DJFace χ ≃o CPFFace cs χ := by
  have hinj : Function.Injective (toCPF cs χ) := by
    intro x y h
    exact le_antisymm ((toCPF_le cs χ hirr x y).1 h.le) ((toCPF_le cs χ hirr y x).1 h.ge)
  have hsurj : Function.Surjective (toCPF cs χ) := by
    intro y
    obtain ⟨f, hf, w, hw⟩ := (mem_cpf_points cs χ y.val).1 y.property
    exact ⟨djFace f hf w, Subtype.ext ((toCPF_djFace cs χ hirr hf w).trans hw.symm)⟩
  exact { Equiv.ofBijective (toCPF cs χ) ⟨hinj, hsurj⟩ with
    map_rel_iff' := fun {x y} => toCPF_le cs χ hirr x y }

omit [Finite W] in
private theorem pointsFace_mul (f : Finset (Vector B)) (u w : W) :
    pointsFace χ f (u * w) = imageFace (act cs u) (pointsFace χ f w) := by
  classical
  simp only [pointsFace, imageFace, Finset.image_image, Function.comp_def, act,
    F16.Glue.geometricRepresentation_mul_apply]

private theorem pointsFace_negate (f : Finset (Vector B)) (w : W) :
    pointsFace (opposite χ) f w = imageFace negatePoint (pointsFace χ f w) := by
  classical
  simp only [pointsFace, imageFace, Finset.image_image, Function.comp_def, negatePoint,
    labelPoint_opposite, map_neg]

omit [Fintype B] in
private theorem negatePoint_twice (v : CPFVtx B) : negatePoint (negatePoint v) = v := by
  cases v
  simp [negatePoint]

omit [Fintype B] in
private theorem image_negate_twice (s : Finset (CPFVtx B)) :
    imageFace negatePoint (imageFace negatePoint s) = s := by
  classical
  simp [imageFace, Finset.image_image, Function.comp_def, negatePoint_twice]

private def signIso : CPFFace cs χ ≃o CPFFace cs (opposite χ) := by
  classical
  let signTo (s : CPFFace cs χ) : CPFFace cs (opposite χ) := by
    refine ⟨imageFace negatePoint s.val, ?_⟩
    obtain ⟨f, hf, w, hw⟩ := (mem_cpf_points cs χ s.val).1 s.property
    exact (mem_cpf_points cs (opposite χ) _).2
      ⟨f, (mem_gamma_opposite cs χ f).2 hf, w, by rw [hw, pointsFace_negate]⟩
  let signFrom (s : CPFFace cs (opposite χ)) : CPFFace cs χ := by
    refine ⟨imageFace negatePoint s.val, ?_⟩
    obtain ⟨f, hf, w, hw⟩ := (mem_cpf_points cs (opposite χ) s.val).1 s.property
    exact (mem_cpf_points cs χ _).2
      ⟨f, (mem_gamma_opposite cs χ f).1 hf, w, by rw [hw, pointsFace_negate, image_negate_twice]⟩
  exact {
    toFun := signTo
    invFun := signFrom
    left_inv := fun s => Subtype.ext (image_negate_twice s.val)
    right_inv := fun s => Subtype.ext (image_negate_twice s.val)
    map_rel_iff' := by
      intro s t
      change imageFace negatePoint s.val ⊆ imageFace negatePoint t.val ↔ s.val ⊆ t.val
      constructor
      · intro h
        have hh := Finset.image_subset_image (f := negatePoint) h
        change imageFace negatePoint (imageFace negatePoint s.val) ⊆
          imageFace negatePoint (imageFace negatePoint t.val) at hh
        simpa only [image_negate_twice] using hh
      · exact Finset.image_subset_image }

end Coxeter

theorem printed : Statement := by
  classical
  constructor
  · intro B W _ _ _ M cs hirr χ
    let e := cpfIso cs χ hirr
    let e' := e.trans (signIso cs χ)
    have he (f : Finset (Vector B)) (hf : f ∈ gammaC χ) (w : W) :
        (e (djFace f hf w)).val = pointsFace χ f w := toCPF_djFace cs χ hirr hf w
    have he' (f : Finset (Vector B)) (hf : f ∈ gammaC χ) (w : W) :
        (e' (djFace f hf w)).val = pointsFace (opposite χ) f w := by
      change imageFace negatePoint (e (djFace f hf w)).val = _
      rw [he, pointsFace_negate]
    exact ⟨e, e', he, fun x => rfl, fun f hf u w =>
      ⟨by rw [he, he, pointsFace_mul], by rw [he', he', pointsFace_mul]⟩⟩
  · intro B W _ _ _ M cs χ w
    exact twoRanks cs χ w

end

end Printed
