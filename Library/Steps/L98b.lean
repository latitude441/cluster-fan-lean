/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.L93marks2
public import Library.Steps.L98sec
public import Library.Base013.Para
public import Library.Base009.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace L98C
open F1 F16 L93Core L93Glue Polynomial
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot
local notation "Λ" => P2FCS.YU cs

/-- The standard character of `ZMod t`. -/
noncomputable abbrev ψ (t : ℕ) [NeZero t] : AddChar (ZMod t) ℂ := ZMod.stdAddChar

theorem char_sum {A : Type*} [AddCommMonoid A] (χ : AddChar A ℂ) (S : Finset B) (f : B → A) : χ (∑ i ∈ S, f i) = ∏ i ∈ S, χ (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **The weight condition**: a coefficient of a conjugate of `c` that is divisible by `t` is zero. It holds when all these coefficients are smaller than `t`. -/
def Wt (cs : CoxeterSystem M W) (s : B → ℝ) (t : ℕ) (c : B → ℤ) : Prop :=
  ∀ (w : W) (d : B → ℤ), sv s d = F16.CoxeterSystem.geometricRepresentation cs w (sv s c) → ∀ i, (t : ℤ) ∣ d i → d i = 0

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) (t : ℕ)

include m in
/-- `c` vanishes on a standard flat when its coefficients on the free nodes are zero. -/
theorem perp_std (J : Finset B) (d : B → ℤ) : (∀ x ∈ Λ J, Bf (sv s d) x = 0) ↔ ∀ i ∈ J, d i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨p, hp⟩ := HXP2CFACEAux.exists_dual cs (fun k => if k = i then 1 else 0)
    have hpJ : p ∈ Λ J := by
      rw [HXP2CFACEAux.mem_YU]
      intro k hk
      rw [hp, ite_eq_right (fun hc => hk (by rw [hc]; exact hi))]
    have h3 := h p hpJ
    rw [sv, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i] at h3
    · rw [map_smul, LinearMap.smul_apply, hp, ite_eq_left rfl, smul_eq_mul, mul_one] at h3
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact_mod_cast h5
      · exact absurd h5 (m.pos i).ne'
    · intro k _ hk
      rw [map_smul, LinearMap.smul_apply, hp, ite_eq_right hk, smul_zero]
    · simp
  · intro h x hx
    rw [sv, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    by_cases hi : i ∈ J
    · rw [h i hi]; simp
    · rw [(HXP2CFACEAux.mem_YU cs J x).mp hx i hi, smul_zero]

include m in
theorem std_set [NeZero t] (J : Finset B) :
    (Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ (Λ J), zv t y β = 0)) =
      Fintype.piFinset (fun i => if i ∈ J then (Finset.univ : Finset (ZMod t)) else {0}) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h i
    by_cases hi : i ∈ J
    · simp [hi]
    · have h2 := h (Pi.single i 1) ⟨Φ.simple_mem i, fun x hx => by
        rw [sv_single, map_smul, LinearMap.smul_apply, (HXP2CFACEAux.mem_YU cs J x).mp hx i hi, smul_zero]⟩
      rw [zv_single] at h2
      simp [hi, h2]
  · rintro h β ⟨_, hβ⟩
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ J
    · rw [(perp_std m J β).mp hβ i hi, Int.cast_zero, zero_mul]
    · have := h i
      simp only [hi, ite_false, Finset.mem_singleton] at this
      rw [this, mul_zero]

include m in
/-- The character sum over a standard flat. -/
theorem char_std [NeZero t] (J : Finset B) (d : B → ℤ) (hd : ∀ i, (t : ℤ) ∣ d i → d i = 0) :
    ∑ y ∈ Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ (Λ J), zv t y β = 0), ψ t (zv t y d) =
      if (∀ x ∈ Λ J, Bf (sv s d) x = 0) then (t : ℂ) ^ J.card else 0 := by
  have h1 : ∀ y : B → ZMod t, ψ t (zv t y d) = ∏ i, ψ t (y i * (d i : ZMod t)) := by
    intro y
    unfold zv
    rw [char_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  simp only [h1]
  rw [std_set m t J, ← Finset.prod_univ_sum (fun i => if i ∈ J then (Finset.univ : Finset (ZMod t)) else {0}) (fun i x => ψ t (x * (d i : ZMod t)))]
  have h2 : ∀ i, (∑ x ∈ (if i ∈ J then (Finset.univ : Finset (ZMod t)) else {0}), ψ t (x * (d i : ZMod t))) =
      if i ∈ J then (if d i = 0 then (t : ℂ) else 0) else 1 := by
    intro i
    by_cases hi : i ∈ J
    · simp only [hi, ite_true]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar t), ZMod.card]
      have h3 : (d i : ZMod t) = 0 ↔ d i = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨hd i, fun h => by rw [h]; exact dvd_zero _⟩
      simp only [h3]
      split_ifs <;> simp
    · simp [hi]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [perp_std m J d]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun i hi => ite_eq_left (h i hi)), Finset.prod_const]
  · push Not at h
    obtain ⟨i, hi, h4⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right h4)

include m in
/-- **The character sum over a flat.** -/
theorem char_flat [NeZero t] {Z : 𝒮} (hZ : P2T1.IsFlat cs Z) {c : B → ℤ} (hc : Wt cs s t c) :
    ∑ y ∈ Finset.univ.filter (fun y : B → ZMod t => ∀ β ∈ KZ M s Φ Z, zv t y β = 0), ψ t (zv t y c) =
      if (∀ x ∈ Z, Bf (sv s c) x = 0) then (t : ℂ) ^ Module.finrank ℝ Z else 0 := by
  obtain ⟨J, g, rfl⟩ := HXP53AAux.flat_is_translated_face cs hZ
  choose A hA using m.act
  let act (w : W) (d : B → ℤ) : B → ℤ := ∑ i, d i • A w i
  have svsum : ∀ (d : B → ℤ) (C : B → B → ℤ), sv s (∑ i, d i • C i) = ∑ i, (d i : ℝ) • sv s (C i) := by
    intro d C
    ext j
    have h := map_sum (Finsupp.lapply (R := ℝ) (M := ℝ) j) (fun i => (d i : ℝ) • sv s (C i)) Finset.univ
    change (∑ i, (d i : ℝ) • sv s (C i)) j = ∑ i, ((d i : ℝ) • sv s (C i)) j at h
    rw [h, sv_apply]
    simp only [Finsupp.smul_apply, sv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hact : ∀ w d, sv s (act w d) = σ w (sv s d) := by
    intro w d
    simp only [act]
    rw [svsum, sv, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hA, map_smul, map_smul, smul_smul]
  have hinv : ∀ w d, act w (act w⁻¹ d) = d := by
    intro w d
    apply sv_inj m.pos
    rw [hact, hact, F16.Glue.geometricRepresentation_apply_inv_apply]
  have hinv' : ∀ w d, act w⁻¹ (act w d) = d := by
    intro w d
    apply sv_inj m.pos
    rw [hact, hact, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hroot : ∀ w, ∀ β ∈ Φ.R, act w β ∈ Φ.R := by
    intro w β hβ
    obtain ⟨v, i, h⟩ := (m.mem β).mp hβ
    exact (m.mem _).mpr ⟨w * v, i, by rw [hact, h, map_smul, F16.Glue.geometricRepresentation_mul_apply]⟩
  let tw (w : W) (y : B → ZMod t) : B → ZMod t := fun i => zv t y (A w i)
  have htw : ∀ w y d, zv t (tw w y) d = zv t y (act w d) := fun w y d => (zv_sum t y d (A w)).symm
  have hA1 : ∀ w i, A w i = act w (Pi.single i 1) := by
    intro w i
    apply sv_inj m.pos
    rw [hact, hA, sv_single]
  have htwinv : ∀ w y, tw w⁻¹ (tw w y) = y := by
    intro w y
    funext i
    change zv t (tw w y) (A w⁻¹ i) = y i
    rw [htw, hA1, hinv, zv_single]
  have htwinv' : ∀ w y, tw w (tw w⁻¹ y) = y := by
    intro w y
    funext i
    change zv t (tw w⁻¹ y) (A w i) = y i
    rw [htw, hA1, hinv', zv_single]
  have hK : ∀ β, β ∈ KZ M s Φ (Λ J) → act g β ∈ KZ M s Φ ((Λ J).map (σ g)) := by
    rintro β ⟨h1, h2⟩
    refine ⟨hroot g β h1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hact, F16.Glue.geometricForm_geometricRepresentation]
    exact h2 x hx
  have hK' : ∀ β, β ∈ KZ M s Φ ((Λ J).map (σ g)) → act g⁻¹ β ∈ KZ M s Φ (Λ J) := by
    rintro β ⟨h1, h2⟩
    refine ⟨hroot _ β h1, fun x hx => ?_⟩
    rw [hact, ← F16.Glue.geometricForm_geometricRepresentation cs g, F16.Glue.geometricRepresentation_apply_inv_apply]
    exact h2 _ ⟨x, hx, rfl⟩
  have hdim : Module.finrank ℝ ((Λ J).map (σ g)) = J.card := by
    have h1 : Function.Injective (σ g) := F16.Glue.geometricRepresentation_apply_injective cs g
    rw [← (Submodule.equivMapOfInjective (σ g) h1 (Λ J)).finrank_eq]
    exact P2DIMYU.unitProof_P2DIMYU B W M cs J
  have hperp : (∀ x ∈ (Λ J).map (σ g), Bf (sv s c) x = 0) ↔ ∀ x ∈ Λ J, Bf (sv s (act g⁻¹ c)) x = 0 := by
    constructor
    · intro h x hx
      rw [hact, ← F16.Glue.geometricForm_geometricRepresentation cs g, F16.Glue.geometricRepresentation_apply_inv_apply]
      exact h _ ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 := h x hx
      rwa [hact, ← F16.Glue.geometricForm_geometricRepresentation cs g, F16.Glue.geometricRepresentation_apply_inv_apply] at h1
  rw [hdim]
  simp only [hperp]
  rw [← char_std m t J (act g⁻¹ c) (hc g⁻¹ _ (hact g⁻¹ c))]
  refine Finset.sum_nbij' (tw g) (tw g⁻¹) ?_ ?_ (fun y _ => htwinv g y) (fun y _ => htwinv' g y) ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro β hβ
    rw [htw]; exact hy _ (hK β hβ)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro β hβ
    rw [htw]; exact hy _ (hK' β hβ)
  · intro y _
    rw [htw, hinv]

/-- Inclusion and exclusion with weights, for one point. -/
theorem incl_excl {ι R : Type*} [DecidableEq ι] [CommRing R] (I : Finset ι) (p : ι → Prop) (g : R) :
    ∑ S ∈ I.powerset, (-1 : R) ^ S.card * (if ∀ r ∈ S, p r then g else 0) = if ∀ r ∈ I, ¬ p r then g else 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∀ S ∈ I.powerset, (-1 : R) ^ (insert a S).card * (if ∀ r ∈ insert a S, p r then g else 0) =
        -(if p a then (-1 : R) ^ S.card * (if ∀ r ∈ S, p r then g else 0) else 0) := by
      intro S hS
      have h2 : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem h2, pow_succ]
      simp only [Finset.forall_mem_insert]
      by_cases h3 : p a
      · simp only [h3, true_and, ite_true]; ring
      · simp [h3]
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ih]
    simp only [Finset.forall_mem_insert]
    by_cases h3 : p a
    · simp only [h3, ite_true, not_true, false_and, ite_false]
      rw [ih]; ring
    · simp [h3]

theorem flat_inf {X : 𝒮} (hX : P2T1.IsFlat cs X) {S : Finset W} (hS : ∀ r ∈ S, cs.IsReflection r) :
    P2T1.IsFlat cs (X ⊓ S.inf (PRINTBR.fixSp cs)) := by
  obtain ⟨A, hA, rfl⟩ := hX
  refine ⟨A ∪ S, fun r hr => ?_, ?_⟩
  · rcases Finset.mem_union.mp hr with h | h
    · exact hA r h
    · exact hS r h
  · rw [Finset.inf_eq_iInf]
    exact (Finset.iInf_union (f := PRINTBR.fixSp cs)).symm

section main
variable {mk : B → ℕ}

/-- The points of the flat `X` modulo `t` that lie on no mirror of `I`. -/
noncomputable def pts (cs : CoxeterSystem M W) (s : B → ℝ) (Φ : Datum B) (t : ℕ) [NeZero t] (I : Finset W) (X : 𝒮) : Finset (B → ZMod t) :=
  Finset.univ.filter fun y => mf cs s Φ t y ≤ X ∧ ∀ r ∈ I, ¬ mf cs s Φ t y ≤ PRINTBR.fixSp cs r

include m in
/-- **The part of `chi` on the flats in the plane of `c` is a character sum over the points.** -/
theorem whIn_eval [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) {c : B → ℤ} (hc : Wt cs s t c) :
    (((L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (Bf (sv s c)))).eval (t : ℤ) : ℤ) : ℂ) =
      ∑ y ∈ pts cs s Φ t I X, ψ t (zv t y c) := by
  have h1 : ∀ S ∈ I.powerset, (∑ y : B → ZMod t, if mf cs s Φ t y ≤ X ∧ ∀ r ∈ S, mf cs s Φ t y ≤ PRINTBR.fixSp cs r then ψ t (zv t y c) else 0) =
      if X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (Bf (sv s c)) then (t : ℂ) ^ Module.finrank ℝ (X ⊓ S.inf (PRINTBR.fixSp cs) : 𝒮) else 0 := by
    intro S hS
    have hf := flat_inf hX (fun r hr => hI r (Finset.mem_powerset.mp hS hr))
    have h2 := char_flat m t hf hc
    rw [Finset.sum_filter] at h2
    have h3 : (∀ x ∈ (X ⊓ S.inf (PRINTBR.fixSp cs) : 𝒮), Bf (sv s c) x = 0) ↔ X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (Bf (sv s c)) := Iff.rfl
    simp only [h3] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h4 : (mf cs s Φ t y ≤ X ∧ ∀ r ∈ S, mf cs s Φ t y ≤ PRINTBR.fixSp cs r) ↔ ∀ β ∈ KZ M s Φ (X ⊓ S.inf (PRINTBR.fixSp cs)), zv t y β = 0 := by
      rw [← mf_le m t hm hmp hmax hco y hf, le_inf_iff, Finset.le_inf_iff]
    simp only [h4]
  unfold L98.whIn pts
  rw [Finset.sum_filter, eval_finsetSum, Int.cast_sum, Finset.sum_filter]
  have h5 : ∀ S ∈ I.powerset, (((if X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (Bf (sv s c)) then
      (-1) ^ S.card * Polynomial.X ^ Module.finrank ℝ (X ⊓ S.inf (PRINTBR.fixSp cs) : 𝒮) else 0 : ℤ[X]).eval (t : ℤ) : ℤ) : ℂ) =
      (-1) ^ S.card * ∑ y : B → ZMod t, if mf cs s Φ t y ≤ X ∧ ∀ r ∈ S, mf cs s Φ t y ≤ PRINTBR.fixSp cs r then ψ t (zv t y c) else 0 := by
    intro S hS
    rw [h1 S hS]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h5]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : mf cs s Φ t y ≤ X
  · have h6 := incl_excl I (fun r => mf cs s Φ t y ≤ PRINTBR.fixSp cs r) (ψ t (zv t y c))
    simp only [hy, true_and]
    generalize ψ t (zv t y c) = g at h6 ⊢
    generalize mf cs s Φ t y = F at h6 ⊢
    convert h6
  · simp [hy]

theorem wt_zero (hs : ∀ i, 0 < s i) (t : ℕ) : Wt cs s t 0 := by
  intro w d hd i _
  have h1 : sv s (0 : B → ℤ) = 0 := by ext j; rw [sv_apply]; simp
  rw [h1, map_zero, ← h1] at hd
  rw [sv_inj hs hd]; rfl

include m in
/-- The value of `chi` is the number of the points (the case `c = 0`). -/
theorem wh_eval [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) :
    (L98.wh (PRINTBR.fixSp cs) I X).eval (t : ℤ) = (pts cs s Φ t I X).card := by
  have h1 := whIn_eval m t hm hmp hmax hco hX hI (wt_zero (cs := cs) m.pos t)
  have h2 : sv s (0 : B → ℤ) = 0 := by ext j; rw [sv_apply]; simp
  have h3 : L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (Bf (sv s 0))) = L98.wh (PRINTBR.fixSp cs) I X := by
    unfold L98.whIn L98.wh
    rw [h2, map_zero, LinearMap.ker_zero, Finset.filter_true_of_mem (fun _ _ => le_top)]
  rw [h3] at h1
  have h4 : ∀ y : B → ZMod t, zv t y 0 = 0 := fun y => by unfold zv; simp
  simp only [h4, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

include m in
/-- **A zero of `chi` that is prime to the marks and beyond the weights is a zero of the part in the plane.** -/
theorem whIn_zero [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) {c : B → ℤ} (hc : Wt cs s t c)
    (h0 : (L98.wh (PRINTBR.fixSp cs) I X).eval (t : ℤ) = 0) :
    (L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (Bf (sv s c)))).eval (t : ℤ) = 0 := by
  rw [wh_eval m t hm hmp hmax hco hX hI] at h0
  have h1 : pts cs s Φ t I X = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast h0)
  have h2 := whIn_eval m t hm hmp hmax hco hX hI hc
  rw [h1, Finset.sum_empty] at h2
  exact_mod_cast h2

include m in
/-- **The new zero.** The same `t` is a zero of `chi` of the section by the plane of `c`. -/
theorem section_zero [NeZero t] (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i)
    (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) (hco : ∀ i, Nat.Coprime t (mk i)) {X : 𝒮} (hX : P2T1.IsFlat cs X)
    {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) {c : B → ℤ} (hc : Wt cs s t c)
    (h0 : (L98.wh (PRINTBR.fixSp cs) I X).eval (t : ℤ) = 0) :
    (L98.wh (PRINTBR.fixSp cs) I (X ⊓ LinearMap.ker (Bf (sv s c)))).eval (t : ℤ) = 0 := by
  have h1 := congrArg (Polynomial.eval (t : ℤ)) (L98.section_identity (PRINTBR.fixSp cs) I X (Bf (sv s c)))
  rw [eval_mul, eval_add, eval_mul, h0, whIn_zero m t hm hmp hmax hco hX hI hc h0, mul_zero, add_zero, eval_X] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast NeZero.ne t)

end main
end L98C

namespace L98Q
open F1 F16 L93Core L93Glue Polynomial L98C
open Classical

/-- A polynomial with a zero at each point of `T` and degree at most `#T` is a constant times the product. -/
theorem eq_C_mul_prod {p : ℤ[X]} (T : Finset ℤ) (hd : p.natDegree ≤ T.card) (h0 : ∀ x ∈ T, p.eval x = 0) :
    p = C (p.coeff T.card) * ∏ x ∈ T, (X - C x) := by
  have hm : (∏ x ∈ T, (X - C x)).Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hn : (∏ x ∈ T, (X - C x)).natDegree = T.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x, Finset.sum_congr rfl fun x _ => natDegree_X_sub_C x]; simp
  rw [← sub_eq_zero]
  refine eq_zero_of_degree_lt_of_eval_finset_eq_zero T ?_ fun x hx => ?_
  · rw [degree_lt_iff_coeff_zero]
    intro n hn'
    rcases hn'.lt_or_eq with h | h
    · have e1 : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)
      have e2 : (∏ x ∈ T, (X - C x)).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hn]; exact h)
      rw [coeff_sub, coeff_C_mul, e1, e2, mul_zero, sub_zero]
    · subst h
      have := hm.coeff_natDegree
      rw [hn] at this
      rw [coeff_sub, coeff_C_mul, this, mul_one, sub_self]
  · rw [eval_sub, h0 x hx, eval_mul, eval_prod, Finset.prod_eq_zero hx (by simp), mul_zero, sub_zero]

section deg
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq ι]
open Module

omit [FiniteDimensional K V] in
/-- The degree of the part in `H` is at most the greatest dimension of a flat in `H`. -/
theorem whIn_deg (f : ι → Submodule K V) (I : Finset ι) (Z H : Submodule K V) (n : ℕ)
    (h : ∀ S ⊆ I, Z ⊓ S.inf f ≤ H → finrank K (Z ⊓ S.inf f : Submodule K V) ≤ n) : (L98.whIn f I Z H).natDegree ≤ n := by
  unfold L98.whIn
  refine natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
  have h3 : ((-1 : ℤ[X]) ^ S.card * X ^ finrank K (Z ⊓ S.inf f : Submodule K V)) = C ((-1) ^ S.card) * X ^ finrank K (Z ⊓ S.inf f : Submodule K V) := by
    simp
  rw [h3]
  exact (natDegree_C_mul_X_pow_le _ _).trans (h S (Finset.mem_powerset.mp h1) h2)

/-- A flat of codimension at most 2 is an intersection of at most two of the planes: so it is enough to look at two planes. -/
theorem flat_two (f : ι → Submodule K V) (hf : ∀ i, finrank K V ≤ finrank K (f i) + 1) (Z : Submodule K V) (S : Finset ι) :
    ∃ T ⊆ S, Z ⊓ T.inf f = Z ⊓ S.inf f ∧ finrank K (Z ⊓ S.inf f : Submodule K V) + T.card = finrank K Z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, le_rfl, rfl, by rw [Finset.inf_empty, inf_top_eq, Finset.card_empty, add_zero]⟩
  | insert a S ha ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih
    by_cases h : Z ⊓ S.inf f ≤ f a
    · refine ⟨T, h1.trans (Finset.subset_insert _ _), ?_, ?_⟩
      · rw [Finset.inf_insert, h2, inf_left_comm, inf_eq_right.mpr h]
      · rw [Finset.inf_insert, inf_left_comm, inf_eq_right.mpr h, h3]
    · refine ⟨insert a T, Finset.insert_subset_insert _ h1, ?_, ?_⟩
      · rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm, h2, inf_left_comm]
      · have h4 : a ∉ T := fun h5 => ha (h1 h5)
        rw [Finset.card_insert_of_notMem h4, Finset.inf_insert, inf_left_comm]
        have h5 := Submodule.finrank_sup_add_finrank_inf_eq (f a) (Z ⊓ S.inf f)
        have h6 : finrank K (f a ⊔ (Z ⊓ S.inf f) : Submodule K V) ≤ finrank K V := Submodule.finrank_le _
        have h7 : f a < f a ⊔ (Z ⊓ S.inf f) := by
          refine lt_of_le_of_ne le_sup_left fun h8 => h ?_
          rw [h8]; exact le_sup_right
        have h8 := Submodule.finrank_lt_finrank_of_lt h7
        have h9 := hf a
        omega

/-- If no two of the planes (and no fewer) cut `Z` down into `H`, each flat in `H` has codimension at least 3. -/
theorem codim_three (f : ι → Submodule K V) (hf : ∀ i, finrank K V ≤ finrank K (f i) + 1) (I : Finset ι) (Z H : Submodule K V)
    (h0 : ¬ Z ≤ H) (h2 : ∀ i ∈ I, ∀ j ∈ I, ¬ Z ⊓ (f i ⊓ f j) ≤ H) :
    ∀ S ⊆ I, Z ⊓ S.inf f ≤ H → finrank K (Z ⊓ S.inf f : Submodule K V) + 3 ≤ finrank K Z := by
  intro S hS h
  obtain ⟨T, h3, h4, h5⟩ := flat_two f hf Z S
  rw [← h4] at h
  by_contra hc
  have h6 : T.card ≤ 2 := by omega
  rcases T.eq_empty_or_nonempty with h7 | ⟨i, hi⟩
  · rw [h7, Finset.inf_empty, inf_top_eq] at h; exact h0 h
  · have h7 : ∃ j ∈ T, T ⊆ {i, j} := by
      rcases (T.erase i).eq_empty_or_nonempty with h8 | ⟨j, hj⟩
      · refine ⟨i, hi, fun k hk => ?_⟩
        by_contra h9
        have : k ∈ T.erase i := Finset.mem_erase.mpr ⟨fun e => h9 (by simp [e]), hk⟩
        rw [h8] at this; simp at this
      · refine ⟨j, Finset.mem_of_mem_erase hj, ?_⟩
        have h9 : ({i, j} : Finset ι) ⊆ T := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hi
          · rw [Finset.mem_singleton.mp hk]; exact Finset.mem_of_mem_erase hj
        rw [Finset.eq_of_subset_of_card_le h9 (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; exact h6)]
    obtain ⟨j, hj, h8⟩ := h7
    refine h2 i (hS (h3 hi)) j (hS (h3 hj)) ((inf_le_inf le_rfl ?_).trans h)
    refine Finset.le_inf fun k hk => ?_
    rcases Finset.mem_insert.mp (h8 hk) with rfl | h9
    · exact inf_le_left
    · rw [Finset.mem_singleton.mp h9]; exact inf_le_right

end deg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}

/-- The numbers that count: positive, prime to the marks, beyond the weights of `c`, and a zero of `chi` of the large arrangement. -/
def Good (cs : CoxeterSystem M W) (s : B → ℝ) (mk : B → ℕ) (c : B → ℤ) (I : Finset W) (X : 𝒮) (t : ℕ) : Prop :=
  t ≠ 0 ∧ (∀ i, Nat.Coprime t (mk i)) ∧ Wt cs s t c ∧ (L98.wh (PRINTBR.fixSp cs) I X).eval (t : ℤ) = 0

include m in
/-- **`C = c Q`.** `T` is a set of good numbers, as many as the greatest dimension of a flat in the plane of `c`. -/
theorem whIn_eq (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    {X : 𝒮} (hX : P2T1.IsFlat cs X) {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) {c : B → ℤ} (T : Finset ℕ)
    (hT : ∀ t ∈ T, Good cs s mk c I X t)
    (hd : ∀ S ⊆ I, X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (Bf (sv s c)) → Module.finrank ℝ (X ⊓ S.inf (PRINTBR.fixSp cs) : 𝒮) ≤ T.card) :
    ∃ e : ℤ, L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (Bf (sv s c))) = C e * ∏ t ∈ T, (Polynomial.X - C (t : ℤ)) := by
  have h1 : (T.image (fun t : ℕ => (t : ℤ))).card = T.card := Finset.card_image_of_injective _ Nat.cast_injective
  have h2 := eq_C_mul_prod (p := L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (Bf (sv s c)))) (T.image (fun t : ℕ => (t : ℤ)))
    (by rw [h1]; exact whIn_deg _ _ _ _ _ hd) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h3, h4, h5, h6⟩ := hT t ht
      have : NeZero t := ⟨h3⟩
      exact whIn_zero m t hm hmp hmax h4 hX hI h5 h6)
  rw [Finset.prod_image (fun _ _ _ _ h => Nat.cast_injective h)] at h2
  exact ⟨_, h2⟩

include m in
/-- A mirror has codimension at most 1. -/
theorem mirror_dim {r : W} (hr : cs.IsReflection r) : Module.finrank ℝ (B →₀ ℝ) ≤ Module.finrank ℝ (PRINTBR.fixSp cs r) + 1 := by
  obtain ⟨β, _, h1⟩ := mirror_root m hr
  have h2 : PRINTBR.fixSp cs r = LinearMap.ker (Bf (sv s β)) := by ext x; rw [h1]; rfl
  have h3 := LinearMap.finrank_range_add_finrank_ker (Bf (sv s β))
  have h4 := Submodule.finrank_le (LinearMap.range (Bf (sv s β)))
  rw [Module.finrank_self] at h4
  rw [h2]; omega

include m in
/-- **The last zero is a sum.** If `chi` of the large arrangement is `(t - 1) (t - a) (t - b)` times the product over `T`, `dim X = #T + 3`, and no two mirrors of `I`
cut `X` down into the plane of `c`, then `chi` of the section is `(t - 1) (t - (a + b))` times the same product. -/
theorem last_zero (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    {X : 𝒮} (hX : P2T1.IsFlat cs X) {I : Finset W} (hI : ∀ r ∈ I, cs.IsReflection r) {c : B → ℤ} (T : Finset ℕ)
    (hT : ∀ t ∈ T, Good cs s mk c I X t) (hdim : Module.finrank ℝ X = T.card + 3)
    (h0 : ¬ X ≤ LinearMap.ker (Bf (sv s c)))
    (h2 : ∀ i ∈ I, ∀ j ∈ I, ¬ X ⊓ (PRINTBR.fixSp cs i ⊓ PRINTBR.fixSp cs j) ≤ LinearMap.ker (Bf (sv s c)))
    {a b : ℤ} (hF : L98.wh (PRINTBR.fixSp cs) I X = (Polynomial.X - 1) * ((Polynomial.X - C a) * (Polynomial.X - C b)) * ∏ t ∈ T, (Polynomial.X - C (t : ℤ))) :
    L98.wh (PRINTBR.fixSp cs) I (X ⊓ LinearMap.ker (Bf (sv s c))) = (Polynomial.X - 1) * (Polynomial.X - C (a + b)) * ∏ t ∈ T, (Polynomial.X - C (t : ℤ)) := by
  obtain ⟨f, hf1, hf2⟩ : ∃ f : W → 𝒮, (∀ r ∈ I, f r = PRINTBR.fixSp cs r) ∧ ∀ r, r ∉ I → f r = ⊤ :=
    ⟨fun r => if r ∈ I then PRINTBR.fixSp cs r else ⊤, fun r hr => ite_eq_left hr, fun r hr => ite_eq_right hr⟩
  have hfI : ∀ S ⊆ I, S.inf f = S.inf (PRINTBR.fixSp cs) := fun S hS => Finset.inf_congr rfl fun r hr => hf1 r (hS hr)
  have h3 : ∀ S ⊆ I, X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (Bf (sv s c)) → Module.finrank ℝ (X ⊓ S.inf (PRINTBR.fixSp cs) : 𝒮) ≤ T.card := by
    intro S hS h
    have h4 := codim_three f (fun r => by
      by_cases hr : r ∈ I
      · rw [hf1 r hr]; exact mirror_dim m (hI r hr)
      · rw [hf2 r hr, finrank_top]; omega) I X (LinearMap.ker (Bf (sv s c))) h0 (fun i hi j hj => by
        rw [hf1 i hi, hf1 j hj]; exact h2 i hi j hj) S hS (by rw [hfI S hS]; exact h)
    rw [hfI S hS] at h4
    omega
  obtain ⟨e, he⟩ := whIn_eq m hm hmp hmax hX hI T hT h3
  refine L98.last_zero_sum (L98.section_identity (PRINTBR.fixSp cs) I X (Bf (sv s c))) hF he ?_
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
  simp only [eval_sub, eval_X, eval_C, zero_sub, ne_eq, neg_eq_zero]
  exact_mod_cast (hT t ht).1

end L98Q

namespace L98P
open F1 F16 L93Core L93Glue Polynomial L98C
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

section Roots
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include m h0

theorem bf_self {β : B → ℤ} (h : β ∈ Φ.R) : Bf (sv s β) (sv s β) = s0 ^ 2 := by
  obtain ⟨w, i, h1⟩ := (m.mem β).mp h
  rw [h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [F16.Glue.geometricForm_root_self, h0, mul_one, pow_two]

/-- The integral product of two roots, as a value of the form. -/
theorem pr_form {β : B → ℤ} (h : β ∈ Φ.R) (d : B → ℤ) : (val (Φ.cor β) d : ℝ) * s0 ^ 2 = 2 * Bf (sv s β) (sv s d) := by
  obtain ⟨w, i, h1, h2⟩ := m.cor β h
  have h3 := h2 d
  rw [h0] at h3 h1
  rw [h1, map_smul, LinearMap.smul_apply, smul_eq_mul]
  linear_combination s0 * h3

theorem s0_pos [Nonempty B] : 0 < s0 := by
  obtain ⟨i⟩ := ‹Nonempty B›
  rw [← h0 i]; exact m.pos i

theorem pr_symm [Nonempty B] {β γ : B → ℤ} (h : β ∈ Φ.R) (h' : γ ∈ Φ.R) : val (Φ.cor β) γ = val (Φ.cor γ) β := by
  have h1 := pr_form m h0 h γ
  have h2 := pr_form m h0 h' β
  rw [F16.Glue.geometricForm_comm] at h2
  have h3 := s0_pos m h0
  have : (val (Φ.cor β) γ : ℝ) = val (Φ.cor γ) β := mul_right_cancel₀ (pow_pos h3 2).ne' (h1.trans h2.symm)
  exact_mod_cast this

theorem pr_zero [Nonempty B] {β : B → ℤ} (h : β ∈ Φ.R) (d : B → ℤ) : val (Φ.cor β) d = 0 ↔ Bf (sv s β) (sv s d) = 0 := by
  have h1 := pr_form m h0 h d
  have h3 := (pow_pos (s0_pos m h0) 2).ne'
  constructor
  · intro h2; rw [h2] at h1; simp at h1; linarith
  · intro h2; rw [h2, mul_zero] at h1
    exact_mod_cast (mul_eq_zero.mp h1).resolve_right h3

theorem pr_le [Nonempty B] {β γ : B → ℤ} (h : β ∈ Φ.R) (h' : γ ∈ Φ.R) (hne : γ ≠ β) : val (Φ.cor β) γ ≤ 1 := by
  have h1 := pr_form m h0 h γ
  have h2 : 0 < Bf (sv s γ - sv s β) (sv s γ - sv s β) :=
    F16.Glue.geometricForm_pos cs _ (fun e => hne (sv_inj m.pos (sub_eq_zero.mp e)))
  simp only [map_sub, LinearMap.sub_apply] at h2
  rw [bf_self m h0 h, bf_self m h0 h', F16.Glue.geometricForm_comm (sv s γ) (sv s β)] at h2
  have h3 := pow_pos (s0_pos m h0) 2
  have h4 : (val (Φ.cor β) γ : ℝ) * s0 ^ 2 < 2 * s0 ^ 2 := by linarith
  have h5 : (val (Φ.cor β) γ : ℝ) < 2 := lt_of_mul_lt_mul_right h4 h3.le
  have : val (Φ.cor β) γ < 2 := by exact_mod_cast h5
  omega

theorem pr_ge [Nonempty B] {β γ : B → ℤ} (h : β ∈ Φ.R) (h' : γ ∈ Φ.R) (hne : γ ≠ -β) : -1 ≤ val (Φ.cor β) γ := by
  have h1 := pr_le m h0 h (neg_mem Φ h') (fun e => hne (by rw [← e, neg_neg]))
  rw [val_neg] at h1; omega

/-- **The lift.** `θ`, `l` are roots with product `-1`. Each root is zero where `θ` and `l` are zero, or it has there the same zeros as a root orthogonal to `θ`. -/
theorem lift [Nonempty B] {θ l : B → ℤ} (hθ : θ ∈ Φ.R) (hl : l ∈ Φ.R) (hp : val (Φ.cor θ) l = -1) {γ : B → ℤ} (hγ : γ ∈ Φ.R) :
    (∀ x, Bf (sv s θ) x = 0 → Bf (sv s l) x = 0 → Bf (sv s γ) x = 0) ∨
    ∃ γ' ∈ Φ.R, val (Φ.cor θ) γ' = 0 ∧ ∀ x, Bf (sv s θ) x = 0 → Bf (sv s l) x = 0 → (Bf (sv s γ') x = 0 ↔ Bf (sv s γ) x = 0) := by
  have hsum : ∀ (a b e : ℤ) (g : B → ℤ) (x : B →₀ ℝ), Bf (sv s (e • g + a • θ + b • l)) x = e * Bf (sv s g) x + a * Bf (sv s θ) x + b * Bf (sv s l) x := by
    intro a b e g x
    have h1 : sv s (e • g + a • θ + b • l) = (e : ℝ) • sv s g + (a : ℝ) • sv s θ + (b : ℝ) • sv s l := by
      ext j; simp only [Finsupp.add_apply, Finsupp.smul_apply, sv_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [h1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul, map_smul]; rfl
  have hp' : val (Φ.cor l) θ = -1 := by rw [pr_symm m h0 hl hθ, hp]
  -- the case of a positive product
  have key : ∀ g ∈ Φ.R, val (Φ.cor θ) g = 1 → (∃ a b : ℤ, g = a • θ + b • l) ∨ ∃ γ' ∈ Φ.R, val (Φ.cor θ) γ' = 0 ∧ ∃ a b : ℤ, γ' = g + a • θ + b • l := by
    intro g hg h1
    by_cases e1 : g = l
    · exact Or.inl ⟨0, 1, by rw [e1]; simp⟩
    by_cases e2 : g = -l
    · exact Or.inl ⟨0, -1, by rw [e2]; simp⟩
    have h2 := pr_le m h0 hl hg e1
    have h3 := pr_ge m h0 hl hg e2
    have h4 : g - θ ∈ Φ.R := by have := Φ.refl_mem θ hθ g hg; rwa [h1, one_smul] at this
    have h5 : val (Φ.cor l) g = -1 ∨ val (Φ.cor l) g = 0 ∨ val (Φ.cor l) g = 1 := by omega
    rcases h5 with h5 | h5 | h5
    · refine Or.inr ⟨g + l, ?_, by rw [val_add, h1, hp]; norm_num, 0, 1, by simp⟩
      have := Φ.refl_mem l hl g hg
      rwa [h5, neg_one_smul, sub_neg_eq_add] at this
    · refine Or.inr ⟨g - θ - l, ?_, by rw [val_sub, val_sub, h1, hp, Φ.cor_self θ hθ]; norm_num, -1, -1, by simp only [neg_smul, one_smul]; abel⟩
      have := Φ.refl_mem l hl (g - θ) h4
      rwa [val_sub, h5, hp', zero_sub, neg_neg, one_smul] at this
    · left
      by_cases e3 : g - θ = l
      · exact ⟨1, 1, by rw [← e3]; simp⟩
      · have := pr_le m h0 hl h4 e3
        rw [val_sub, h5, hp'] at this; omega
  by_cases e1 : γ = θ
  · left; intro x h1 _; rw [e1]; exact h1
  by_cases e2 : γ = -θ
  · left; intro x h1 _
    have := hsum (-1) 0 0 0 x
    rw [e2, show -θ = (0 : ℤ) • (0 : B → ℤ) + (-1 : ℤ) • θ + (0 : ℤ) • l by simp, this, h1]; simp
  have h2 := pr_le m h0 hθ hγ e1
  have h3 := pr_ge m h0 hθ hγ e2
  have h5 : val (Φ.cor θ) γ = -1 ∨ val (Φ.cor θ) γ = 0 ∨ val (Φ.cor θ) γ = 1 := by omega
  rcases h5 with h5 | h5 | h5
  · rcases key (-γ) (neg_mem Φ hγ) (by rw [val_neg, h5]; norm_num) with ⟨a, b, h6⟩ | ⟨γ', h6, h7, a, b, h8⟩
    · left; intro x hx1 hx2
      have := hsum (-a) (-b) 0 0 x
      have e : γ = (0 : ℤ) • (0 : B → ℤ) + (-a) • θ + (-b) • l := by
        rw [← neg_neg γ, h6]; simp only [neg_smul, zero_smul]; abel
      rw [← e] at this; rw [this, hx1, hx2]; simp
    · refine Or.inr ⟨γ', h6, h7, fun x hx1 hx2 => ?_⟩
      have := hsum a b (-1) γ x
      rw [show (-1 : ℤ) • γ + a • θ + b • l = γ' by rw [h8, neg_one_smul], hx1, hx2] at this
      rw [this]; simp
  · exact Or.inr ⟨γ, hγ, h5, fun x _ _ => Iff.rfl⟩
  · rcases key γ hγ h5 with ⟨a, b, h6⟩ | ⟨γ', h6, h7, a, b, h8⟩
    · left; intro x hx1 hx2
      have := hsum a b 0 0 x
      have e : γ = (0 : ℤ) • (0 : B → ℤ) + a • θ + b • l := by rw [h6]; simp
      rw [← e] at this; rw [this, hx1, hx2]; simp
    · refine Or.inr ⟨γ', h6, h7, fun x hx1 hx2 => ?_⟩
      have := hsum a b 1 γ x
      rw [show (1 : ℤ) • γ + a • θ + b • l = γ' by rw [h8, one_smul], hx1, hx2] at this
      rw [this]; simp

end Roots

section Para
variable (K : Set B)

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K

theorem mem_fix' {G I : Type} [Group G] {D : CoxeterMatrix I} (S : CoxeterSystem D G) (g : G) (x : I →₀ ℝ) :
    x ∈ PRINTBR.fixSp S g ↔ F16.CoxeterSystem.geometricRepresentation S g x = x := by
  have h : x ∈ PRINTBR.fixSp S g ↔ (F16.CoxeterSystem.geometricRepresentation S g - (LinearMap.id : (I →₀ ℝ) →ₗ[ℝ] (I →₀ ℝ))) x = 0 := Iff.rfl
  rw [h, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The mirrors of the parabolic system are the cuts of the mirrors of the large system. -/
theorem fix_emb (p : (F13.restrictMatrix M K).Group) (x : K →₀ ℝ) : emb x ∈ PRINTBR.fixSp cs (F13.Para.psi cs K p) ↔ x ∈ PRINTBR.fixSp cK p := by
  rw [mem_fix', mem_fix']
  have h1 : F16.CoxeterSystem.geometricRepresentation cs (F13.Para.psi cs K p) (emb x) = emb (F16.CoxeterSystem.geometricRepresentation cK p x) :=
    F13.Para.psi_embed cs K p x
  rw [h1]
  exact (F13.Para.embed_injective K).eq_iff

theorem psi_refl {p : (F13.restrictMatrix M K).Group} (h : (cK).IsReflection p) : cs.IsReflection (F13.Para.psi cs K p) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨F13.Para.psi cs K w, i, by rw [map_mul, map_mul, map_inv, F13.Para.psi_simple]⟩

theorem refl_of_len {G I : Type} [Group G] {D : CoxeterMatrix I} (S : CoxeterSystem D G) (g : G) (h : F9.reflLength S g = 1) : S.IsReflection g := by
  obtain ⟨l, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength S g
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h)
  rw [List.prod_singleton] at hp
  exact hp ▸ hr x List.mem_cons_self

variable [Fintype K] [Finite (F13.restrictMatrix M K).Group]

/-- A reflection of the large group that lies in the parabolic subgroup is a reflection of the parabolic system. -/
theorem refl_psi {p : (F13.restrictMatrix M K).Group} (h : cs.IsReflection (F13.Para.psi cs K p)) : (cK).IsReflection p := by
  apply refl_of_len
  have h1 := F9.carter_reflLength_add_finrank_ker cK p
  obtain ⟨w, i, h2⟩ := h
  let f : (K →₀ ℝ) →ₗ[ℝ] ℝ := (Bf (σ w (α i))).comp emb
  have h3 : PRINTBR.fixSp cK p = LinearMap.ker f := by
    ext x
    rw [← fix_emb (cs := cs), h2, HXP2CFACEAux.mem_fixSp_conj]; rfl
  have h4 := LinearMap.finrank_range_add_finrank_ker f
  have h5 := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at h5
  rw [Module.finrank_finsupp_self] at h4
  have h6 : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cK p - LinearMap.id)) = Module.finrank ℝ (LinearMap.ker f) := by
    rw [← h3]; rfl
  have h1' : F9.reflLength cK p + Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cK p - LinearMap.id)) = Fintype.card K := h1
  rw [h6] at h1'
  have h7 : F9.reflLength cK p ≠ 0 := by
    intro h8
    obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cK p
    rw [List.length_eq_zero_iff.mp (hl.trans h8), List.prod_nil] at hp
    have h9 : (1 : W) = w * cs.simple i * w⁻¹ := by rw [← h2, ← hp, map_one]
    have h10 : cs.simple i = 1 := by
      have := congrArg (fun x => w⁻¹ * x * w) h9
      simpa [mul_assoc] using this.symm
    have h11 := cs.length_simple i
    rw [h10, cs.length_one] at h11
    exact absurd h11 (by norm_num)
  omega

end Para

section Map
variable {F V V' ι : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] [DecidableEq ι]

/-- An injective map does not change the Whitney sum. -/
theorem wh_map (E : V' →ₗ[F] V) (hE : Function.Injective E) (f : ι → Submodule F V') (I : Finset ι) (Z : Submodule F V') :
    L98.wh f I Z = L98.wh (fun i => (f i).map E) I (Z.map E) := by
  unfold L98.wh
  refine Finset.sum_congr rfl fun S hS => ?_
  clear hS
  have h1 : (Z ⊓ S.inf f).map E = Z.map E ⊓ S.inf (fun i => (f i).map E) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq, inf_top_eq]
    | insert a S _ ih => rw [Finset.inf_insert, Finset.inf_insert, inf_left_comm, Submodule.map_inf E hE, ih, inf_left_comm]
  rw [← h1, (Submodule.equivMapOfInjective E hE _).finrank_eq]

end Map

section Main
variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)

/-- The highest root, as a vector. -/
noncomputable abbrev tv (s : B → ℝ) (mk : B → ℕ) : B →₀ ℝ := sv s (fun i => (mk i : ℤ))

include m h0 hm hmax in
theorem dom (i : B) : 0 ≤ Bf (α i) (tv s mk) := by
  have : Nonempty B := ⟨i⟩
  have h1 := Φ.refl_mem _ (Φ.simple_mem i) _ hm
  have h2 := hmax _ h1 i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
  have h3 : 0 ≤ val (Φ.cor (Pi.single i 1)) (fun i => (mk i : ℤ)) := by omega
  have h4 := pr_form m h0 (Φ.simple_mem i) (fun i => (mk i : ℤ))
  rw [sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul, h0] at h4
  have h5 := s0_pos m h0
  have h6 : (0 : ℝ) ≤ (val (Φ.cor (Pi.single i 1)) (fun i => (mk i : ℤ)) : ℝ) * s0 ^ 2 := mul_nonneg (by exact_mod_cast h3) (sq_nonneg _)
  rw [h4] at h6
  by_contra h7
  have := mul_neg_of_pos_of_neg h5 (not_le.mp h7)
  linarith

variable (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

omit [Fintype K] [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hmax hK in
/-- The parabolic subgroup is the stabilizer of the highest root. -/
theorem stab (w : W) : σ w (tv s mk) = tv s mk ↔ w ∈ F13.parabolic cs K := by
  have h1 := F9.Glue.fix_iff_mem_parabolic cs (x := tv s mk) (dom m h0 hm hmax) w
  rw [hK]; exact h1

include m h0 hm hmax hK in
/-- A root orthogonal to the highest root gives a mirror of the parabolic system. -/
theorem perp_mirror {γ : B → ℤ} (hγ : γ ∈ Φ.R) (h : val (Φ.cor (fun i => (mk i : ℤ))) γ = 0) :
    ∃ p, (cK).IsReflection p ∧ ∀ x, x ∈ PRINTBR.fixSp cK p ↔ Bf (sv s γ) (emb x) = 0 := by
  obtain ⟨i, _⟩ := (m.mem _).mp hγ |>.choose_spec
  have : Nonempty B := ⟨i⟩
  obtain ⟨r, hr, h1⟩ := root_mirror m hγ
  have h2 : tv s mk ∈ PRINTBR.fixSp cs r := by
    rw [h1, F16.Glue.geometricForm_comm]; exact (pr_zero m h0 hm γ).mp h
  rw [mem_fix', stab m h0 hm hmax K hK, ← F13.Para.psi_range] at h2
  obtain ⟨p, rfl⟩ := h2
  exact ⟨p, refl_psi K hr, fun x => by rw [← fix_emb (cs := cs), h1]⟩

variable (hc : Fintype.card K + 1 = Fintype.card B)

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hK hc in
/-- The space orthogonal to the highest root is the space of the parabolic system. -/
theorem perp_range {x : B →₀ ℝ} (hx : Bf (tv s mk) x = 0) : ∃ x', emb x' = x := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let P : 𝒮 := LinearMap.ker (Bf (tv s mk))
  have h1 : LinearMap.range emb ≤ P := by
    rintro _ ⟨y, rfl⟩
    change Bf (tv s mk) (emb y) = 0
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | single k a =>
      have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
      rw [F13.Para.embed_single]
      have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
      rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
  have h2 : Module.finrank ℝ (LinearMap.range emb) = Fintype.card K := by
    rw [LinearMap.finrank_range_of_inj (F13.Para.embed_injective K), Module.finrank_finsupp_self]
  have h3 := LinearMap.finrank_range_add_finrank_ker (Bf (tv s mk))
  have h4 : LinearMap.range (Bf (tv s mk)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    apply LinearMap.surjective
    intro h5
    have h6 := bf_self m h0 hm
    change Bf (tv s mk) (tv s mk) = _ at h6
    rw [h5, LinearMap.zero_apply] at h6
    exact (pow_pos (s0_pos m h0) 2).ne h6
  rw [h4, finrank_top, Module.finrank_self, Module.finrank_finsupp_self] at h3
  have h5 : LinearMap.range emb = P := Submodule.eq_of_le_of_finrank_eq h1 (by change _ = Module.finrank ℝ (LinearMap.ker (Bf (tv s mk))); omega)
  have h6 : x ∈ LinearMap.range emb := h5 ▸ hx
  exact h6

omit [Fintype B] [DecidableEq B] [Fintype K] in
theorem emb_in (x : K →₀ ℝ) (i : K) : emb x (i : B) = x i := Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

omit [Fintype B] [DecidableEq B] [Fintype K] in
theorem emb_out (x : K →₀ ℝ) {i : B} (hi : i ∉ K) : emb x i = 0 :=
  Finsupp.mapDomain_of_notMem_range x i (fun ⟨k, hk⟩ => hi (hk ▸ k.2))

/-- The section functional `2 l + θ`, in the coordinates of the parabolic system. -/
def cf (K : Set B) (mk : B → ℕ) (l : B → ℤ) : K → ℤ := fun i => 2 * l i + mk i

variable {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hK hc hl hp in
theorem emb_cf : emb (sv (fun i : K => s i) (cf K mk l)) = (2 : ℝ) • sv s l + tv s mk := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have h1 : Bf (tv s mk) ((2 : ℝ) • sv s l + tv s mk) = 0 := by
    have h2 := pr_form m h0 hm l
    rw [hp] at h2
    have h3 := bf_self m h0 hm
    rw [map_add, map_smul, smul_eq_mul]
    change _ + Bf (sv s fun i => (mk i : ℤ)) (sv s fun i => (mk i : ℤ)) = 0
    rw [h3]; push_cast at h2; linarith
  obtain ⟨x, hx⟩ := perp_range m h0 hm K hK hc h1
  rw [← hx]
  congr 1
  ext i
  rw [sv_apply, ← emb_in K x i, hx]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, sv_apply, smul_eq_mul, cf]
  push_cast; ring

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hK hc hl hp in
/-- On the space of the parabolic system the planes of `l` and of `2 l + θ` are equal. -/
theorem ker_cf (x : K →₀ ℝ) : BK (sv (fun i : K => s i) (cf K mk l)) x = 0 ↔ Bf (sv s l) (emb x) = 0 := by
  have h1 : BK (sv (fun i : K => s i) (cf K mk l)) x = Bf (emb (sv (fun i : K => s i) (cf K mk l))) (emb x) := (F13.Para.form_embed M K _ _).symm
  have h2 : Bf (tv s mk) (emb x) = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv, add_zero]
      all_goals exact (F13.Para.form_embed M K _ _).symm
    | single k a =>
      have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
      rw [F13.Para.embed_single]
      have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
      rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
  rw [h1, emb_cf m h0 hm K hK hc hl hp, map_add, LinearMap.add_apply, h2, add_zero, map_smul, LinearMap.smul_apply, smul_eq_mul]
  simp

omit [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hmax hK hc hl hp in
/-- **The weight bound.** The coefficients of a conjugate of `2 l + θ` are `2 l'_i + m_i` with `-m_i ≤ l'_i ≤ 0`: they lie between `-m_i` and `m_i`. -/
theorem weight {t : ℕ} (ht : ∀ i, mk i < t) : Wt cK (fun i : K => s i) t (cf K mk l) := by
  intro p d hd i hdiv
  have hB : Nonempty B := ⟨i⟩
  have hs := s0_pos m h0
  set g := F13.Para.psi cs K p with hg
  have h1 : emb (sv (fun i : K => s i) d) = σ g ((2 : ℝ) • sv s l + tv s mk) := by
    rw [hd, ← emb_cf m h0 hm K hK hc hl hp]
    exact (F13.Para.psi_embed cs K p _).symm
  have h2 : σ g (tv s mk) = tv s mk := by
    rw [stab m h0 hm hmax K hK, ← F13.Para.psi_range]; exact ⟨p, rfl⟩
  obtain ⟨w, k, h3⟩ := (m.mem l).mp hl
  obtain ⟨l', h4⟩ := m.act (g * w) k
  have h5 : sv s l' = σ g (sv s l) := by
    rw [h4, h3, F16.Glue.geometricRepresentation_mul_apply, map_smul, map_smul]
  have h6 : l' ∈ Φ.R := (m.mem l').mpr ⟨g * w, k, by rw [h4, map_smul]⟩
  have h7 : d i = 2 * l' i + mk i := by
    have h8 := DFunLike.congr_fun h1 (i : B)
    rw [emb_in, map_add, map_smul, ← h5, h2] at h8
    simp only [Finsupp.add_apply, Finsupp.smul_apply, sv_apply, smul_eq_mul] at h8
    have h9 : (d i : ℝ) = 2 * l' i + mk i := by
      apply mul_right_cancel₀ (m.pos (i : B)).ne'
      rw [h8]; push_cast; ring
    exact_mod_cast h9
  have h8 : Bf (tv s mk) (sv s l') < 0 := by
    have e1 : Bf (tv s mk) (sv s l') = Bf (tv s mk) (sv s l) := by
      rw [h5]; nth_rewrite 1 [← h2]; exact F16.Glue.geometricForm_geometricRepresentation cs g _ _
    have e2 := pr_form m h0 hm l
    rw [hp] at e2
    change _ = 2 * Bf (tv s mk) (sv s l) at e2
    rw [e1]; have := pow_pos hs 2; push_cast at e2; linarith
  have h9 : ∀ j, l' j ≤ 0 := by
    rcases Φ.sign l' h6 with h | h
    · exfalso
      have e1 : 0 ≤ Bf (tv s mk) (sv s l') := by
        unfold sv
        rw [map_sum]
        refine Finset.sum_nonneg fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        refine mul_nonneg (mul_nonneg (by exact_mod_cast h j) (m.pos j).le) ?_
        rw [F16.Glue.geometricForm_comm]; exact dom m h0 hm hmax j
      linarith
    · exact h
  have h10 := hmax _ (neg_mem Φ h6) i
  simp only [Pi.neg_apply] at h10
  have h11 := h9 i
  have h12 := ht i
  refine Int.eq_zero_of_abs_lt_dvd hdiv ?_
  rw [abs_lt]; omega

include m h0 hm hmax hK hc hl hp in
/-- **The arrangement `A^X` is a section.** `Y` is a flat of the parabolic system, `X` its cut by the plane of `l`; each root orthogonal to `θ` that vanishes on `X`
vanishes on `Y`. Then `chi(A^X)` is `chi` of the section of the parabolic arrangement on `Y` by the plane of `2 l + θ`. -/
theorem wh_eq (Y : Submodule ℝ (K →₀ ℝ))
    (hY : ∀ p, (cK).IsReflection p → Y ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) ≤ PRINTBR.fixSp cK p → Y ≤ PRINTBR.fixSp cK p)
    {X : 𝒮} (hX : X = Y.map emb ⊓ LinearMap.ker (Bf (sv s l))) :
    L98.wh (PRINTBR.fixSp cs) (Finset.univ.filter fun r => cs.IsReflection r ∧ ¬ X ≤ PRINTBR.fixSp cs r) X =
      L98.wh (PRINTBR.fixSp cK) (Finset.univ.filter fun p => (cK).IsReflection p ∧ ¬ Y ≤ PRINTBR.fixSp cK p)
        (Y ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l)))) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hker := ker_cf m h0 hm K hK hc hl hp
  have hX' : (Y ⊓ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l)))).map emb = X := by
    rw [hX]; ext x; constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨y, h1, rfl⟩, (hker y).mp h2⟩
    · rintro ⟨⟨y, h1, rfl⟩, h2⟩
      exact ⟨y, ⟨h1, (hker y).mpr h2⟩, rfl⟩
  have hθ : ∀ y : K →₀ ℝ, Bf (tv s mk) (emb y) = 0 := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | single k a =>
      have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
      rw [F13.Para.embed_single]
      have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
      rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
  have hmap : ∀ (p : (F13.restrictMatrix M K).Group) (y : K →₀ ℝ), emb y ∈ (PRINTBR.fixSp cK p).map emb ↔ y ∈ PRINTBR.fixSp cK p := fun p y =>
    ⟨fun ⟨z, h1, h2⟩ => F13.Para.embed_injective K h2 ▸ h1, fun h => ⟨y, h, rfl⟩⟩
  rw [wh_map emb (F13.Para.embed_injective K), hX']
  apply L98.wh_congr
  · intro r hr
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨β, hβ, h3⟩ := mirror_root m h1
    rcases lift m h0 hm hl hp hβ with h4 | ⟨γ, hγ, h4, h5⟩
    · exfalso; apply h2
      rw [← hX']
      rintro _ ⟨y, ⟨_, h6⟩, rfl⟩
      rw [h3]; exact h4 _ (hθ y) ((hker y).mp h6)
    · obtain ⟨p, h6, h7⟩ := perp_mirror m h0 hm hmax K hK hγ h4
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, fun h8 => h2 ?_⟩, ?_⟩
      · rw [← hX']
        rintro _ ⟨y, ⟨h9, h10⟩, rfl⟩
        rw [h3, ← h5 _ (hθ y) ((hker y).mp h10), ← h7]; exact h8 h9
      · rw [← hX']
        ext x; constructor
        · rintro ⟨⟨y, h9, rfl⟩, h10⟩
          refine ⟨⟨y, h9, rfl⟩, (hmap p y).mpr ?_⟩
          rw [h7, h5 _ (hθ y) ((hker y).mp h9.2), ← h3]; exact h10
        · rintro ⟨⟨y, h9, rfl⟩, h10⟩
          refine ⟨⟨y, h9, rfl⟩, ?_⟩
          rw [SetLike.mem_coe, h3, ← h5 _ (hθ y) ((hker y).mp h9.2), ← h7]; exact (hmap p y).mp h10
  · intro p hpI
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hpI).2
    refine ⟨F13.Para.psi cs K p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, psi_refl K h1, fun h3 => h2 (hY p h1 fun y hy => ?_)⟩, ?_⟩
    · rw [← fix_emb (cs := cs)]; exact h3 (hX' ▸ ⟨y, hy, rfl⟩)
    · rw [← hX']
      ext x; constructor
      · rintro ⟨⟨y, h9, rfl⟩, h10⟩
        exact ⟨⟨y, h9, rfl⟩, (hmap p y).mpr ((fix_emb (cs := cs) K p y).mp h10)⟩
      · rintro ⟨⟨y, h9, rfl⟩, h10⟩
        exact ⟨⟨y, h9, rfl⟩, (fix_emb (cs := cs) K p y).mpr ((hmap p y).mp h10)⟩

end Main

end L98P

namespace L98X
open F1 F16 L93Core L93Glue Polynomial L98C
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- The mirrors that do not contain `X`. -/
noncomputable def IX (cs : CoxeterSystem M W) (X : 𝒮) : Finset W := Finset.univ.filter fun r => cs.IsReflection r ∧ ¬ X ≤ PRINTBR.fixSp cs r

theorem IX_refl {X : 𝒮} {r : W} (h : r ∈ IX cs X) : cs.IsReflection r := (Finset.mem_filter.mp h).2.1

/-- `chiX` as a polynomial. -/
theorem chiX_poly (cs : CoxeterSystem M W) (μ : 𝒮 → 𝒮 → ℤ) (X : 𝒮) : ∃ p : ℤ[X], ∀ t : ℤ, P2T1.chiX cs μ X t = p.eval t := by
  have hf : {Y : 𝒮 | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := (HXP1FLMAux.flats_finite cs).subset fun Y h => h.1
  refine ⟨∑ Y ∈ hf.toFinset, C (μ X Y) * Polynomial.X ^ Module.finrank ℝ Y, fun t => ?_⟩
  rw [eval_finsetSum]
  have h1 : P2T1.chiX cs μ X t = ∑ᶠ Y ∈ {Y : 𝒮 | P2T1.IsFlat cs Y ∧ Y ≤ X}, μ X Y * t ^ Module.finrank ℝ Y := rfl
  rw [h1, finsum_mem_eq_finite_toFinset_sum _ hf]
  exact Finset.sum_congr rfl fun Y _ => by simp

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {mk : B → ℕ}

theorem pts_eq (t : ℕ) [NeZero t] {X : 𝒮} (hX : P2T1.IsFlat cs X) :
    pts cs s Φ t (IX cs X) X = Finset.univ.filter (fun y : B → ZMod t => mf cs s Φ t y = X) := by
  unfold pts
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm h1 ?_
    obtain ⟨A, hA, h3⟩ := mf_flat (cs := cs) (s := s) (Φ := Φ) t y
    rw [h3] at h2 ⊢
    refine le_iInf fun r => le_iInf fun hr => ?_
    by_contra h4
    exact h2 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA r hr, h4⟩) (iInf_le_of_le r (iInf_le _ hr))
  · intro h
    rw [h]
    exact ⟨le_rfl, fun r hr => (Finset.mem_filter.mp hr).2.2⟩

include m in
/-- **`chi(A^X, t)` is the Whitney sum**, for every integer `t`. -/
theorem chiX_eq_wh (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
    {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {X : 𝒮} (hX : P2T1.IsFlat cs X) (t : ℤ) :
    P2T1.chiX cs μ X t = (L98.wh (PRINTBR.fixSp cs) (IX cs X) X).eval t := by
  obtain ⟨p, hp⟩ := chiX_poly cs μ X
  have h1 : ∀ k : ℕ, p.eval ((1 + k * ∏ i, mk i : ℕ) : ℤ) = (L98.wh (PRINTBR.fixSp cs) (IX cs X) X).eval ((1 + k * ∏ i, mk i : ℕ) : ℤ) := by
    intro k
    have : NeZero (1 + k * ∏ i, mk i) := ⟨by omega⟩
    have hco : ∀ i, Nat.Coprime (1 + k * ∏ i, mk i) (mk i) := by
      intro i
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem mk (Finset.mem_univ i)
      rw [hc, show 1 + k * (mk i * c) = 1 + mk i * (k * c) by ring]
      simp
    rw [← hp, chi_eq_card m _ hm hmp hmax hco hμ hX, wh_eval m _ hm hmp hmax hco hX (fun r hr => IX_refl hr), pts_eq _ hX]
  have h2 : p = L98.wh (PRINTBR.fixSp cs) (IX cs X) X := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Set.range fun k : ℕ => ((1 + k * ∏ i, mk i : ℕ) : ℤ)) ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact h1 k
    · refine Set.infinite_range_of_injective fun a b h => ?_
      have h3 : 0 < ∏ i, mk i := Finset.prod_pos fun i _ => hmp i
      have h4 : 1 + a * ∏ i, mk i = 1 + b * ∏ i, mk i := by exact_mod_cast h
      exact Nat.eq_of_mul_eq_mul_right h3 (by omega)
  rw [hp, h2]

end L98X

namespace L98F
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

/-- The flat of the parabolic system on `K` cut out by its mirrors that contain `X`. -/
noncomputable def YX (M : CoxeterMatrix B) (K : Set B) [Fintype (F13.restrictMatrix M K).Group] (X : Submodule ℝ (B →₀ ℝ)) : Submodule ℝ (K →₀ ℝ) :=
  ⨅ p ∈ Finset.univ.filter (fun p : (F13.restrictMatrix M K).Group =>
    (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)).IsReflection p ∧
      X.comap (F13.Para.embed K) ≤ PRINTBR.fixSp (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) p),
    PRINTBR.fixSp (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) p

theorem YX_flat (M : CoxeterMatrix B) (K : Set B) [Fintype (F13.restrictMatrix M K).Group] (X : Submodule ℝ (B →₀ ℝ)) :
    P2T1.IsFlat (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (YX M K X) := ⟨_, fun _ hr => (Finset.mem_filter.mp hr).2.1, rfl⟩

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include m h0 hm hmax hK hc hl hp in
/-- `X` is the cut of its flat `Y` by the plane of `l`. -/
theorem X_eq {X : 𝒮} (hX : P2T1.IsFlat cs X) (hθX : ∀ x ∈ X, Bf (tv s mk) x = 0) (hlX : ∀ x ∈ X, Bf (sv s l) x = 0) :
    X = (YX M K X).map emb ⊓ LinearMap.ker (Bf (sv s l)) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc (hθX x hx)
    refine ⟨⟨y, ?_, rfl⟩, hlX _ hx⟩
    unfold YX
    simp only [SetLike.mem_coe, Submodule.mem_iInf]
    intro p hpp
    exact (Finset.mem_filter.mp hpp).2.2 hx
  · rintro _ ⟨⟨y, hy, rfl⟩, hy2⟩
    have hy3 : Bf (sv s l) (emb y) = 0 := hy2
    have hθy : Bf (tv s mk) (emb y) = 0 := by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add u v _ _ =>
        have h9 : ∀ z : K →₀ ℝ, Bf (tv s mk) (emb z) = 0 := by
          intro z
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
          | single k a =>
            have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
            rw [F13.Para.embed_single]
            have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
            rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
        exact h9 _
      | single k a =>
        have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
        rw [F13.Para.embed_single]
        have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • α (k : B) := by simp [F16.simpleRoot]
        rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
    obtain ⟨A, hA, hXA⟩ := hX
    rw [hXA]
    simp only [Submodule.mem_iInf]
    intro r hr
    have hXr : X ≤ PRINTBR.fixSp cs r := hXA ▸ iInf_le_of_le r (iInf_le _ hr)
    obtain ⟨β, hβ, h3⟩ := mirror_root m (hA r hr)
    change emb y ∈ PRINTBR.fixSp cs r
    rw [h3]
    rcases lift m h0 hm hl hp hβ with h4 | ⟨γ, hγ, h4, h5⟩
    · exact h4 _ hθy hy3
    · obtain ⟨p, h6, h7⟩ := perp_mirror m h0 hm hmax K hK hγ h4
      rw [← h5 _ hθy hy3, ← h7]
      have h8 : X.comap emb ≤ PRINTBR.fixSp cK p := by
        intro z hz
        have hz' : emb z ∈ X := hz
        rw [h7, h5 _ (hθX _ hz') (hlX _ hz'), ← h3]; exact hXr hz'
      unfold YX at hy
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at hy
      exact hy p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h6, h8⟩)

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The new zero.** `θ` is the highest root, `l` a root with product `-1`, `X` any flat on which `θ` and `l` vanish, `Y` the flat of the parabolic system `θ^⊥`
cut out by its mirrors that contain `X`. A number `t` greater than each mark of the large system and prime to the marks of `θ^⊥` that is a zero of `chi` of the
arrangement of `θ^⊥` on `Y` is a zero of `chi(A^X)`. -/
theorem new_zero {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    {X : 𝒮} (hX : P2T1.IsFlat cs X) (hθX : ∀ x ∈ X, Bf (tv s mk) x = 0) (hlX : ∀ x ∈ X, Bf (sv s l) x = 0)
    {t : ℕ} (ht : ∀ i, mk i < t) (hco : ∀ i, Nat.Coprime t (mk' i)) (hz : P2T1.chiX cK μ' (YX M K X) t = 0) : P2T1.chiX cs μ X t = 0 := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hE := X_eq m h0 hm hmax K hK hc hl hp hX hθX hlX
  have hf := YX_flat M K X
  have : NeZero t := ⟨by obtain ⟨i⟩ := hB; have := ht i; omega⟩
  rw [chiX_eq_wh m' hm' hmp' hmax' hμ' hf] at hz
  rw [chiX_eq_wh m hm hmp hmax hμ hX]
  have h1 := wh_eq m h0 hm hmax K hK hc hl hp (YX M K X) (fun p hpr h => ?_) hE
  · unfold IX
    rw [h1]
    exact section_zero m' t hm' hmp' hmax' hco hf (fun r hr => IX_refl hr) (weight m h0 hm hmax K hK hc hl hp ht) hz
  · refine iInf_le_of_le p (iInf_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, fun z hz' => h ?_⟩))
    have hz2 : emb z ∈ X := hz'
    have hz3 := hz2
    rw [hE] at hz3
    obtain ⟨⟨w, h2, h3⟩, h4⟩ := hz3
    rw [← F13.Para.embed_injective K h3]
    exact ⟨h2, (ker_cf m h0 hm K hK hc hl hp w).mpr (by rw [h3]; exact h4)⟩

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The new zero from the marks alone.** `t` is greater than each mark of the large system, prime to the marks of `θ^⊥`, and smaller than 1 plus each sum of `dim Y`
marks of `θ^⊥` and each sum of `dim Y + 1` marks. -/
theorem new_zero_low {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    {X : 𝒮} (hX : P2T1.IsFlat cs X) (hθX : ∀ x ∈ X, Bf (tv s mk) x = 0) (hlX : ∀ x ∈ X, Bf (sv s l) x = 0)
    {t : ℕ} (ht : ∀ i, mk i < t) (hco : ∀ i, Nat.Coprime t (mk' i))
    (h1 : ∀ S : Finset K, Module.finrank ℝ (YX M K X) ≤ S.card → t < 1 + ∑ i ∈ S, mk' i)
    (h2 : ∀ S : Finset K, Module.finrank ℝ (YX M K X) + 1 ≤ S.card → t < ∑ i ∈ S, mk' i) : P2T1.chiX cs μ X t = 0 := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have : NeZero t := ⟨by obtain ⟨i⟩ := hB; have := ht i; omega⟩
  refine new_zero m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' hX hθX hlX ht hco ?_
  by_contra h3
  rcases bound_of_ne_zero m' t hm' hmp' hmax' hco hμ' (YX_flat M K X) h3 with ⟨S, h4, h5⟩ | ⟨S, h4, h5⟩
  · exact absurd (h1 S h4) (not_lt.mpr h5)
  · exact absurd (h2 S h4) (not_lt.mpr h5)

theorem gram_no {a b : ℝ} {p q g : ℤ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hq1 : -1 ≤ q) (hq2 : q ≤ 1) (hg1 : -2 ≤ g) (hg2 : g ≤ 2)
    (h1 : a * p + b * q = 3) (h2 : (2 : ℝ) * p = 2 * a + b * g) (h3 : (2 : ℝ) * q = a * g + 2 * b) : False := by
  interval_cases p <;> interval_cases q <;> interval_cases g <;> push_cast at h1 h2 h3 <;> linarith

omit [Fintype K] [Fintype (F13.restrictMatrix M K).Group] in
include m h0 hm hmax hK in
/-- The root of a mirror of the parabolic system. -/
theorem mirror_perp {p : (F13.restrictMatrix M K).Group} (h : (cK).IsReflection p) :
    ∃ β ∈ Φ.R, Bf (tv s mk) (sv s β) = 0 ∧ ∀ x, x ∈ PRINTBR.fixSp cK p ↔ Bf (sv s β) (emb x) = 0 := by
  obtain ⟨β, hβ, h1⟩ := mirror_root m (psi_refl (cs := cs) K h)
  refine ⟨β, hβ, ?_, fun x => by rw [← fix_emb (cs := cs), h1]⟩
  have h2 : tv s mk ∈ PRINTBR.fixSp cs (F13.Para.psi cs K p) := by
    rw [mem_fix', stab m h0 hm hmax K hK, ← F13.Para.psi_range]; exact ⟨p, rfl⟩
  rw [h1] at h2
  rw [F16.Glue.geometricForm_comm]; exact h2

include m h0 hm hmax hK hc hl hp in
/-- **No two mirrors of `θ^⊥` cut the space down into the plane of `2 l + θ`.** Norms: `(2 l + θ)^2 = 6`, and no vector of the span of two roots with these products has this norm. -/
theorem codim_two {p q : (F13.restrictMatrix M K).Group} (h1 : (cK).IsReflection p) (h2 : (cK).IsReflection q) :
    ¬ (⊤ : Submodule ℝ (K →₀ ℝ)) ⊓ (PRINTBR.fixSp cK p ⊓ PRINTBR.fixSp cK q) ≤ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) := by
  intro h
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := pow_pos (s0_pos m h0) 2
  obtain ⟨β, hβ, h3, h4⟩ := mirror_perp m h0 hm hmax K hK h1
  obtain ⟨γ, hγ, h5, h6⟩ := mirror_perp m h0 hm hmax K hK h2
  -- the functionals on the space of the parabolic system
  let f : Fin 2 → (K →₀ ℝ) →ₗ[ℝ] ℝ := ![(Bf (sv s β)).comp emb, (Bf (sv s γ)).comp emb]
  let f0 : (K →₀ ℝ) →ₗ[ℝ] ℝ := (Bf (sv s l)).comp emb
  have h7 : f0 ∈ Submodule.span ℝ (Set.range f) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have e1 : x ∈ PRINTBR.fixSp cK p := (h4 x).mpr (hx 0)
    have e2 : x ∈ PRINTBR.fixSp cK q := (h6 x).mpr (hx 1)
    exact (ker_cf m h0 hm K hK hc hl hp x).mp (h ⟨trivial, e1, e2⟩)
  rw [Submodule.mem_span_range_iff_exists_fun] at h7
  obtain ⟨c, h8⟩ := h7
  rw [Fin.sum_univ_two] at h8
  have h9 : ∀ v : B →₀ ℝ, Bf (tv s mk) v = 0 → Bf (sv s l) v = c 0 * Bf (sv s β) v + c 1 * Bf (sv s γ) v := by
    intro v hv
    obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc hv
    exact (LinearMap.congr_fun h8 y).symm
  have hθl : 2 * Bf (tv s mk) (sv s l) = -s0 ^ 2 := by
    have := pr_form m h0 hm l; rw [hp] at this; push_cast at this; change _ = 2 * Bf (tv s mk) (sv s l) at this; linarith
  have hθθ : Bf (tv s mk) (tv s mk) = s0 ^ 2 := bf_self m h0 hm
  have hll := bf_self m h0 hl
  have hββ := bf_self m h0 hβ
  have hγγ := bf_self m h0 hγ
  have hP := pr_form m h0 hβ l
  have hQ := pr_form m h0 hγ l
  have hG := pr_form m h0 hβ γ
  have k1 := h9 ((2 : ℝ) • sv s l + tv s mk) (by rw [map_add, map_smul, smul_eq_mul, hθθ]; linarith)
  have k2 := h9 (sv s β) h3
  have k3 := h9 (sv s γ) h5
  have c1 := F16.Glue.geometricForm_comm (M := M) (sv s l) (tv s mk)
  have c2 := F16.Glue.geometricForm_comm (M := M) (sv s l) (sv s β)
  have c3 := F16.Glue.geometricForm_comm (M := M) (sv s l) (sv s γ)
  have c4 := F16.Glue.geometricForm_comm (M := M) (sv s γ) (sv s β)
  have c5 := F16.Glue.geometricForm_comm (M := M) (sv s β) (tv s mk)
  have c6 := F16.Glue.geometricForm_comm (M := M) (sv s γ) (tv s mk)
  simp only [map_add, map_smul, smul_eq_mul] at k1
  rw [hll, c1, c5, c6, h3, h5] at k1
  rw [c2, hββ, c4] at k2
  rw [c3, hγγ] at k3
  have hne : ∀ δ ∈ Φ.R, Bf (tv s mk) (sv s δ) = 0 → -1 ≤ val (Φ.cor δ) l ∧ val (Φ.cor δ) l ≤ 1 := by
    intro δ hδ hd
    refine ⟨pr_ge m h0 hδ hl fun e => ?_, pr_le m h0 hδ hl fun e => ?_⟩
    · have : Bf (tv s mk) (sv s l) = 0 := by
        rw [e, show sv s (-δ) = -sv s δ by ext j; simp [sv_apply], map_neg, hd, neg_zero]
      rw [this] at hθl; linarith
    · rw [e] at hθl; rw [hd] at hθl; linarith
  have hg : -2 ≤ val (Φ.cor β) γ ∧ val (Φ.cor β) γ ≤ 2 := by
    constructor
    · by_cases e : γ = -β
      · rw [e, val_neg, Φ.cor_self β hβ]
      · have := pr_ge m h0 hβ hγ e; omega
    · by_cases e : γ = β
      · rw [e, Φ.cor_self β hβ]
      · have := pr_le m h0 hβ hγ e; omega
  obtain ⟨hp1, hp2⟩ := hne β hβ h3
  obtain ⟨hq1, hq2⟩ := hne γ hγ h5
  refine gram_no (a := 2 * c 0) (b := 2 * c 1) hp1 hp2 hq1 hq2 hg.1 hg.2 ?_ ?_ ?_
  · apply mul_right_cancel₀ hs.ne'
    linear_combination 2 * (c 0) * hP + 2 * (c 1) * hQ - 2 * k1 + hθl
  · apply mul_right_cancel₀ hs.ne'
    linear_combination 2 * hP + 4 * k2 - 2 * c 1 * hG
  · apply mul_right_cancel₀ hs.ne'
    linear_combination 2 * hQ + 4 * k3 - 2 * c 0 * hG

end L98F

namespace L98G
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

theorem top_flat {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] {M' : CoxeterMatrix B'} (S : CoxeterSystem M' W') :
    P2T1.IsFlat S (⊤ : Submodule ℝ (B' →₀ ℝ)) := ⟨∅, by simp, by simp⟩

include m h0 hm hmax hK hc hl hp in
/-- The plane of `2 l + θ` is not a mirror of `θ^⊥`, and it is not the whole space. -/
theorem not_mirror {p : (F13.restrictMatrix M K).Group} (h : (cK).IsReflection p) :
    ¬ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) ≤ PRINTBR.fixSp cK p := by
  intro h1
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := pow_pos (s0_pos m h0) 2
  obtain ⟨β, hβ, h3, h4⟩ := mirror_perp m h0 hm hmax K hK h
  apply codim_two m h0 hm hmax K hK hc hl hp h h
  rw [top_inf_eq, inf_idem]
  -- the two functionals are proportional
  have h5 : (Bf (sv s β)).comp emb ∈ Submodule.span ℝ (Set.range ![BK (sv (fun i : K => s i) (cf K mk l))]) := by
    apply mem_span_of_iInf_ker_le_ker
    intro x hx
    rw [Submodule.mem_iInf] at hx
    exact (h4 x).mp (h1 (hx 0))
  rw [Submodule.mem_span_range_iff_exists_fun] at h5
  obtain ⟨c, h6⟩ := h5
  rw [Fin.sum_univ_one] at h6
  have h7 : ∀ x, c 0 * BK (sv (fun i : K => s i) (cf K mk l)) x = Bf (sv s β) (emb x) := fun x => LinearMap.congr_fun h6 x
  have h8 : c 0 ≠ 0 := by
    intro h9
    obtain ⟨y, hy⟩ := perp_range m h0 hm K hK hc h3
    have := h7 y
    rw [h9, zero_mul, hy, bf_self m h0 hβ] at this
    linarith
  intro x hx
  have h9 := (h4 x).mp hx
  rw [← h7] at h9
  exact (mul_eq_zero.mp h9).resolve_left h8

include m h0 hm hK hc hl hp in
theorem not_top : ¬ (⊤ : Submodule ℝ (K →₀ ℝ)) ≤ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) := by
  intro h
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hs := pow_pos (s0_pos m h0) 2
  have hθl : 2 * Bf (tv s mk) (sv s l) = -s0 ^ 2 := by
    have := pr_form m h0 hm l; rw [hp] at this; push_cast at this; change _ = 2 * Bf (tv s mk) (sv s l) at this; linarith
  have hθθ : Bf (tv s mk) (tv s mk) = s0 ^ 2 := bf_self m h0 hm
  obtain ⟨y, hy⟩ := perp_range m h0 hm K hK hc (x := (2 : ℝ) • sv s l + tv s mk) (by rw [map_add, map_smul, smul_eq_mul, hθθ]; linarith)
  have h1 := (ker_cf m h0 hm K hK hc hl hp y).mp (h trivial)
  rw [hy, map_add, map_smul, smul_eq_mul, bf_self m h0 hl, F16.Glue.geometricForm_comm] at h1
  linarith

/-- The flat on which `θ` and `l` vanish. -/
noncomputable abbrev XA2 (M : CoxeterMatrix B) (s : B → ℝ) (mk : B → ℕ) (l : B → ℤ) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (F16.CoxeterMatrix.geometricForm M (tv s mk)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s l))

include m hm hl in
theorem XA2_flat : P2T1.IsFlat cs (XA2 M s mk l) := by
  obtain ⟨r1, h1, h2⟩ := root_mirror m hm
  obtain ⟨r2, h3, h4⟩ := root_mirror m hl
  refine ⟨{r1, r2}, by simp [h1, h3], ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Submodule.mem_iInf, forall_eq_or_imp, forall_eq]
  exact and_congr (h2 x).symm (h4 x).symm

/-- The numbers that count for `θ^⊥`: greater than each mark of the large system, prime to the marks of `θ^⊥`, and a zero of its `chi`. -/
def GoodT (M : CoxeterMatrix B) (K : Set B) [Fintype (F13.restrictMatrix M K).Group] (mk : B → ℕ) (mk' : K → ℕ)
    (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ) (t : ℕ) : Prop :=
  (∀ i, mk i < t) ∧ (∀ i, Nat.Coprime t (mk' i)) ∧ P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = 0

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- If `T` holds good numbers, `n - 4` of them, then
`C(t)` is a constant times the product of the `t - q`, `q ∈ T`. -/
theorem C_eq {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    (T : Finset ℕ) (hT : ∀ t ∈ T, GoodT M K mk mk' μ' t) (hcard : T.card + 4 = Fintype.card B) :
    ∃ e : ℤ, ∀ t : ℤ, t * P2T1.chiX cs μ (XA2 M s mk l) t = P2T1.chiX cK μ' ⊤ t + (t - 1) * (e * ∏ q ∈ T, (t - q)) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hf := top_flat cK
  have hX := XA2_flat m hm hl
  have hrange : XA2 M s mk l = (⊤ : Submodule ℝ (K →₀ ℝ)).map emb ⊓ LinearMap.ker (Bf (sv s l)) := by
    apply le_antisymm
    · rintro x ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := perp_range m h0 hm K hK hc h1
      exact ⟨⟨y, trivial, rfl⟩, h2⟩
    · rintro _ ⟨⟨y, _, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      have h3 := X_eq m h0 hm hmax K hK hc hl hp hX (fun x hx => hx.1) (fun x hx => hx.2)
      -- each vector of the parabolic space is orthogonal to `θ`
      have h9 : ∀ z : K →₀ ℝ, Bf (tv s mk) (emb z) = 0 := by
        intro z
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
        | single k a =>
          have h2 : (k : B) ∈ {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0} := hK ▸ k.2
          rw [F13.Para.embed_single]
          have h3 : (Finsupp.single (k : B) a : B →₀ ℝ) = a • (F16.simpleRoot (k : B)) := by simp [F16.simpleRoot]
          rw [h3, map_smul, F16.Glue.geometricForm_comm, h2, smul_zero]
      exact h9 y
  have h1 := wh_eq m h0 hm hmax K hK hc hl hp ⊤ (fun p hpr h => absurd (by rwa [top_inf_eq] at h) (not_mirror m h0 hm hmax K hK hc hl hp hpr)) hrange
  have hgood : ∀ t ∈ T, L98Q.Good cK (fun i : K => s i) mk' (cf K mk l) (IX cK ⊤) ⊤ t := by
    intro t ht
    obtain ⟨h2, h3, h4⟩ := hT t ht
    refine ⟨by obtain ⟨i⟩ := hB; have := h2 i; omega, h3, weight m h0 hm hmax K hK hc hl hp h2, ?_⟩
    rw [← chiX_eq_wh m' hm' hmp' hmax' hμ' hf]; exact h4
  have hdeg : ∀ S ⊆ IX cK ⊤, (⊤ : Submodule ℝ (K →₀ ℝ)) ⊓ S.inf (PRINTBR.fixSp cK) ≤ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))) →
      Module.finrank ℝ ((⊤ : Submodule ℝ (K →₀ ℝ)) ⊓ S.inf (PRINTBR.fixSp cK) : Submodule ℝ (K →₀ ℝ)) ≤ T.card := by
    intro S hS h
    obtain ⟨f, hf1, hf2⟩ : ∃ f : (F13.restrictMatrix M K).Group → Submodule ℝ (K →₀ ℝ), (∀ r ∈ IX cK ⊤, f r = PRINTBR.fixSp cK r) ∧ ∀ r, r ∉ IX cK ⊤ → f r = ⊤ :=
      ⟨fun r => if r ∈ IX cK ⊤ then PRINTBR.fixSp cK r else ⊤, fun r hr => ite_eq_left hr, fun r hr => ite_eq_right hr⟩
    have hfI : S.inf f = S.inf (PRINTBR.fixSp cK) := Finset.inf_congr rfl fun r hr => hf1 r (hS hr)
    have h4 := L98Q.codim_three f (fun r => by
      by_cases hr : r ∈ IX cK ⊤
      · rw [hf1 r hr]; exact L98Q.mirror_dim m' (IX_refl hr)
      · rw [hf2 r hr, finrank_top]; omega) (IX cK ⊤) ⊤ _ (not_top m h0 hm K hK hc hl hp) (fun i hi j hj => by
        rw [hf1 i hi, hf1 j hj]; exact codim_two m h0 hm hmax K hK hc hl hp (IX_refl hi) (IX_refl hj)) S hS (by rw [hfI]; exact h)
    rw [hfI, finrank_top, Module.finrank_finsupp_self] at h4
    omega
  obtain ⟨e, he⟩ := L98Q.whIn_eq m' hm' hmp' hmax' hf (fun r hr => IX_refl hr) T hgood hdeg
  refine ⟨e, fun t => ?_⟩
  have h5 := congrArg (Polynomial.eval t) (L98.section_identity (PRINTBR.fixSp cK) (IX cK ⊤) ⊤ (BK (sv (fun i : K => s i) (cf K mk l))))
  rw [he] at h5
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_one, eval_C, eval_prod] at h5
  rw [chiX_eq_wh m hm hmp hmax hμ hX, chiX_eq_wh m' hm' hmp' hmax' hμ' hf, ← h5]
  unfold IX
  rw [h1]

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in

theorem last_zero {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    (T : Finset ℕ) (hT : ∀ t ∈ T, GoodT M K mk mk' μ' t) (hcard : T.card + 4 = Fintype.card B) {a b : ℤ}
    (hF : ∀ t : ℤ, P2T1.chiX cK μ' ⊤ t = (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ T, (t - q)) (t : ℤ) :
    P2T1.chiX cs μ (XA2 M s mk l) t = (t - 1) * (t - (a + b)) * ∏ q ∈ T, (t - q) := by
  obtain ⟨e, he⟩ := C_eq m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' T hT hcard
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hQ : ∏ q ∈ T, ((0 : ℤ) - q) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    obtain ⟨i⟩ := hB
    have := (hT q hq).1 i
    omega
  have h1 : e = -(a * b) := by
    have h2 := he 0
    rw [hF 0] at h2
    have h3 : (∏ q ∈ T, ((0 : ℤ) - q)) * (a * b + e) = 0 := by linear_combination h2
    have := (mul_eq_zero.mp h3).resolve_left hQ
    linarith
  obtain ⟨p, hpp⟩ := chiX_poly cs μ (XA2 M s mk l)
  have h2 : Polynomial.X * p = Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X - C (a + b)) * ∏ q ∈ T, (Polynomial.X - C (q : ℤ))) := by
    apply Polynomial.funext
    intro x
    have h3 := he x
    rw [hF x, h1, hpp] at h3
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod]
    rw [h3]; ring
  have h3 := mul_left_cancel₀ X_ne_zero h2
  rw [hpp, h3]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod]

end L98G

namespace L98H
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)

/-- The good numbers: greater than the greatest mark `Mx`, smaller than `h' = 1 + ∑ m'_i`, prime to each mark `m'_i`. -/
noncomputable def TT {K : Type} [Fintype K] (Mx : ℕ) (mk' : K → ℕ) : Finset ℕ :=
  (Finset.Ioo Mx (1 + ∑ i, mk' i)).filter fun t => ∀ i, Nat.Coprime t (mk' i)

/-- A polynomial `∏ (t - e_i)` that vanishes at the distinct numbers of `U` is `∏_U (t - u)` times the product over the other `e_i`. -/
theorem split_roots (s : Multiset ℤ) (U : Finset ℤ) (hU : ∀ u ∈ U, u ∈ s) :
    ∃ s' : Multiset ℤ, s = U.val + s' := by
  have h1 : U.val ≤ s := (Multiset.le_iff_subset U.nodup).mpr fun u hu => hU u hu
  exact ⟨s - U.val, (add_tsub_cancel_of_le h1).symm⟩

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include m' hm' hmp' hmax' in
/-- `1` is a zero of `chi(θ^⊥)` when `θ^⊥` has a node: modulo 1 the only point has all roots zero. -/
theorem one_zero (hK : Nonempty K) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ') :
    P2T1.chiX cK μ' ⊤ 1 = 0 := by
  obtain ⟨i⟩ := hK
  have h1 := chi_eq_card m' 1 hm' hmp' hmax' (fun _ => Nat.coprime_one_left _) hμ' (top_flat cK)
  push_cast at h1
  rw [h1]
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ h2
  have h3 : F16.simpleRoot i ∈ mf cK (fun i : K => s i) Φ' 1 y := by rw [h2]; trivial
  rw [mem_mf m' 1 y] at h3
  have h4 := h3 (Pi.single i 1) (Φ'.simple_mem i) (Subsingleton.elim _ _)
  rw [sv_single, map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self, mul_one] at h4
  exact (m'.pos i).ne' h4

include m' hm' hmp' hmax' in
/-- Each good number is a zero of `chi(θ^⊥)`: there is no point modulo it (the bound of `θ^⊥` itself). -/
theorem good_zero {Mx : ℕ} {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ') {t : ℕ} (ht : t ∈ TT Mx mk') :
    P2T1.chiX cK μ' ⊤ t = 0 := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨h3, h4⟩ := Finset.mem_Ioo.mp h1
  have : NeZero t := ⟨by omega⟩
  by_contra h5
  have hd : Module.finrank ℝ (⊤ : Submodule ℝ (K →₀ ℝ)) = Fintype.card K := by rw [finrank_top, Module.finrank_finsupp_self]
  rcases bound_of_ne_zero m' t hm' hmp' hmax' h2 hμ' (top_flat cK) h5 with ⟨S, h6, h7⟩ | ⟨S, h6, h7⟩
  · rw [hd] at h6
    have h8 : S = Finset.univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) h6)
    rw [h8] at h7; omega
  · rw [hd] at h6
    have := Finset.card_le_univ S; omega

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/--
If the good numbers are `n - 4`, then `chi(θ^⊥) = (t - 1)(t - a)(t - b) ∏_T (t - q)` and `chi(A^X) = (t - 1)(t - (a + b)) ∏_T (t - q)`. -/
theorem last_zero_marks {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    {Mx : ℕ} (hMx : ∀ i, mk i ≤ Mx) (hcount : (TT Mx mk').card + 4 = Fintype.card B)
    (e : Fin (Fintype.card K) → ℕ) (he : ∀ t : ℤ, P2T1.chiX cK μ' ⊤ t = ∏ i, (t - e i)) :
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX cK μ' ⊤ t = (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (XA2 M s mk l) t = (t - 1) * (t - (a + b)) * ∏ q ∈ TT Mx mk', (t - q) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have h1e : ∃ i, e i = 1 := by
    have h2 := one_zero K m' hm' hmp' hmax' (Fintype.card_pos_iff.mp (by omega)) hμ'
    rw [he] at h2
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h2
    exact ⟨i, by omega⟩
  set T := TT Mx mk' with hT
  have hgood : ∀ t ∈ T, GoodT M K mk mk' μ' t := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
    obtain ⟨h3, _⟩ := Finset.mem_Ioo.mp h1
    exact ⟨fun i => lt_of_le_of_lt (hMx i) h3, h2, good_zero K m' hm' hmp' hmax' hμ' ht⟩
  -- the exponents as a multiset of integers
  let se : Multiset ℤ := (Finset.univ.val.map fun i => ((e i : ℕ) : ℤ))
  have hpe : ∀ t : ℤ, ∏ i, (t - e i) = ((se.map fun x => Polynomial.X - C x).prod).eval t := by
    intro t
    simp only [se, Multiset.map_map, Function.comp, Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    simp
  let U : Finset ℤ := insert 1 (T.image fun q : ℕ => (q : ℤ))
  have h1U : (1 : ℤ) ∉ T.image fun q : ℕ => (q : ℤ) := by
    intro h
    obtain ⟨q, hq, hq1⟩ := Finset.mem_image.mp h
    obtain ⟨i⟩ := hB
    have := (hgood q hq).1 i
    have := hmp i
    omega
  have hroot : ∀ u ∈ U, u ∈ se := by
    intro u hu
    have h2 : ((se.map fun x => Polynomial.X - C x).prod).IsRoot u := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · obtain ⟨i, hi⟩ := h1e
        rw [Polynomial.IsRoot, ← hpe]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; simp)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
        rw [Polynomial.IsRoot, ← hpe, ← he]
        exact (hgood q hq).2.2
    have h3 : ((se.map fun x => Polynomial.X - C x).prod).roots = se := Polynomial.roots_multiset_prod_X_sub_C se
    have h4 : (se.map fun x => Polynomial.X - C x).prod ≠ 0 := (Polynomial.monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x).ne_zero
    rw [← h3]
    exact (Polynomial.mem_roots h4).mpr h2
  obtain ⟨s', hs'⟩ := split_roots se U hroot
  have hcard : Multiset.card s' = 2 := by
    have h2 := congrArg Multiset.card hs'
    rw [Multiset.card_add] at h2
    have h3 : Multiset.card se = Fintype.card K := by simp [se]
    have h4 : U.card = T.card + 1 := by
      rw [Finset.card_insert_of_notMem h1U, Finset.card_image_of_injective _ Nat.cast_injective]
    have h5 : Multiset.card U.val = U.card := rfl
    omega
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, s' = {a, b} := by
    rcases Multiset.card_eq_two.mp hcard with ⟨a, b, h⟩
    exact ⟨a, b, h⟩
  have hF : ∀ t : ℤ, P2T1.chiX cK μ' ⊤ t = (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ T, (t - q) := by
    intro t
    rw [he, hpe, hs', hab, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul]
    have h6 : (U.val.map fun x => Polynomial.X - C x).prod = ∏ u ∈ U, (Polynomial.X - C u) := rfl
    rw [h6, Finset.prod_insert h1U, Finset.prod_image fun x _ y _ h => Nat.cast_injective h]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_prod,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, map_one]
    ring
  exact ⟨a, b, hF, L98G.last_zero m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' T hgood hcount hF⟩

end L98H

namespace L98I
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "Bf" => F16.CoxeterMatrix.geometricForm M

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0) {mk : B → ℕ}
  (hm : (fun i => (mk i : ℤ)) ∈ Φ.R) (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B)
  {l : B → ℤ} (hl : l ∈ Φ.R) (hp : val (Φ.cor (fun i => (mk i : ℤ))) l = -1)
  {Φ' : Datum K}

local notation "cK" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)
local notation "emb" => F13.Para.embed K
local notation "BK" => F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K)

variable (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include m h0 hm hmp hmax hK hc hl hp m' hm' hmp' hmax' in
/-- **The last zero of a flat with `D = 3`.** `X` is a flat on which `θ` and `l` vanish, `Y` its flat in `θ^⊥`. If `T` holds numbers greater than each mark,
prime to the marks of `θ^⊥` and zeros of `chi(θ^⊥ on Y)`, `dim Y = #T + 3`, `Y` is not in the plane of `2 l + θ`, no two mirrors of `θ^⊥` cut `Y` into
it, and `chi(θ^⊥ on Y) = (t - 1)(t - a)(t - b) ∏_T (t - q)`, then `chi(A^X) = (t - 1)(t - (a + b)) ∏_T (t - q)`. -/
theorem last_zero_gen {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ) {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius cK μ')
    {X : 𝒮} (hX : P2T1.IsFlat cs X) (hθX : ∀ x ∈ X, Bf (tv s mk) x = 0) (hlX : ∀ x ∈ X, Bf (sv s l) x = 0)
    (T : Finset ℕ) (hT : ∀ t ∈ T, (∀ i, mk i < t) ∧ (∀ i, Nat.Coprime t (mk' i)) ∧ P2T1.chiX cK μ' (YX M K X) t = 0)
    (hdim : Module.finrank ℝ (YX M K X) = T.card + 3)
    (hY0 : ¬ YX M K X ≤ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))))
    (hY2 : ∀ p ∈ IX cK (YX M K X), ∀ q ∈ IX cK (YX M K X),
      ¬ YX M K X ⊓ (PRINTBR.fixSp cK p ⊓ PRINTBR.fixSp cK q) ≤ LinearMap.ker (BK (sv (fun i : K => s i) (cf K mk l))))
    {a b : ℤ} (hF : ∀ t : ℤ, P2T1.chiX cK μ' (YX M K X) t = (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ T, (t - q)) (t : ℤ) :
    P2T1.chiX cs μ X t = (t - 1) * (t - (a + b)) * ∏ q ∈ T, (t - q) := by
  have hB : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  have hE := X_eq m h0 hm hmax K hK hc hl hp hX hθX hlX
  have hf := YX_flat M K X
  have h1 := wh_eq m h0 hm hmax K hK hc hl hp (YX M K X) (fun p hpr h => by
    refine iInf_le_of_le p (iInf_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, fun z hz' => h ?_⟩))
    have hz2 : emb z ∈ X := hz'
    have hz3 := hz2
    rw [hE] at hz3
    obtain ⟨⟨w, h2, h3⟩, h4⟩ := hz3
    rw [← F13.Para.embed_injective K h3]
    exact ⟨h2, (ker_cf m h0 hm K hK hc hl hp w).mpr (by rw [h3]; exact h4)⟩) hE
  have hgood : ∀ t ∈ T, L98Q.Good cK (fun i : K => s i) mk' (cf K mk l) (IX cK (YX M K X)) (YX M K X) t := by
    intro t ht
    obtain ⟨h2, h3, h4⟩ := hT t ht
    refine ⟨by obtain ⟨i⟩ := hB; have := h2 i; omega, h3, weight m h0 hm hmax K hK hc hl hp h2, ?_⟩
    rw [← chiX_eq_wh m' hm' hmp' hmax' hμ' hf]; exact h4
  have hF' : L98.wh (PRINTBR.fixSp cK) (IX cK (YX M K X)) (YX M K X) =
      (Polynomial.X - 1) * ((Polynomial.X - C a) * (Polynomial.X - C b)) * ∏ q ∈ T, (Polynomial.X - C (q : ℤ)) := by
    apply Polynomial.funext
    intro x
    rw [← chiX_eq_wh m' hm' hmp' hmax' hμ' hf, hF x]
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod]
  have h5 := L98Q.last_zero m' hm' hmp' hmax' hf (fun r hr => IX_refl hr) T hgood hdim hY0 hY2 hF'
  rw [chiX_eq_wh m hm hmp hmax hμ hX]
  unfold IX
  rw [h1]
  change (L98.wh (PRINTBR.fixSp cK) (IX cK (YX M K X)) _).eval t = _
  rw [h5]
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_prod]

end L98I

namespace L98J
open F1 F16 L93Core L93Glue Polynomial L98C L98P L98X L98F L98G L98H
open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "𝒮" => Submodule ℝ (B →₀ ℝ)
local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs
local notation "Bf" => F16.CoxeterMatrix.geometricForm M
local notation "α" => F16.simpleRoot

variable {s : B → ℝ} {Φ : Datum B} (m : Model cs s Φ) {s0 : ℝ} (h0 : ∀ i, s i = s0)

include m h0 in
/-- The datum reflection in a simple root is the simple reflection. -/
theorem sv_rf (i : B) (γ : B → ℤ) : sv s (rf Φ (Pi.single i 1) γ) = σ (cs.simple i) (sv s γ) := by
  have hB : Nonempty B := ⟨i⟩
  have h1 := pr_form m h0 (Φ.simple_mem i) γ
  rw [sv_single, h0, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have hs := s0_pos m h0
  have h2 : (val (Φ.cor (Pi.single i 1)) γ : ℝ) * s0 = 2 * Bf (α i) (sv s γ) := by
    apply mul_right_cancel₀ hs.ne'; linear_combination h1
  unfold rf
  rw [F16.Glue.geometricRepresentation_simple_apply, sv_sub, sv_smul, sv_single, h0, smul_smul, ← h2]

include m h0 in
/-- Two simple roots of a joined pair are conjugate. -/
theorem simple_conj {i j : B} (h : val (Φ.cor (Pi.single i 1)) (Pi.single j 1) = -1) : σ (cs.simple i * cs.simple j) (α i) = α j := by
  have hB : Nonempty B := ⟨i⟩
  have h' : val (Φ.cor (Pi.single j 1)) (Pi.single i 1) = -1 := by rw [pr_symm m h0 (Φ.simple_mem j) (Φ.simple_mem i), h]
  have e2 : rf Φ (Pi.single j 1) (Pi.single i 1) = Pi.single i 1 + Pi.single j 1 := by
    unfold rf; rw [h', neg_one_smul, sub_neg_eq_add]
  have e3 : rf Φ (Pi.single i 1) (rf Φ (Pi.single j 1) (Pi.single i 1)) = Pi.single j 1 := by
    rw [e2]; unfold rf; rw [val_add, Φ.cor_self _ (Φ.simple_mem i), h]; norm_num
  have h1 := sv_rf m h0 i (rf Φ (Pi.single j 1) (Pi.single i 1))
  rw [sv_rf m h0 j, e3, sv_single, sv_single, h0, h0, map_smul, map_smul] at h1
  have hs := (s0_pos m h0).ne'
  have h3 := congrArg (fun v => s0⁻¹ • v) h1
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at h3
  rw [F16.Glue.geometricRepresentation_mul_apply]; exact h3.symm

include m h0 in
/-- **All simple roots are conjugate** (irreducible, one root length). -/
theorem all_conj (I : Irr Φ) (i j : B) : ∃ w : W, σ w (α i) = α j := by
  have hB : Nonempty B := ⟨i⟩
  let S : Finset B := Finset.univ.filter fun j => ∃ w : W, σ w (α i) = α j
  have hS : S = Finset.univ := by
    by_contra hne
    have h1 : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, F16.Glue.geometricRepresentation_one_apply cs _⟩⟩
    obtain ⟨a, ha, b, hb, hab⟩ := I.conn S h1 hne
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hb).2
    have h2 : val (Φ.cor (Pi.single b 1)) (Pi.single a 1) = -1 := by
      have h3 : Φ.cor (Pi.single a 1) b = val (Φ.cor (Pi.single a 1)) (Pi.single b 1) := (val_single _ b).symm
      have hne' : a ≠ b := fun e => ha (e ▸ hb)
      have h4 := pr_ge m h0 (Φ.simple_mem a) (Φ.simple_mem b) (fun e => by
        have := congrFun e b; simp [hne'.symm] at this)
      rw [pr_symm m h0 (Φ.simple_mem b) (Φ.simple_mem a)]; omega
    apply ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, cs.simple b * cs.simple a * w, ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, hw, simple_conj m h0 h2]
  have := Finset.mem_univ j
  rw [← hS] at this
  exact (Finset.mem_filter.mp this).2

include m h0 in
/-- **All roots are conjugate.** -/
theorem root_conj (I : Irr Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : ∃ w : W, σ w (sv s β) = sv s γ := by
  obtain ⟨u, i, h1⟩ := (m.mem β).mp hβ
  obtain ⟨v, j, h2⟩ := (m.mem γ).mp hγ
  obtain ⟨w, hw⟩ := all_conj m h0 I i j
  refine ⟨v * w * u⁻¹, ?_⟩
  rw [h1, h2, map_smul, h0, h0, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply, hw]

variable {mk : B → ℕ} (hm : (fun i => (mk i : ℤ)) ∈ Φ.R)

include m h0 hm in

theorem a2_conj (I : Irr Φ) {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hp : val (Φ.cor β) γ = -1) :
    ∃ (w : W) (l : B → ℤ), l ∈ Φ.R ∧ val (Φ.cor (fun i => (mk i : ℤ))) l = -1 ∧
      (LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ))).map (σ w) = XA2 M s mk l := by
  have hB : Nonempty B := I.ne
  obtain ⟨w, hw⟩ := root_conj m h0 I hβ hm
  obtain ⟨v, j, h1⟩ := (m.mem γ).mp hγ
  obtain ⟨l, hl⟩ := m.act (w * v) j
  have hlR : l ∈ Φ.R := (m.mem l).mpr ⟨w * v, j, by rw [hl, map_smul]⟩
  have hlw : sv s l = σ w (sv s γ) := by
    rw [hl, h1, map_smul, map_smul, F16.Glue.geometricRepresentation_mul_apply]
  refine ⟨w, l, hlR, ?_, ?_⟩
  · have e1 := pr_form m h0 hm l
    have e2 := pr_form m h0 hβ γ
    rw [hp] at e2
    change _ = 2 * Bf (sv s fun i => (mk i : ℤ)) (sv s l) at e1
    rw [← hw, hlw, F16.Glue.geometricForm_geometricRepresentation] at e1
    have hs := pow_pos (s0_pos m h0) 2
    have : ((val (Φ.cor (fun i => (mk i : ℤ))) l : ℤ) : ℝ) = -1 := by
      apply mul_right_cancel₀ hs.ne'; push_cast at e2 ⊢; linarith
    exact_mod_cast this
  · ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change Bf (sv s fun i => (mk i : ℤ)) (σ w y) = 0
        rw [← hw, F16.Glue.geometricForm_geometricRepresentation]; exact h2
      · rw [hlw, F16.Glue.geometricForm_geometricRepresentation]; exact h3
    · rintro ⟨h2, h3⟩
      refine ⟨σ w⁻¹ x, ⟨?_, ?_⟩, F16.Glue.geometricRepresentation_apply_inv_apply cs w x⟩
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs w, hw, F16.Glue.geometricRepresentation_apply_inv_apply]; exact h2
      · rw [← F16.Glue.geometricForm_geometricRepresentation cs w, ← hlw, F16.Glue.geometricRepresentation_apply_inv_apply]; exact h3

include m hm in
theorem a2_flat {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) : P2T1.IsFlat cs (LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ))) := by
  obtain ⟨r1, h1, h2⟩ := root_mirror m hβ
  obtain ⟨r2, h3, h4⟩ := root_mirror m hγ
  refine ⟨{r1, r2}, by simp [h1, h3], ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Submodule.mem_iInf, forall_eq_or_imp, forall_eq]
  exact and_congr (h2 x).symm (h4 x).symm

variable (hmp : ∀ i, 1 ≤ mk i) (hmax : ∀ β ∈ Φ.R, ∀ i, β i ≤ mk i)
  (K : Set B) (hK : K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (tv s mk) = 0}) [Fintype K] [Fintype (F13.restrictMatrix M K).Group]
  (hc : Fintype.card K + 1 = Fintype.card B) {Φ' : Datum K}
  (m' : Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ') {mk' : K → ℕ}
  (hm' : (fun i => (mk' i : ℤ)) ∈ Φ'.R) (hmp' : ∀ i, 1 ≤ mk' i) (hmax' : ∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i)

include m h0 hm hmp hmax hK hc m' hm' hmp' hmax' in

theorem last_zero_all (hirr : F16.IsIrreducible M) {μ : 𝒮 → 𝒮 → ℤ} (hμ : P2T1.IsMobius cs μ)
    {μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ} (hμ' : P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ')
    {Mx : ℕ} (hMx : ∀ i, mk i ≤ Mx) (hcount : (TT Mx mk').card + 4 = Fintype.card B)
    (e : Fin (Fintype.card K) → ℕ) (he : ∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = ∏ i, (t - e i))
    {β γ : B → ℤ} (hβ : β ∈ Φ.R) (hγ : γ ∈ Φ.R) (hp : val (Φ.cor β) γ = -1) :
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t =
        (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ))) t = (t - 1) * (t - (a + b)) * ∏ q ∈ TT Mx mk', (t - q) := by
  have I := irr_of_model m hirr
  obtain ⟨w, l, hl, hp', hmap⟩ := a2_conj m h0 hm I hβ hγ hp
  obtain ⟨a, b, hF, hX⟩ := last_zero_marks m h0 hm hmp hmax K hK hc hl hp' m' hm' hmp' hmax' hμ hμ' hMx hcount e he
  refine ⟨a, b, hF, fun t => ?_⟩

  have hchi : P2T1.chiX cs μ ((LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ))).map (σ w)) t =
      P2T1.chiX cs μ (LinearMap.ker (Bf (sv s β)) ⊓ LinearMap.ker (Bf (sv s γ))) t :=
    HXP2L6AAux.sum_below_tr cs hμ w (a2_flat m hm hβ hγ) (fun z k => z * t ^ k)
  rw [← hchi, hmap]
  exact hX t

end L98J

namespace L98B
open F1 F16 L93Core L93Glue

def CLAUSE1 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) → (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X → ∀ (I : Finset W), (∀ r ∈ I, cs.IsReflection r) → ∀ (c : B → ℤ) (T : Finset ℕ),
    (∀ t ∈ T, L98Q.Good cs s mk c I X t) →
    (∀ S ⊆ I, X ⊓ S.inf (PRINTBR.fixSp cs) ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s c)) →
      Module.finrank ℝ (X ⊓ S.inf (PRINTBR.fixSp cs) : Submodule ℝ (B →₀ ℝ)) ≤ T.card) →
    ∃ e : ℤ, L98.whIn (PRINTBR.fixSp cs) I X (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s c))) =
      Polynomial.C e * ∏ t ∈ T, (Polynomial.X - Polynomial.C (t : ℤ))

def CLAUSE2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (l : B → ℤ), l ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l = -1 →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ), P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' →
    ∀ (Mx : ℕ), (∀ i, mk i ≤ Mx) → (L98H.TT Mx mk').card + 4 = Fintype.card B →
    ∀ (e : Fin (Fintype.card K) → ℕ), (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = ∏ i, (t - e i)) →
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t =
        (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (L98G.XA2 M s mk l) t = (t - 1) * (t - (a + b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)

def CLAUSE3 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R → (∀ i, 1 ≤ mk i) →
    (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (l : B → ℤ), l ∈ Φ.R → val (Φ.cor (fun i => (mk i : ℤ))) l = -1 →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ), P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' →
    ∀ (X : Submodule ℝ (B →₀ ℝ)), P2T1.IsFlat cs X →
    (∀ x ∈ X, F16.CoxeterMatrix.geometricForm M (L98P.tv s mk) x = 0) → (∀ x ∈ X, F16.CoxeterMatrix.geometricForm M (sv s l) x = 0) →
    ∀ (T : Finset ℕ), (∀ t ∈ T, (∀ i, mk i < t) ∧ (∀ i, Nat.Coprime t (mk' i)) ∧
      P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' (L98F.YX M K X) t = 0) →
    Module.finrank ℝ (L98F.YX M K X) = T.card + 3 →
    ¬ L98F.YX M K X ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (sv (fun i : K => s i) (L98P.cf K mk l))) →
    (∀ p ∈ L98X.IX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (L98F.YX M K X),
      ∀ q ∈ L98X.IX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (L98F.YX M K X),
      ¬ L98F.YX M K X ⊓ (PRINTBR.fixSp (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) p ⊓
        PRINTBR.fixSp (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) q) ≤
        LinearMap.ker (F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M K) (sv (fun i : K => s i) (L98P.cf K mk l)))) →
    ∀ (a b : ℤ), (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' (L98F.YX M K X) t =
      (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ T, (t - q)) →
    ∀ t : ℤ, P2T1.chiX cs μ X t = (t - 1) * (t - (a + b)) * ∏ q ∈ T, (t - q)

def CLAUSE4 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W),
    F16.IsIrreducible M → ∀ (s : B → ℝ) (Φ : Datum B), Model cs s Φ → ∀ (s0 : ℝ), (∀ i, s i = s0) → ∀ (mk : B → ℕ), (fun i => (mk i : ℤ)) ∈ Φ.R →
    (∀ i, 1 ≤ mk i) → (∀ β ∈ Φ.R, ∀ i, β i ≤ mk i) →
    ∀ (K : Set B), K = {i | F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (L98P.tv s mk) = 0} →
    ∀ [Fintype K] [Fintype (F13.restrictMatrix M K).Group], Fintype.card K + 1 = Fintype.card B →
    ∀ (Φ' : Datum K), Model (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) (fun i : K => s i) Φ' →
    ∀ (mk' : K → ℕ), (fun i => (mk' i : ℤ)) ∈ Φ'.R → (∀ i, 1 ≤ mk' i) → (∀ β ∈ Φ'.R, ∀ i, β i ≤ mk' i) →
    ∀ (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ), P2T1.IsMobius cs μ →
    ∀ (μ' : Submodule ℝ (K →₀ ℝ) → Submodule ℝ (K →₀ ℝ) → ℤ), P2T1.IsMobius (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' →
    ∀ (Mx : ℕ), (∀ i, mk i ≤ Mx) → (L98H.TT Mx mk').card + 4 = Fintype.card B →
    ∀ (e : Fin (Fintype.card K) → ℕ), (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t = ∏ i, (t - e i)) →
    ∀ (β γ : B → ℤ), β ∈ Φ.R → γ ∈ Φ.R → val (Φ.cor β) γ = -1 →
    ∃ a b : ℤ, (∀ t : ℤ, P2T1.chiX (CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M K)) μ' ⊤ t =
        (t - 1) * ((t - a) * (t - b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)) ∧
      ∀ t : ℤ, P2T1.chiX cs μ (LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s β)) ⊓ LinearMap.ker (F16.CoxeterMatrix.geometricForm M (sv s γ))) t =
        (t - 1) * (t - (a + b)) * ∏ q ∈ L98H.TT Mx mk', (t - q)

def UNIT_L98B : Prop := CLAUSE1 ∧ CLAUSE2 ∧ CLAUSE3 ∧ CLAUSE4

theorem unitProof_L98B : UNIT_L98B := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B W _ _ _ _ _ M cs s Φ m mk hm hmp hmax X hX I hI c T hT hd
    exact L98Q.whIn_eq m hm hmp hmax hX hI T hT hd
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc l hl hp Φ' m' mk' hm' hmp' hmax' μ hμ μ' hμ' Mx hMx hcount e he
    exact L98H.last_zero_marks m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' hMx hcount e he
  · intro B W _ _ _ _ _ M cs s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc l hl hp Φ' m' mk' hm' hmp' hmax' μ hμ μ' hμ' X hX hθX hlX T hT hdim hY0 hY2 a b hF t
    exact L98I.last_zero_gen m h0 hm hmp hmax K hK hc hl hp m' hm' hmp' hmax' hμ hμ' hX hθX hlX T hT hdim hY0 hY2 hF t
  · intro B W _ _ _ _ _ M cs hirr s Φ m s0 h0 mk hm hmp hmax K hK _ _ hc Φ' m' mk' hm' hmp' hmax' μ hμ μ' hμ' Mx hMx hcount e he β γ hβ hγ hp
    exact L98J.last_zero_all m h0 hm hmp hmax K hK hc m' hm' hmp' hmax' hirr hμ hμ' hMx hcount e he hβ hγ hp

end L98B
