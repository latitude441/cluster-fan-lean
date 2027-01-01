/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Conj86full

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace VI9TRC
open Finset F16 F48
open scoped Classical

/-- the product `f (m-1) * ... * f 1 * f 0`, with decreasing indices from left to right -/
def desc {R : Type*} [Monoid R] (f : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 => f m * desc f m

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}

/-- the slice `T_i`, `i ∈ ℤ`: the reflections `t_a` of the labels `a` of the column `i mod h` -/
noncomputable def T (χ : Bicolouring cs) (i : ℤ) : Finset W :=
  univ.filter fun t => ∃ a ∈ lev χ (i % (χ.order : ℤ)).toNat, rootRefl cs a = t

/-- `p ∈ 𝒫`: `p ≤_T c` and `p τ = τ p` -/
def InP (χ : Bicolouring cs) (τ p : W) : Prop := absLe cs p (RT.cox χ) ∧ p * τ = τ * p

/-- the vector space `𝔅` over `ℚ` with the basis `[p]`, `p ∈ 𝒫`: the families of coefficients -/
def NCA (χ : Bicolouring cs) (τ : W) : Type := {p : W // InP χ τ p} → ℚ

variable {χ : Bicolouring cs} {τ : W}

noncomputable instance : AddCommGroup (NCA χ τ) := inferInstanceAs (AddCommGroup ({p : W // InP χ τ p} → ℚ))
noncomputable instance : Module ℚ (NCA χ τ) := inferInstanceAs (Module ℚ ({p : W // InP χ τ p} → ℚ))

/-- the product: `[p][q] = [pq]` if `pq ≤_T c` and `ℓ(pq) = ℓ(p) + ℓ(q)`, and `0` otherwise, extended bilinearly -/
noncomputable instance : Mul (NCA χ τ) :=
  ⟨fun x y v => ∑ p : {p : W // InP χ τ p}, ∑ q : {q : W // InP χ τ q},
    if p.1 * q.1 = v.1 ∧ reflLength cs (p.1 * q.1) = reflLength cs p.1 + reflLength cs q.1 then x p * y q else 0⟩

noncomputable instance : One (NCA χ τ) := ⟨fun v => if v.1 = 1 then 1 else 0⟩

/-- the element `[p]` of `𝔅` (the basis vector if `p ∈ 𝒫`) -/
noncomputable def br (χ : Bicolouring cs) (τ p : W) : NCA χ τ := fun q => if q.1 = p then 1 else 0

theorem inP_iff (p : W) : (RT.Dc cs χ τ).P p ↔ InP χ τ p := by
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · calc p * τ = (τ * p * τ⁻¹) * τ := by rw [h]
      _ = τ * p := by group
  · rw [← h]; group

noncomputable def Phi (x : NCA χ τ) : RT.Alg (RT.Dc cs χ τ) :=
  RT.Alg.mk (fun v => if h : InP χ τ v then x ⟨v, h⟩ else 0) fun v hv => dif_neg fun h => hv ((inP_iff v).mpr h)

theorem Phi_co (x : NCA χ τ) (v : W) : (Phi x).co v = if h : InP χ τ v then x ⟨v, h⟩ else 0 := rfl

theorem Phi_co' (x : NCA χ τ) (v : {p : W // InP χ τ p}) : (Phi x).co v.1 = x v := by rw [Phi_co, dif_pos v.2]

theorem Phi_inj : Function.Injective (Phi : NCA χ τ → _) := fun x y h => funext fun v =>
  (Phi_co' x v).symm.trans ((congrArg (fun z => RT.Alg.co z v.1) h).trans (Phi_co' y v))

theorem Phi_add (x y : NCA χ τ) : Phi (x + y) = Phi x + Phi y := RT.Alg.ext' fun v => by
  rw [RT.co_add, Phi_co, Phi_co, Phi_co]
  split_ifs with h
  · rfl
  · simp

theorem Phi_smul (c : ℚ) (x : NCA χ τ) : Phi (c • x) = c • Phi x := RT.Alg.ext' fun v => by
  rw [RT.co_smul, Phi_co, Phi_co]
  split_ifs with h
  · rfl
  · simp

theorem Phi_zero : Phi (0 : NCA χ τ) = 0 := RT.Alg.ext' fun v => by
  rw [Phi_co]; split_ifs <;> rfl

theorem one_InP : InP χ τ 1 := (inP_iff 1).mp (RT.Dc cs χ τ).P_one

theorem Phi_one : Phi (1 : NCA χ τ) = 1 := RT.Alg.ext' fun v => by
  rw [Phi_co, RT.co_one]
  by_cases h : InP χ τ v
  · rw [dif_pos h]; rfl
  · rw [dif_neg h, if_neg]
    rintro rfl; exact h one_InP

theorem Phi_mul (x y : NCA χ τ) : Phi (x * y) = Phi y * Phi x := RT.Alg.ext' fun v => by
  rw [RT.co_mul]
  by_cases hv : InP χ τ v
  swap
  · rw [Phi_co, dif_neg hv]
    exact (Finset.sum_eq_zero fun p _ => if_neg fun h => hv ((inP_iff v).mp h.1)).symm
  rw [Phi_co, dif_pos hv, ← Fintype.sum_subtype_add_sum_subtype (InP χ τ) (fun p => if (RT.Dc cs χ τ).P v ∧ (RT.Dc cs χ τ).l p +
    (RT.Dc cs χ τ).l (v * p⁻¹) = (RT.Dc cs χ τ).l v then (Phi y).co p * (Phi x).co (v * p⁻¹) else 0),
    Finset.sum_eq_zero (s := (univ : Finset {p : W // ¬ InP χ τ p})) (fun p _ => by rw [Phi_co, dif_neg p.2]; simp), add_zero]
  change (∑ p : {p : W // InP χ τ p}, ∑ q : {q : W // InP χ τ q},
    if p.1 * q.1 = v ∧ reflLength cs (p.1 * q.1) = reflLength cs p.1 + reflLength cs q.1 then x p * y q else 0) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Phi_co' y q]
  by_cases h : InP χ τ (v * q.1⁻¹)
  · rw [Finset.sum_eq_single ⟨v * q.1⁻¹, h⟩]
    · rw [Phi_co, dif_pos h]
      have e : v * q.1⁻¹ * q.1 = v := by group
      dsimp only
      rw [e, mul_comm (y q)]
      refine if_congr ⟨fun h1 => ⟨(inP_iff v).mpr hv, ?_⟩, fun h1 => ⟨rfl, ?_⟩⟩ rfl rfl
      · have := h1.2; change reflLength cs q.1 + reflLength cs (v * q.1⁻¹) = reflLength cs v; omega
      · have : reflLength cs q.1 + reflLength cs (v * q.1⁻¹) = reflLength cs v := h1.2; omega
    · intro p _ hp
      refine if_neg fun h1 => hp (Subtype.ext ?_)
      dsimp only; rw [← h1.1]; group
    · intro h1; exact absurd (mem_univ _) h1
  · rw [Phi_co, dif_neg h, mul_zero, ite_self]
    refine Finset.sum_eq_zero fun p _ => if_neg fun h1 => h ?_
    rw [← h1.1, show p.1 * q.1 * q.1⁻¹ = p.1 by group]; exact p.2

noncomputable instance : Ring (NCA χ τ) :=
  { (inferInstance : AddCommGroup (NCA χ τ)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun x y z => Phi_inj (by rw [Phi_mul, Phi_mul, Phi_mul, Phi_mul, mul_assoc])
    one_mul := fun x => Phi_inj (by rw [Phi_mul, Phi_one, mul_one])
    mul_one := fun x => Phi_inj (by rw [Phi_mul, Phi_one, one_mul])
    zero_mul := fun x => Phi_inj (by rw [Phi_mul, Phi_zero, mul_zero])
    mul_zero := fun x => Phi_inj (by rw [Phi_mul, Phi_zero, zero_mul])
    left_distrib := fun x y z => Phi_inj (by rw [Phi_mul, Phi_add, Phi_add, Phi_mul, Phi_mul, add_mul])
    right_distrib := fun x y z => Phi_inj (by rw [Phi_mul, Phi_add, Phi_add, Phi_mul, Phi_mul, mul_add]) }

noncomputable instance : Algebra ℚ (NCA χ τ) :=
  Algebra.ofModule (fun c x y => Phi_inj (by rw [Phi_mul, Phi_smul, Phi_smul, Phi_mul, mul_smul_comm]))
    (fun c x y => Phi_inj (by rw [Phi_mul, Phi_smul, Phi_smul, Phi_mul, smul_mul_assoc]))

noncomputable def PhiL : NCA χ τ →ₗ[ℚ] RT.Alg (RT.Dc cs χ τ) where
  toFun := Phi
  map_add' := Phi_add
  map_smul' := Phi_smul

theorem PhiL_apply (x : NCA χ τ) : PhiL x = Phi x := rfl

theorem Phi_sum {ι : Type*} (s : Finset ι) (f : ι → NCA χ τ) : Phi (∑ i ∈ s, f i) = ∑ i ∈ s, Phi (f i) := map_sum PhiL f s

theorem Phi_sub (x y : NCA χ τ) : Phi (x - y) = Phi x - Phi y := map_sub PhiL x y

theorem Phi_br (p : W) : Phi (br χ τ p) = RT.e (RT.Dc cs χ τ) p := RT.Alg.ext' fun v => by
  rw [Phi_co, RT.co_e]
  by_cases h : InP χ τ v
  · rw [dif_pos h]
    refine if_congr ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩ rfl rfl
    have h1 : v = p := h1
    rw [← h1]; exact (inP_iff v).mpr h
  · rw [dif_neg h, if_neg]
    rintro ⟨h1, h2⟩; exact h (h1 ▸ (inP_iff p).mp h2)

theorem Phi_pow (x : NCA χ τ) (n : ℕ) : Phi (x ^ n) = Phi x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Phi_one]
  | succ n ih => rw [pow_succ, Phi_mul, ih, pow_succ']

theorem Phi_desc (f : ℕ → NCA χ τ) (m : ℕ) : Phi (desc f m) = Conj86.seg (fun i => Phi (f i)) 0 m := by
  induction m with
  | zero => exact Phi_one
  | succ m ih =>
    rw [desc, Phi_mul, ih, Conj86.seg_add]
    simp [Conj86.seg]

theorem Phi_list (l : List (NCA χ τ)) : Phi l.prod = (l.map Phi).reverse.prod := by
  induction l with
  | nil => exact Phi_one
  | cons a l ih => rw [List.prod_cons, Phi_mul, ih, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]

/-- the product rule of the print -/
theorem br_mul {p q : W} (hp : InP χ τ p) (hq : InP χ τ q) : br χ τ p * br χ τ q =
    if absLe cs (p * q) (RT.cox χ) ∧ reflLength cs (p * q) = reflLength cs p + reflLength cs q then br χ τ (p * q) else 0 := by
  apply Phi_inj
  rw [Phi_mul, Phi_br, Phi_br, RT.e_mul]
  have hc : (p * q) * τ = τ * (p * q) := by rw [mul_assoc, hq.2, ← mul_assoc, hp.2, mul_assoc]
  by_cases h1 : reflLength cs (p * q) = reflLength cs p + reflLength cs q
  · rw [if_pos ⟨(inP_iff q).mpr hq, (inP_iff p).mpr hp, by change reflLength cs q + reflLength cs p = _; rw [add_comm]; exact h1.symm⟩]
    by_cases h2 : absLe cs (p * q) (RT.cox χ)
    · rw [if_pos ⟨h2, h1⟩, Phi_br]
    · rw [if_neg fun h => h2 h.1, Phi_zero]
      exact RT.e_zero fun h => h2 h.1
  · rw [if_neg (c := absLe cs (p * q) (RT.cox χ) ∧ _) fun h => h1 h.2, Phi_zero]
    refine if_neg fun h => h1 ?_
    have h3 : reflLength cs q + reflLength cs p = reflLength cs (p * q) := h.2.2
    omega

theorem eq_sum_br (x : NCA χ τ) : x = ∑ p : {p : W // InP χ τ p}, x p • br χ τ p.1 := by
  funext v
  have : (∑ p : {p : W // InP χ τ p}, x p • br χ τ p.1) v = ∑ p : {p : W // InP χ τ p}, x p * (if v.1 = p.1 then 1 else 0) := by
    exact Finset.sum_apply v univ (fun p => (x p • br χ τ p.1 : {p : W // InP χ τ p} → ℚ))
  rw [this, Finset.sum_eq_single v]
  · simp
  · intro p _ hp; rw [if_neg fun h => hp (Subtype.ext h.symm), mul_zero]
  · intro h; exact absurd (mem_univ _) h

end Gen
end VI9TRC

namespace VI9TRC
open Finset F16 F48
open scoped Classical

/-! ### The product over the orbits of one slice -/
section Prod
variable {G : Type} [Group G] [Fintype G] {D : RT.Dat G} {τ : G}
open RT

theorem orb_disj {X : Finset G} (hX : Stab τ X) {t : G} (h : t ∉ X) : Disjoint (orb τ t) X := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  exact h (orb_sub hX hs' (orb_symm hs))

theorem sdiff_stab {X : Finset G} (hX : Stab τ X) (t : G) : Stab τ (X \ orb τ t) := by
  intro s hs
  rw [mem_sdiff] at hs ⊢
  refine ⟨hX s hs.1, fun h => hs.2 ?_⟩
  have h2 : τ * s * τ⁻¹ ∈ orb τ s := mem_orb.mpr ⟨1, by simp⟩
  rw [← orb_eq h, orb_eq h2]; exact self_mem_orb s

theorem union_stab {X Y : Finset G} (hX : Stab τ X) (hY : Stab τ Y) : Stab τ (X ∪ Y) := by
  intro s hs
  rcases mem_union.mp hs with h | h
  · exact mem_union_left _ (hX s h)
  · exact mem_union_right _ (hY s h)

theorem sg_orb_union {X : Finset G} (hX : Stab τ X) {t : G} (h : t ∉ X) : sg τ (orb τ t ∪ X) = - sg τ X := by
  have h1 : (orb τ t ∪ X).image (orb τ) = insert (orb τ t) (X.image (orb τ)) := by
    ext A
    simp only [mem_image, mem_union, mem_insert]
    constructor
    · rintro ⟨s, h2 | h2, rfl⟩
      · exact Or.inl (orb_eq h2)
      · exact Or.inr ⟨s, h2, rfl⟩
    · rintro (rfl | ⟨s, h2, rfl⟩)
      · exact ⟨t, Or.inl (self_mem_orb t), rfl⟩
      · exact ⟨s, Or.inr h2, rfl⟩
  have h2 : orb τ t ∉ X.image (orb τ) := by
    rw [mem_image]; rintro ⟨s, hs, h3⟩
    apply h; apply orb_sub hX hs; rw [h3]; exact self_mem_orb t
  unfold sg
  rw [h1, card_insert_of_notMem h2, pow_succ]; ring

theorem Ss_union {U : Finset G} (t : G) (hd : Disjoint (orb τ t) U) :
    Ss τ (orb τ t ∪ U) = Ss τ U ∪ (Ss τ U).image (fun X => orb τ t ∪ X) := by
  ext X
  simp only [Ss, mem_union, mem_image, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : t ∈ X
    · refine Or.inr ⟨X \ orb τ t, ⟨?_, sdiff_stab h2 t⟩, union_sdiff_of_subset (orb_sub h2 h)⟩
      intro s hs
      rw [mem_sdiff] at hs
      exact (mem_union.mp (h1 hs.1)).resolve_left hs.2
    · refine Or.inl ⟨fun s hs => ?_, h2⟩
      exact (mem_union.mp (h1 hs)).resolve_left fun h3 => Finset.disjoint_left.mp (orb_disj h2 h) h3 hs
  · rintro (⟨h1, h2⟩ | ⟨X, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨h1.trans subset_union_right, h2⟩
    · exact ⟨union_subset_union_right h1, union_stab (orb_stab t) h2⟩

theorem prod_orb {S : Finset G} (hT : IsSlice D τ S) (hS : Stab τ S) (l : List (Finset G)) (hl : l.Nodup)
    (h : ∀ O ∈ l, O ∈ S.image (orb τ)) :
    (l.map fun O => 1 - e D (pi O)).prod = As D τ (l.toFinset.biUnion id) ∧ l.toFinset.biUnion id ⊆ S ∧
      Stab τ (l.toFinset.biUnion id) := by
  induction l with
  | nil =>
    refine ⟨?_, by simp, by intro s hs; simp at hs⟩
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil, biUnion_empty, As]
    have : Ss τ (∅ : Finset G) = {∅} := by
      ext X; simp only [Ss, powerset_empty, mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; intro s hs; simp at hs⟩⟩
    rw [this, sum_singleton, RT.pi_empty, e_one]; simp [sg]
  | cons O l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (List.nodup_cons.mp hl).2 fun O' h' => h O' (List.mem_cons_of_mem _ h')
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (h O List.mem_cons_self)
    set U := l.toFinset.biUnion id with hU
    have htU : t ∉ U := by
      rw [hU, mem_biUnion]
      rintro ⟨O', hO', h4⟩
      obtain ⟨t', _, rfl⟩ := mem_image.mp (h O' (List.mem_cons_of_mem _ (List.mem_toFinset.mp hO')))
      have : orb τ t = orb τ t' := orb_eq h4
      exact (List.nodup_cons.mp hl).1 (this ▸ List.mem_toFinset.mp hO')
    have hd := orb_disj h3 htU
    have e1 : (orb τ t :: l).toFinset.biUnion id = orb τ t ∪ U := by
      rw [List.toFinset_cons, biUnion_insert]; rfl
    rw [e1]
    have hOS := orb_sub hS ht
    refine ⟨?_, union_subset hOS h2, union_stab (orb_stab t) h3⟩
    rw [List.map_cons, List.prod_cons, h1, sub_mul, one_mul]
    unfold As
    have hdj : Disjoint (Ss τ U) ((Ss τ U).image fun X => orb τ t ∪ X) := by
      rw [Finset.disjoint_left]
      intro X hX hX'
      obtain ⟨Y, _, rfl⟩ := mem_image.mp hX'
      exact htU ((mem_powerset.mp (mem_filter.mp hX).1) (mem_union_left _ (self_mem_orb t)))
    have hXU : ∀ X ∈ Ss τ U, X ⊆ U ∧ Stab τ X := fun X hX => ⟨mem_powerset.mp (mem_filter.mp hX).1, (mem_filter.mp hX).2⟩
    rw [Ss_union t hd, sum_union hdj, sum_image, Finset.mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    · congr 1
      refine Finset.sum_congr rfl fun X hX => ?_
      have hX' := hXU X hX
      have hdX : Disjoint (orb τ t) X := Finset.disjoint_of_subset_right hX'.1 hd
      rw [mul_smul_comm, slice_mul hT (mem_filter.mpr ⟨mem_powerset.mpr hOS, orb_stab t⟩)
        (mem_filter.mpr ⟨mem_powerset.mpr (hX'.1.trans h2), hX'.2⟩), if_pos hdX, sg_orb_union hX'.2 fun h => htU (hX'.1 h), neg_smul]
    · intro X hX Y hY hXY
      have a1 := Finset.disjoint_of_subset_right (hXU X hX).1 hd
      have a2 := Finset.disjoint_of_subset_right (hXU Y hY).1 hd
      have hXY : orb τ t ∪ X = orb τ t ∪ Y := hXY
      rw [← union_sdiff_cancel_left a1, hXY, union_sdiff_cancel_left a2]

end Prod

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}

/-- `z = ∑ [p]`, `p ∈ 𝒫` -/
noncomputable def zz (χ : Bicolouring cs) (τ : W) : NCA χ τ := ∑ p : {p : W // InP χ τ p}, br χ τ p.1

/-- `a_i = ∏ (1 - [ϖ(O)])` over the orbits `O` of the conjugation by `τ` on `T_i` -/
noncomputable def aa (χ : Bicolouring cs) (τ : W) (i : ℤ) : NCA χ τ :=
  (((T χ i).image (RT.orb τ)).toList.map fun O => 1 - br χ τ (RT.pi O)).prod

variable {χ : Bicolouring cs} {τ : W}

theorem T_ts {i : ℤ} {n : ℕ} (h : i % (χ.order : ℤ) = (n : ℤ) % (χ.order : ℤ)) : T χ i = RT.Ts χ n := by
  unfold T RT.Ts
  rw [h, ← Int.natCast_mod, Int.toNat_natCast]

theorem T_nat (n : ℕ) : T χ (n : ℤ) = RT.Ts χ n := T_ts rfl

theorem exists_nat (h : 0 < χ.order) (i : ℤ) : ∃ n : ℕ, i % (χ.order : ℤ) = (n : ℤ) % (χ.order : ℤ) := by
  have h1 : (χ.order : ℤ) ≠ 0 := by exact_mod_cast h.ne'
  exact ⟨(i % (χ.order : ℤ)).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h1), Int.emod_emod_of_dvd _ dvd_rfl]⟩

theorem T_add {i : ℤ} {n : ℕ} (h : i % (χ.order : ℤ) = (n : ℤ) % (χ.order : ℤ)) (m : ℕ) : T χ (i + m) = RT.Ts χ (n + m) :=
  T_ts (by push_cast; exact Int.ModEq.add_right _ h)

theorem stab_T (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ) : RT.Stab τ (T χ i) :=
  (RT.stab_iff τ _).mpr (hτ i)

theorem Phi_aa (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ) :
    Phi (aa χ τ i) = RT.As (RT.Dc cs χ τ) τ (T χ i) := by
  obtain ⟨n, hn⟩ := exists_nat (χ := χ) (by omega) i
  have hS : RT.IsSlice (RT.Dc cs χ τ) τ (T χ i) := by rw [T_ts hn]; exact RT.isSlice hL h2 τ n
  have hst := stab_T hτ i
  unfold aa
  rw [Phi_list, List.map_map, ← List.map_reverse]
  have e : (Phi ∘ fun O => 1 - br χ τ (RT.pi O)) = fun O => 1 - RT.e (RT.Dc cs χ τ) (RT.pi O) := by
    funext O; simp only [Function.comp]; rw [Phi_sub, Phi_one, Phi_br]
  rw [e, (prod_orb hS hst _ (List.nodup_reverse.mpr (nodup_toList _)) fun O hO => by
    rw [List.mem_reverse, mem_toList] at hO; exact hO).1]
  congr 1
  ext s
  simp only [mem_biUnion, List.mem_toFinset, List.mem_reverse, mem_toList, mem_image, id]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hs⟩; exact RT.orb_sub hst ht hs
  · intro hs; exact ⟨_, ⟨s, hs, rfl⟩, RT.self_mem_orb s⟩

/-- `a_i` is the signed sum over the stable subsets -/
theorem aa_sum (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ) :
    aa χ τ i = ∑ Y ∈ (T χ i).powerset.filter (fun Y => ∀ t ∈ Y, τ * t * τ⁻¹ ∈ Y),
      (-1 : ℚ) ^ (Y.image (RT.orb τ)).card • br χ τ (RT.pi Y) := by
  apply Phi_inj
  rw [Phi_aa hL h2 hτ, Phi_sum]
  refine Finset.sum_congr (by unfold RT.Ss RT.Stab; congr!) fun Y _ => ?_
  rw [Phi_smul, Phi_br]; rfl

theorem Phi_zz : Phi (zz χ τ) = RT.Zz (RT.Dc cs χ τ) := by
  unfold zz RT.Zz
  rw [Phi_sum, ← Fintype.sum_subtype_add_sum_subtype (InP χ τ) (fun p => RT.e (RT.Dc cs χ τ) p),
    Finset.sum_eq_zero (s := (univ : Finset {p : W // ¬ InP χ τ p})) (fun p _ => RT.e_zero fun h => p.2 ((inP_iff _).mp h)), add_zero]
  exact Finset.sum_congr rfl fun p _ => Phi_br _

theorem zz_central (x : NCA χ τ) : zz χ τ * x = x * zz χ τ := by
  apply Phi_inj
  rw [Phi_mul, Phi_mul, Phi_zz]
  exact RT.Zz_comm (RlApi.reflLength_conj cs) _

/-- **Lemma 9.29, the period** -/
theorem period (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ) :
    desc (fun j => aa χ τ (i + j)) χ.order * zz χ τ = 1 ∧ zz χ τ * desc (fun j => aa χ τ (i + j)) χ.order = 1 := by
  have key : desc (fun j => aa χ τ (i + j)) χ.order * zz χ τ = 1 := by
    apply Phi_inj
    obtain ⟨n, hn⟩ := exists_nat (χ := χ) (by omega) i
    have hS := RT.isSlice (cs := cs) hL h2 τ
    have hτ' : ∀ n : ℕ, (RT.Ts χ n).image (fun t => τ * t * τ⁻¹) = RT.Ts χ n := fun n => by rw [← T_nat]; exact hτ n
    have hp := RT.period_all (D := RT.Dc cs χ τ) (RlApi.reflLength_conj cs) (fun n => RT.As (RT.Dc cs χ τ) τ (RT.Ts χ n)) χ.order
      (fun i => by rw [RT.Ts_period]) (fun i => RT.aug_As (hS i)) (by omega)
      (RT.period_one τ (RT.Ts χ) hS χ.order fun v hv => RT.rising_stab hL h2 τ hτ' hv) n
    rw [Phi_mul, Phi_desc, Phi_zz, Phi_one, ← RT.Zz_comm (RlApi.reflLength_conj cs), ← hp]
    congr 1
    refine RT.seg_congr _ _ _ fun k _ => ?_
    rw [Phi_aa hL h2 hτ, zero_add, T_add hn]
  exact ⟨key, by rw [zz_central]; exact key⟩

end Gen
end VI9TRC

namespace VI9TRC
open Finset F16 F48
open scoped Classical

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}

/-- `α(y) = c^(-l) y c^l` on `W` -/
noncomputable def al (χ : Bicolouring cs) (l : ℤ) (y : W) : W := RT.cox χ ^ (-l) * y * RT.cox χ ^ l

/-- the map `α` of `𝔅`: the coefficient of `α(x)` at `v` is the coefficient of `x` at `α⁻¹(v) = c^l v c^(-l)` -/
noncomputable def alB (χ : Bicolouring cs) (τ : W) (l : ℤ) (x : NCA χ τ) : NCA χ τ :=
  fun v => if h : InP χ τ (RT.cox χ ^ l * v.1 * RT.cox χ ^ (-l)) then x ⟨_, h⟩ else 0

/-- `q(p) = α^(r-1)(p) ... α(p) p` -/
noncomputable def qp (χ : Bicolouring cs) (l : ℤ) (r : ℕ) (p : W) : W := desc (fun m => (al χ l)^[m] p) r

/-- `x(p) = q(p)⁻¹ c` -/
noncomputable def xp (χ : Bicolouring cs) (l : ℤ) (r : ℕ) (p : W) : W := (qp χ l r p)⁻¹ * RT.cox χ

/-- `p` is admissible: `q(p) ≤_T c` and `ℓ(q(p)) = r ℓ(p)` -/
def Adm (χ : Bicolouring cs) (l : ℤ) (r : ℕ) (p : W) : Prop :=
  absLe cs (qp χ l r p) (RT.cox χ) ∧ reflLength cs (qp χ l r p) = r * reflLength cs p

/-- the number of the cosets `C ∈ W/W(x(p))` with `w C = C c^l p` -/
noncomputable def nfix (χ : Bicolouring cs) (l : ℤ) (r : ℕ) (w p : W) : ℕ :=
  Set.ncard {C : Set W | (∃ u : W, C = (fun y => u * y) '' (RT.Par cs (xp χ l r p) : Set W)) ∧
    (fun y => w * y) '' C = (fun y => y * (RT.cox χ ^ l * p)) '' C}

/-- the linear map `φ_w : 𝔅 → ℚ` -/
noncomputable def ph (χ : Bicolouring cs) (τ : W) (l : ℤ) (r : ℕ) (w : W) : NCA χ τ →ₗ[ℚ] ℚ where
  toFun x := ∑ p : {p : W // InP χ τ p}, x p * (if Adm χ l r p.1 then (nfix χ l r w p.1 : ℚ) else 0)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => add_mul (x p) (y p) _
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => mul_assoc c (x p) _

variable {χ : Bicolouring cs} {τ : W}

theorem ph_br (l : ℤ) (r : ℕ) (w : W) {p : W} (hp : InP χ τ p) :
    ph χ τ l r w (br χ τ p) = if Adm χ l r p then (nfix χ l r w p : ℚ) else 0 := by
  change ∑ q : {p : W // InP χ τ p}, (if q.1 = p then (1 : ℚ) else 0) * _ = _
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · rw [if_pos rfl, one_mul]
  · intro q _ hq; rw [if_neg fun h => hq (Subtype.ext h), zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-! ### The arithmetic of a sector -/

/-- The sector condition: `k ≥ 2`, `2 k = j L - e`, `L = r e`, `L = h + 2`, `r, e ≥ 1` -/
structure Sector (h k : ℕ) (j : ℤ) (r e : ℕ) : Prop where
  k_ge : 2 ≤ k
  r_pos : 1 ≤ r
  e_pos : 1 ≤ e
  eq_k : 2 * (k : ℤ) = j * ((h : ℤ) + 2) - e
  eq_L : (h : ℤ) + 2 = r * e

theorem Sector.sec {h k : ℕ} {j : ℤ} {r e : ℕ} (S : Sector h k j r e) (h2 : 2 ≤ h) {l : ℤ} (hl : l = k - j) :
    ∃ n : ℕ, l = n ∧ RT.Sec h k n r e := by
  have h1 : (h : ℤ) * k = l * (h + 2) + e := by rw [hl]; linear_combination -S.eq_k
  have h3 : (e : ℤ) ≤ h + 2 := by
    rw [S.eq_L]
    have := S.r_pos
    exact_mod_cast Nat.le_mul_of_pos_left e (by omega)
  have h4 : 0 ≤ l := by
    by_contra h5
    have h6 : l ≤ -1 := by omega
    have h7 : l * ((h : ℤ) + 2) ≤ -1 * (h + 2) := mul_le_mul_of_nonneg_right h6 (by positivity)
    have h8 : (0 : ℤ) < (h : ℤ) * k := by have := S.k_ge; positivity
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h4
  exact ⟨n, rfl, ⟨S.e_pos, S.r_pos, by exact_mod_cast S.eq_L.symm, by exact_mod_cast h1⟩⟩

/-! ### Powers of `c` -/

theorem conj_aux {G : Type*} [Group G] (c g p : G) (h : Commute g c) : (g * p * g⁻¹)⁻¹ * c = g * (p⁻¹ * c) * g⁻¹ := by
  calc (g * p * g⁻¹)⁻¹ * c = g * p⁻¹ * (g⁻¹ * c) := by group
    _ = g * p⁻¹ * (c * g⁻¹) := by rw [h.inv_left.eq]
    _ = _ := by group

theorem InP_conj (hτ : Commute (RT.cox χ) τ) (l : ℤ) {p : W} (hp : InP χ τ p) : InP χ τ (RT.cox χ ^ l * p * RT.cox χ ^ (-l)) := by
  have hc : Commute (RT.cox χ ^ l) τ := hτ.zpow_left l
  have hi : (RT.cox χ ^ l)⁻¹ = RT.cox χ ^ (-l) := (zpow_neg _ _).symm
  refine ⟨?_, ?_⟩
  · have h3 := (RlApi.absLe_iff cs _ _).mp hp.1
    rw [RlApi.absLe_iff, ← hi, RlApi.reflLength_conj, conj_aux _ _ p ((Commute.refl (RT.cox χ)).zpow_left l), RlApi.reflLength_conj]
    exact h3
  · rw [← hi]
    calc RT.cox χ ^ l * p * (RT.cox χ ^ l)⁻¹ * τ = RT.cox χ ^ l * p * ((RT.cox χ ^ l)⁻¹ * τ) := by group
      _ = RT.cox χ ^ l * (p * τ) * (RT.cox χ ^ l)⁻¹ := by rw [hc.inv_left.eq]; group
      _ = (RT.cox χ ^ l * τ) * p * (RT.cox χ ^ l)⁻¹ := by rw [hp.2]; group
      _ = _ := by rw [hc.eq]; group

theorem alB_inv (hτ : Commute (RT.cox χ) τ) (l : ℤ) (x : NCA χ τ) : alB χ τ l (alB χ τ (-l) x) = x := by
  funext v
  have h := InP_conj hτ l v.2
  have h' : InP χ τ (RT.cox χ ^ (-l) * (RT.cox χ ^ l * v.1 * RT.cox χ ^ (-l)) * RT.cox χ ^ (- -l)) := InP_conj hτ (-l) h
  change (if h : InP χ τ (RT.cox χ ^ l * v.1 * RT.cox χ ^ (-l)) then alB χ τ (-l) x ⟨_, h⟩ else 0) = _
  rw [dif_pos h]
  change (if h : InP χ τ (RT.cox χ ^ (-l) * (RT.cox χ ^ l * v.1 * RT.cox χ ^ (-l)) * RT.cox χ ^ (- -l)) then x ⟨_, h⟩ else 0) = _
  rw [dif_pos h']
  congr 1; apply Subtype.ext; dsimp only; group

theorem alB_bij (hτ : Commute (RT.cox χ) τ) (l : ℤ) : Function.Bijective (alB χ τ l) :=
  Function.bijective_iff_has_inverse.mpr ⟨alB χ τ (-l), fun x => by have := alB_inv hτ (-l) x; rwa [neg_neg] at this, alB_inv hτ l⟩

theorem DP_conj (hτ : Commute (RT.cox χ) τ) (n : ℕ) (x : W) :
    (RT.Dc cs χ τ).P (((RT.cox χ ^ n)⁻¹)⁻¹ * x * (RT.cox χ ^ n)⁻¹) ↔ (RT.Dc cs χ τ).P x := by
  rw [inP_iff, inP_iff]
  have e : ∀ y : W, RT.cox χ ^ (n : ℤ) * y * RT.cox χ ^ (-(n : ℤ)) = ((RT.cox χ ^ n)⁻¹)⁻¹ * y * (RT.cox χ ^ n)⁻¹ := by
    intro y; rw [zpow_neg, zpow_natCast, inv_inv]
  constructor
  · intro h
    have := InP_conj hτ (-(n : ℤ)) h
    rw [neg_neg, zpow_neg, zpow_natCast] at this
    convert this using 1; group
  · intro h; rw [← e]; exact InP_conj hτ _ h

theorem Dl_conj (n : ℕ) (x : W) :
    (RT.Dc cs χ τ).l (((RT.cox χ ^ n)⁻¹)⁻¹ * x * (RT.cox χ ^ n)⁻¹) = (RT.Dc cs χ τ).l x := by
  rw [inv_inv]; exact RlApi.reflLength_conj cs _ _

theorem Phi_alB (hτ : Commute (RT.cox χ) τ) (n : ℕ) (x : NCA χ τ) :
    Phi (alB χ τ n x) = RT.conjA (RT.Dc cs χ τ) (RT.cox χ ^ n)⁻¹ (Dl_conj n) (DP_conj hτ n) (Phi x) := by
  apply RT.Alg.ext'
  intro v
  change _ = (Phi x).co (((RT.cox χ ^ n)⁻¹)⁻¹ * v * (RT.cox χ ^ n)⁻¹)
  have e : ((RT.cox χ ^ n)⁻¹)⁻¹ * v * (RT.cox χ ^ n)⁻¹ = RT.cox χ ^ (n : ℤ) * v * RT.cox χ ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_inv]
  rw [Phi_co, Phi_co]
  by_cases h : InP χ τ v
  · rw [dif_pos h]
    change (if h : InP χ τ (RT.cox χ ^ (n : ℤ) * v * RT.cox χ ^ (-(n : ℤ))) then x ⟨_, h⟩ else 0) = _
    simp only [e]
  · rw [dif_neg h, dif_neg]
    intro h1; exact h ((inP_iff v).mp ((DP_conj hτ n v).mp ((inP_iff _).mpr h1)))

theorem al_nat (n : ℕ) (y : W) : al χ n y = (RT.cox χ ^ n)⁻¹ * y * ((RT.cox χ ^ n)⁻¹)⁻¹ := by
  unfold al; rw [zpow_neg, zpow_natCast, inv_inv]

theorem alB_mul (hτ : Commute (RT.cox χ) τ) (n : ℕ) (x y : NCA χ τ) : alB χ τ n (x * y) = alB χ τ n x * alB χ τ n y :=
  Phi_inj (by rw [Phi_alB hτ, Phi_mul, map_mul, Phi_mul, Phi_alB hτ, Phi_alB hτ])

theorem alB_br (hτ : Commute (RT.cox χ) τ) (n : ℕ) (p : W) : alB χ τ n (br χ τ p) = br χ τ (al χ n p) :=
  Phi_inj (by rw [Phi_alB hτ, Phi_br, Phi_br, RT.conjA_e, al_nat])

theorem alB_zz (hτ : Commute (RT.cox χ) τ) (n : ℕ) : alB χ τ n (zz χ τ) = zz χ τ := by
  apply Phi_inj
  rw [Phi_alB hτ, Phi_zz]
  unfold RT.Zz
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (MulAut.conj (RT.cox χ ^ n)⁻¹).toEquiv (fun q => RT.e (RT.Dc cs χ τ) q)]
  exact Finset.sum_congr rfl fun p _ => by rw [RT.conjA_e]; rfl

theorem al_iter (n m : ℕ) (p : W) : (al χ n)^[m] p = ((RT.cox χ ^ n)⁻¹) ^ m * p * (((RT.cox χ ^ n)⁻¹) ^ m)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, al_nat, pow_succ']; group

theorem qp_nat (n r : ℕ) (p : W) : qp χ n r p = Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p := by
  unfold qp
  induction r with
  | zero => rfl
  | succ r ih => rw [desc, ih, Conj86.qprod, al_iter]

theorem adm_nat (n r : ℕ) (p : W) : Adm χ n r p ↔ reflLength cs (Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p) = r * reflLength cs p ∧
    reflLength cs (Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p) + reflLength cs ((Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p)⁻¹ * RT.cox χ) =
      reflLength cs (RT.cox χ) := by
  unfold Adm; rw [qp_nat, RlApi.absLe_iff]; exact and_comm

theorem comm_facts {n r : ℕ} (hτ : τ = RT.cox χ ^ (n * r + 1)) :
    Commute ((RT.cox χ ^ n)⁻¹) (RT.cox χ) ∧ Commute (RT.cox χ) τ ∧ Commute ((RT.cox χ ^ n)⁻¹) τ ∧
      ((RT.cox χ ^ n)⁻¹) ^ r = RT.cox χ * τ⁻¹ := by
  have hac : Commute ((RT.cox χ ^ n)⁻¹) (RT.cox χ) := ((Commute.refl (RT.cox χ)).pow_left n).inv_left
  refine ⟨hac, by rw [hτ]; exact (Commute.refl _).pow_right _, by rw [hτ]; exact hac.pow_right _, ?_⟩
  rw [hτ, inv_pow, ← pow_mul, pow_succ']; group

theorem nfix_nat {n r : ℕ} (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) {p : W} (hp : InP χ τ p) :
    (nfix χ n r w p : ℚ) = (Conj86.fixCount (RT.Par cs) w ((Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p)⁻¹ * RT.cox χ)
      (((RT.cox χ ^ n)⁻¹)⁻¹ * p) : ℚ) / Nat.card (RT.Par cs ((Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p)⁻¹ * RT.cox χ)) := by
  obtain ⟨h1, _, _, h4⟩ := comm_facts hτ
  rw [← RT.coset_count w _ _ 0 (RT.mult_comm (l := 0) h1 h4 ((inP_iff p).mpr hp).2) _ rfl]
  congr 1
  unfold nfix xp
  rw [qp_nat, ← Set.ncard_coe_finset]
  congr 1
  ext C
  rw [coe_filter, Set.mem_setOf_eq, Set.mem_setOf_eq, and_iff_right (mem_univ _), pow_zero, mul_one, inv_inv, zpow_natCast]
  refine and_congr (exists_congr fun u => ?_) ?_
  · have : (fun y => u * y) '' (RT.Par cs ((Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p)⁻¹ * RT.cox χ) : Set W) =
        {v | u⁻¹ * v ∈ RT.Par cs ((Conj86.qprod ((RT.cox χ ^ n)⁻¹) r p)⁻¹ * RT.cox χ)} := by
      ext v
      constructor
      · rintro ⟨y, hy, rfl⟩; change u⁻¹ * (u * y) ∈ RT.Par cs _; rw [inv_mul_cancel_left]; exact hy
      · intro hv; exact ⟨u⁻¹ * v, hv, mul_inv_cancel_left _ _⟩
    rw [this]
  · set b := RT.cox χ ^ n * p
    have a1 : ∀ v, v ∈ (fun y => w * y) '' C ↔ w⁻¹ * v ∈ C := fun v =>
      ⟨by rintro ⟨y, hy, rfl⟩; change w⁻¹ * (w * y) ∈ C; rwa [inv_mul_cancel_left], fun h => ⟨_, h, mul_inv_cancel_left _ _⟩⟩
    have a2 : ∀ v, v ∈ (fun y => y * b) '' C ↔ v * b⁻¹ ∈ C := fun v =>
      ⟨by rintro ⟨y, hy, rfl⟩; change y * b * b⁻¹ ∈ C; rwa [mul_inv_cancel_right], fun h => ⟨_, h, inv_mul_cancel_right _ _⟩⟩
    constructor
    · intro h; ext v
      change w⁻¹ * v * b ∈ C ↔ v ∈ C
      rw [mul_assoc, ← a1, h, a2, mul_inv_cancel_right]
    · intro h; ext v
      rw [a1, a2]
      have : v * b⁻¹ ∈ {v | w⁻¹ * v * b ∈ C} ↔ v * b⁻¹ ∈ C := by rw [h]
      rw [← this]
      change _ ↔ w⁻¹ * (v * b⁻¹) * b ∈ C
      rw [show w⁻¹ * (v * b⁻¹) * b = w⁻¹ * v by group]

theorem val_nat {n r : ℕ} (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) {p : W} (hp : InP χ τ p) :
    (if Adm χ n r p then (nfix χ n r w p : ℚ) else 0) = RT.Nw cs χ ((RT.cox χ ^ n)⁻¹) r w p := by
  unfold RT.Nw
  exact if_congr (adm_nat n r p) (nfix_nat hτ w hp) rfl

theorem ph_Fl {n r : ℕ} (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) (x : NCA χ τ) :
    ph χ τ n r w x = RT.Fl (RT.Dc cs χ τ) (RT.Nw cs χ ((RT.cox χ ^ n)⁻¹) r w) (Phi x) := by
  change _ = ∑ p, (Phi x).co p * RT.Nw cs χ ((RT.cox χ ^ n)⁻¹) r w p
  rw [← Fintype.sum_subtype_add_sum_subtype (InP χ τ) (fun p => (Phi x).co p * RT.Nw cs χ ((RT.cox χ ^ n)⁻¹) r w p),
    Finset.sum_eq_zero (s := (univ : Finset {p : W // ¬ InP χ τ p})) (fun p _ => by rw [Phi_co, dif_neg p.2, zero_mul]), add_zero]
  exact Finset.sum_congr rfl fun p _ => by rw [Phi_co', val_nat hτ w p.2]

/-- **Lemma 9.35, the twisted trace** -/
theorem twist {n r : ℕ} (hr : 0 < r) (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) (x y : NCA χ τ) :
    ph χ τ n r w (y * x) = ph χ τ n r w (alB χ τ n x * y) := by
  obtain ⟨_, h2, _, h4⟩ := comm_facts hτ
  set a := (RT.cox χ ^ n)⁻¹ with ha
  have hbr : ∀ p q : W, InP χ τ p → InP χ τ q → ph χ τ n r w (br χ τ p * br χ τ q) = ph χ τ n r w (br χ τ (al χ n q) * br χ τ p) := by
    intro p q hp hq
    have hq' : InP χ τ (al χ n q) := by have := InP_conj h2 (-(n : ℤ)) hq; rwa [neg_neg] at this
    have key : ∀ s t : W, InP χ τ s → InP χ τ t → ph χ τ n r w (br χ τ s * br χ τ t) =
        if reflLength cs t + reflLength cs s = reflLength cs (s * t) then RT.Nw cs χ a r w (s * t) else 0 := by
      intro s t hs ht
      rw [br_mul hs ht]
      have hc : (s * t) * τ = τ * (s * t) := by rw [mul_assoc, ht.2, ← mul_assoc, hs.2, mul_assoc]
      by_cases h5 : reflLength cs (s * t) = reflLength cs s + reflLength cs t
      · rw [if_pos (show reflLength cs t + reflLength cs s = _ by omega)]
        by_cases h6 : absLe cs (s * t) (RT.cox χ)
        · rw [if_pos ⟨h6, h5⟩, ph_br _ _ _ ⟨h6, hc⟩, val_nat hτ w ⟨h6, hc⟩]
        · rw [if_neg fun h => h6 h.1, map_zero]
          by_contra h7; exact h6 (RT.Nw_P hr fun h8 => h7 h8.symm)
      · rw [if_neg fun h => h5 h.2, if_neg (by omega), map_zero]
    rw [key p q hp hq, key _ p hq' hp, RT.Nw_twist hr h4 w q p ((inP_iff q).mpr hq).2, al_nat, RlApi.reflLength_conj, add_comm (reflLength cs q)]
  have hadd : ∀ u v : NCA χ τ, alB χ τ n (u + v) = alB χ τ n u + alB χ τ n v := fun u v =>
    Phi_inj (by rw [Phi_alB h2, Phi_add, map_add, Phi_add, Phi_alB h2, Phi_alB h2])
  have hsm : ∀ (q : ℚ) (u : NCA χ τ), alB χ τ n (q • u) = q • alB χ τ n u := fun q u =>
    Phi_inj (by rw [Phi_alB h2, Phi_smul, Phi_smul, Phi_alB h2]; rfl)
  let A : NCA χ τ →ₗ[ℚ] NCA χ τ := { toFun := alB χ τ n, map_add' := hadd, map_smul' := hsm }
  have hA : ∀ u, alB χ τ n u = A u := fun _ => rfl
  rw [hA, eq_sum_br x, eq_sum_br y]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hA, alB_br h2, hbr _ _ p.2 q.2]
  simp only [smul_eq_mul]; ring

end Gen
end VI9TRC

namespace VI9TRC
open Finset F16 F48
open scoped Classical

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {τ : W}

/-- the facts on `τ` and `α` before the lemmas: `α(T_i) = T_(i+e)` and `τ T_i τ⁻¹ = T_i` -/
theorem shifts (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {k n r e : ℕ} (S : RT.Sec χ.order k n r e) (hτ : τ = RT.cox χ ^ (n * r + 1)) (i : ℤ) :
    (T χ i).image (al χ n) = T χ (i + e) ∧ (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i := by
  obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
  constructor
  · rw [T_add hm, T_ts hm, ← RT.conj_a_Ts hL h2 S m]
    congr 1; funext t; exact al_nat n t
  · rw [T_ts hm, hτ, RT.Ts_conj_pow hL h2]
    apply RT.Ts_mod
    have := S.modl.add_left m; rwa [add_zero] at this

theorem alB_aa (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {k n r e : ℕ} (S : RT.Sec χ.order k n r e) (hτ : τ = RT.cox χ ^ (n * r + 1)) (i : ℤ) :
    alB χ τ n (aa χ τ i) = aa χ τ (i + e) := by
  have hst := fun i => (shifts hL h2 S hτ i).2
  obtain ⟨_, h3, h4, _⟩ := comm_facts hτ
  obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
  apply Phi_inj
  rw [Phi_alB h3, Phi_aa hL h2 hst, Phi_aa hL h2 hst]
  refine RT.conjA_As (by rw [T_ts hm]; exact RT.isSlice hL h2 τ m) _ h4 ?_ _ _
  rw [← (shifts hL h2 S hτ i).1]
  congr 1; funext t; exact (al_nat n t).symm

/-- `φ_w(a_(e-1) ... -/
theorem ph_sector (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) {k n r e : ℕ} (S : RT.Sec χ.order k n r e) (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) :
    ph χ τ n r w (desc (fun i => aa χ τ i) e) =
      ∑ X ∈ Fintype.piFinset (fun j : Fin e => RT.Ss τ (RT.Ts χ j)),
        (∏ j, RT.sg τ (X j)) * (if ∑ j, (X j).card = reflLength cs (RT.rpr fun j => RT.pi (X j)) then
          RT.Nw cs χ (RT.cox χ ^ n)⁻¹ r w (RT.rpr fun j => RT.pi (X j)) else 0) := by
  have hst := fun i => (shifts hL h2 S hτ i).2
  have hr := S.hr
  rw [ph_Fl hτ, Phi_desc]
  have hT := RT.isSlice (cs := cs) hL h2 τ
  have e1 : (fun i : ℕ => Phi (aa χ τ (i : ℤ))) = fun i => ∑ X ∈ RT.Ss τ (RT.Ts χ i), RT.sg τ X • RT.e (RT.Dc cs χ τ) (RT.pi X) := by
    funext i; rw [Phi_aa hL h2 hst, T_nat]; rfl
  rw [e1, RT.seg_expand (fun i => RT.Ss τ (RT.Ts χ i)) (fun _ X => RT.sg τ X • RT.e (RT.Dc cs χ τ) (RT.pi X)), map_sum]
  have hi : (fun j : Fin e => RT.Ss τ (RT.Ts χ (0 + j))) = fun j : Fin e => RT.Ss τ (RT.Ts χ j) := by funext j; rw [zero_add]
  rw [hi]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Fintype.mem_piFinset] at hX
  have hX' : ∀ j, X j ⊆ RT.Ts χ j ∧ RT.Stab τ (X j) := fun j => by have := hX j; rwa [RT.Ss, mem_filter, mem_powerset] at this
  have hp : ∀ j, (RT.Dc cs χ τ).P (RT.pi (X j)) := fun j => (hT _).mem _ (hX' j).1 (hX' j).2
  rw [RT.ofFn_smul, map_smul, smul_eq_mul, RT.Fl_ofFn _ _ hp fun _ h => ⟨RT.Nw_P hr h, by
    rw [← RT.rpr_conj]; congr 1; funext j; exact (hp j).2⟩]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => ((hT _).len _ (hX' j).1).symm]
  rfl

/-- **Lemma 9.36, the powers of `z`** -/
theorem powers (hNC : RT.NC cs χ (RT.eigD cs)) (h2 : 2 ≤ χ.order) {k n r e : ℕ} (S : RT.Sec χ.order k n r e)
    (hτ : τ = RT.cox χ ^ (n * r + 1)) (w : W) (t : ℕ) (ht : 1 ≤ t) :
    ph χ τ n r w (zz χ τ ^ t) = ((r : ℚ) * χ.order * t + 1) ^ RT.eigD cs w (Complex.exp (2 * Real.pi * Complex.I * k / (χ.order + 2))) := by
  have hr := S.hr
  obtain ⟨_, _, h4, h5⟩ := comm_facts hτ
  have hz : RT.Zz (RT.Dc cs χ τ) = ∑ p ∈ univ.filter (RT.Dc cs χ τ).P, RT.e (RT.Dc cs χ τ) p := by
    unfold RT.Zz
    rw [← Finset.sum_filter_add_sum_filter_not univ (RT.Dc cs χ τ).P,
      Finset.sum_eq_zero (s := univ.filter fun x => ¬ (RT.Dc cs χ τ).P x) (fun p hp => RT.e_zero (mem_filter.mp hp).2), add_zero]
  have hseg : ∀ (m i : ℕ), RT.Zz (RT.Dc cs χ τ) ^ m = Conj86.seg (fun _ => ∑ p ∈ univ.filter (RT.Dc cs χ τ).P, RT.e (RT.Dc cs χ τ) p) i m := by
    intro m
    induction m with
    | zero => intro i; simp [Conj86.seg]
    | succ m ih => intro i; rw [Conj86.seg, ← ih, ← hz, pow_succ']
  have : NeZero (r * t) := ⟨(Nat.mul_pos hr ht).ne'⟩
  have h6 : ph χ τ n r w (zz χ τ ^ t) = (RT.parkFix cs χ (r * t) (n * (r * t) + t) w : ℚ) := by
    rw [RT.park_sum hr ht rfl h5 h4 w, ph_Fl hτ, Phi_pow, Phi_zz, hseg t 0,
      RT.seg_expand (fun _ => univ.filter (RT.Dc cs χ τ).P) (fun _ p => RT.e (RT.Dc cs χ τ) p), map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Fintype.mem_piFinset] at hy
    have hy' : ∀ j, (RT.Dc cs χ τ).P (y j) := fun j => (mem_filter.mp (hy j)).2
    exact RT.Fl_ofFn _ y hy' fun _ h => ⟨RT.Nw_P hr h, by rw [← RT.rpr_conj]; congr 1; funext j; exact (hy' j).2⟩
  rw [h6, hNC (r * t) (n * (r * t) + t) w]
  have e0 : (2 * Real.pi * Complex.I * ((n * (r * t) + t : ℕ) : ℂ) / (((r * t : ℕ) : ℂ) * χ.order)) =
      2 * Real.pi * Complex.I * k / (χ.order + 2) := by
    have a1 : (t : ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have a2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have a3 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast (show χ.order ≠ 0 by omega)
    have a4 : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (show χ.order + 2 ≠ 0 by omega)
    have a5 : ((χ.order : ℂ) + 2) * (n * r + 1) = r * χ.order * k := by
      have a6 : (χ.order + 2) * (n * r + 1) = r * χ.order * k := by
        have a7 := S.hk
        calc (χ.order + 2) * (n * r + 1) = r * (n * (χ.order + 2)) + (χ.order + 2) := by ring
          _ = r * (n * (χ.order + 2) + e) := by rw [← S.hrA]; ring
          _ = _ := by rw [← a7]; ring
      exact_mod_cast a6
    rw [div_eq_div_iff (by push_cast; exact mul_ne_zero (mul_ne_zero a2 a1) a3) a4]
    push_cast
    linear_combination (2 * Real.pi * Complex.I * t) * a5
  rw [e0]; push_cast; congr 1; ring

end Gen

section Tr
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQ (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-- **Lemma 9.31, the sum over the sectors** -/
theorem sectorsum (Q : F18.CoxFactor) {k n r e : ℕ} (S : RT.Sec Q.chi.order k n r e) (τ : Q.G) (hτ : τ = RT.cox Q.chi ^ (n * r + 1)) (w : Q.G) :
    (∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = act Q.cs w ((Rx Q.chi)^[k] v.1)) ∧
    ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = act Q.cs w ((Rx Q.chi)^[k] v.1)) →
      (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
        LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
          (-1 : ℚ) ^ Fintype.card Q.B * ph Q.chi τ n r w (desc (fun i => aa Q.chi τ i) e) := by
  have haut := F52.Shared.isSimpAut_comp _ (F52.Shared.rx_iter_isSimpAut Q k) (F52.Shared.act_isSimpAut Q w)
  have hcomm : ∀ v : LTJ.Vt Q, act Q.cs w ((Rx Q.chi)^[k] v.1) = (Rx Q.chi)^[k] (act Q.cs w v.1) := fun v =>
    (F56.Rot.iterate_rx_act Q w k v.2).symm
  simp only [hcomm]
  refine ⟨RT.perm_of haut, fun g hg => ⟨RT.induced_of haut hg, fun φ hφ => ?_⟩⟩
  rw [RT.trace_fixed Q g (fun s hs => (RT.map_iff haut hg s).mpr hs) φ hφ, ph_sector (RT.lvQ Q) (F59.Orb.order_ge_two Q) S hτ w,
    RT.sum_sectors S hg, hτ]

end Tr
end VI9TRC

namespace VI9TRC
open Finset F16 F48
open scoped Classical

section Gen
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W] {cs : CoxeterSystem M W}
variable {χ : Bicolouring cs} {τ : W}

/-- the set-up of Subsection 9.6 on the slices -/
theorem slices (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) :
    (∀ i : ℕ, i ≤ χ.order + 1 → ∀ t, t ∈ T χ i ↔ ∃ a ∈ lev χ i, rootRefl cs a = t) ∧
    (∀ i : ℤ, T χ (i + χ.order) = T χ i ∧ T χ (i + 2) = (T χ i).image fun t => RT.cox χ * t * (RT.cox χ)⁻¹) ∧
    ∀ (i : ℤ) (Y : Finset W), Y ⊆ T χ i → (∀ l : List W, l.Nodup → (∀ t, t ∈ l ↔ t ∈ Y) → l.prod = RT.pi Y) ∧
      absLe cs (RT.pi Y) (RT.cox χ) ∧ reflLength cs (RT.pi Y) = Y.card := by
  refine ⟨fun i hi t => by rw [T_nat]; exact RT.mem_Ts_lev hL h2 hi t, fun i => ?_, fun i Y hY => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
    refine ⟨by rw [T_add hm, T_ts hm, RT.Ts_period], ?_⟩
    have := T_add hm 2
    rw [Nat.cast_ofNat] at this
    rw [this, T_ts hm, RT.Ts_conj_c hL h2]
  · obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
    rw [T_ts hm] at hY
    exact ⟨fun l hl h => RT.pi_of_list (fun s hs t ht => RT.slice_comm hL h2 m s (hY hs) t (hY ht)) l hl h, RT.slice_basic hL h2 m hY⟩

theorem basis (x : NCA χ τ) : ∃! f : {p : W // InP χ τ p} → ℚ, x = ∑ p, f p • br χ τ p.1 :=
  ⟨x, eq_sum_br x, fun f hf => ((eq_sum_br (χ := χ) (τ := τ) f).trans hf.symm)⟩

theorem one_br : (1 : NCA χ τ) = br χ τ 1 := rfl

theorem factors_comm (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hτ : ∀ i : ℤ, (T χ i).image (fun t => τ * t * τ⁻¹) = T χ i) (i : ℤ)
    (O O' : Finset W) (hO : O ∈ (T χ i).image (RT.orb τ)) (hO' : O' ∈ (T χ i).image (RT.orb τ)) :
    Commute (1 - br χ τ (RT.pi O)) (1 - br χ τ (RT.pi O')) := by
  have hst := stab_T hτ i
  obtain ⟨m, hm⟩ := exists_nat (χ := χ) (by omega) i
  have hS : RT.IsSlice (RT.Dc cs χ τ) τ (T χ i) := by rw [T_ts hm]; exact RT.isSlice hL h2 τ m
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hO
  obtain ⟨t', ht', rfl⟩ := mem_image.mp hO'
  have a1 : ∀ s ∈ T χ i, RT.orb τ s ∈ RT.Ss τ (T χ i) := fun s hs =>
    mem_filter.mpr ⟨mem_powerset.mpr (RT.orb_sub hst hs), RT.orb_stab s⟩
  have a2 : Commute (br χ τ (RT.pi (RT.orb τ t))) (br χ τ (RT.pi (RT.orb τ t'))) := by
    apply Phi_inj
    rw [Phi_mul, Phi_mul, Phi_br, Phi_br, RT.slice_mul hS (a1 t ht) (a1 t' ht'), RT.slice_mul hS (a1 t' ht') (a1 t ht), union_comm]
    exact if_congr disjoint_comm rfl rfl
  exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right a2))

end Gen

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite
noncomputable local instance instFQ' (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite _

/-- The statement: Lemmas 9.29, 9.31, 9.35 and 9.36 of the earlier paper on twisted integral duality, with the set-up that they use. -/
def UNIT_VI9TRC : Prop := ∀ Q : F18.CoxFactor,
  -- the slices `T_i` and the products `ϖ(Y)`
  ((∀ i : ℕ, i ≤ Q.chi.order + 1 → ∀ t, t ∈ T Q.chi i ↔ ∃ a ∈ lev Q.chi i, rootRefl Q.cs a = t) ∧
    (∀ i : ℤ, T Q.chi (i + Q.chi.order) = T Q.chi i ∧
      T Q.chi (i + 2) = (T Q.chi i).image fun t => RT.cox Q.chi * t * (RT.cox Q.chi)⁻¹) ∧
    ∀ (i : ℤ) (Y : Finset Q.G), Y ⊆ T Q.chi i →
      (∀ l : List Q.G, l.Nodup → (∀ t, t ∈ l ↔ t ∈ Y) → l.prod = RT.pi Y) ∧
        absLe Q.cs (RT.pi Y) (RT.cox Q.chi) ∧ reflLength Q.cs (RT.pi Y) = Y.card) ∧
  -- the rotation `R` on the vertices of `X`
  (∀ v : LTJ.Vt Q, Rx Q.chi v.1 = ⟨Rphi Q.chi v.1.root,
    if (∃ i, Q.chi.colour i = false ∧ v.1.root = simpleRoot i) ∨ ∃ i, Q.chi.colour i = true ∧ v.1.root = -simpleRoot i
      then -v.1.pt else v.1.pt⟩) ∧
  -- the algebra `𝔅` for a power `τ` of `c` with `τ T_i τ⁻¹ = T_i`
  (∀ τ : Q.G, τ ∈ Subgroup.zpowers (RT.cox Q.chi) → (∀ i : ℤ, (T Q.chi i).image (fun t => τ * t * τ⁻¹) = T Q.chi i) →
    ((∀ x : NCA Q.chi τ, ∃! f : {p : Q.G // InP Q.chi τ p} → ℚ, x = ∑ p, f p • br Q.chi τ p.1) ∧
      (∀ p q : Q.G, InP Q.chi τ p → InP Q.chi τ q → br Q.chi τ p * br Q.chi τ q =
        if absLe Q.cs (p * q) (RT.cox Q.chi) ∧ reflLength Q.cs (p * q) = reflLength Q.cs p + reflLength Q.cs q
          then br Q.chi τ (p * q) else 0) ∧
      (1 : NCA Q.chi τ) = br Q.chi τ 1 ∧
      ∀ i : ℤ, (∀ O ∈ (T Q.chi i).image (RT.orb τ), ∀ O' ∈ (T Q.chi i).image (RT.orb τ),
          Commute (1 - br Q.chi τ (RT.pi O)) (1 - br Q.chi τ (RT.pi O'))) ∧
        aa Q.chi τ i = ∑ Y ∈ (T Q.chi i).powerset.filter (fun Y => ∀ t ∈ Y, τ * t * τ⁻¹ ∈ Y),
          (-1 : ℚ) ^ (Y.image (RT.orb τ)).card • br Q.chi τ (RT.pi Y)) ∧
    -- Lemma 9.29
    (∀ x : NCA Q.chi τ, zz Q.chi τ * x = x * zz Q.chi τ) ∧
    ∀ i : ℤ, desc (fun m => aa Q.chi τ (i + m)) Q.chi.order * zz Q.chi τ = 1 ∧
      zz Q.chi τ * desc (fun m => aa Q.chi τ (i + m)) Q.chi.order = 1) ∧
  -- the sectors
  (∀ (k : ℕ) (j : ℤ) (r e : ℕ), Sector Q.chi.order k j r e → ∀ l : ℤ, l = k - j → ∀ τ : Q.G, τ = RT.cox Q.chi ^ (l * r + 1) →
    (0 ≤ l ∧ τ ∈ Subgroup.zpowers (RT.cox Q.chi) ∧
      (∀ i : ℤ, (T Q.chi i).image (fun t => τ * t * τ⁻¹) = T Q.chi i ∧ (T Q.chi i).image (al Q.chi l) = T Q.chi (i + e)) ∧
      Function.Bijective (alB Q.chi τ l) ∧ (∀ x y, alB Q.chi τ l (x * y) = alB Q.chi τ l x * alB Q.chi τ l y) ∧
      (∀ p, alB Q.chi τ l (br Q.chi τ p) = br Q.chi τ (al Q.chi l p)) ∧
      alB Q.chi τ l (zz Q.chi τ) = zz Q.chi τ ∧ ∀ i : ℤ, alB Q.chi τ l (aa Q.chi τ i) = aa Q.chi τ (i + e)) ∧
    ∀ w : Q.G,
      (∀ p, InP Q.chi τ p → ph Q.chi τ l r w (br Q.chi τ p) = if Adm Q.chi l r p then (nfix Q.chi l r w p : ℚ) else 0) ∧
      -- Lemma 9.31
      ((∃ g : Equiv.Perm (LTJ.Vt Q), ∀ v, (g v).1 = act Q.cs w ((Rx Q.chi)^[k] v.1)) ∧
        ∀ g : Equiv.Perm (LTJ.Vt Q), (∀ v, (g v).1 = act Q.cs w ((Rx Q.chi)^[k] v.1)) →
          (∃ φ, LTJ.Induced Q g φ) ∧ ∀ φ, LTJ.Induced Q g φ →
            LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
              (-1 : ℚ) ^ Fintype.card Q.B * ph Q.chi τ l r w (desc (fun i => aa Q.chi τ i) e)) ∧
      -- Lemma 9.35
      (∀ x y : NCA Q.chi τ, ph Q.chi τ l r w (y * x) = ph Q.chi τ l r w (alB Q.chi τ l x * y)) ∧
      -- Lemma 9.36
      ∀ t : ℕ, 1 ≤ t → ph Q.chi τ l r w (zz Q.chi τ ^ t) =
        ((r : ℚ) * Q.chi.order * t + 1) ^ RT.eigD Q.cs w (Complex.exp (2 * Real.pi * Complex.I * k / (Q.chi.order + 2))))

/-- **The earlier paper on twisted integral duality, Lemmas 9.29, 9.31, 9.35 and 9.36**, for every finite irreducible Coxeter group of rank `n ≥ 1` with either colouring. -/
theorem unitProof_VI9TRC : UNIT_VI9TRC := by
  intro Q
  have hL := RT.lvQ Q
  have h2 : 2 ≤ Q.chi.order := F59.Orb.order_ge_two Q
  refine ⟨slices hL h2, fun v => ((F44.rx_eq Q.cs Q.chi (F56.Base.levelsL1_44 Q) v.1 v.2).1).trans (by congr!), fun τ _ hτ => ⟨⟨basis, fun p q hp hq => br_mul hp hq, one_br,
    fun i => ⟨fun O hO O' hO' => factors_comm hL h2 hτ i O O' hO hO', aa_sum hL h2 hτ i⟩⟩, zz_central, period hL h2 hτ⟩, ?_⟩
  intro k j r e S l hl τ hτ
  obtain ⟨n, rfl, S'⟩ := S.sec h2 hl
  have hτz : τ ∈ Subgroup.zpowers (RT.cox Q.chi) := ⟨_, hτ.symm⟩
  have hτ' : τ = RT.cox Q.chi ^ (n * r + 1) := by rw [hτ, ← zpow_natCast]; push_cast; rfl
  obtain ⟨_, h3, _, _⟩ := comm_facts hτ'
  refine ⟨⟨by omega, hτz, fun i => (shifts hL h2 S' hτ' i).symm, alB_bij h3 n, alB_mul h3 n, alB_br h3 n, alB_zz h3 n,
    alB_aa hL h2 S' hτ'⟩, fun w => ⟨fun p hp => ph_br _ _ _ hp, sectorsum Q S' τ hτ' w, twist S'.hr hτ' w,
    powers (C86.nc Q.irr Q.chi) h2 S' hτ' w⟩⟩

end VI9TRC
