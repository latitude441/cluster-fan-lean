/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Msthm2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace MSLIFT

open F1 F16 L84F

/-- **The potential and the reduction to lift cosets**: see the hand statement. -/
def UNIT_MSLIFT : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    (∀ (Λ : Set (B →₀ ℝ)) (g g' : W) (x a₀ : B →₀ ℝ), (∀ y ∈ Λ, gr cs (g⁻¹ * g') y = y) →
      (∀ β ∈ positiveRoots cs, (∀ y ∈ Λ, F16.CoxeterMatrix.geometricForm M β y = 0) → 0 ≤ F16.CoxeterMatrix.geometricForm M x (gr cs g β)) →
      (∀ i, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) a₀) →
        F16.CoxeterMatrix.geometricForm M x (gr cs g' a₀) ≤ F16.CoxeterMatrix.geometricForm M x (gr cs g a₀) ∧
          (F16.CoxeterMatrix.geometricForm M x (gr cs g' a₀) = F16.CoxeterMatrix.geometricForm M x (gr cs g a₀) ↔ gr cs (g' * g⁻¹) x = x)) ∧
    ∀ (L : Submodule ℝ (B →₀ ℝ)) (x : B →₀ ℝ), x ∈ L →
      (∀ β ∈ roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 → ∀ y ∈ L, F16.CoxeterMatrix.geometricForm M β y = 0) →
        (∀ u : W, gr cs u x = x ↔ ∀ y ∈ L, gr cs u y = y) ∧
        (∀ (F : Type) [Finite F] (P : F → F → Prop) (g : F → W) (Λ : F → Set (B →₀ ℝ)), (∀ G H, P G H → ∀ y ∈ Λ G, gr cs ((g G)⁻¹ * g H) y = y) →
          (∀ G H, P G H → ∀ β ∈ positiveRoots cs, (∀ y ∈ Λ G, F16.CoxeterMatrix.geometricForm M β y = 0) → 0 ≤ F16.CoxeterMatrix.geometricForm M x (gr cs (g G) β)) →
            (∀ G H, Relation.TransGen P G H → Relation.TransGen P H G → ∀ y ∈ L, gr cs (g H * (g G)⁻¹) y = y) ∧
              ∀ σ : Equiv.Perm F, (∀ G, P G (σ G)) → ∀ G, ∀ y ∈ L, gr cs (g (σ G) * (g G)⁻¹) y = y) ∧
        ∀ (N : ℕ) (v₁ v₂ : B →₀ ℝ),
          (∀ β ∈ roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
            F16.CoxeterMatrix.geometricForm M β (v₁ + x) ^ 2 + F16.CoxeterMatrix.geometricForm M β v₂ ^ 2 <
              (Real.sin (Real.pi / (2 * N)) * F16.CoxeterMatrix.geometricForm M β x) ^ 2) →
          ∀ (F ι : Type) [Finite F] [Fintype ι] (P : F → F → Prop) (g : F → W) (y : F → ι → (B →₀ ℝ)) (q : F → ι → ℕ) (c : F → ι → ℝ), (∀ G a, q G a ≤ N) →
            (∀ G, -v₁ = ∑ a, (c G a * Real.cos (q G a * (Real.pi / N))) • gr cs (g G) (y G a)) →
            (∀ G, -v₂ = ∑ a, (c G a * Real.sin (q G a * (Real.pi / N))) • gr cs (g G) (y G a)) →
            (∀ G H, P G H → ∀ a, c G a < 0 → gr cs ((g G)⁻¹ * g H) (y G a) = y G a) →
            (∀ G, ∀ β ∈ positiveRoots cs, (∀ a, c G a < 0 → F16.CoxeterMatrix.geometricForm M β (y G a) = 0) →
              ∃ r < N, ∀ a, (q G a ≤ r → 0 ≤ F16.CoxeterMatrix.geometricForm M β (y G a)) ∧ (r < q G a → F16.CoxeterMatrix.geometricForm M β (y G a) ≤ 0)) →
              (∀ G H, Relation.TransGen P G H → Relation.TransGen P H G → ∀ z ∈ L, gr cs (g H * (g G)⁻¹) z = z) ∧
                ∀ σ : Equiv.Perm F, (∀ G, P G (σ G)) → ∀ G, ∀ z ∈ L, gr cs (g (σ G) * (g G)⁻¹) z = z

end MSLIFT

namespace MSL

open MSTHM2
open F1 F16 L84F
open scoped Classical
set_option linter.unusedSectionVars false
variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]

/-! ### The potential and the lift cosets -/

local notation "⟪" x ", " y "⟫_" M => F16.CoxeterMatrix.geometricForm M x y

theorem form_comm' (x y : B →₀ ℝ) : (⟪x, y⟫_M) = ⟪y, x⟫_M := F16.Glue.geometricForm_comm x y

/-- `y - u y` is a nonnegative combination of simple roots for a dominant `y`. -/
theorem dom_sub (cs : CoxeterSystem M W) {y : B →₀ ℝ} (hy : ∀ i, 0 ≤ crd M y i) : ∀ (n : ℕ) (u : W), cs.length u = n → ∀ i, 0 ≤ (y - gr cs u y) i := by
  intro n
  induction n with
  | zero =>
    intro u hu i
    rw [cs.length_eq_zero_iff.1 hu, gr_one, sub_self]; exact le_rfl
  | succ n ih =>
    intro u hu i
    have hne : u ≠ 1 := fun h => by rw [h, cs.length_one] at hu; omega
    obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hne
    have h1 : cs.length (cs.simple s * u) + 1 = cs.length u := (cs.isLeftDescent_iff).1 hs
    obtain ⟨v, hv⟩ : ∃ v, v = cs.simple s * u := ⟨_, rfl⟩
    have huv : u = cs.simple s * v := by rw [hv, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    rw [← hv] at h1
    have h2 : gr cs v⁻¹ (simpleRoot s) ∈ positiveRoots cs := by
      by_contra h
      have := (sgn cs s v).2 h
      rw [← huv] at this; omega
    have h3 : 0 ≤ crd M (gr cs v y) s := by
      have e : crd M (gr cs v y) s = pr (gr cs v⁻¹ (simpleRoot s)) (crd M y) := by
        rw [pr_crd, ← form_gr cs v (gr cs v⁻¹ (simpleRoot s)), gr_gr_inv]; rfl
      rw [e]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h2.2 j) (hy j)
    have h4 := ih v (by omega) i
    rw [huv, gr_mul, gr_simple, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, sr_apply, smul_eq_mul]
    rw [Finsupp.sub_apply] at h4
    split_ifs <;> linarith

/-- The same for a vector that is dominant for the letters of `c` and an element of their parabolic subgroup. -/
theorem dom_sub_par {cs : CoxeterSystem M W} {c : List B} {u : W} (hu : InP cs c u) {y : B →₀ ℝ} (hy : ∀ i ∈ c, 0 ≤ crd M y i) (i : B) :
    0 ≤ (y - gr cs u y) i := by
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ j, 0 ≤ crd M y j + N := by
    refine ⟨∑ j, |crd M y j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun j => |crd M y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := neg_abs_le (crd M y j)
    linarith
  obtain ⟨o, ho⟩ : ∃ o, o = ∑ i ∈ Finset.univ.filter (fun i => i ∉ c), (fun _ => N) i • wt cs i := ⟨_, rfl⟩
  have hoc : ∀ j, crd M o j = if j ∈ c then 0 else N := fun j => by
    rw [ho, crd_comb]; by_cases hj : j ∈ c <;> simp [hj]
  have huo : gr cs u o = o := hu.fix fun i hi => by rw [hoc, ite_eq_left hi]
  have h := dom_sub cs (y := y + o) (fun j => by
    rw [crd_add, hoc]; split_ifs with hj
    · rw [add_zero]; exact hy j hj
    · exact hN j) _ u rfl i
  rwa [map_add, huo, add_sub_add_right_eq_sub] at h

/-- A generic vector in the span of `Λ`: a root is orthogonal to it exactly when it is orthogonal to `Λ`. -/
theorem exists_generic (cs : CoxeterSystem M W) (Λ : Set (B →₀ ℝ)) : ∃ l ∈ Submodule.span ℝ Λ, ∀ β ∈ roots cs, (⟪β, l⟫_M) = 0 → ∀ y ∈ Λ, (⟪β, y⟫_M) = 0 := by
  have hfin : (roots cs).Finite := (Set.finite_range fun q : W × B => gr cs q.1 (simpleRoot q.2)).subset fun β hβ => by obtain ⟨w, i, h⟩ := hβ; exact ⟨(w, i), h⟩
  have : Finite {β // β ∈ roots cs ∧ ∃ y ∈ Λ, (⟪β, y⟫_M) ≠ 0} := Set.Finite.to_subtype (s := {β | β ∈ roots cs ∧ ∃ y ∈ Λ, (⟪β, y⟫_M) ≠ 0}) (hfin.subset fun β hβ => hβ.1)
  obtain ⟨l, hl, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (K := ℝ) (Submodule.span ℝ Λ)
    (fun β : {β // β ∈ roots cs ∧ ∃ y ∈ Λ, (⟪β, y⟫_M) ≠ 0} => (F16.CoxeterMatrix.geometricForm M β.1 : Module.Dual ℝ (B →₀ ℝ)))
    fun β => by obtain ⟨y, hy, h⟩ := β.2.2; exact ⟨y, Submodule.subset_span hy, h⟩
  exact ⟨l, hl, fun β hβ h0 y hy => by by_contra hne; exact h ⟨β, hβ, y, hy, hne⟩ h0⟩

/-- Then
`⟨x, g' a₀⟩ ≤ ⟨x, g a₀⟩` for each strictly dominant `a₀`, with equality exactly when `g' g⁻¹` fixes `x`. -/
theorem potential {cs : CoxeterSystem M W} {Λ : Set (B →₀ ℝ)} {g g' : W} (hu : ∀ y ∈ Λ, gr cs (g⁻¹ * g') y = y) {x a₀ : B →₀ ℝ}
    (hx : ∀ β ∈ positiveRoots cs, (∀ y ∈ Λ, (⟪β, y⟫_M) = 0) → 0 ≤ ⟪x, gr cs g β⟫_M) (ha : ∀ i, 0 < crd M a₀ i) :
    (⟪x, gr cs g' a₀⟫_M) ≤ (⟪x, gr cs g a₀⟫_M) ∧ ((⟪x, gr cs g' a₀⟫_M) = (⟪x, gr cs g a₀⟫_M) ↔ gr cs (g' * g⁻¹) x = x) := by
  obtain ⟨l, hl, hgen⟩ := exists_generic cs Λ
  have hul : gr cs (g⁻¹ * g') l = l := by
    clear hgen
    induction hl using Submodule.span_induction with
    | mem y hy => exact hu y hy
    | zero => exact map_zero _
    | add y z _ _ h1 h2 => rw [map_add, h1, h2]
    | smul t y _ h1 => rw [map_smul, h1]
  -- the shortest element that makes `l` dominant
  have hex : ∃ n, ∃ p : W, cs.length p = n ∧ ∀ i, 0 ≤ crd M (gr cs p l) i := by
    obtain ⟨p, hp⟩ := F8.exists_mem_closedChamber cs l
    refine ⟨_, p, rfl, fun i => ?_⟩
    have h : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot i) (gr cs p l) := hp i
    unfold crd; linarith
  obtain ⟨p, hpn, hp⟩ := Nat.find_spec hex
  have hmin : ∀ j, crd M (gr cs p l) j = 0 → gr cs p⁻¹ (simpleRoot j) ∈ positiveRoots cs := fun j hj => by
    by_contra h
    have h1 := (sgn cs j p).2 h
    rw [hpn] at h1
    refine Nat.find_min hex h1 ⟨_, rfl, fun i => ?_⟩
    rw [gr_mul, gr_simple, hj, zero_smul, sub_zero]; exact hp i
  obtain ⟨c, hc⟩ : ∃ c : List B, ∀ j, j ∈ c ↔ crd M (gr cs p l) j = 0 := ⟨(Finset.univ.filter fun j => crd M (gr cs p l) j = 0).toList, fun j => by simp⟩
  -- the conjugate of `g⁻¹ g'` lies in the standard parabolic subgroup
  obtain ⟨v, hv⟩ : ∃ v, v = p * (g⁻¹ * g') * p⁻¹ := ⟨_, rfl⟩
  have hvP : InP cs c v := by
    have h1 : gr cs v (gr cs p l) = gr cs p l := by rw [hv, ← gr_mul, inv_mul_cancel_right, gr_mul, hul]
    have h2 := (dom_unique (c := Finset.univ.toList) (u := v) (d := gr cs p l) (e := gr cs p l) (fun i hi => absurd (by simp) hi) (fun j hj => absurd (by simp) hj)
      (fun j hj => absurd (by simp) hj) (fun i _ => hp i) (fun i _ => hp i) (by rw [h1])).2
    exact fun i hi => h2 i (lt_of_le_of_ne (hp i) fun h => hi ((hc i).2 h.symm))
  obtain ⟨y, hy⟩ : ∃ y, y = gr cs g⁻¹ x := ⟨_, rfl⟩
  have hgy : gr cs g y = x := by rw [hy, gr_gr_inv]
  have hinv : (g⁻¹ * g')⁻¹ = g'⁻¹ * g := by rw [mul_inv_rev, inv_inv]
  have e1 : (⟪x, gr cs g a₀⟫_M) = ⟪y, a₀⟫_M := by rw [← hgy, form_gr]
  have e2 : (⟪x, gr cs g' a₀⟫_M) = ⟪gr cs (g⁻¹ * g')⁻¹ y, a₀⟫_M := by
    rw [← form_gr cs g' _ a₀, ← gr_mul, hinv, mul_inv_cancel_left, hgy]
  have hpinv : ∀ z, gr cs p (gr cs (g⁻¹ * g')⁻¹ z) = gr cs v⁻¹ (gr cs p z) := fun z => by
    rw [hv, ← gr_mul, ← gr_mul]; congr 2; group
  have h0 : ∀ i, 0 ≤ (gr cs p y - gr cs v⁻¹ (gr cs p y)) i := dom_sub_par hvP.inv fun i hi => by
    have hj := (hc i).1 hi
    have h3 := hx _ (hmin i hj) fun z hz => hgen _ ⟨p⁻¹, i, rfl⟩ (by
      rw [← form_gr cs p, gr_gr_inv]; unfold crd at hj; linarith) z hz
    rw [← hgy, form_gr, form_comm', ← form_gr cs p, gr_gr_inv] at h3
    unfold crd; linarith
  have hoff : ∀ i, i ∉ c → (gr cs p y - gr cs v⁻¹ (gr cs p y)) i = 0 := fun i hi => by
    rw [← half _ cs i, map_sub, LinearMap.sub_apply]
    have : (⟪gr cs v⁻¹ (gr cs p y), wt cs i⟫_M) = ⟪gr cs p y, wt cs i⟫_M := by
      conv_lhs => rw [← hvP.inv i hi]
      exact form_gr cs _ _ _
    rw [this, sub_self, mul_zero]
  have e3 : 2 * ((⟪x, gr cs g a₀⟫_M) - ⟪x, gr cs g' a₀⟫_M) = ∑ i, (gr cs p y - gr cs v⁻¹ (gr cs p y)) i * crd M (gr cs p a₀) i := by
    rw [← form_expand, e1, e2, ← hpinv, ← map_sub, form_gr, map_sub, LinearMap.sub_apply]
  have hpa : ∀ i ∈ c, 0 < crd M (gr cs p a₀) i := fun i hi => by
    have h3 := hmin i ((hc i).1 hi)
    have e : crd M (gr cs p a₀) i = ∑ j, (gr cs p⁻¹ (simpleRoot i)) j * crd M a₀ j := by
      rw [← form_expand, ← form_gr cs p, gr_gr_inv]; rfl
    rw [e]
    obtain ⟨j, hj⟩ : ∃ j, gr cs p⁻¹ (simpleRoot i) j ≠ 0 := by
      by_contra hno; push Not at hno
      exact F16.Glue.root_ne_zero cs h3.1 (Finsupp.ext hno)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h3.2 j) (ha j).le) ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (h3.2 j) (Ne.symm hj)) (ha j)⟩
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ (gr cs p y - gr cs v⁻¹ (gr cs p y)) i * crd M (gr cs p a₀) i := fun i _ => by
    by_cases hi : i ∈ c
    · exact mul_nonneg (h0 i) (hpa i hi).le
    · rw [hoff i hi, zero_mul]
  have h1 := Finset.sum_nonneg hterm
  refine ⟨by linarith, fun h => ?_, fun h => ?_⟩
  · rw [h, sub_self, mul_zero] at e3
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 e3.symm
    have h3 : gr cs p y = gr cs v⁻¹ (gr cs p y) := sub_eq_zero.1 (Finsupp.ext fun i => by
      by_cases hi : i ∈ c
      · exact (mul_eq_zero.1 (h2 i (Finset.mem_univ i))).resolve_right (hpa i hi).ne'
      · exact hoff i hi)
    rw [← hpinv] at h3
    have h3' := gr_inj cs p h3
    have h4 : gr cs g'⁻¹ x = gr cs g⁻¹ x := by rw [hinv, gr_mul, hgy] at h3'; rw [← h3', hy]
    rw [gr_mul, ← h4, gr_gr_inv]
  · have h3 : gr cs g' (gr cs g⁻¹ x) = x := by rw [← gr_mul]; exact h
    conv_lhs => rw [← h3]
    rw [form_gr, e1, hy]

/-- For `x` in `L` that lies on no mirror except those that contain `L`, an element fixes `x` exactly when it fixes `L` pointwise. -/
theorem fix_generic (cs : CoxeterSystem M W) {L : Submodule ℝ (B →₀ ℝ)} {x : B →₀ ℝ} (hxL : x ∈ L)
    (hgen : ∀ β ∈ roots cs, (⟪β, x⟫_M) = 0 → ∀ y ∈ L, (⟪β, y⟫_M) = 0) (u : W) : gr cs u x = x ↔ ∀ y ∈ L, gr cs u y = y := by
  refine ⟨fun h => ?_, fun h => h x hxL⟩
  obtain ⟨p, hp⟩ := F8.exists_mem_closedChamber cs x
  have hp' : gr cs p x ∈ F8.closedChamber M := hp
  have h1 : gr cs (p * u * p⁻¹) (gr cs p x) = gr cs p x := by rw [← gr_mul, inv_mul_cancel_right, gr_mul, h]
  have h2 := (F73.common_dominant_fixer cs {gr cs p x} (fun y hy i => by rw [Finset.mem_singleton.1 hy]; exact hp' i) (p * u * p⁻¹)).1
    fun y hy => by rw [Finset.mem_singleton.1 hy]; exact h1
  have key : ∀ v ∈ parabolic cs {i | ∀ y ∈ ({gr cs p x} : Finset (B →₀ ℝ)), (⟪simpleRoot i, y⟫_M) = 0}, ∀ y ∈ L, gr cs v (gr cs p y) = gr cs p y := by
    intro v hv y hy
    unfold parabolic at hv
    induction hv using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨k, hk, rfl⟩ := ha
      have h3 := hk _ (Finset.mem_singleton_self _)
      have h4 := hgen (gr cs p⁻¹ (simpleRoot k)) ⟨p⁻¹, k, rfl⟩ (by rw [← form_gr cs p, gr_gr_inv]; exact h3) y hy
      rw [← form_gr cs p, gr_gr_inv] at h4
      rw [gr_simple]; unfold crd; rw [h4, mul_zero, zero_smul, sub_zero]
    | one => exact gr_one cs _
    | mul a b _ _ ha hb => rw [gr_mul, hb, ha]
    | inv a _ ha => conv_lhs => rw [← ha, gr_inv_gr]
  intro y hy
  have h3 := key _ h2 y hy
  rw [← gr_mul, inv_mul_cancel_right, gr_mul] at h3
  exact gr_inj cs p h3

/-- `F` is a finite set of facets, `g G` a lift of the facet `G`, `P G H` the incidence, `Λ G` a set of vectors. For
each incidence let `(g G)⁻¹ (g H)` fix each vector of `Λ G` and let `⟨x, g G β⟩ ≥ 0` for each positive root `β` orthogonal to `Λ G`. Then two facets on one cycle
of `P` have lifts in one coset `W_L g`, and each permutation `σ` with `P G (σ G)` for all `G` keeps the cosets. -/
theorem lift_cosets (cs : CoxeterSystem M W) {L : Submodule ℝ (B →₀ ℝ)} {x : B →₀ ℝ} (hxL : x ∈ L)
    (hgen : ∀ β ∈ roots cs, (⟪β, x⟫_M) = 0 → ∀ y ∈ L, (⟪β, y⟫_M) = 0) {F : Type*} [Finite F] (P : F → F → Prop) (g : F → W) (Λ : F → Set (B →₀ ℝ))
    (hu : ∀ G H, P G H → ∀ y ∈ Λ G, gr cs ((g G)⁻¹ * g H) y = y)
    (h5 : ∀ G H, P G H → ∀ β ∈ positiveRoots cs, (∀ y ∈ Λ G, (⟪β, y⟫_M) = 0) → 0 ≤ ⟪x, gr cs (g G) β⟫_M) :
    (∀ G H, Relation.TransGen P G H → Relation.TransGen P H G → ∀ y ∈ L, gr cs (g H * (g G)⁻¹) y = y) ∧
      ∀ σ : Equiv.Perm F, (∀ G, P G (σ G)) → ∀ G, ∀ y ∈ L, gr cs (g (σ G) * (g G)⁻¹) y = y := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : B →₀ ℝ, ∀ i, crd M a₀ i = 1 := exists_vec cs fun _ => 1
  have ha : ∀ i, 0 < crd M a₀ i := fun i => by rw [ha₀]; exact one_pos
  obtain ⟨h, hh⟩ : ∃ h : F → ℝ, ∀ G, h G = ⟪x, gr cs (g G) a₀⟫_M := ⟨_, fun _ => rfl⟩
  have step : ∀ G H, P G H → h H ≤ h G ∧ (h H = h G ↔ ∀ y ∈ L, gr cs (g H * (g G)⁻¹) y = y) := fun G H hGH => by
    have := potential (hu G H hGH) (h5 G H hGH) ha
    rw [hh, hh, ← fix_generic cs hxL hgen]; exact this
  have mono : ∀ G H, Relation.TransGen P G H → h H ≤ h G := fun G H hGH => by
    induction hGH with
    | single h1 => exact (step _ _ h1).1
    | tail _ h1 ih => exact (step _ _ h1).1.trans ih
  constructor
  · intro G H hGH hHG
    have hend : h H = h G := le_antisymm (mono G H hGH) (mono H G hHG)
    clear hHG
    induction hGH with
    | single h1 => exact (step _ _ h1).2.1 hend
    | @tail K H hGK h1 ih =>
      have e1 := (step _ _ h1).1
      have e2 := mono _ _ hGK
      have e3 := ih (by linarith)
      have e4 := (step _ _ h1).2.1 (by linarith)
      intro y hy
      have : g H * (g G)⁻¹ = g H * (g K)⁻¹ * (g K * (g G)⁻¹) := by group
      rw [this, gr_mul, e3 y hy, e4 y hy]
  · intro σ hσ G
    have := Fintype.ofFinite F
    have h1 : ∑ G, h (σ G) = ∑ G, h G := Equiv.sum_comp σ h
    exact (step _ _ (hσ G)).2.1 ((Finset.sum_eq_sum_iff_of_le fun G _ => (step _ _ (hσ G)).1).1 h1 G (Finset.mem_univ G))

open Real in
/-- One term of the sector inequality: `t` has the sign of the cut at `r`, and `c ≥ 0` or `t = 0`. -/
theorem sector_term {N r q : ℕ} (hN : 0 < N) (hr : r < N) (hq : q ≤ N) {c t : ℝ} (h : 0 ≤ c ∨ t = 0) (h1 : q ≤ r → 0 ≤ t) (h2 : r < q → t ≤ 0) :
    c * t * sin ((q - r - 1 / 2) * (π / N)) ≤ 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < π / N := div_pos pi_pos hN'
  have hdN : (N : ℝ) * (π / N) = π := by field_simp
  rcases h with hc | h0
  · rcases le_or_gt q r with hqr | hqr
    · have ht := h1 hqr
      have a1 : (q : ℝ) ≤ r := by exact_mod_cast hqr
      have a2 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
      have a3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc ht) (sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
      · have : (-(N : ℝ)) * (π / N) ≤ (q - r - 1 / 2) * (π / N) := mul_le_mul_of_nonneg_right (by linarith) hd.le
        linarith
    · have ht := h2 hqr
      have a1 : (r : ℝ) + 1 ≤ q := by exact_mod_cast hqr
      have a2 : (q : ℝ) ≤ N := by exact_mod_cast hq
      have a3 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc ht) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hd.le) ?_)
      calc ((q : ℝ) - r - 1 / 2) * (π / N) ≤ N * (π / N) := mul_le_mul_of_nonneg_right (by linarith) hd.le
        _ = π := hdN
  · rw [h0, mul_zero, zero_mul]

open Real in
/-- `A + i B = ∑ c_a t_a e^{iπ q_a / N}` with the sign cut at `r`. Then
`Im (e^{-iπ(r + 1/2)/N} (A + i B)) ≤ 0`. -/
theorem sector {ι : Type*} [Fintype ι] {N r : ℕ} (hr : r < N) {q : ι → ℕ} (hq : ∀ a, q a ≤ N) {c t : ι → ℝ} (h : ∀ a, 0 ≤ c a ∨ t a = 0)
    (h1 : ∀ a, q a ≤ r → 0 ≤ t a) (h2 : ∀ a, r < q a → t a ≤ 0) :
    (∑ a, c a * t a * sin (q a * (π / N))) * cos ((r + 1 / 2) * (π / N)) - (∑ a, c a * t a * cos (q a * (π / N))) * sin ((r + 1 / 2) * (π / N)) ≤ 0 := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun a _ => ?_
  have := sector_term (lt_of_le_of_lt (Nat.zero_le r) hr) hr (hq a) (h a) (h1 a) (h2 a)
  rw [show ((q a : ℝ) - r - 1 / 2) * (π / N) = q a * (π / N) - (r + 1 / 2) * (π / N) by ring, sin_sub] at this
  linarith

open Real in
/-- The half-plane inequality at `A + i B = s - (d + i e)` with `d² + e² < (sin(π/2N) s)²` gives `s ≥ 0`. -/
theorem sector_real {N r : ℕ} (hr : r < N) {s d e : ℝ} (hb : s ≠ 0 → d ^ 2 + e ^ 2 < (sin (π / (2 * N)) * s) ^ 2)
    (h : (-e) * cos ((r + 1 / 2) * (π / N)) - (s - d) * sin ((r + 1 / 2) * (π / N)) ≤ 0) : 0 ≤ s := by
  by_contra hs
  push Not at hs
  have hN' : (0 : ℝ) < N := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le r) hr
  have hr' : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = π / (2 * N) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδN : 2 * N * δ = π := by rw [hδ]; field_simp
  have e1 : ((r : ℝ) + 1 / 2) * (π / N) = (2 * r + 1) * δ := by rw [hδ]; field_simp
  rw [e1] at h
  rw [← hδ] at hb
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (2 * (r : ℝ) + 1) * δ := ⟨_, rfl⟩
  rw [← hφ] at h
  have hsδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0 (by nlinarith [pi_pos])
  have f1 : δ ≤ φ := by rw [hφ]; nlinarith
  have f2 : φ ≤ π - δ := by rw [hφ, ← hδN]; nlinarith
  have f3 : sin δ ≤ sin φ := by
    rcases le_total φ (π / 2) with h3 | h3
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h3 f1
    · rw [← sin_pi_sub φ]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have hb' := hb hs.ne
  -- the size of the perturbation term
  have g1 : (e * cos φ - d * sin φ) ^ 2 ≤ d ^ 2 + e ^ 2 := by
    nlinarith [sq_nonneg (e * sin φ + d * cos φ), sin_sq_add_cos_sq φ]
  have g2 : (e * cos φ - d * sin φ) ^ 2 < (sin δ * -s) ^ 2 := by
    have : (sin δ * -s) ^ 2 = (sin δ * s) ^ 2 := by ring
    linarith
  have g3 := (abs_lt.1 (abs_lt_of_sq_lt_sq g2 (mul_nonneg hsδ.le (by linarith)))).1
  have g4 : sin δ * -s ≤ sin φ * -s := mul_le_mul_of_nonneg_right f3 (by linarith)
  nlinarith

open Real in

theorem lift_cosets_cut (cs : CoxeterSystem M W) {L : Submodule ℝ (B →₀ ℝ)} {x : B →₀ ℝ} (hxL : x ∈ L)
    (hgen : ∀ β ∈ roots cs, (⟪β, x⟫_M) = 0 → ∀ y ∈ L, (⟪β, y⟫_M) = 0) {N : ℕ} {v₁ v₂ : B →₀ ℝ}
    (hv : ∀ β ∈ roots cs, (⟪β, x⟫_M) ≠ 0 → (⟪β, v₁ + x⟫_M) ^ 2 + (⟪β, v₂⟫_M) ^ 2 < (sin (π / (2 * N)) * ⟪β, x⟫_M) ^ 2)
    {F ι : Type*} [Finite F] [Fintype ι] (P : F → F → Prop) (g : F → W) (y : F → ι → (B →₀ ℝ)) (q : F → ι → ℕ) (c : F → ι → ℝ) (hq : ∀ G a, q G a ≤ N)
    (e1 : ∀ G, -v₁ = ∑ a, (c G a * cos (q G a * (π / N))) • gr cs (g G) (y G a)) (e2 : ∀ G, -v₂ = ∑ a, (c G a * sin (q G a * (π / N))) • gr cs (g G) (y G a))
    (hu : ∀ G H, P G H → ∀ a, c G a < 0 → gr cs ((g G)⁻¹ * g H) (y G a) = y G a)
    (h6 : ∀ G, ∀ β ∈ positiveRoots cs, (∀ a, c G a < 0 → (⟪β, y G a⟫_M) = 0) →
      ∃ r < N, ∀ a, (q G a ≤ r → 0 ≤ ⟪β, y G a⟫_M) ∧ (r < q G a → (⟪β, y G a⟫_M) ≤ 0)) :
    (∀ G H, Relation.TransGen P G H → Relation.TransGen P H G → ∀ z ∈ L, gr cs (g H * (g G)⁻¹) z = z) ∧
      ∀ σ : Equiv.Perm F, (∀ G, P G (σ G)) → ∀ G, ∀ z ∈ L, gr cs (g (σ G) * (g G)⁻¹) z = z := by
  refine lift_cosets cs hxL hgen P g (fun G => {z | ∃ a, c G a < 0 ∧ z = y G a}) (fun G H h z hz => ?_) fun G H _ β hβ hort => ?_
  · obtain ⟨a, ha, rfl⟩ := hz; exact hu G H h a ha
  · have hort' : ∀ a, c G a < 0 → (⟪β, y G a⟫_M) = 0 := fun a ha => hort _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr, hcut⟩ := h6 G β hβ hort'
    have hsec := sector (c := c G) (t := fun a => ⟪β, y G a⟫_M) hr (hq G) (fun a => (le_or_gt 0 (c G a)).imp id (hort' a)) (fun a => (hcut a).1) fun a => (hcut a).2
    have t1 : (⟪gr cs (g G) β, -v₁⟫_M) = ∑ a, c G a * (⟪β, y G a⟫_M) * cos (q G a * (π / N)) := by
      rw [e1 G, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, form_gr, smul_eq_mul]; ring
    have t2 : (⟪gr cs (g G) β, -v₂⟫_M) = ∑ a, c G a * (⟪β, y G a⟫_M) * sin (q G a * (π / N)) := by
      rw [e2 G, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, form_gr, smul_eq_mul]; ring
    simp only [← t1, ← t2] at hsec
    have hroot : gr cs (g G) β ∈ roots cs := by
      obtain ⟨w, i, h⟩ := hβ.1
      refine ⟨g G * w, i, ?_⟩
      rw [← h]; exact gr_mul cs _ _ _
    rw [form_comm']
    refine sector_real hr (d := ⟪gr cs (g G) β, v₁ + x⟫_M) (e := ⟪gr cs (g G) β, v₂⟫_M) (fun h => hv _ hroot h) ?_
    rw [map_neg, map_neg] at hsec
    rw [map_add]
    linarith

end MSL

/-- **The potential inequality and the reduction to lift cosets.** -/
theorem MSLIFT.unitProof_MSLIFT : MSLIFT.UNIT_MSLIFT := by
  intro B W _ M _ _ cs
  exact ⟨fun Λ g g' x a₀ hu hx ha => MSL.potential hu hx fun i => mul_pos two_pos (ha i), fun L x hxL hgen =>
    ⟨MSL.fix_generic cs hxL hgen, fun F _ P g Λ hu h5 => MSL.lift_cosets cs hxL hgen P g Λ hu h5,
      fun N v₁ v₂ hv F ι _ _ P g y q c hq e1 e2 hu h6 => MSL.lift_cosets_cut cs hxL hgen hv P g y q c hq e1 e2 hu h6⟩⟩
