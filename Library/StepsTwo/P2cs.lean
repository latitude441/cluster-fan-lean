/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr
public import Library.StepsTwo.P2layer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L2

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2L2

namespace P2L3

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2L3

namespace P2T1

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

end Defs

end P2T1

namespace P2CS

end P2CS

namespace HXP2CSAux

open Finset PRINTBR Classical

section Chains

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_one_of_length_zero {w : W} (h : reflLen cs w = 0) : w = 1 := by
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs w
  have he : l = [] := List.length_eq_zero_iff.mp (hl.trans h)
  simpa [he] using hp.symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem absOrd_self (w : W) : absOrd cs w w := by
  have h : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  simp [absOrd, h]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_of_absOrd_of_eq_length {u v : W} (huv : absOrd cs u v)
    (h : reflLen cs u = reflLen cs v) : u = v := by
  unfold absOrd at huv
  have hz : reflLen cs (u⁻¹ * v) = 0 := by omega
  simpa [← mul_assoc] using (congrArg (u * ·) (eq_one_of_length_zero cs hz)).symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sameType_finrank {X Y : Submodule ℝ (B →₀ ℝ)} (h : P2L2.SameType cs X Y) :
    Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨w, rfl⟩ := h
  let e := LinearEquiv.ofBijective (HXPRINTBR.sg cs w)
    ⟨(show Function.LeftInverse (HXPRINTBR.sg cs w⁻¹) (HXPRINTBR.sg cs w) from
      HXPRINTBR.sg_inv_sg cs w).injective,
     fun y => ⟨HXPRINTBR.sg cs w⁻¹ y, HXPRINTBR.sg_sg_inv cs w y⟩⟩
  exact e.finrank_map_eq X

open Classical in
private theorem Kpos_column (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) (c : P2L2.NCt χ)
    (hc : c.val = coxC χ) :
    P2T1.Kpos cs χ X m = ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.val)
      then (P2L2.zeta1 χ ^ m) u c else 0 := by
  unfold P2T1.Kpos
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single c]
  · simp [hc]
  · intro v _ hv
    have hn : v.val ≠ coxC χ := fun h => hv (Subtype.ext (h.trans hc.symm))
    simp [hn]
  · simp

private noncomputable def ncTop : P2L2.NCt χ := ⟨coxC χ, absOrd_self cs _⟩

open Classical in
private noncomputable def lowerCount (X : Submodule ℝ (B →₀ ℝ)) (v : P2L2.NCt χ) : ℤ :=
  ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.val) ∧ absOrd cs u.val v.val then 1 else 0

private theorem top_pow (a : ℕ) (v : P2L2.NCt χ) :
    (P2L2.zeta1 χ ^ a) (ncTop cs χ) v = (1 : Matrix (P2L2.NCt χ) _ ℤ) (ncTop cs χ) v := by
  classical
  let c := ncTop cs χ
  have row (j : P2L2.NCt χ) : P2L2.zeta1 χ c j = (1 : Matrix (P2L2.NCt χ) _ ℤ) c j := by
    by_cases h : c = j
    · subst j
      simp [P2L2.zeta1, absOrd_self]
    · have hn : ¬ absOrd cs c.val j.val := by
        intro hj
        have hj' : absOrd cs j.val c.val := j.property
        apply h
        apply Subtype.ext
        apply eq_of_absOrd_of_eq_length cs hj
        unfold absOrd at hj hj'
        omega
      simp [P2L2.zeta1, hn, h]
  change (P2L2.zeta1 χ ^ a) c v = (1 : Matrix (P2L2.NCt χ) _ ℤ) c v
  induction a with
  | zero => rfl
  | succ a ih =>
    calc
      _ = ((1 : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) * P2L2.zeta1 χ ^ a) c v := by
        simp only [pow_succ', Matrix.mul_apply, row]
      _ = _ := by simpa only [one_mul] using ih

open Classical in
theorem Kpos_split_first (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ) :
    P2T1.Kpos cs χ X (a + 1) =
      ∑ v : P2L2.NCt χ, lowerCount cs χ X v * (P2L2.zeta1 χ ^ a) v (ncTop cs χ) := by
  classical
  rw [Kpos_column cs χ X _ (ncTop cs χ) rfl]
  simp_rw [lowerCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : P2L2.SameType cs X (fixSp cs u.val)
  · simp [hu, pow_succ', Matrix.mul_apply, P2L2.zeta1, ite_mul]
  · simp [hu]

private theorem lowerCount_top (X : Submodule ℝ (B →₀ ℝ)) :
    lowerCount cs χ X (ncTop cs χ) = P2T1.Kpos cs χ X 1 := by
  classical
  rw [Kpos_column cs χ X 1 (ncTop cs χ) rfl, pow_one]
  have h (u : P2L2.NCt χ) : absOrd cs u.val (ncTop cs χ).val := u.property
  simp [lowerCount, P2L2.zeta1, h]

private theorem lowerCount_of_finrank_le (X : Submodule ℝ (B →₀ ℝ)) (v : P2L2.NCt χ)
    (hd : Module.finrank ℝ X ≤ Module.finrank ℝ (fixSp cs v.val)) :
    lowerCount cs χ X v = (if P2L2.SameType cs X (fixSp cs v.val) then 1 else 0) := by
  classical
  unfold lowerCount
  rw [Finset.sum_eq_single v]
  · simp [absOrd_self]
  · intro u _ huv
    apply if_neg
    rintro ⟨ht, ho⟩
    have hu : reflLen cs u.val + Module.finrank ℝ (fixSp cs u.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs u.val
    have hv : reflLen cs v.val + Module.finrank ℝ (fixSp cs v.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs v.val
    rw [sameType_finrank cs ht] at hu
    apply huv
    apply Subtype.ext
    apply eq_of_absOrd_of_eq_length cs ho
    unfold absOrd at ho
    omega
  · simp

private theorem dim_fix_pos (v : P2L2.NCt χ) (hv : v ≠ ncTop cs χ) :
    0 < Module.finrank ℝ (fixSp cs v.val) := by
  have h₁ : reflLen cs v.val + Module.finrank ℝ (fixSp cs v.val) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs v.val
  have h₂ : reflLen cs (coxC χ) + Module.finrank ℝ (fixSp cs (coxC χ)) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs _
  rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot, add_zero] at h₂
  by_contra! he
  apply hv
  apply Subtype.ext
  change v.val = coxC χ
  exact eq_of_absOrd_of_eq_length cs v.property (by omega)

/-- With the first chain cut after one step, both endpoints can be removed.  The
remaining coefficient at each intermediate element is a single-step count. -/
theorem Kpos_strict_middle (X : Submodule ℝ (B →₀ ℝ)) (hX : 0 < Module.finrank ℝ X) (a : ℕ) :
    P2T1.Kpos cs χ X (a + 1) - P2T1.Kpos cs χ X a - P2T1.Kpos cs χ X 1 =
      ∑ v : P2L2.NCt χ, if 0 < Module.finrank ℝ (fixSp cs v.val) ∧
          Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X
        then lowerCount cs χ X v * (P2L2.zeta1 χ ^ a) v (ncTop cs χ) else 0 := by
  classical
  let c := ncTop cs χ
  have hone : P2T1.Kpos cs χ X 1 =
      ∑ v : P2L2.NCt χ, if v = c then P2T1.Kpos cs χ X 1 else 0 := by simp
  rw [Kpos_split_first cs χ X a, Kpos_column cs χ X a c rfl, hone, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hc : v = c
  · subst v
    have hz : Module.finrank ℝ (fixSp cs c.val) = 0 := by
      change Module.finrank ℝ (fixSp cs (coxC χ)) = 0
      rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot]
    have hn : ¬ P2L2.SameType cs X (fixSp cs c.val) := fun h =>
      (Nat.ne_of_gt hX) ((sameType_finrank cs h).symm.trans hz)
    simp [c, top_pow, lowerCount_top, hn, hz]
  · have hp := dim_fix_pos cs χ v hc
    by_cases hd : Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X
    · have hn : ¬ P2L2.SameType cs X (fixSp cs v.val) := fun h =>
        hd.ne (sameType_finrank cs h)
      simp [hc, hp, hd, hn]
    · rw [lowerCount_of_finrank_le cs χ X v (le_of_not_gt hd)]
      by_cases ht : P2L2.SameType cs X (fixSp cs v.val) <;> simp [hc, hd, ht, c]

end Chains

section ParabolicIntervals

variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private theorem fix_mul_of_add (u v : W) (h : reflLen cs (u*v) = reflLen cs u + reflLen cs v) :
    fixSp cs (u*v) = fixSp cs u ⊓ fixSp cs v := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact HXPRINTBR.mem_fix.mpr (by rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hx.2, HXPRINTBR.mem_fix.mp hx.1])
  · have dim (w : W) : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs w
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs u) (fixSp cs v)
    have hb : Module.finrank ℝ (fixSp cs u ⊔ fixSp cs v : Submodule ℝ (B →₀ ℝ)) ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using (fixSp cs u ⊔ fixSp cs v).finrank_le
    have hu := dim u
    have hv := dim v
    have hm := dim (u*v)
    omega

theorem fix_antitone {u v : W} (h : absOrd cs u v) : fixSp cs v ≤ fixSp cs u := by
  have hm : reflLen cs (u * (u⁻¹*v)) = reflLen cs u + reflLen cs (u⁻¹*v) := by
    rw [mul_inv_cancel_left]; exact h.symm
  simpa only [mul_inv_cancel_left] using (fix_mul_of_add cs u (u⁻¹*v) hm).le.trans inf_le_left

theorem isFlat_fixSp (w : W) : P2T1.IsFlat cs (fixSp cs w) := by
  classical
  obtain ⟨l, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength cs w
  have H (l : List W) (href : ∀ t ∈ l, cs.IsReflection t) (hlen : reflLen cs l.prod = l.length) :
      fixSp cs l.prod = ⨅ t ∈ l.toFinset, fixSp cs t := by
    induction l with
    | nil =>
      have htop : fixSp cs 1 = ⊤ := top_unique fun x _ => HXPRINTBR.fix_one cs x
      simp [htop]
    | cons t l ih =>
      have hr := href t (by simp)
      have hs : ∀ s ∈ l, cs.IsReflection s := fun s hh => href s (by simp [hh])
      have htail : reflLen cs l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l hs rfl
      have hm : reflLen cs (t * l.prod) ≤ reflLen cs l.prod + 1 :=
        F9.Carter.reflLength_mul_le cs hr _
      have ht : reflLen cs t = 1 := by
        have hb : reflLen cs t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (by simpa) (by simp)
        have hn : reflLen cs t ≠ 0 := by
          intro h
          have ht' := eq_one_of_length_zero cs h
          simpa [ht'] using hr.length_mul_right_ne (1 : W)
        omega
      simp only [List.prod_cons, List.length_cons] at hlen
      have heq : reflLen cs l.prod = l.length := by omega
      rw [List.prod_cons, fix_mul_of_add cs t l.prod (by omega), ih hs heq]
      ext x
      simp [Submodule.mem_iInf, or_imp, forall_and]
  refine ⟨l.toFinset, fun t ht => hr _ (by simpa using ht), ?_⟩
  rw [← hp]
  exact H l hr (by rw [hp]; exact hl.symm)

private theorem length_under_embedding
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (φ : W' →* W) (L : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hL : Function.Injective L)
    (hact : ∀ g x, HXPRINTBR.sg cs (φ g) (L x) = L (HXPRINTBR.sg cs' g x))
    (hs : ∀ i, cs.IsReflection (φ (cs'.simple i))) (g : W') :
    reflLen cs (φ g) = reflLen cs' g := by
  apply le_antisymm
  · obtain ⟨l, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength cs' g
    have h := F9.Carter.reflLength_le_length cs (l.map φ) (w := φ g) (by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨a, i, rfl⟩ := hr x hx
      simpa using HXPRINTBR.isRefl_conj cs (φ a) (hs i)) (by rw [← map_list_prod, hp])
    change F9.reflLength cs (φ g) ≤ F9.reflLength cs' g
    simpa only [List.length_map, hl] using h
  · have hle : (movSp cs' g).map L ≤ movSp cs (φ g) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨L x, ?_⟩
      change HXPRINTBR.sg cs (φ g) (L x) - L x = L (HXPRINTBR.sg cs' g x - x)
      rw [hact, map_sub]
    let e := Submodule.equivMapOfInjective L hL (movSp cs' g)
    calc
      _ = Module.finrank ℝ (movSp cs' g) := F9.carter_reflLength cs' g
      _ = Module.finrank ℝ ((movSp cs' g).map L) := e.finrank_eq
      _ ≤ Module.finrank ℝ (movSp cs (φ g)) := Submodule.finrank_mono hle
      _ = _ := (F9.carter_reflLength cs _).symm

end ParabolicIntervals

section WordIntervals

open HXPRINTBR

variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private theorem length_mul_le (a b : W) :
    PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨s, hs, hrs, hps⟩ := F9.Carter.exists_list_reflLength cs a
  obtain ⟨t, ht, hrt, hpt⟩ := F9.Carter.exists_list_reflLength cs b
  have h := F9.Carter.reflLength_le_length cs (w := a * b) (s ++ t)
    (fun v hv => (List.mem_append.mp hv).elim (hrs v) (hrt v)) (by simp [hps, hpt])
  change F9.reflLength cs (a * b) ≤ F9.reflLength cs a + F9.reflLength cs b
  simpa [List.length_append, hs, ht] using h

private theorem absOrd_trans {a b c : W} (hab : PRINTBR.absOrd cs a b) (hbc : PRINTBR.absOrd cs b c) :
    PRINTBR.absOrd cs a c := by
  have h₁ := length_mul_le cs (a⁻¹ * b) (b⁻¹ * c)
  have h₂ := length_mul_le cs a (a⁻¹ * c)
  rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h₁
  rw [show a * (a⁻¹ * c) = c by group] at h₂
  unfold PRINTBR.absOrd at *
  omega

private theorem length_cyclic (a b : W) : reflLen cs (a*b) = reflLen cs (b*a) := by
  simpa [mul_assoc] using reflLen_conj cs a (b*a)

private theorem conjugate_order (g : W) {u v : W} (hu : absOrd cs u v) :
    absOrd cs (g*u*g⁻¹) (g*v*g⁻¹) := by
  unfold absOrd
  rw [show (g*u*g⁻¹)⁻¹ * (g*v*g⁻¹) = g*(u⁻¹*v)*g⁻¹ by group, reflLen_conj, reflLen_conj, reflLen_conj]
  exact hu

private theorem strip_reflection {v g : W} (hv : absOrd cs v g) (ne : v ≠ g) :
    ∃ t : W, cs.IsReflection t ∧ absOrd cs t g ∧ absOrd cs v (t*g) := by
  classical
  obtain ⟨l, hl, hr, he⟩ := F9.Carter.exists_list_reflLength cs (g*v⁻¹)
  cases l with
  | nil =>
    have e : 1 = g*v⁻¹ := he
    exact (ne (by simpa using congrArg (fun x => x*v) e)).elim
  | cons t l =>
    have ht := hr t List.mem_cons_self
    have ti : t⁻¹ = t := by
      obtain ⟨w, i, rfl⟩ := ht
      simp [mul_assoc, cs.inv_simple]
    have tt : t*t = 1 := by simpa only [ti] using inv_mul_cancel t
    have nle : reflLen cs l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l
      (fun b hb => hr b (List.mem_cons_of_mem t hb)) rfl
    have tone : reflLen cs t = 1 := by
      have le : reflLen cs t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (by simpa using ht) (by simp)
      have nz : reflLen cs t ≠ 0 := by
        intro h
        have ht' := ht.length_mul_right_ne (1:W)
        simpa [eq_one_of_length_zero cs h] using ht'
      omega
    have hg : t*l.prod*v = g := by simpa using congrArg (fun a => a*v) he
    have prod : t*g = l.prod*v := by
      calc t*g = t*(t*l.prod*v) := congrArg (t*·) hg.symm
           _ = _ := by simp only [← mul_assoc, tt, one_mul]
    have top : reflLen cs g ≤ reflLen cs (t*g) + 1 := by
      change F9.reflLength cs g ≤ F9.reflLength cs (t*g) + 1
      simpa only [← mul_assoc, tt, one_mul] using F9.Carter.reflLength_mul_le cs ht (t*g)
    have low := length_mul_le cs l.prod v
    rw [← prod] at low
    have len : l.length+1 = reflLen cs (v⁻¹*g) := by
      rw [length_cyclic]
      exact hl
    change reflLen cs v + reflLen cs (v⁻¹*g) = reflLen cs g at hv
    refine ⟨t, ht, ?_, ?_⟩
    · change reflLen cs t + reflLen cs (t⁻¹*g) = _
      rw [ti]; omega
    · change reflLen cs v + reflLen cs (v⁻¹*(t*g)) = _
      rw [length_cyclic, prod, mul_inv_cancel_right, ← prod]
      omega

private theorem crossing_letter (L : List B) {β : B →₀ ℝ} (hp : β ∈ F26.positiveRoots cs)
    (hn : sg cs (cs.wordProd L)⁻¹ β ∉ F26.positiveRoots cs) :
    ∃ (A : List B) (i : B) (J : List B), L = A ++ i :: J ∧
      F16.rootRefl cs β = cs.wordProd A * cs.simple i * (cs.wordProd A)⁻¹ := by
  induction L generalizing β with
  | nil => exact (hn (by simpa only [CoxeterSystem.wordProd_nil, inv_one, sg_one] using hp)).elim
  | cons i L ih =>
    by_cases he : β = F16.simpleRoot i
    · subst β
      exact ⟨[], i, L, rfl, by simp [F48.RootApi.rootRefl_simpleRoot]⟩
    have hp' := (F26.Glue.simple_apply_mem_positiveRoots cs i hp he).1
    have hn' : sg cs (cs.wordProd L)⁻¹ (sg cs (cs.simple i) β) ∉ F26.positiveRoots cs := by
      simpa only [CoxeterSystem.wordProd_cons, mul_inv_rev, cs.inv_simple, sg_mul] using hn
    obtain ⟨A,j,J,e,hr⟩ := ih hp' hn'
    refine ⟨i::A, j, J, congrArg (i :: ·) e, ?_⟩
    have hc := F48.RootApi.rootRefl_conj cs hp.1 (cs.simple i)
    change F16.rootRefl cs (sg cs (cs.simple i) β) = _ at hc hr
    rw [hr] at hc
    rw [CoxeterSystem.wordProd_cons]
    calc F16.rootRefl cs β =
           (cs.simple i)⁻¹ * (cs.simple i * F16.rootRefl cs β * (cs.simple i)⁻¹) * cs.simple i := by group
         _ = _ := by rw [← hc]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]

private theorem orbit_crossing {g t : W} (ht : absOrd cs t g) {β : B →₀ ℝ}
    (hp : β ∈ F26.positiveRoots cs) (he : F16.rootRefl cs β = t) :
    ∃ j : ℕ, sg cs (g⁻¹ ^ j) β ∈ F26.positiveRoots cs ∧
      sg cs g⁻¹ (sg cs (g⁻¹ ^ j) β) ∉ F26.positiveRoots cs := by
  classical
  let d := g⁻¹
  have hmov := F9.Carter.mem_range_of_perp cs d (β := β) (by
    intro x h
    change sg cs g⁻¹ x = x at h
    have hg : sg cs g x = x := by rw [← h, sg_sg_inv]; exact h.symm
    apply (F73.RootApi.rootRefl_fix_iff cs hp.1 x).mp
    rw [he]
    exact mem_fix.mp ((fix_antitone cs ht) (mem_fix.mpr hg)))
  obtain ⟨z, hz⟩ := hmov
  change sg cs d z - z = β at hz
  obtain ⟨i, hi⟩ : ∃ i, 0 < β i := by
    by_contra! h
    apply F16.Glue.root_ne_zero cs hp.1
    ext i
    exact le_antisymm (h i) (hp.2 i)
  let b (j : ℕ) := sg cs (d^j) β
  let f (j : ℕ) := sg cs (d^j) z i
  have delta (j : ℕ) : b j i = f (j+1) - f j := by
    simp only [b, f, ← hz, map_sub, Finsupp.sub_apply, pow_succ, sg_mul]
  have tel (n : ℕ) : ∑ j ∈ Finset.range n, b j i = f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, delta]; ring
  have total : ∑ j ∈ Finset.range (orderOf d), b j i = 0 := by
    rw [tel]; simp only [f, pow_orderOf_eq_one, pow_zero, sub_self]
  by_contra! h
  have pos (j : ℕ) : b j ∈ F26.positiveRoots cs := by
    induction j with
    | zero => simpa [b, sg_one] using hp
    | succ j ih => simpa only [b, pow_succ', sg_mul, d] using h j ih
  have hzero : 0 ∈ Finset.range (orderOf d) := Finset.mem_range.mpr (orderOf_pos d)
  have le := Finset.single_le_sum (s := Finset.range (orderOf d)) (f := fun j => b j i)
    (fun j _ => (pos j).2 i) hzero
  rw [total] at le
  exact (not_lt_of_ge (by simpa [b, sg_one] using le : β i ≤ 0)) hi

private theorem delete_conjugate (L : List B) {t : W}
    (hr : cs.IsReflection t) (ht : absOrd cs t (cs.wordProd L)) :
    ∃ (A : List B) (i : B) (J : List B) (z : W), L = A ++ i :: J ∧
      z * (t * cs.wordProd L) * z⁻¹ = cs.wordProd (A ++ J) := by
  classical
  obtain ⟨β, hp, he'⟩ := F73.RootApi.exists_rootRefl_of_isReflection cs hr
  have he : F16.rootRefl cs β = t := he'.symm
  let g := cs.wordProd L
  obtain ⟨j, hj, hn⟩ := orbit_crossing cs ht hp he
  let z := g⁻¹ ^ j
  obtain ⟨A,i,J,eq,letter⟩ := crossing_letter cs L hj hn
  have hc : z*t*z⁻¹ = cs.wordProd A * cs.simple i * (cs.wordProd A)⁻¹ := by
    rw [← he, ← F48.RootApi.rootRefl_conj cs hp.1]
    exact letter
  have comm : Commute z g := (Commute.refl g).inv_left.pow_left j
  have hg : g = cs.wordProd A * (cs.simple i * cs.wordProd J) := by
    simp only [g, eq, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]
  refine ⟨A, i, J, z, eq, ?_⟩
  change z*(t*g)*z⁻¹ = _
  calc z*(t*g)*z⁻¹ = (z*t*z⁻¹)*g := by
         have e := comm.inv_left.eq
         calc _ = z*t*(g*z⁻¹) := by group
              _ = _ := by rw [← e]; group
       _ = _ := by rw [hc, hg, CoxeterSystem.wordProd_append]
                   simp [mul_assoc]

/-- Every principal endpoint below a word is conjugate to a subword product.
Applied to the bipartite Coxeter word, the subword retains both colour blocks. -/
theorem conjugate_subword (L : List B) (v : W) (hv : absOrd cs v (cs.wordProd L)) :
    ∃ (A : List B) (w : W), A.Sublist L ∧ v = w * cs.wordProd A * w⁻¹ := by
  classical
  by_cases he : v = cs.wordProd L
  · exact ⟨L, 1, List.Sublist.refl _, by simpa using he⟩
  obtain ⟨t,hr,ht,hu⟩ := strip_reflection cs hv he
  obtain ⟨A,i,J,z,e,eq⟩ := delete_conjugate cs L hr ht
  have hd : (A++J).length < L.length := by simp [e]
  have ho := conjugate_order cs z hu
  rw [eq] at ho
  obtain ⟨S,w,hs,hw⟩ := conjugate_subword (A++J) (z*v*z⁻¹) ho
  have hs' : (A ++ J).Sublist L := e ▸ ((List.Sublist.refl J).cons i).append_left A
  refine ⟨S, z⁻¹*w, hs.trans hs', ?_⟩
  calc v = z⁻¹*(z*v*z⁻¹)*z := by group
       _ = _ := by rw [hw]; group
termination_by L.length

private theorem length_in_parabolic (K : Set B) [Fintype K] (u : F13.parabolic cs K) :
    reflLen cs (u : W) = reflLen (F13.Para.paraSystem cs K) u := by
  let small := F13.Para.paraSystem cs K
  exact length_under_embedding cs small (F13.parabolic cs K).subtype (F13.Para.embed K)
    (F13.Para.embed_injective K)
    (F49.BaseApi.transport_apply cs small Subtype.val (fun _ _ => rfl) _
      (F13.Para.paraSystem_simple cs K))
    (fun i => by change cs.IsReflection ((small.simple i : F13.parabolic cs K) : W)
                 rw [F13.Para.paraSystem_simple]; exact cs.isReflection_simple i.1) u

/-- The support of an endpoint in the bipartite interval gives an actual standard
parabolic Coxeter system. Its rank is the codimension of the endpoint's fixed space. -/
theorem parabolic_endpoint [DecidableEq B] (χ : F16.Bicolouring cs) (v : P2L2.NCt χ) :
    ∃ (K : Finset B) (χ' : F16.Bicolouring (F13.Para.paraSystem cs (K : Set B))) (w : W),
      v.1 = w * ((coxC χ' : F13.parabolic cs (K : Set B)) : W) * w⁻¹ ∧
      K.card + Module.finrank ℝ (fixSp cs v.1) = Fintype.card B := by
  classical
  let colour : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let cl := F26.classList colour
  have full : cs.wordProd (cl true ++ cl false) = coxC χ :=
    (cs.wordProd_append _ _).trans (congrArg₂ (· * ·)
      (F26.Glue.prod_eq_wordProd_classList colour true).symm
      (F26.Glue.prod_eq_wordProd_classList colour false).symm)
  obtain ⟨L,w,hl,hw⟩ := conjugate_subword cs (cl true ++ cl false) v.1 (by rw [full]; exact v.property)
  obtain ⟨A,J,rfl,hA,hJ⟩ := List.sublist_append_iff.mp hl
  let K := (A++J).toFinset
  let χ₀ : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let small := F13.Para.paraSystem cs (K : Set B)
  let restricted := F13.CC.restrictBic cs χ₀ (K : Set B) small (F13.Para.paraSystem_simple cs _)
  let χ' : F16.Bicolouring small := ⟨restricted.colour, restricted.comm⟩
  have cp (b : Bool) : ((χ'.prod b : F13.parabolic cs (K : Set B)) : W) = χ₀.prodOn K b :=
    F13.CC.restrictBic_prod cs χ₀ K small (F13.Para.paraSystem_simple cs _) b
  have colA (i) (hi : i ∈ A) : χ.colour i = true := (F26.Glue.mem_classList colour true i).mp (hA.subset hi)
  have colJ (i) (hi : i ∈ J) : χ.colour i = false := (F26.Glue.mem_classList colour false i).mp (hJ.subset hi)
  have part (b : Bool) (R : List B) (nodup : R.Nodup) (col : ∀ i ∈ R, χ.colour i = b)
      (eq : K.filter (fun i => χ.colour i = b) = R.toFinset) : χ₀.prodOn K b = cs.wordProd R := by
    let comm : (↑R.toFinset : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)) :=
      fun i hi j hj _ => χ.comm i j ((col i (List.mem_toFinset.mp hi)).trans (col j (List.mem_toFinset.mp hj)).symm)
    rw [← show R.toFinset.noncommProd cs.simple comm = cs.wordProd R from
      Finset.noncommProd_toFinset R cs.simple comm nodup]
    exact Finset.noncommProd_congr eq (fun _ _ => rfl) _
  have cls (i : B) : i ∈ K ↔ i ∈ A ∨ i ∈ J := by simp [K]
  have pA := part true A ((F26.Glue.nodup_classList colour true).sublist hA) colA (by
    ext i; simp only [Finset.mem_filter, cls, List.mem_toFinset]
    exact ⟨fun ⟨h,c⟩ => h.elim id (fun hj => by simp [colJ i hj] at c), fun hi => ⟨Or.inl hi,colA i hi⟩⟩)
  have pJ := part false J ((F26.Glue.nodup_classList colour false).sublist hJ) colJ (by
    ext i; simp only [Finset.mem_filter, cls, List.mem_toFinset]
    exact ⟨fun ⟨h,c⟩ => h.elim (fun ha => by simp [colA i ha] at c) id, fun hj => ⟨Or.inr hj,colJ i hj⟩⟩)
  let c : F13.parabolic cs (K : Set B) := coxC χ'
  have prod : (c : W) = cs.wordProd (A++J) :=
    ((congrArg₂ (· * ·) ((cp true).trans pA) ((cp false).trans pJ))).trans (cs.wordProd_append A J).symm
  have ve : v.1 = w * (c:W) * w⁻¹ := prod ▸ hw
  refine ⟨K,χ',w,ve,?_⟩
  have dim : reflLen cs v.1 + Module.finrank ℝ (fixSp cs v.1) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs v.1
  have len : reflLen cs v.1 = K.card := by
    rw [ve, reflLen_conj, length_in_parabolic]
    exact (show reflLen small c = Fintype.card (K : Set B) from F48.Ncc.reflLength_cox small χ').trans
      (Fintype.card_coe K)
  rwa [len] at dim

end WordIntervals

namespace FlatKernel

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- The reflections of `W_Y`: the reflections `t` whose hyperplane `Fix(t)` contains `Y`. -/
private def reflsOf (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {t | cs.IsReflection t ∧ Y ≤ PRINTBR.fixSp cs t}

/-- Two reflections of `W_Y` that do not commute. -/
private def linked (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (t t' : W) : Prop :=
  t ∈ reflsOf cs Y ∧ t' ∈ reflsOf cs Y ∧ t * t' ≠ t' * t

/-- `C` is (the set of reflections of) an irreducible component of `W_Y`: a class of the reflections of `W_Y` under the
equivalence generated by "do not commute". -/
private def IsComp (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W) : Prop :=
  ∃ t ∈ reflsOf cs Y, C = {t' | t' ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t t'}

/-- The intersection of the hyperplanes `Fix(t)`, `t ∈ A` (`V` for the empty set). -/
private noncomputable def interH (cs : CoxeterSystem M W) (A : Set W) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ (t : W) (_ : t ∈ A), PRINTBR.fixSp cs t

/-- The rank of a component: `dim V_C = n - dim (⋂_{t ∈ C} Fix(t))`, `V_C` the span of its roots. -/
private noncomputable def rankC (cs : CoxeterSystem M W) (C : Set W) : ℕ :=
  Fintype.card B - Module.finrank ℝ (interH cs C)

/-- The Coxeter number of a component: `h_C = 2 |C| / rank_C` (a component of rank `r` with Coxeter number `h` has `r h / 2`
reflections). -/
private noncomputable def coxNumC (cs : CoxeterSystem M W) (C : Set W) : ℚ :=
  2 * (C.ncard : ℚ) / (rankC cs C : ℚ)

/-- `P_C(X)`: the intersection of the hyperplanes of `C` that contain `X`; then `X_C = X ∩ V_C = P_C(X) ∩ V_C`. -/
private noncomputable def PC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  interH cs {t | t ∈ C ∧ X ≤ PRINTBR.fixSp cs t}

/-- `dim X_C = rank_C - codim P_C(X)`. -/
private noncomputable def dimXC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  rankC cs C - (Fintype.card B - Module.finrank ℝ (PC cs C X))

/-- `F` is a flat of the arrangement of the component `C`: an intersection of hyperplanes `Fix(t)`, `t ∈ C`. -/
private def IsCFlat (cs : CoxeterSystem M W) (C : Set W) (F : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ A : Finset W, (∀ t ∈ A, t ∈ C) ∧ F = ⨅ t ∈ A, PRINTBR.fixSp cs t

open Classical in
/-- `B_m(Y, X) = ∏_C (m h_C)^(dim X_C)` over the components `C` of `W_Y` (`0` unless `Y ⊆ X`). -/
private noncomputable def Bm (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℤ) : ℚ :=
  if Y ≤ X then ∏ᶠ (C : Set W) (_ : IsComp cs Y C), ((m : ℚ) * coxNumC cs C) ^ dimXC cs C X else 0

end Defs

open F1

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem finite_flats [Fintype W] : {X | P2T1.IsFlat cs X}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro X ⟨A, _, hX⟩
  exact ⟨A, hX.symm⟩

private theorem interH_isCFlat [Fintype W] (C A : Set W) (hA : A ⊆ C) : IsCFlat cs C (interH cs A) := by
  classical
  refine ⟨(Set.toFinite A).toFinset, fun t ht => hA (by simpa using ht), ?_⟩
  simp [interH]

private theorem interH_le_cflat {C : Set W} {F : Submodule ℝ (B →₀ ℝ)}
    (hF : IsCFlat cs C F) : interH cs C ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hF
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t (hA t ht)

private theorem comp_subset {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : C ⊆ reflsOf cs Y := by
  obtain ⟨t, _, rfl⟩ := hC
  exact fun _ hr => hr.1

private theorem PC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : PC cs C Y = interH cs C := by
  apply congrArg (interH cs)
  ext t
  exact ⟨And.left, fun ht => ⟨ht, (comp_subset cs hC ht).2⟩⟩

variable [Fintype B]

private theorem dimXC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : dimXC cs C Y = 0 := by
  have hdim := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_at_base cs hC)
  rw [dimXC, hdim, rankC, Nat.sub_self]

omit [Fintype B] in
private theorem sum_flat_diagonal (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X)
    {R : Type*} [AddCommMonoid R] (f : Submodule ℝ (B →₀ ℝ) → R) :
    (∑ᶠ (Z) (_ : P2T1.IsFlat cs Z ∧ X ≤ Z ∧ Z ≤ X), f Z) = f X := by
  have hsingle (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs Z ∧ X ≤ Z ∧ Z ≤ X) ↔ Z = X := by
    constructor
    · exact fun h => le_antisymm h.2.2 h.2.1
    · rintro rfl
      exact ⟨hX, le_rfl, le_rfl⟩
  simp only [hsingle, finsum_cond_eq_left]

omit [Fintype B] in
private theorem PC_reflsOf {Y X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    PC cs (reflsOf cs Y) X = X := by
  obtain ⟨A, hA, hcut⟩ := hX
  apply le_antisymm
  · conv_rhs => rw [hcut]
    refine le_iInf fun t => le_iInf fun ht => iInf₂_le t ?_
    have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
    exact ⟨⟨hA t ht, hYX.trans hXt⟩, hXt⟩
  · exact le_iInf fun t => le_iInf fun ht => ht.2

private theorem interH_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    interH cs (reflsOf cs ⊥) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hs (i : B) : HXPRINTBR.sg cs (cs.simple i) v = v := by
    apply HXPRINTBR.mem_fix.mp
    exact (iInf₂_le (cs.simple i) (show cs.simple i ∈ reflsOf cs ⊥ from
      ⟨cs.isReflection_simple i, bot_le⟩) : interH cs (reflsOf cs ⊥) ≤ _) hv
  have hw (w : W) : HXPRINTBR.sg cs w v = v := by
    induction w using cs.simple_induction_left with
    | one => exact HXPRINTBR.sg_one cs v
    | mul_simple_left w i ih => rw [HXPRINTBR.sg_mul, ih, hs]
  rw [← HXPRINTBR.fix_c_bot cs χ]
  exact HXPRINTBR.mem_fix.mpr (hw _)

private theorem bot_isFlat [Fintype W] (χ : F16.Bicolouring cs) : P2T1.IsFlat cs ⊥ := by
  obtain ⟨A, hA, h⟩ := interH_isCFlat cs (reflsOf cs ⊥) (reflsOf cs ⊥) (fun _ ht => ht)
  exact ⟨A, fun t ht => (hA t ht).1, (interH_all_reflections cs χ).symm.trans h⟩

omit [Fintype B] in
private theorem isComp_bot_iff (hirr : F26.IsIrreducible M) (C : Set W) :
    IsComp cs ⊥ C ↔ C = reflsOf cs ⊥ := by
  obtain ⟨o⟩ := hirr.1
  let R := Relation.EqvGen (linked cs ⊥)
  have step {i j : B} (hij : (F26.coxeterGraph M).Adj i j) : R (cs.simple i) (cs.simple j) := by
    refine .rel _ _ ⟨⟨cs.isReflection_simple i, bot_le⟩, ⟨cs.isReflection_simple j, bot_le⟩, ?_⟩
    intro h
    have hpow : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [(show Commute (cs.simple i) (cs.simple j) from h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [F16.Glue.orderOf_simple_mul_simple] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact M.off_diagonal i j hij.1 h1
    · rcases hij.2 with hn | hn
      · exact hn h2
      · exact hn ((M.symmetric j i).trans h2)
  have simples (i j : B) : R (cs.simple i) (cs.simple j) := by
    obtain ⟨p⟩ := hirr.2 i j
    induction p with
    | nil => exact .refl _
    | cons e _ ih => exact .trans _ _ _ (step e) ih
  have conjugate {s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t) : R t (s * t * s⁻¹) := by
    by_cases he : s * t = t * s
    · rw [he, mul_inv_cancel_right]
      exact .refl _
    · apply Relation.EqvGen.trans _ s _ (.rel _ _ ⟨⟨ht, bot_le⟩, ⟨hs, bot_le⟩, Ne.symm he⟩)
      refine .rel _ _ ⟨⟨hs, bot_le⟩, ⟨ht.conj s, bot_le⟩, ?_⟩
      intro h
      apply he
      calc
        s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
        _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [h]
        _ = t * s := by group
  have all (t : W) (ht : cs.IsReflection t) : R (cs.simple o) t := by
    obtain ⟨w, j, rfl⟩ := ht
    induction w using cs.simple_induction_left with
    | one => simpa using simples o j
    | mul_simple_left w i ih =>
      simpa [mul_assoc] using Relation.EqvGen.trans _ _ _ ih
        (conjugate (cs.isReflection_simple i) ((cs.isReflection_simple j).conj w))
  have whole {t : W} (ht : t ∈ reflsOf cs ⊥) :
      {r | r ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) t r} = reflsOf cs ⊥ := by
    ext r
    exact ⟨And.left, fun hr => ⟨hr, .trans _ _ _ (.symm _ _ (all t ht.1)) (all r hr.1)⟩⟩
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact whole ht
  · rintro rfl
    have hs : cs.simple o ∈ reflsOf cs ⊥ := ⟨cs.isReflection_simple o, bot_le⟩
    exact ⟨cs.simple o, hs, (whole hs).symm⟩

private theorem reflection_count [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    2 * (reflsOf cs ⊥).ncard = Fintype.card B * P2L2.hC χ := by
  classical
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hbij := F16.Glue.rootReflection_bijective cs
  have hcard : (F26.positiveRoots cs).ncard = (reflsOf cs ⊥).ncard := by
    change (F16.positiveRoots cs).ncard = _
    let f := fun β (hβ : β ∈ F16.positiveRoots cs) => (hbij.1 β hβ).exists.choose
    have hf (β) (hβ : β ∈ F16.positiveRoots cs) : F16.IsRootReflection cs β (f β hβ) :=
      (hbij.1 β hβ).exists.choose_spec
    have hr (β) (hβ : β ∈ F16.positiveRoots cs) : f β hβ ∈ reflsOf cs ⊥ := by
      obtain ⟨w, i, _, ht⟩ := hf β hβ
      exact ⟨⟨w, i, ht⟩, bot_le⟩
    apply Set.ncard_congr f hr
    · intro β γ hβ hγ he
      exact (hbij.2 _ (hr β hβ).1).unique ⟨hβ, hf β hβ⟩ ⟨hγ, he ▸ hf γ hγ⟩
    · intro t ht
      obtain ⟨β, ⟨hβ, hrβ⟩, _⟩ := hbij.2 t ht.1
      exact ⟨β, hβ, (hbij.1 β hβ).unique (hf β hβ) hrβ⟩
  let w₀ := F26.longest cs Set.univ
  have hw₀ : cs.length w₀ = (F26.positiveRoots cs).ncard := by
    rw [← (F26.Glue.inversionSet_finite_ncard cs w₀).2]
    congr 1
    ext β
    refine ⟨And.left, fun hβ => ⟨hβ, ?_⟩⟩
    have hn := Set.mem_image_of_mem
      (fun v => F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) v) hβ
    rw [(F26.Glue.longest_roots_univ cs).1] at hn
    simpa only [w₀, F26.Glue.longest_inv] using hn.2
  have hword (e : Bool) : (F26.awList c e c.order).length = cs.length w₀ := by
    have hw : cs.wordProd (F26.awList c e c.order) = w₀ := by
      rw [F26.Glue.wordProd_awList]
      cases e
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).2
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).1
    rw [← hw]
    exact (F26.hred cs hirr c e).eq.symm
  have hcol : (F26.classList c true).length + (F26.classList c false).length = Fintype.card B := by
    rw [F26.Glue.length_classList, F26.Glue.length_classList, ← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c.colour i = true) using 2
    congr 1
  have words (n : ℕ) : (F26.awList c true n).length + (F26.awList c false n).length = Fintype.card B * n := by
    induction n with
    | zero => simp [F26.Glue.awList_zero]
    | succ n ih =>
      simp only [F26.Glue.awList_succ, Bool.not_true, Bool.not_false, List.length_append, Nat.mul_succ]
      omega
  change 2 * (reflsOf cs ⊥).ncard = Fintype.card B * c.order
  rw [← words c.order, hword, hword, hw₀, hcard, two_mul]

private theorem rankC_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    rankC cs (reflsOf cs ⊥) = Fintype.card B := by
  rw [rankC, interH_all_reflections cs χ]
  simp

private theorem coxNumC_all_reflections [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    coxNumC cs (reflsOf cs ⊥) = (P2L2.hC χ : ℚ) := by
  have : Nonempty B := hirr.1
  have hcard : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coxNumC, rankC_all_reflections cs χ, div_eq_iff hcard, mul_comm (P2L2.hC χ : ℚ)]
  exact_mod_cast reflection_count cs hirr χ

private theorem dimXC_all_reflections [Finite W] (χ : F16.Bicolouring cs)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    dimXC cs (reflsOf cs ⊥) X = Module.finrank ℝ X := by
  have hd := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_reflsOf cs hX (bot_le : ⊥ ≤ X))
  rw [dimXC, hd, rankC_all_reflections cs χ]
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using X.finrank_le
  omega

section Components

open F16

local notation "V" => B →₀ ℝ
local notation "S" => Submodule ℝ (B →₀ ℝ)
local notation "G" => F16.CoxeterMatrix.geometricForm M

private abbrev CompIndex (Y : S) := {C : Set W // IsComp cs Y C}

private noncomputable abbrev rootSpan (A : Set W) : S :=
  Submodule.span ℝ {r | r ∈ roots cs ∧ rootRefl cs r ∈ A}

omit [Fintype B] in
private theorem root_fixed_of_commute {s : W} {r : V} (hs : cs.IsReflection s)
    (hr : r ∈ roots cs) (hne : s ≠ rootRefl cs r) (hc : Commute s (rootRefl cs r)) :
    r ∈ PRINTBR.fixSp cs s := by
  apply HXPRINTBR.mem_fix.mpr
  have hconj := F48.RootApi.rootRefl_conj cs hr s
  rw [hc.eq, mul_inv_cancel_right] at hconj
  rcases F48.RootApi.rootRefl_inj cs (F16.Glue.geometricRepresentation_mem_roots cs s hr) hr hconj with hf | hn
  · exact hf
  obtain ⟨p, hp, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs hs
  rw [F48.RootApi.rootRefl_apply cs hp] at hn
  have he : (2 : ℝ) • r = (2 * G p r) • p := by
    rw [two_smul]
    calc
      r + r = r - (-r) := by abel
      _ = r - (r - (2 * G p r) • p) := by rw [hn]
      _ = _ := by abel
  rw [mul_smul] at he
  have hline := smul_right_injective (V) (two_ne_zero : (2 : ℝ) ≠ 0) he
  let d := G p r
  have hline' : r = d • p := hline
  have hunit : d * d = 1 := by
    have h := F73.RootApi.form_root_self cs hr
    conv_lhs at h => rw [hline']
    simpa [map_smul, LinearMap.smul_apply, F73.RootApi.form_root_self cs hp] using h
  exfalso
  apply hne
  rcases mul_self_eq_one_iff.mp hunit with h | h
  · rw [h, one_smul] at hline'
    rw [hline']
  · rw [h, neg_one_smul] at hline'
    rw [hline', F48.RootApi.rootRefl_neg cs hp]

omit [Fintype B] in
private theorem interH_eq_orthogonal {A : Set W} (href : ∀ t ∈ A, cs.IsReflection t) :
    interH cs A = (G).orthogonal (rootSpan cs A) := by
  ext v
  simp only [interH, Submodule.mem_iInf]
  constructor
  · intro h u hu
    rw [F16.Glue.geometricForm_comm (M := M) u v]
    have hle : rootSpan cs A ≤ LinearMap.ker (G v) := by
      apply Submodule.span_le.mpr
      rintro r ⟨hr, ht⟩
      change G v r = 0
      rw [F16.Glue.geometricForm_comm (M := M) v r]
      exact (F73.RootApi.rootRefl_fix_iff cs hr v).mp (HXPRINTBR.mem_fix.mp (h _ ht))
    exact hle hu
  · intro h t ht
    obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (href t ht)
    apply HXPRINTBR.mem_fix.mpr
    exact (F73.RootApi.rootRefl_fix_iff cs hr v).mpr (h r (Submodule.subset_span ⟨hr, ht⟩))

omit [Fintype B] in
private theorem comp_of_refl {Y : S} {t : W} (ht : t ∈ reflsOf cs Y) :
    ∃ C : CompIndex cs Y, t ∈ C.1 := by
  let A := {r | r ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t r}
  exact ⟨⟨A, t, ht, rfl⟩, ht, .refl _⟩

omit [Fintype B] in
private theorem comp_eq_of_common {Y : S} (C D : CompIndex cs Y) {t : W}
    (htC : t ∈ C.1) (htD : t ∈ D.1) : C = D := by
  obtain ⟨C, c, _, rfl⟩ := C
  obtain ⟨D, d, _, rfl⟩ := D
  apply Subtype.ext
  ext u
  change (_ ∧ Relation.EqvGen _ c u) ↔ (_ ∧ Relation.EqvGen _ d u)
  have hcd : Relation.EqvGen (linked cs Y) c d := .trans _ _ _ htC.2 (.symm _ _ htD.2)
  exact and_congr_right fun _ => ⟨fun h => .trans _ _ _ (.symm _ _ hcd) h, fun h => .trans _ _ _ hcd h⟩

omit [Fintype B] in
private theorem span_le_other {Y : S} (C : CompIndex cs Y) :
    rootSpan cs C.1 ≤ interH cs (reflsOf cs Y \ C.1) := by
  have hC := comp_subset cs C.2
  apply Submodule.span_le.mpr
  rintro r ⟨hr, ht⟩
  change r ∈ interH cs (reflsOf cs Y \ C.1)
  simp only [interH, Submodule.mem_iInf]
  intro s hs
  have hc : Commute s (rootRefl cs r) := by
    by_contra hn
    apply hs.2
    obtain ⟨c, _, he⟩ := C.2
    have hlinked : linked cs Y (rootRefl cs r) s := ⟨hC ht, hs.1, Ne.symm hn⟩
    rw [he] at ht ⊢
    exact ⟨hs.1, .trans _ _ _ ht.2 (.rel _ _ hlinked)⟩
  exact root_fixed_of_commute cs hs.1.1 hr (fun he => hs.2 (he ▸ ht)) hc

private theorem span_compl [Finite W] {Y : S} (C : CompIndex cs Y) :
    IsCompl (rootSpan cs C.1) (interH cs C.1) := by
  have hC := comp_subset cs C.2
  have hdis : Disjoint (rootSpan cs C.1) ((G).orthogonal (rootSpan cs C.1)) := by
    rw [Submodule.disjoint_def]
    intro v hv ho
    by_contra hn
    exact (F16.Glue.geometricForm_pos cs v hn).ne' (ho v hv)
  rw [interH_eq_orthogonal cs (fun s hs => (hC hs).1)]
  exact (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    (F73.RootApi.geometricForm_isRefl (M := M))).mpr hdis

private theorem component_sup_other [Finite W] {Y : S} (C : CompIndex cs Y) :
    interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) = ⊤ :=
  top_unique ((span_compl cs C).sup_eq_top.ge.trans
    (sup_le ((span_le_other cs C).trans le_sup_right) le_sup_left))

omit [Fintype B] in
private theorem le_PC (C : Set W) (X : S) : X ≤ PC cs C X :=
  le_iInf fun _ => le_iInf fun h => h.2

omit [Fintype B] in
private theorem PC_le_cflat {C : Set W} {X F : S} (hf : IsCFlat cs C F) (hx : X ≤ F) :
    PC cs C X ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hf
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t ⟨hA t ht, hx.trans (iInf₂_le t ht)⟩

omit [Fintype B] in
private theorem PC_isCFlat [Fintype W] (C : Set W) (X : S) : IsCFlat cs C (PC cs C X) :=
  interH_isCFlat cs C _ (fun _ h => h.1)

omit [Fintype B] in
private theorem iInf_component_PC {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    (⨅ C : CompIndex cs Y, PC cs C.1 X) = X := by
  apply le_antisymm _ (le_iInf fun _ => le_PC cs _ _)
  obtain ⟨A, hA, hcut⟩ := hX
  conv_rhs => rw [hcut]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
  obtain ⟨C, hc⟩ := comp_of_refl cs (show t ∈ reflsOf cs Y from ⟨hA t ht, hYX.trans hXt⟩)
  exact (iInf_le _ C).trans (iInf₂_le t ⟨hc, hXt⟩ : PC cs C.1 X ≤ _)

private theorem PC_iInf_components [Fintype W] {Y : S} (F : CompIndex cs Y → S)
    (hF : ∀ C, IsCFlat cs C.1 (F C)) (C : CompIndex cs Y) :
    PC cs C.1 (⨅ D, F D) = F C := by
  apply le_antisymm (PC_le_cflat cs (hF C) (iInf_le F C))
  intro x hx
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show x ∈ interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) by rw [component_sup_other cs C]; trivial)
  have huF := interH_le_cflat cs (hF C) hu
  have hvF : v ∈ F C := by
    have hh := (F C).sub_mem hx huF
    rwa [← huv, add_sub_cancel_left] at hh
  have hvAll : v ∈ ⨅ D, F D := by
    apply (Submodule.mem_iInf _).mpr
    intro D
    by_cases hd : D = C
    · simpa [hd] using hvF
    · apply interH_le_cflat cs (hF D)
      apply (Submodule.mem_iInf _).mpr
      intro t
      apply (Submodule.mem_iInf _).mpr
      intro ht
      exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
        ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
        interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) hv
  rw [← huv]
  exact Submodule.add_mem _ (interH_le_cflat cs (PC_isCFlat cs _ _) hu) (le_PC cs _ _ hvAll)

private noncomputable abbrev laplacian [Fintype W] (C : Set W) : V →ₗ[ℝ] V :=
  ∑ t ∈ (Set.toFinite C).toFinset, (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem conjugate_mem_component {Y : S} {C : Set W} (hC : IsComp cs Y C) {s t : W}
    (hs : s ∈ reflsOf cs Y) (ht : t ∈ C) : s * t * s⁻¹ ∈ C := by
  by_cases h : s * t = t * s
  · rwa [h, mul_inv_cancel_right]
  have htY := comp_subset cs hC ht
  have hconj : s * t * s⁻¹ ∈ reflsOf cs Y := by
    refine ⟨htY.1.conj s, fun v hv => HXPRINTBR.mem_fix.mpr ?_⟩
    simp only [HXPRINTBR.sg_mul, hs.1.inv, HXPRINTBR.mem_fix.mp (hs.2 hv), HXPRINTBR.mem_fix.mp (htY.2 hv)]
  obtain ⟨o, _, rfl⟩ := hC
  refine ⟨hconj, .trans _ s _ (.trans _ _ _ ht.2 (.rel _ _ ⟨htY, hs, Ne.symm h⟩)) ?_⟩
  refine .rel _ _ ⟨hs, hconj, fun hh => h ?_⟩
  calc
    s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
    _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [hh]
    _ = t * s := by group

omit [Fintype B] in
private theorem laplacian_comm [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    {s : W} (hs : s ∈ reflsOf cs Y) (v : V) :
    HXPRINTBR.sg cs s (laplacian cs C v) = laplacian cs C (HXPRINTBR.sg cs s v) := by
  have hsi : s⁻¹ ∈ reflsOf cs Y := by rwa [hs.1.inv]
  have hc (t : W) : t ∈ C ↔ (MulAut.conj s) t ∈ C := by
    refine ⟨conjugate_mem_component cs hC hs, fun ht => ?_⟩
    have hh := conjugate_mem_component cs hC hsi ht
    simpa [MulAut.conj_apply, mul_assoc] using hh
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_sub]
  apply Finset.sum_equiv (MulAut.conj s).toEquiv
  · intro t
    change t ∈ (Set.toFinite C).toFinset ↔ (MulAut.conj s) t ∈ (Set.toFinite C).toFinset
    simpa only [Set.Finite.mem_toFinset] using hc t
  · intro t _
    change _ = _ - HXPRINTBR.sg cs (s * t * s⁻¹) (HXPRINTBR.sg cs s v)
    simp only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg]

omit [Fintype B] in
private theorem laplacian_symmetric [Fintype W] {C : Set W} (hC : ∀ t ∈ C, cs.IsReflection t)
    (u v : V) : G (laplacian cs C u) v = G u (laplacian cs C v) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum,
    map_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have h := F16.Glue.geometricForm_geometricRepresentation cs t u (HXPRINTBR.sg cs t v)
  have hi := HXPRINTBR.sg_inv_sg cs t v
  rw [(hC t ((Set.toFinite C).mem_toFinset.mp ht)).inv] at hi
  change G (HXPRINTBR.sg cs t u) (HXPRINTBR.sg cs t (HXPRINTBR.sg cs t v)) = _ at h
  rw [hi] at h
  rw [h]

omit [Fintype B] in
private theorem laplacian_scalar_on_roots [Fintype W] {Y : S} {C : Set W}
    (hC : IsComp cs Y C) : ∃ a : ℝ, ∀ x ∈ rootSpan cs C, laplacian cs C x = a • x := by
  classical
  let r (t : W) : V := if h : cs.IsReflection t then
    (F48.RootApi.exists_root_of_isReflection cs h).choose else 0
  have hr {t : W} (ht : cs.IsReflection t) : r t ∈ roots cs ∧ rootRefl cs (r t) = t := by
    simpa only [r, dite_eq_left ht] using (F48.RootApi.exists_root_of_isReflection cs ht).choose_spec
  let a (t : W) := G (r t) (laplacian cs C (r t))
  have eig {t : W} (ht : t ∈ reflsOf cs Y) : laplacian cs C (r t) = a t • r t := by
    obtain ⟨hrt, he⟩ := hr ht.1
    have hs := F73.RootApi.rootRefl_self cs hrt
    rw [he] at hs
    have hn := laplacian_comm cs hC ht (r t)
    rw [show HXPRINTBR.sg cs t (r t) = -r t from hs, map_neg] at hn
    have hv := F48.RootApi.rootRefl_apply cs hrt (laplacian cs C (r t))
    rw [he] at hv
    change HXPRINTBR.sg cs t (laplacian cs C (r t)) = _ at hv
    rw [hn] at hv
    let v := laplacian cs C (r t)
    have hh : (2 : ℝ) • v = (2 * a t) • r t := by
      change -v = v - (2 * a t) • r t at hv
      rw [two_smul]
      calc
        v + v = v - (-v) := by abel
        _ = _ := by rw [hv]; abel
    rw [mul_smul] at hh
    exact smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) hh
  have along {s t : W} (h : linked cs Y s t) : a s = a t := by
    have hn : G (r s) (r t) ≠ 0 := by
      intro hz
      have hc := F48.RootApi.commute_rootRefl_of_orthogonal cs (hr h.1.1).1 (hr h.2.1.1).1 hz
      rw [(hr h.1.1).2, (hr h.2.1.1).2] at hc
      exact h.2.2 hc.eq
    have e := laplacian_symmetric cs (C := C) (fun s hs => (comp_subset cs hC hs).1) (r s) (r t)
    rw [eig h.1, eig h.2.1] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    exact mul_right_cancel₀ hn e
  have connected {s t : W} (h : Relation.EqvGen (linked cs Y) s t) : a s = a t := by
    induction h with
    | rel _ _ h => exact along h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨o, _, hset⟩ := hC
  refine ⟨a o, ?_⟩
  have hle : rootSpan cs C ≤ (laplacian cs C - a o • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨hv, ht⟩
    change laplacian cs C v - a o • v = 0
    apply sub_eq_zero.mpr
    rw [hset] at ht
    have er := eig ht.1
    rw [← connected ht.2] at er
    rcases F48.RootApi.rootRefl_inj cs hv (hr ht.1.1).1 (hr ht.1.1).2.symm with h | h
    · exact h ▸ er
    · calc
        laplacian cs C v = laplacian cs C (-r (rootRefl cs v)) := congrArg _ h
        _ = a o • (-r (rootRefl cs v)) := by rw [map_neg, er, smul_neg]
        _ = a o • v := congrArg _ h.symm
  exact fun x hx => sub_eq_zero.mp (hle hx)

private theorem component_laplacian [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    (v : V) (hv : v ∈ (G).orthogonal (interH cs C)) :
    (∑ t ∈ (Set.toFinite C).toFinset, (v - HXPRINTBR.sg cs t v)) = (coxNumC cs C : ℝ) • v := by
  classical
  let U := rootSpan cs C
  have ht {t : W} (h : t ∈ C) := (comp_subset cs hC h).1
  have horth : interH cs C = (G).orthogonal U := interH_eq_orthogonal cs fun t h => ht h
  have hvU : v ∈ U := by
    rwa [horth, F73.RootApi.orthogonal_orthogonal cs] at hv
  have hdim : rankC cs C = Module.finrank ℝ U := by
    rw [rankC, horth, LinearMap.BilinForm.finrank_orthogonal (F73.RootApi.geometricForm_nondegenerate cs),
      Module.finrank_finsupp_self]
    have hle : Module.finrank ℝ U ≤ Fintype.card B := by simpa only [Module.finrank_finsupp_self] using U.finrank_le
    omega
  obtain ⟨a, ha⟩ := laplacian_scalar_on_roots cs hC
  have hrange (x : V) : laplacian cs C x ∈ U := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Submodule.sum_mem
    intro t ht'
    have hmem := (Set.toFinite C).mem_toFinset.mp ht'
    obtain ⟨r, hr, he⟩ := F48.RootApi.exists_root_of_isReflection cs (ht hmem)
    have hs : r ∈ U := Submodule.subset_span ⟨hr, he ▸ hmem⟩
    rw [← he]
    change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x ∈ U
    rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
    exact U.smul_mem _ hs
  let L := (laplacian cs C).codRestrict U hrange
  have htr : LinearMap.trace ℝ V (laplacian cs C) = a * Module.finrank ℝ U := by
    have := Module.Free.of_divisionRing ℝ U
    change LinearMap.trace ℝ V (U.subtype ∘ₗ L) = _
    rw [LinearMap.trace_comp_comm' (R := ℝ) (M := V) (N := U) L U.subtype]
    have he : L ∘ₗ U.subtype = a • LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (ha x x.2)
    rw [he, map_smul, smul_eq_mul]
    exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := U))
  have tr : LinearMap.trace ℝ V (laplacian cs C) = 2 * (C.ncard : ℝ) := by
    rw [laplacian, map_sum]
    calc
      _ = ∑ _t ∈ (Set.toFinite C).toFinset, (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t hm
        obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (ht ((Set.toFinite C).mem_toFinset.mp hm))
        have he : LinearMap.id - HXPRINTBR.sg cs (rootRefl cs r) = (2 : ℝ) • (G r).smulRight r := by
          apply LinearMap.ext
          intro x
          change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x = _
          rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
          simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, mul_smul]
        rw [he, map_smul, LinearMap.trace_smulRight, F73.RootApi.form_root_self cs hr, smul_eq_mul, mul_one]
      _ = _ := by
        rw [Set.ncard_eq_toFinset_card C (Set.toFinite C), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpos : C.Nonempty := by
    obtain ⟨t, hx, rfl⟩ := hC
    exact ⟨t, hx, .refl _⟩
  have hcpos : (0 : ℝ) < C.ncard := by exact_mod_cast ((Set.ncard_pos (Set.toFinite C)).mpr hpos)
  have hr0 : (Module.finrank ℝ U : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, tr] at htr
    linarith
  have he : (coxNumC cs C : ℝ) = a := by
    have e := tr.symm.trans htr
    rw [coxNumC, hdim]
    push_cast
    exact (div_eq_iff hr0).mpr e
  rw [he]
  simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using ha v hvU

private theorem PC_component_split [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : PC cs C.1 X = (X ⊓ rootSpan cs C.1) ⊔ interH cs C.1 := by
  apply le_antisymm _ (sup_le (inf_le_left.trans (le_PC cs _ _)) (interH_le_cflat cs (PC_isCFlat cs _ _)))
  intro x hx
  obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp
    (show x ∈ rootSpan cs C.1 ⊔ interH cs C.1 by rw [(span_compl cs C).sup_eq_top]; trivial)
  refine Submodule.mem_sup.mpr ⟨u, ⟨?_, hu⟩, b, hb, he⟩
  change u ∈ X
  rw [← iInf_component_PC cs hX hYX]
  apply (Submodule.mem_iInf _).mpr
  intro D
  by_cases hd : D = C
  · subst D
    have hh := (PC cs C.1 X).sub_mem hx (interH_le_cflat cs (PC_isCFlat cs _ _) hb)
    rwa [← he, add_sub_cancel_right] at hh
  · apply interH_le_cflat cs (PC_isCFlat cs _ _)
    simp only [interH, Submodule.mem_iInf]
    intro t ht
    exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
      ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
      interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) (span_le_other cs C hu)

private theorem dimXC_eq_finrank [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : dimXC cs C.1 X = Module.finrank ℝ (X ⊓ rootSpan cs C.1 : S) := by
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ rootSpan cs C.1) (interH cs C.1)
  have hd := (span_compl cs C).disjoint.mono_left (inf_le_right : X ⊓ rootSpan cs C.1 ≤ rootSpan cs C.1)
  rw [← PC_component_split cs hX hYX C, hd.eq_bot, finrank_bot, add_zero] at hl
  have he : Module.finrank ℝ (PC cs C.1 X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs C.1 X).finrank_le
  unfold dimXC rankC
  omega

private noncomputable abbrev retractTo (X : S) : V →ₗ[ℝ] X :=
  X.projectionOnto X.exists_isCompl.choose X.exists_isCompl.choose_spec

private noncomputable abbrev traceOn (X : S) (f : V →ₗ[ℝ] V) : ℝ :=
  LinearMap.trace ℝ X (retractTo X ∘ₗ f ∘ₗ X.subtype)

private noncomputable abbrev normalWeight (X : S) (t : W) : ℝ :=
  traceOn X (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem normalWeight_zero (X : S) {t : W} (hx : X ≤ PRINTBR.fixSp cs t) :
    normalWeight cs X t = 0 := by
  have he : (LinearMap.id - HXPRINTBR.sg cs t) ∘ₗ X.subtype = 0 := by
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mpr (HXPRINTBR.mem_fix.mp (hx x.2)).symm
  simp only [normalWeight, traceOn, he, LinearMap.comp_zero, map_zero]

/-- The projected contributions from one component have total trace (h_C \,\dim X_C). -/
private theorem component_projected_trace [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    {A : Set W} (hA : IsComp cs Y A) :
    (∑ t ∈ (Set.toFinite A).toFinset, normalWeight cs X t) =
      (coxNumC cs A : ℝ) * dimXC cs A X := by
  classical
  let C : CompIndex cs Y := ⟨A, hA⟩
  let P := X ⊓ rootSpan cs A
  let a : ℝ := coxNumC cs A
  have hact {u : V} (hu : u ∈ rootSpan cs A) : laplacian cs A u = a • u := by
    have ho := interH_eq_orthogonal cs (A := A) (fun s hs => (comp_subset cs hA hs).1)
    have hx : u ∈ (G).orthogonal (interH cs A) := by rwa [ho, F73.RootApi.orthogonal_orthogonal cs]
    simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using
      component_laplacian cs hA u hx
  have hfix {b : V} (hb : b ∈ interH cs A) : laplacian cs A b = 0 := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Finset.sum_eq_zero
    intro t ht
    have hb' := (iInf₂_le t ((Set.toFinite A).mem_toFinset.mp ht) : interH cs A ≤ PRINTBR.fixSp cs t) hb
    rw [HXPRINTBR.mem_fix.mp hb', sub_self]
  have hmem (x : X) : laplacian cs A x ∈ P := by
    have hx := le_PC cs A X x.2
    rw [PC_component_split cs hX hYX C] at hx
    obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp hx
    rw [← he, map_add, hfix hb, add_zero, hact hu.2]
    exact P.smul_mem _ hu
  let f := ((laplacian cs A).comp X.subtype).codRestrict P hmem
  let j : P →ₗ[ℝ] X := Submodule.inclusion inf_le_left
  have h₁ : retractTo X ∘ₗ laplacian cs A ∘ₗ X.subtype = j ∘ₗ f := by
    apply LinearMap.ext
    intro x
    exact X.projectionOnto_apply_of_mem_left _ (hmem x).1
  have h₂ : f ∘ₗ j = a • LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (hact u.2.2)
  have := Module.Free.of_divisionRing ℝ X
  have := Module.Free.of_divisionRing ℝ P
  calc
    _ = traceOn X (laplacian cs A) := by
      unfold normalWeight traceOn
      rw [← map_sum]
      apply congrArg (LinearMap.trace ℝ X)
      ext x
      simp [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    _ = LinearMap.trace ℝ P (a • LinearMap.id) := by
      rw [traceOn, h₁, LinearMap.trace_comp_comm' (R := ℝ) (M := X) (N := P) f j, h₂]
    _ = a * Module.finrank ℝ P := by
      rw [map_smul, smul_eq_mul]
      exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := P))
    _ = _ := by rw [dimXC_eq_finrank cs hX hYX C]

private theorem finrank_cut [Fintype W] {X : S} {t : W} (ht : cs.IsReflection t)
    (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    Module.finrank ℝ (X ⊓ PRINTBR.fixSp cs t : S) + 1 = Module.finrank ℝ X := by
  obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs ht
  let H := PRINTBR.fixSp cs (rootRefl cs r)
  have hmem (v : V) : v ∈ H ↔ G r v = 0 := HXPRINTBR.mem_fix.trans (F73.RootApi.rootRefl_fix_iff cs hr v)
  let f := (G r).comp X.subtype
  have hf : f ≠ 0 := by
    intro h
    apply hn
    intro v hv
    exact (hmem v).mpr (LinearMap.congr_fun h (⟨v,hv⟩ : X))
  have he : f.ker = (X ⊓ H).comap X.subtype := by
    ext u
    change G r u = 0 ↔ u.1 ∈ X ∧ u.1 ∈ H
    simp only [u.2, true_and, hmem]
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (V₁ := X) (f := f) hf
  rw [he, (Submodule.comapSubtypeEquivOfLe (inf_le_left : X ⊓ H ≤ X)).finrank_eq] at h
  exact h

omit [Fintype B] in
private theorem cflat_cut {C : Set W} {F : S} {t : W} (hF : IsCFlat cs C F) (ht : t ∈ C) :
    IsCFlat cs C (F ⊓ PRINTBR.fixSp cs t) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hF
  refine ⟨insert t A, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_insert.mp hs).elim (fun he => he ▸ ht) (hA s)
  · rw [Finset.iInf_insert, inf_comm]

private theorem cut_coordinates [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) {t : W} (ht : t ∈ C.1) (D : CompIndex cs Y) :
    PC cs D.1 (X ⊓ PRINTBR.fixSp cs t) =
      @ite S (D = C) (Classical.propDecidable _) (PC cs D.1 X ⊓ PRINTBR.fixSp cs t) (PC cs D.1 X) := by
  classical
  let F (D : CompIndex cs Y) := if D = C then PC cs D.1 X ⊓ PRINTBR.fixSp cs t else PC cs D.1 X
  have hF (D : CompIndex cs Y) : IsCFlat cs D.1 (F D) := by
    by_cases h : D = C
    · subst D
      simpa [F] using cflat_cut cs (PC_isCFlat cs C.1 X) ht
    · simpa [F, h] using PC_isCFlat cs D.1 X
  have hi : (⨅ D, F D) = X ⊓ PRINTBR.fixSp cs t := by
    apply le_antisymm
    · apply le_inf
      · rw [← iInf_component_PC cs hX hYX]
        exact iInf_mono fun D => by by_cases hd : D = C <;> simp [F, hd]
      · exact (iInf_le F C).trans (by simp [F])
    · refine le_iInf fun D => ?_
      by_cases hd : D = C <;> simp [F, hd, inf_le_left.trans (le_PC cs _ X), inf_le_right]
  rw [← hi]
  by_cases hd : D = C <;> simpa only [F, hd, ite_true, ite_false] using PC_iInf_components cs F hF D

end Components

section FiniteIncidence

variable {A : Type*} [PartialOrder A] (p : A → Prop)
local notation "Points" => {x : A // p x}

private noncomputable abbrev intervalSum {R : Type*} [AddCommMonoid R] (Y X : A)
    (f : A → R) : R :=
  ∑ᶠ (Z) (_ : p Z ∧ Y ≤ Z ∧ Z ≤ X), f Z

open Classical in
private noncomputable abbrev flatMatrix (f : A → A → ℚ) :
    Matrix Points Points ℚ :=
  Matrix.of fun Y X => if Y.1 ≤ X.1 then f Y.1 X.1 else 0

open Classical in
omit [PartialOrder A] in
private theorem sum_subtype_filter [Fintype Points] {R : Type*} [AddCommMonoid R]
    (q : A → Prop) [DecidablePred q] (f : A → R) :
    (∑ᶠ (Z) (_ : p Z ∧ q Z), f Z) = ∑ Z : Points, if q Z.1 then f Z.1 else 0 := by
  classical
  let g := fun Z : A => if q Z then f Z else 0
  change _ = ∑ Z : Points, g Z.1
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond (f := g)]
  apply finsum_congr
  intro Z
  by_cases hz : p Z <;> by_cases h : q Z <;> simp [g, hz, h]

open Classical in
private theorem intervalSum_eq [Fintype Points] {R : Type*} [AddCommMonoid R]
    (Y X : A) (f : A → R) :
    intervalSum p Y X f = ∑ Z : Points, if Y ≤ Z.1 ∧ Z.1 ≤ X then f Z.1 else 0 :=
  sum_subtype_filter p (fun Z => Y ≤ Z ∧ Z ≤ X) f

private theorem flatMatrix_mul [Fintype Points] (f g : A → A → ℚ) :
    flatMatrix p f * flatMatrix p g =
      flatMatrix p (fun Y X => intervalSum p Y X fun Z => f Y Z * g Z X) := by
  classical
  ext Y X
  rw [Matrix.mul_apply]
  simp only [flatMatrix, Matrix.of_apply]
  by_cases hYX : Y.1 ≤ X.1
  · rw [ite_eq_left hYX, intervalSum_eq]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1 <;> by_cases h₂ : Z.1 ≤ X.1 <;> simp [h₁, h₂]
  · rw [ite_eq_right hYX]
    apply Finset.sum_eq_zero
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1
    · have h₂ : ¬ Z.1 ≤ X.1 := fun h => hYX (h₁.trans h)
      simp [h₂]
    · simp [h₁]

private theorem flatMatrix_eq_iff (f g : A → A → ℚ) :
    flatMatrix p f = flatMatrix p g ↔
      ∀ Y X, p Y → p X → Y ≤ X → f Y X = g Y X := by
  constructor
  · intro h Y X hY hX hYX
    have he := congrArg (fun A : Matrix Points Points ℚ => A ⟨Y, hY⟩ ⟨X, hX⟩) h
    simpa only [flatMatrix, Matrix.of_apply, ite_eq_left hYX] using he
  · intro h
    ext Y X
    by_cases hYX : Y.1 ≤ X.1
    · simp only [flatMatrix, Matrix.of_apply, ite_eq_left hYX, h _ _ Y.2 X.2 hYX]
    · simp only [flatMatrix, Matrix.of_apply, ite_eq_right hYX]

private theorem mobius_right_inverse [Fintype Points] [DecidableEq Points] {u : A → A → ℤ}
    (hμ : (∀ X, p X → u X X = 1) ∧
      ∀ X Y, p X → p Y → Y ≤ X → Y ≠ X → intervalSum p Y X (u X) = 0) :
    flatMatrix p (fun _ _ => 1) * flatMatrix p (fun Y X => (u X Y : ℚ)) = 1 := by
  classical
  rw [flatMatrix_mul]
  ext Y X
  simp only [flatMatrix, Matrix.of_apply, Matrix.one_apply, one_mul]
  by_cases he : Y = X
  · subst X
    have hsingle (Z : A) : (p Z ∧ Y.1 ≤ Z ∧ Z ≤ Y.1) ↔ Z = Y.1 :=
      ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => by subst Z; exact ⟨Y.2, le_rfl, le_rfl⟩⟩
    simp only [le_refl, ite_true, intervalSum, hsingle, finsum_cond_eq_left, hμ.1 _ Y.2, Int.cast_one]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · rw [ite_eq_left hYX]
      have hn := hμ.2 X Y X.2 Y.2 hYX (fun h => he (Subtype.ext h))
      change intervalSum p Y X (u X) = 0 at hn
      rw [intervalSum_eq] at hn ⊢
      have hc := congrArg (fun k : ℤ => (k : ℚ)) hn
      push_cast at hc
      simpa only [apply_ite (fun k : ℤ => (k : ℚ)), Int.cast_zero] using hc
    · exact ite_eq_right hYX

private theorem vecMul_flatMatrix [Fintype Points] (v : A → ℚ) (k : A → A → ℚ) (X : Points) :
    Matrix.vecMul (fun Z : Points => v Z.1) (flatMatrix p k) X =
      ∑ᶠ (Z) (_ : p Z ∧ Z ≤ X.1), v Z * k Z X.1 := by
  classical
  rw [sum_subtype_filter, Matrix.vecMul, dotProduct]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X.1
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_left h]
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_right h, mul_zero]

end FiniteIncidence

local notation "FlatSpace" => Submodule ℝ (B →₀ ℝ)

private noncomputable abbrev componentWeight (Y X : FlatSpace) (q : Set W → ℚ) : ℚ :=
  ∏ᶠ (C) (_ : IsComp cs Y C), q C ^ dimXC cs C X

omit [Fintype B] in
private theorem isCFlat_all_reflections (X : FlatSpace) :
    IsCFlat cs (reflsOf cs ⊥) X ↔ P2T1.IsFlat cs X := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => (hA t ht).1, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => ⟨hA t ht, bot_le⟩, rfl⟩

section Translation

open Classical
open Polynomial

local notation "S" => Submodule ℝ (B →₀ ℝ)
local notation "Flats" => {X : S // P2T1.IsFlat cs X}
variable [Fintype W]

private noncomputable local instance componentIndexFintype (Y : S) : Fintype (CompIndex cs Y) :=
  Fintype.ofFinite _

private noncomputable local instance flatIndexFintype : Fintype Flats := (finite_flats cs).fintype

omit [Fintype W] in
private theorem component_rank_difference (A : Set W) (X : S) :
    dimXC cs A X = Module.finrank ℝ (PC cs A X) - Module.finrank ℝ (interH cs A) := by
  have hd : Module.finrank ℝ (PC cs A X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs A X).finrank_le
  unfold dimXC rankC
  omega

private theorem exists_positive_coordinate {Y X : S} (hY : P2T1.IsFlat cs Y)
    (hX : P2T1.IsFlat cs X) (hYX : Y < X) :
    ∃ D : CompIndex cs Y, 0 < dimXC cs D.1 X := by
  by_contra! hn
  apply hYX.ne
  rw [← iInf_component_PC cs hY (le_refl Y), ← iInf_component_PC cs hX hYX.le]
  apply iInf_congr
  intro D
  rw [PC_at_base cs D.2]
  apply Submodule.eq_of_le_of_finrank_le (interH_le_cflat cs (PC_isCFlat cs D.1 X))
  have hd := hn D
  rw [component_rank_difference] at hd
  omega

private theorem dimensions_after_cut {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) + 1 = dimXC cs D.1 X ∧
    ∀ A : CompIndex cs Y, A ≠ D → dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t) = dimXC cs A.1 X := by
  have he := cut_coordinates cs hX hYX D ht D
  rw [ite_eq_left rfl] at he
  have hb := Submodule.finrank_mono (interH_le_cflat cs (PC_isCFlat cs D.1 (X ⊓ PRINTBR.fixSp cs t)))
  have hf := finrank_cut cs (X := PC cs D.1 X) (comp_subset cs D.2 ht).1
    (fun h => hn ((le_PC cs _ _).trans h))
  have hh := congrArg (fun Z : S => Module.finrank ℝ Z) he
  constructor
  · rw [component_rank_difference, component_rank_difference]
    omega
  · intro A ha
    have h := cut_coordinates cs hX hYX D ht A
    rw [ite_eq_right ha] at h
    rw [component_rank_difference, component_rank_difference, h]

omit [Fintype B] in
private theorem sum_over_components {K : Type*} [AddCommMonoid K] (Y : S) (f : W → K) :
    (∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset, f t) =
      ∑ t ∈ (Set.toFinite (reflsOf cs Y)).toFinset, f t := by
  let s := fun D : CompIndex cs Y => (Set.toFinite D.1).toFinset
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (CompIndex cs Y))) s := by
    intro D _ A _ hDA
    exact Finset.disjoint_left.mpr fun _ ht ha => hDA
      (comp_eq_of_common cs D A ((Set.toFinite D.1).mem_toFinset.mp ht) ((Set.toFinite A.1).mem_toFinset.mp ha))
  have he : Finset.univ.biUnion s = (Set.toFinite (reflsOf cs Y)).toFinset := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, s, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨D, ht⟩ => comp_subset cs D.2 ht, comp_of_refl cs⟩
  rw [← he, Finset.sum_biUnion hdis]

private noncomputable def linearFactor (q : Set W → ℝ) (A : Set W) : Polynomial ℝ :=
  Polynomial.C (q A) + Polynomial.X * Polynomial.C (coxNumC cs A : ℝ)

private noncomputable def polyEntry (q : Set W → ℝ) (Y X : S) : Polynomial ℝ :=
  if Y ≤ X then ∏ D : CompIndex cs Y, linearFactor cs q D.1 ^ dimXC cs D.1 X else 0

private theorem polyEntry_zero_eval (Y X : Flats) :
    (polyEntry cs (fun _ => 0) Y.1 X.1).eval 0 = if Y = X then 1 else 0 := by
  by_cases he : Y = X
  · subst X
    have hd (D : CompIndex cs Y.1) : dimXC cs D.1 Y.1 = 0 := dimXC_at_base cs D.2
    simp [polyEntry, hd]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · obtain ⟨D, hd⟩ := exists_positive_coordinate cs Y.2 X.2
        (lt_of_le_of_ne hYX (fun h => he (Subtype.ext h)))
      rw [polyEntry, ite_eq_left hYX, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ D)
      simp [linearFactor, zero_pow hd.ne']
    · simp [polyEntry, hYX]

private noncomputable def cutTerm (f : S → Polynomial ℝ) (X : S) (t : W) : Polynomial ℝ :=
  if cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t then
    Polynomial.C (normalWeight cs X t) * f (X ⊓ PRINTBR.fixSp cs t) else 0

private theorem polyEntry_derivative (q : Set W → ℝ) (Y X : S) (hX : P2T1.IsFlat cs X) :
    derivative (polyEntry cs q Y X) = ∑ t : W, cutTerm cs (polyEntry cs q Y) X t := by
  by_cases hYX : Y ≤ X
  · let p := fun D : CompIndex cs Y => linearFactor cs q D.1
    let d := fun D : CompIndex cs Y => dimXC cs D.1 X
    let low := fun D : CompIndex cs Y =>
      (∏ A ∈ Finset.univ.erase D, p A ^ d A) * p D ^ (d D - 1)
    have dh (D : CompIndex cs Y) : derivative (p D) = Polynomial.C (coxNumC cs D.1 : ℝ) := by
      simp [p, linearFactor, Polynomial.derivative_mul]
    have cut (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) :
        Polynomial.C (normalWeight cs X t) * low D = cutTerm cs (polyEntry cs q Y) X t := by
      obtain ⟨hr, hYt⟩ := comp_subset cs D.2 ht
      by_cases hXt : X ≤ PRINTBR.fixSp cs t
      · simp [cutTerm, hXt, normalWeight_zero cs X hXt]
      · rw [cutTerm, ite_eq_left ⟨hr, hXt⟩, polyEntry, ite_eq_left (le_inf hYX hYt)]
        apply congrArg (fun v : Polynomial ℝ => Polynomial.C (normalWeight cs X t) * v)
        obtain ⟨hc, ho⟩ := dimensions_after_cut cs hX hYX D ht hXt
        have hd : d D - 1 = dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by dsimp [d]; omega
        calc
          low D = (∏ A ∈ Finset.univ.erase D, p A ^ dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t)) *
              p D ^ dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by
            dsimp only [low]
            rw [hd]
            congr 1
            apply Finset.prod_congr rfl
            intro A hA
            rw [ho A (Finset.mem_erase.mp hA).1]
          _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ D)
    calc
      derivative (polyEntry cs q Y X) =
          ∑ D : CompIndex cs Y, Polynomial.C ((coxNumC cs D.1 : ℝ) * (d D : ℝ)) * low D := by
        rw [polyEntry, ite_eq_left hYX, Polynomial.derivative_prod_finset]
        apply Finset.sum_congr rfl
        intro D _
        change (∏ A ∈ Finset.univ.erase D, p A ^ d A) * derivative (p D ^ d D) = _
        rw [Polynomial.derivative_pow, dh, map_mul]
        dsimp only [low]
        ring
      _ = ∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset,
            cutTerm cs (polyEntry cs q Y) X t := by
        apply Finset.sum_congr rfl
        intro D _
        dsimp only [d]
        rw [← component_projected_trace cs hX hYX D.2, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t ht => cut D ((Set.toFinite D.1).mem_toFinset.mp ht)
      _ = _ := by
        rw [sum_over_components]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        by_cases h : cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t
        · have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun hy => ht
            ((Set.toFinite (reflsOf cs Y)).mem_toFinset.mpr ⟨h.1, hy.trans inf_le_right⟩)
          simp [cutTerm, h, polyEntry, hn]
        · simp [cutTerm, h]
  · rw [polyEntry, ite_eq_right hYX, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun h => hYX (h.trans inf_le_left)
    simp [cutTerm, polyEntry, hn]

private theorem polyEntry_convolution (q : Set W → ℝ) (Y X : Flats) :
    polyEntry cs q Y.1 X.1 =
      ∑ Z : Flats, Polynomial.C ((polyEntry cs q Y.1 Z.1).eval 0) *
        polyEntry cs (fun _ => 0) Z.1 X.1 := by
  let v (Z : Flats) := (polyEntry cs q Y.1 Z.1).eval 0
  let rhs (U : S) := ∑ Z : Flats, Polynomial.C (v Z) * polyEntry cs (fun _ => 0) Z.1 U
  have hrhs (U : S) (hU : P2T1.IsFlat cs U) :
      derivative (rhs U) = ∑ t : W, cutTerm cs rhs U t := by
    calc
      _ = ∑ Z : Flats, Polynomial.C (v Z) * ∑ t : W, cutTerm cs (polyEntry cs (fun _ => 0) Z.1) U t := by
        rw [show derivative (rhs U) = _ from Polynomial.derivative_sum]
        apply Finset.sum_congr rfl
        intro Z _
        rw [Polynomial.derivative_C_mul, polyEntry_derivative cs _ Z.1 U hU]
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : cs.IsReflection t ∧ ¬ U ≤ PRINTBR.fixSp cs t
        · simp only [cutTerm, ite_eq_left ht, rhs, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Z _
          ring
        · simp [cutTerm, ht]
  have hzero (U : Flats) : (rhs U.1).eval 0 = v U := by
    simp only [rhs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, polyEntry_zero_eval]
    simp [mul_ite]
  suffices h : ∀ n (U : Flats), Module.finrank ℝ U.1 = n → polyEntry cs q Y.1 U.1 = rhs U.1 from
    h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hdim
    have hd : derivative (polyEntry cs q Y.1 U.1) = derivative (rhs U.1) := by
      rw [polyEntry_derivative cs _ _ _ U.2, hrhs _ U.2]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : cs.IsReflection t ∧ ¬ U.1 ≤ PRINTBR.fixSp cs t
      · have hflat := (isCFlat_all_reflections cs (U.1 ⊓ PRINTBR.fixSp cs t)).mp
          (cflat_cut cs ((isCFlat_all_reflections cs U.1).mpr U.2) ⟨ht.1, bot_le⟩)
        let A : Flats := ⟨U.1 ⊓ PRINTBR.fixSp cs t, hflat⟩
        have hcut := finrank_cut cs ht.1 ht.2
        have hh : Module.finrank ℝ A.1 < n := by
          change Module.finrank ℝ (U.1 ⊓ PRINTBR.fixSp cs t : S) < n
          omega
        simp only [cutTerm, ite_eq_left ht]
        exact congrArg (fun w : Polynomial ℝ => Polynomial.C (normalWeight cs U.1 t) * w) (ih _ hh A rfl)
      · simp [cutTerm, ht]
    apply sub_eq_zero.mp
    have hc := Polynomial.eq_C_of_derivative_eq_zero (p := polyEntry cs q Y.1 U.1 - rhs U.1)
      (by rw [map_sub, hd, sub_self])
    rw [hc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, hzero U]
    simp [v]

private theorem eval_polyEntry_rat (q : Set W → ℚ) (Y X : S) (m : ℤ) :
    (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
      if Y ≤ X then (componentWeight cs Y X (fun A => q A + (m : ℚ) * coxNumC cs A) : ℝ) else 0 := by
  by_cases hYX : Y ≤ X
  · rw [polyEntry, ite_eq_left hYX, ite_eq_left hYX, Polynomial.eval_prod, componentWeight,
      ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
    push_cast
    apply Finset.prod_congr rfl
    intro D _
    simp [linearFactor]
    rw [mul_comm (coxNumC cs D.1 : ℝ) (m : ℝ)]
  · simp [polyEntry, hYX]

/-- Translation of the factored dimension polynomial, with an arbitrary origin in each component. -/
private theorem projected_normals (Y X : S) (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (q : Set W → ℚ) (m : ℤ) :
    (∏ᶠ (A) (_ : IsComp cs Y A), (q A + (m : ℚ) * coxNumC cs A) ^ dimXC cs A X) =
      ∑ᶠ (Z) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X),
        (∏ᶠ (A) (_ : IsComp cs Y A), q A ^ dimXC cs A Z) * Bm cs Z X m := by
  have ev0 (Z : Flats) :
      (polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0 =
        if Y ≤ Z.1 then (componentWeight cs Y Z.1 q : ℝ) else 0 := by
    simpa only [Int.cast_zero, zero_mul, add_zero] using eval_polyEntry_rat cs q Y Z.1 0
  have evB (Z : Flats) : (polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) = (Bm cs Z.1 X m : ℝ) := by
    by_cases hZX : Z.1 ≤ X <;>
      simpa [Bm, componentWeight, hZX] using eval_polyEntry_rat cs (fun _ => 0) Z.1 X m
  have h := congrArg (Polynomial.eval (m : ℝ))
    (polyEntry_convolution cs (fun A => (q A : ℝ)) ⟨Y, hY⟩ ⟨X, hX⟩)
  change (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
    (∑ Z : Flats, Polynomial.C ((polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0) *
      polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) at h
  rw [eval_polyEntry_rat, ite_eq_left hYX, Polynomial.eval_finsetSum] at h
  change componentWeight cs Y X _ = intervalSum (P2T1.IsFlat cs) Y X (fun Z => componentWeight cs Y Z q * Bm cs Z X m)
  rw [intervalSum_eq]
  apply Rat.cast_injective (α := ℝ)
  rw [h]
  push_cast
  apply Finset.sum_congr rfl
  intro Z _
  rw [Polynomial.eval_mul, Polynomial.eval_C, ev0, evB]
  by_cases hYZ : Y ≤ Z.1 <;> by_cases hZX : Z.1 ≤ X <;> simp [hYZ, hZX, Bm]

end Translation

section OneStep

variable [Fintype W]
local notation "Flat" => {X : FlatSpace // P2T1.IsFlat cs X}
private noncomputable local instance flatFintypeForStep : Fintype Flat := (finite_flats cs).fintype

/-- The flat transition for one step, in its incidence form E B₁ M. -/
private noncomputable def flatStep (μ : FlatSpace → FlatSpace → ℤ) : Matrix Flat Flat ℚ :=
  flatMatrix (P2T1.IsFlat cs)
    (fun Y X => componentWeight cs Y X (fun A => 1 + coxNumC cs A)) *
  flatMatrix (P2T1.IsFlat cs) (fun Y X => (μ X Y : ℚ))

private theorem chi_as_row (μ : FlatSpace → FlatSpace → ℤ) (t : ℤ) :
    (fun X : Flat => (P2T1.chiX cs μ X.1 t : ℚ)) =
      Matrix.vecMul (fun Y : Flat => (t : ℚ) ^ Module.finrank ℝ Y.1)
        (flatMatrix (P2T1.IsFlat cs) fun Y X => (μ X Y : ℚ)) := by
  classical
  funext X
  rw [vecMul_flatMatrix (P2T1.IsFlat cs) (fun Y : FlatSpace => (t : ℚ) ^ Module.finrank ℝ Y)
    (fun Y X => (μ X Y : ℚ)) X, P2T1.chiX, sum_subtype_filter, sum_subtype_filter, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X.1 <;> simp [h, mul_comm]

theorem chi_translate_one (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (t : ℤ) (X : Flat) :
    (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) =
      ∑ Y : Flat, (P2T1.chiX cs μ Y.1 t : ℚ) * flatStep cs μ Y X := by
  classical
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y X => (μ X Y : ℚ))
  let B₁ := flatMatrix (P2T1.IsFlat cs) (fun Y X => Bm cs Y X 1)
  let P (s : ℤ) := fun Y : Flat => (s : ℚ) ^ Module.finrank ℝ Y.1
  have cancel : U * E = 1 := mul_eq_one_comm.mp (mobius_right_inverse (P2T1.IsFlat cs) hμ)
  have prod_step : E * B₁ = flatMatrix (P2T1.IsFlat cs)
      (fun Y X => componentWeight cs Y X (fun A => 1 + coxNumC cs A)) := by
    dsimp only [E, B₁]
    rw [flatMatrix_mul, flatMatrix_eq_iff]
    intro Y X hY hX hYX
    simpa [componentWeight, intervalSum] using
      (projected_normals cs Y X hY hX hYX (fun _ => 1) 1).symm
  have shift : P (t + P2L2.hC χ) = Matrix.vecMul (P t) B₁ := by
    funext Z
    dsimp only [P, B₁]
    rw [vecMul_flatMatrix (P2T1.IsFlat cs) (fun Y : FlatSpace => (t : ℚ) ^ Module.finrank ℝ Y)
      (fun Y X => Bm cs Y X 1) Z]
    have hp := projected_normals cs ⊥ Z.1 (bot_isFlat cs χ) Z.2 bot_le (fun _ => (t : ℚ)) 1
    simp only [isComp_bot_iff cs hirr, finprod_cond_eq_left, coxNumC_all_reflections cs hirr χ,
      Int.cast_one, one_mul, bot_le, true_and, dimXC_all_reflections cs χ Z.2] at hp
    rw [Int.cast_add, Int.cast_natCast]
    apply hp.trans
    apply finsum_mem_congr (s := {Y | P2T1.IsFlat cs Y ∧ Y ≤ Z.1}) rfl
    intro Y hY
    rw [dimXC_all_reflections cs χ hY.1]
  have row (s : ℤ) : (fun Y : Flat => (P2T1.chiX cs μ Y.1 s : ℚ)) =
      Matrix.vecMul (P s) U := chi_as_row cs μ s
  have matrixStep : flatStep cs μ = E * B₁ * U := by rw [prod_step]; rfl
  have rows : (fun Y : Flat => (P2T1.chiX cs μ Y.1 (t + P2L2.hC χ) : ℚ)) =
      Matrix.vecMul (fun Y : Flat => (P2T1.chiX cs μ Y.1 t : ℚ)) (flatStep cs μ) := by
    rw [row, row, shift, matrixStep, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cancel, Matrix.one_mul]
  exact congrFun rows X

private theorem step_diag {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat) :
    flatStep cs μ X X = 1 := by
  rw [flatStep, flatMatrix_mul]
  simp only [flatMatrix, Matrix.of_apply, le_refl, ite_true, intervalSum, sum_flat_diagonal cs _ X.2,
    hμ.1 _ X.2, Int.cast_one, mul_one, componentWeight]
  apply finprod_mem_eq_one_of_forall_eq_one (s := {C | IsComp cs X.1 C})
  intro C hC
  rw [dimXC_at_base cs hC, pow_zero]

private theorem step_zero (μ : FlatSpace → FlatSpace → ℤ) (Y X : Flat) (h : ¬ Y.1 ≤ X.1) :
    flatStep cs μ Y X = 0 := by
  rw [flatStep, flatMatrix_mul]
  exact ite_eq_right h

private theorem chi_point (χ : F16.Bicolouring cs) {μ : FlatSpace → FlatSpace → ℤ}
    (hμ : P2T1.IsMobius cs μ) (t : ℤ) : P2T1.chiX cs μ ⊥ t = 1 := by
  classical
  have hb := bot_isFlat cs χ
  unfold P2T1.chiX
  rw [finsum_eq_single _ ⊥]
  · simp [finsum_eq_if, hb, hμ.1 _ hb]
  · intro Y hY
    simp [finsum_eq_if, le_bot_iff, hY]

private theorem step_from_point (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat) :
    flatStep cs μ ⟨⊥, bot_isFlat cs χ⟩ X = (P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) : ℚ) := by
  rw [chi_translate_one cs χ hirr hμ]
  rw [Finset.sum_eq_single (⟨⊥, bot_isFlat cs χ⟩ : Flat)]
  · simp [chi_point cs χ hμ]
  · intro Y _ hn
    have hY : Y.1 ≠ ⊥ := fun he => hn (Subtype.ext he)
    have hzero : P2T1.chiX cs μ Y.1 1 = 0 := by
      simpa [P2T1.chiX] using hμ.2 Y.1 ⊥ Y.2 (bot_isFlat cs χ) bot_le hY.symm
    simp [hzero]
  · simp

theorem chi_strict_middle (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat)
    (hX : 0 < Module.finrank ℝ X.1) (t : ℤ) :
    (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) - P2T1.chiX cs μ X.1 t -
      P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) =
      ∑ Y : Flat, if 0 < Module.finrank ℝ Y.1 ∧ Module.finrank ℝ Y.1 < Module.finrank ℝ X.1
        then (P2T1.chiX cs μ Y.1 t : ℚ) * flatStep cs μ Y X else 0 := by
  classical
  let O : Flat := ⟨⊥, bot_isFlat cs χ⟩
  let C (Y : Flat) := (P2T1.chiX cs μ Y.1 t : ℚ)
  have hdO : Module.finrank ℝ O.1 = 0 := finrank_bot ..
  have hXO : X ≠ O := by rintro rfl; omega
  have hxsum : C X = ∑ Y : Flat, if Y = X then C X else 0 := by simp
  have hpsum : (P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) : ℚ) =
      ∑ Y : Flat, if Y = O then flatStep cs μ O X else 0 := by
    rw [← step_from_point cs χ hirr hμ]; simp [O]
  rw [chi_translate_one cs χ hirr hμ]
  change (∑ Y : Flat, C Y * _) - C X - _ = _
  rw [hxsum, hpsum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  by_cases ho : Y = O
  · subst Y
    have hc : C O = 1 := by simp [C, O, chi_point cs χ hμ]
    simp [hdO, hc, hXO.symm]
  by_cases he : Y = X
  · subst Y
    simp [ho, step_diag cs hμ]
  have hp : 0 < Module.finrank ℝ Y.1 := by
    by_contra! hz
    exact ho (Subtype.ext (Submodule.finrank_eq_zero.mp (by omega)))
  by_cases hd : Module.finrank ℝ Y.1 < Module.finrank ℝ X.1
  · simp [hp, hd, he, ho, C]
  · have hn : ¬ Y.1 ≤ X.1 := fun hh =>
        he (Subtype.ext (Submodule.eq_of_le_of_finrank_le hh (le_of_not_gt hd)))
    simp [hd, he, ho, step_zero cs μ Y X hn]

private theorem cardWX_ne_zero (Y : FlatSpace) : (P2T1.cardWX cs Y : ℚ) ≠ 0 := by
  have pos : 0 < {u : W | ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs u x = x}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, fun x _ => HXPRINTBR.sg_one cs x⟩
  unfold P2T1.cardWX
  exact_mod_cast (show ({u : W | ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs u x = x}.ncard : ℕ) ≠ 0 from pos.ne')

private noncomputable def stabilizerIndex (Y : FlatSpace) : ℚ :=
  (P2T1.cardN cs Y : ℚ) / (P2T1.cardWX cs Y : ℚ)

private theorem normalize_count (Y : FlatSpace) {K C : ℤ}
    (h : K * P2T1.cardN cs Y = C * P2T1.cardWX cs Y) :
    (K : ℚ) * stabilizerIndex cs Y = C := by
  rw [stabilizerIndex, ← mul_div_assoc, div_eq_iff (cardWX_ne_zero cs Y)]
  exact_mod_cast h

section OrbitTransport

local notation "V" => B →₀ ℝ
local notation "σ" => HXPRINTBR.sg cs

private noncomputable abbrev translate (g : W) (F : FlatSpace) := F.map (σ g)

private theorem translate_mul (a b : W) (F : FlatSpace) :
    translate cs (a * b) F = translate cs a (translate cs b F) := by
  unfold translate
  rw [← Submodule.map_comp, HXPRINTBR.sg]
  rw [map_mul]
  rfl

private theorem translate_one (F : FlatSpace) : translate cs 1 F = F := by
  unfold translate HXPRINTBR.sg
  rw [map_one]
  exact Submodule.map_id _

private theorem mem_translate_iff (g : W) (z : V) (F : FlatSpace) :
    z ∈ translate cs g F ↔ σ g⁻¹ z ∈ F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change σ g⁻¹ (σ g v) ∈ F
    rw [HXPRINTBR.sg_inv_sg]
    exact hv
  · intro h
    exact ⟨_, h, HXPRINTBR.sg_sg_inv cs g z⟩

private theorem conj_fix_mem (g t : W) (z : V) :
    z ∈ fixSp cs (g*t*g⁻¹) ↔ σ g⁻¹ z ∈ fixSp cs t := by
  simp only [HXPRINTBR.mem_fix, HXPRINTBR.sg_mul]
  constructor
  · intro h
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) h
  · intro h
    rw [h, HXPRINTBR.sg_sg_inv]

private theorem translate_flat (g : W) {F : FlatSpace} (hF : P2T1.IsFlat cs F) :
    P2T1.IsFlat cs (translate cs g F) := by
  obtain ⟨A, hA, hF⟩ := hF
  refine ⟨A.image (fun t => g*t*g⁻¹), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact HXPRINTBR.isRefl_conj cs g (hA t ht)
  · ext z
    rw [mem_translate_iff, hF]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (conj_fix_mem cs g t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs g t z).1 (h _ (Finset.mem_image_of_mem _ ht))

private theorem cardN_sum (F : FlatSpace) :
    (P2T1.cardN cs F : ℚ) = ∑ g : W, if translate cs g F = F then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => translate cs g F = F)
  have he : {g : W | translate cs g F = F} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardN
  change ((({g : W | translate cs g F = F}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_sum (F : FlatSpace) :
    (P2T1.cardWX cs F : ℚ) = ∑ g : W, if ∀ x ∈ F, σ g x = x then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => ∀ x ∈ F, σ g x = x)
  have he : {g : W | ∀ x ∈ F, σ g x = x} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardWX
  change ((({g : W | ∀ x ∈ F, σ g x = x}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_translate (g : W) (F : FlatSpace) :
    (P2T1.cardWX cs (translate cs g F) : ℚ) = (P2T1.cardWX cs F : ℚ) := by
  have hconj (t : W) : (∀ x ∈ translate cs g F, σ (g*t*g⁻¹) x = x) ↔ ∀ z ∈ F, σ t z = z := by
    constructor
    · intro h z hz
      have eq := h (σ g z) (Submodule.mem_map_of_mem hz)
      simpa only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) eq
    · rintro h _ ⟨z,hz,rfl⟩
      change σ (g*t*g⁻¹) (σ g z) = σ g z
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul, h z hz]
  rw [cardWX_sum, cardWX_sum]
  let f (t : W) : ℚ := if ∀ x ∈ translate cs g F, σ t x = x then 1 else 0
  calc
    _ = ∑ t : W, f ((MulAut.conj g) t) := ((MulAut.conj g).toEquiv.sum_comp f).symm
    _ = _ := by simp only [f, MulAut.conj_apply, hconj]

/-- Counting the group elements taking one subspace to another gives the setwise stabilizer
    whenever the two subspaces have the same type. -/
theorem transporter_count (A Z : FlatSpace) :
    (∑ g : W, if translate cs g A = Z then (1 : ℚ) else 0) =
      if P2L2.SameType cs Z A then (P2T1.cardN cs Z : ℚ) else 0 := by
  by_cases ht : P2L2.SameType cs Z A
  · rw [if_pos ht, cardN_sum]
    obtain ⟨b,rfl⟩ := ht
    let f (g : W) : ℚ := if translate cs g Z = Z then 1 else 0
    change (∑ g : W, if translate cs g (translate cs b Z) = Z then (1 : ℚ) else 0) = ∑ g, f g
    simp_rw [← translate_mul]
    exact Equiv.sum_comp (Equiv.mulRight b) f
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro e
    apply ht
    refine ⟨g⁻¹, ?_⟩
    change A = translate cs g⁻¹ Z
    rw [← e, ← translate_mul, inv_mul_cancel, translate_one]

end OrbitTransport

private theorem orbit_sum (A : Flat) (f : FlatSpace → ℚ) :
    (∑ Z : Flat, if P2L2.SameType cs Z.1 A.1 then stabilizerIndex cs Z.1 * f Z.1 else 0) =
      ∑ g : W, f (translate cs g A.1) / P2T1.cardWX cs A.1 := by
  classical
  have entry (Z : Flat) :
      (if P2L2.SameType cs Z.1 A.1 then stabilizerIndex cs Z.1 * f Z.1 else 0) =
        ∑ g : W, if translate cs g A.1 = Z.1 then f Z.1 / P2T1.cardWX cs A.1 else 0 := by
    calc _ = (∑ g : W, if translate cs g A.1 = Z.1 then (1:ℚ) else 0) *
            (f Z.1 / P2T1.cardWX cs A.1) := by
              rw [transporter_count]
              by_cases h : P2L2.SameType cs Z.1 A.1
              · obtain ⟨w, hw⟩ := h
                have eq : (P2T1.cardWX cs A.1 : ℚ) = P2T1.cardWX cs Z.1 := hw ▸ cardWX_translate cs w Z.1
                simp only [ite_eq_left (show P2L2.SameType cs Z.1 A.1 from ⟨w,hw⟩), stabilizerIndex, eq]
                ring
              · simp [h]
         _ = _ := by
           rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro g _
           by_cases h : translate cs g A.1 = Z.1 <;> simp [h]
  simp_rw [entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  let T : Flat := ⟨_, translate_flat cs g A.2⟩
  rw [Finset.sum_eq_single T]
  · simp [T]
  · intro Z _ hz
    exact if_neg (fun he => hz (Subtype.ext he.symm))
  · simp

private theorem weighted_lower (χ : F16.Bicolouring cs) (v : P2L2.NCt χ) (f : FlatSpace → ℚ) :
    (∑ Z : Flat, (lowerCount cs χ Z.1 v : ℚ) * stabilizerIndex cs Z.1 * f Z.1) =
      ∑ u : W, if absOrd cs u v.1 then
        ∑ g : W, f (translate cs g (fixSp cs u)) / P2T1.cardWX cs (fixSp cs u) else 0 := by
  classical
  let G (u : W) := ∑ g : W, f (translate cs g (fixSp cs u)) / P2T1.cardWX cs (fixSp cs u)
  let q (u : W) := if absOrd cs u v.1 then G u else 0
  calc _ = ∑ Z : Flat, ∑ u : P2L2.NCt χ, if absOrd cs u.1 v.1 then
             (if P2L2.SameType cs Z.1 (fixSp cs u.1) then stabilizerIndex cs Z.1 * f Z.1 else 0) else 0 := by
             apply Finset.sum_congr rfl; intro Z _
             rw [lowerCount, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
             apply Finset.sum_congr rfl; intro u _
             by_cases hu : absOrd cs u.1 v.1 <;> by_cases ht : P2L2.SameType cs Z.1 (fixSp cs u.1) <;> simp [hu, ht]
       _ = ∑ u : P2L2.NCt χ, q u.1 := by
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl; intro u _
         by_cases h : absOrd cs u.1 v.1
         · simp only [q, h, ite_true]
           exact orbit_sum cs ⟨_, isFlat_fixSp cs u.1⟩ f
         · simp [q, h]
       _ = _ := by
         rw [← Finset.sum_subtype (Finset.univ.filter (fun w : W => absOrd cs w (coxC χ))) (by simp) q,
           Finset.sum_filter]
         apply Finset.sum_congr rfl; intro u _
         by_cases h : absOrd cs u v.1
         · simp [q, h, absOrd_trans cs h v.2, G]
         · simp [q, h]

private noncomputable def intervalMark (v : W) (F : FlatSpace) : ℚ :=
  ∑ u : W, if absOrd cs u v then ∑ g : W, (if translate cs g (fixSp cs u) ≤ F then 1 else 0) /
    (P2T1.cardWX cs (fixSp cs u) : ℚ) else 0

private noncomputable def componentMoment (Y F : FlatSpace) : ℚ :=
  if Y ≤ F then componentWeight cs Y F (fun A => 1 + coxNumC cs A) else 0

/-- Applying the inverse incidence matrix recovers the one-step interval counts
from cumulative counts on the flats contained in the target. -/
theorem interval_counts_of_marks (χ : F16.Bicolouring cs) {μ : FlatSpace → FlatSpace → ℤ}
    (hμ : P2T1.IsMobius cs μ) (X : Flat) (v : P2L2.NCt χ)
    (marks : ∀ F : Flat, F.1 ≤ X.1 → intervalMark cs v.1 F.1 =
      ∑ g : W, componentMoment cs (translate cs g (fixSp cs v.1)) F.1 / P2T1.cardWX cs (fixSp cs v.1)) :
    (lowerCount cs χ X.1 v : ℚ) * stabilizerIndex cs X.1 =
      ∑ Y : Flat, if P2L2.SameType cs Y.1 (fixSp cs v.1)
        then stabilizerIndex cs Y.1 * flatStep cs μ Y X else 0 := by
  classical
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y Z => (μ Z Y : ℚ))
  let H := flatMatrix (P2T1.IsFlat cs) (fun Y Z => componentWeight cs Y Z (fun A => 1 + coxNumC cs A))
  let L (Z : Flat) := (lowerCount cs χ Z.1 v : ℚ) * stabilizerIndex cs Z.1
  let A (Z : Flat) := if P2L2.SameType cs Z.1 (fixSp cs v.1) then stabilizerIndex cs Z.1 else 0
  have he : E * U = 1 := mobius_right_inverse (P2T1.IsFlat cs) hμ
  have lhs (F : Flat) : Matrix.vecMul L E F = intervalMark cs v.1 F.1 := by
    exact weighted_lower cs χ v (fun Y => if Y ≤ F.1 then 1 else 0)
  have rhs (F : Flat) : Matrix.vecMul A H F =
      ∑ g : W, componentMoment cs (translate cs g (fixSp cs v.1)) F.1 / P2T1.cardWX cs (fixSp cs v.1) := by
    rw [← orbit_sum cs ⟨_,isFlat_fixSp cs v.1⟩ (fun Y => componentMoment cs Y F.1)]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_congr rfl; intro Y _
    by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.1) <;> simp [A, H, componentMoment, flatMatrix, h]
  have rows : Matrix.vecMul (Matrix.vecMul L E) U X = Matrix.vecMul (Matrix.vecMul A H) U X := by
    change (∑ F : Flat, Matrix.vecMul L E F * U F X) = ∑ F : Flat, Matrix.vecMul A H F * U F X
    apply Finset.sum_congr rfl
    intro F _
    by_cases hf : F.1 ≤ X.1
    · rw [lhs, rhs, marks F hf]
    · have hz : U F X = 0 := if_neg hf
      rw [hz, mul_zero, mul_zero]
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, he, Matrix.vecMul_one] at rows
  change L X = _
  rw [rows]
  change (∑ Y : Flat, A Y * flatStep cs μ Y X) = _
  apply Finset.sum_congr rfl; intro Y _
  by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.1) <;> simp [A, h]

private theorem exists_flat_mobius : ∃ μ, P2T1.IsMobius cs μ := by
  classical
  let S : Set FlatSpace := {A | P2T1.IsFlat cs A}
  have finite : S.Finite := finite_flats cs
  let _ : Fintype S := finite.fintype
  let _ : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let η (A B : Submodule ℝ (B →₀ ℝ)) := if hA : A ∈ S then if hB : B ∈ S then
    IncidenceAlgebra.mu ℤ (⟨B,hB⟩ : S) (⟨A,hA⟩ : S) else 0 else 0
  have value (a b : S) : η a.1 b.1 = IncidenceAlgebra.mu ℤ b a := by simp [η,a.property,b.property]
  refine ⟨η, fun A hA => (value ⟨A,hA⟩ ⟨A,hA⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro P Q hP hQ _ hne
  let a : S := ⟨P,hP⟩
  let b : S := ⟨Q,hQ⟩
  let I := Finset.Icc b a
  have mem (Z : Submodule ℝ (B →₀ ℝ)) :
      P2T1.IsFlat cs Z ∧ Q ≤ Z ∧ Z ≤ P ↔ Z ∈ I.image Subtype.val := by
    constructor
    · rintro ⟨hZ,h1,h2⟩
      exact Finset.mem_image.mpr ⟨⟨Z,hZ⟩,Finset.mem_Icc.mpr ⟨h1,h2⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have hz' : b ≤ z ∧ z ≤ a := Finset.mem_Icc.mp (show z ∈ Finset.Icc b a from hz)
      exact ⟨z.property,hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => mem Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc b a, η a.1 z.1) = 0
  simp only [value,IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right (show b ≠ a from fun he => hne (congrArg Subtype.val he))]

/-- For a full bipartite endpoint the first count, summed over flats below F,
evaluates this group average at the order of the Coxeter element plus one. -/
theorem full_mark_of_first_count [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (firstCount : ∀ μ, P2T1.IsMobius cs μ → ∀ Z, P2T1.IsFlat cs Z →
      P2T1.Kpos cs χ Z 1 * P2T1.cardN cs Z =
        P2T1.chiX cs μ Z ((P2L2.hC χ : ℤ) + 1) * P2T1.cardWX cs Z)
    (F : FlatSpace) (hF : P2T1.IsFlat cs F) :
    intervalMark cs (coxC χ) F = (1 + (P2L2.hC χ : ℚ)) ^ Module.finrank ℝ F := by
  classical
  obtain ⟨μ,hμ⟩ := exists_flat_mobius cs
  let t : ℤ := (P2L2.hC χ : ℤ) + 1
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y Z => (μ Z Y : ℚ))
  have hu : U * E = 1 := mul_eq_one_comm.mp (mobius_right_inverse (P2T1.IsFlat cs) hμ)
  have row := congrArg (fun q : Flat → ℚ => Matrix.vecMul q E (⟨F,hF⟩ : Flat)) (chi_as_row cs μ t)
  change Matrix.vecMul (fun Z : Flat => (P2T1.chiX cs μ Z.1 t : ℚ)) E ⟨F,hF⟩ =
    Matrix.vecMul (Matrix.vecMul (fun Z : Flat => (t : ℚ)^Module.finrank ℝ Z.1) U) E ⟨F,hF⟩ at row
  rw [Matrix.vecMul_vecMul, hu, Matrix.vecMul_one] at row
  have cast_t : (t : ℚ) = 1 + (P2L2.hC χ : ℚ) := by simp [t, add_comm]
  rw [← cast_t, ← row]
  change intervalMark cs (ncTop cs χ).1 F = _
  rw [← show (∑ Z : Flat, (lowerCount cs χ Z.1 (ncTop cs χ) : ℚ) * stabilizerIndex cs Z.1 *
      (if Z.1 ≤ F then 1 else 0)) = intervalMark cs (ncTop cs χ).1 F from
    weighted_lower cs χ (ncTop cs χ) (fun Y => if Y ≤ F then 1 else 0)]
  change _ = ∑ Z : Flat, (P2T1.chiX cs μ Z.1 t : ℚ) * (if Z.1 ≤ F then 1 else 0)
  apply Finset.sum_congr rfl
  intro Z _
  rw [lowerCount_top, normalize_count cs Z.1 (firstCount μ hμ Z.1 Z.2)]

private theorem double_mark (v : W) (F : FlatSpace) : intervalMark cs v F = ∑ u : W, ∑ p : W,
    if absOrd cs u v ∧ translate cs p (fixSp cs u) ≤ F then (1:ℚ) / P2T1.cardWX cs (fixSp cs u) else 0 := by
  classical
  unfold intervalMark
  apply Finset.sum_congr rfl; intro u _
  by_cases h : absOrd cs u v
  · simp only [h, true_and, ite_true]
    apply Finset.sum_congr rfl; intro p _
    split <;> simp
  · simp [h]

private theorem conjugate_fix (a u : W) :
    translate cs a (fixSp cs u) = fixSp cs (a*u*a⁻¹) := by
  ext z
  exact (mem_translate_iff cs a z _).trans (conj_fix_mem cs a u z).symm

private theorem transport_parameters
    {B' W' : Type} [Fintype B'] [Group W'] [Fintype W'] {M' : CoxeterMatrix B'}
    (small : CoxeterSystem M' W') (φ : W' → W) (hφ : Function.Injective φ)
    (lift : Submodule ℝ (B' →₀ ℝ) → FlatSpace) (d : ℕ)
    (size : Fintype.card B = Fintype.card B' + d)
    (rank : ∀ A, Module.finrank ℝ (lift A) = Module.finrank ℝ A + d)
    (inter : ∀ A, interH cs (φ '' A) = lift (interH small A))
    (F : FlatSpace) (Z : Submodule ℝ (B' →₀ ℝ))
    (pc : ∀ A, PC cs (φ '' A) F = lift (PC small A Z)) (C : Set W') :
    coxNumC cs (φ '' C) = coxNumC small C ∧ dimXC cs (φ '' C) F = dimXC small C Z := by
  have er : rankC cs (φ '' C) = rankC small C := by
    rw [rankC, rankC, inter, rank, size, Nat.add_sub_add_right]
  constructor
  · rw [coxNumC, coxNumC, er, Set.ncard_image_of_injective _ hφ]
  · rw [dimXC, dimXC, er, pc, rank, size, Nat.add_sub_add_right]

set_option maxHeartbeats 2000000 in
theorem product_mark [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (factorMark : ∀ {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
      {M' : CoxeterMatrix B'} (small : CoxeterSystem M' W') (χ' : F16.Bicolouring small),
      F26.IsIrreducible M' → Fintype.card B' ≤ Fintype.card B →
      ∀ Z, P2T1.IsFlat small Z → intervalMark small (coxC χ') Z =
        (1 + (P2L2.hC χ' : ℚ)) ^ Module.finrank ℝ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    intervalMark cs (coxC χ) X = componentMoment cs ⊥ X := by
  classical
  obtain ⟨P, blocks, bij, _, _⟩ := HXRF.U04Aux.component_presentation cs χ
  let _ (j : Fin P.r) : Fintype (P.Q j).B := (P.Q j).instFintype
  let _ (j : Fin P.r) : DecidableEq (P.Q j).B := (P.Q j).instDecEq
  let _ (j : Fin P.r) : Group (P.Q j).G := (P.Q j).instGroup
  let _ (j : Fin P.r) : Finite (P.Q j).G := (P.Q j).instFinite
  let _ (j : Fin P.r) : Fintype (P.Q j).G := Fintype.ofFinite _
  let E (j : Fin P.r) := Finsupp.lmapDomain ℝ ℝ (P.e j)
  let q (j : Fin P.r) := Finsupp.lcomapDomain (R := ℝ) (M := ℝ) (P.e j) (blocks.e_inj j)
  have qE (j) (y : (P.Q j).B →₀ ℝ) : q j (E j y) = y :=
    Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℝ) _ (blocks.e_inj j) y
  have qOther (j k : Fin P.r) (hne : j ≠ k) (y : (P.Q k).B →₀ ℝ) : q j (E k y) = 0 := by
    ext b
    apply Finsupp.mapDomain_of_notMem_range
    exact fun ⟨a,ha⟩ => blocks.e_ne hne b a ha.symm
  have projExt (x y : B →₀ ℝ) (h : ∀ j, q j x = q j y) : x = y := by
    ext a
    obtain ⟨j,b,rfl⟩ := blocks.cov a
    exact congrArg (fun t : (P.Q j).B →₀ ℝ => t b) (h j)
  have qSum (ys : ∀ j, (P.Q j).B →₀ ℝ) (j) : q j (∑ k, E k (ys k)) = ys j := by
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk => qOther j k (Ne.symm hk) _)
      (fun h => (h (Finset.mem_univ j)).elim), qE]
  have decomp (x : B →₀ ℝ) : ∑ j, E j (q j x) = x := projExt _ x (fun j => qSum (fun k => q k x) j)
  let σ := HXPRINTBR.sg cs
  let rep (j : Fin P.r) := HXPRINTBR.sg (P.Q j).cs
  have coefficients (w : W) (g : ∀ j, (P.Q j).G) (hw : ∀ j y, σ w (E j y) = E j (rep j (g j) y))
      (j) (x : B →₀ ℝ) : q j (σ w x) = rep j (g j) (q j x) := by
    have he : σ w x = ∑ k, E k (rep k (g k) (q k x)) := by
      calc
        _ = σ w (∑ k, E k (q k x)) := congrArg (σ w) (decomp x).symm
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun k _ => hw k _)
    rw [he, qSum]
  have pAction (g : ∀ j, (P.Q j).G) := coefficients (F18.pelt P g) g
    (fun j y => F49.ProdApiAuxBlock.pelt_act blocks g j y)
  have cAction := coefficients (PRINTBR.coxC χ) (fun j => PRINTBR.coxC (P.Q j).chi)
    (fun j y => F49.ProdApiAuxBlock.cprod_block blocks j y)
  have pmul (g h : ∀ j, (P.Q j).G) : F18.pelt P (g*h) = F18.pelt P g * F18.pelt P h := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro j
    change q j (σ (F18.pelt P (g*h)) x) = _
    rw [pAction, HXPRINTBR.sg_mul]
    change rep j ((g*h) j) (q j x) = q j (σ (F18.pelt P g) (σ (F18.pelt P h) x))
    rw [pAction, pAction]
    exact HXPRINTBR.sg_mul (P.Q j).cs _ _ _
  let groupMap : (∀ j, (P.Q j).G) ≃* W := ⟨Equiv.ofBijective (F18.pelt P) bij, pmul⟩
  let atom (j : Fin P.r) (a : (P.Q j).G) : ∀ k, (P.Q k).G := Pi.mulSingle j a
  have atSelf (j) (a : (P.Q j).G) : atom j a j = a := by simp [atom, Pi.mulSingle]
  have atOther (j k) (ne : k ≠ j) (a : (P.Q j).G) : atom j a k = 1 := by simp [atom, Pi.mulSingle, ne]
  have atomEq (j) (a : (P.Q j).G) : groupMap (atom j a) = P.iota j a := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro k
    change q k (σ (F18.pelt P (atom j a)) x) = _
    rw [pAction]
    apply Eq.symm
    apply coefficients
    intro l y
    by_cases hl : l = j
    · subst l
      rw [atSelf]
      exact F49.ProdApiAuxBlock.act_block blocks j a y
    · rw [atOther _ _ hl, show rep l 1 y = y from HXPRINTBR.sg_one _ _]
      exact F49.ProdApiAuxBlock.act_other blocks (Ne.symm hl) a y
  have iInj (j) : Function.Injective (P.iota j) := by
    intro a b he
    rw [← atomEq, ← atomEq] at he
    exact ((atSelf j a).symm.trans (congrFun (groupMap.injective he) j)).trans (atSelf j b)
  have reflectBlock (t : W) (ht : cs.IsReflection t) : ∃ j a, (P.Q j).cs.IsReflection a ∧ P.iota j a = t := by
    obtain ⟨w,b,rfl⟩ := ht
    obtain ⟨j,d,rfl⟩ := blocks.cov b
    let g := groupMap.symm w
    let s := (P.Q j).cs.simple d
    refine ⟨j, g j * s * (g j)⁻¹, ((P.Q j).cs.isReflection_simple d).conj _, ?_⟩
    have he : atom j (g j * s * (g j)⁻¹) = g * atom j s * g⁻¹ := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Pi.mul_apply, Pi.inv_apply, atSelf]
      · simp only [Pi.mul_apply, Pi.inv_apply, atOther _ _ hk, mul_one, mul_inv_cancel]
    rw [← atomEq, he, map_mul, map_mul, map_inv, atomEq, blocks.gen, show groupMap g = w from groupMap.apply_symm_apply _]
  have liftFix (j) (a : (P.Q j).G) (x : B →₀ ℝ) :
      x ∈ PRINTBR.fixSp cs (P.iota j a) ↔ q j x ∈ PRINTBR.fixSp (P.Q j).cs a := by
    rw [HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, ← atomEq]
    have each (k) : q k (σ (groupMap (atom j a)) x) = rep k (atom j a k) (q k x) := pAction (atom j a) k x
    constructor
    · intro h
      have hh := each j
      rw [show σ (groupMap (atom j a)) x = x from h, atSelf] at hh
      exact hh.symm
    · intro h
      apply projExt
      intro k
      rw [each]
      by_cases hk : k = j
      · subst k
        rw [atSelf]
        exact h
      · rw [atOther _ _ hk]
        exact HXPRINTBR.sg_one _ _
  let Z (j : Fin P.r) := X.comap (E j)
  have splitX (x : B →₀ ℝ) : x ∈ X ↔ ∀ j, q j x ∈ Z j := by
    constructor
    · obtain ⟨S,hS,hs⟩ := hX
      intro hx j
      change E j (q j x) ∈ X
      rw [hs] at hx ⊢
      simp only [Submodule.mem_iInf] at hx ⊢
      intro t ht
      obtain ⟨k,a,_,rfl⟩ := reflectBlock _ (hS t ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        exact (liftFix j a x).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _
    · intro h
      exact decomp x ▸ X.sum_mem (fun j _ => h j)
  have flatZ (j : Fin P.r) : P2T1.IsFlat (P.Q j).cs (Z j) := by
    let D := Finset.univ.filter (fun a : (P.Q j).G => (P.Q j).cs.IsReflection a ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a)
    refine ⟨D, fun a ha => (Finset.mem_filter.mp ha).2.1, le_antisymm ?_ ?_⟩
    · exact le_iInf fun a => le_iInf fun ha => (Finset.mem_filter.mp ha).2.2
    · intro y hy
      obtain ⟨S, hS, hs⟩ := hX
      change E j y ∈ X
      rw [hs]
      simp only [Submodule.mem_iInf] at hy ⊢
      intro t ht
      obtain ⟨k,a,ha,rfl⟩ := reflectBlock _ (hS _ ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        apply hy a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩)
        intro z hz
        have hx : E j z ∈ X := hz
        rw [hs] at hx
        simp only [Submodule.mem_iInf] at hx
        simpa only [qE] using (liftFix j a (E j z)).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _

  have testBlock (A : ∀ j, Submodule ℝ ((P.Q j).B →₀ ℝ)) (j) (y : (P.Q j).B →₀ ℝ) :
      (∀ k, q k (E j y) ∈ A k) ↔ y ∈ A j := by
    refine ⟨fun h => qE j y ▸ h j, fun h k => ?_⟩
    by_cases hk : k = j
    · subst k
      rw [qE]
      exact h
    · rw [qOther _ _ hk]
      exact Submodule.zero_mem _

  have countPi {A : Type} {D : Fin P.r → Type} (S : Set A) (T : ∀ j, Set (D j)) (f : (∀ j, D j) → A)
      (into : ∀ g, (∀ j, g j ∈ T j) → f g ∈ S)
      (inj : ∀ g h, (∀ j, g j ∈ T j) → (∀ j, h j ∈ T j) → f g = f h → g = h)
      (onto : ∀ x ∈ S, ∃ g, (∀ j, g j ∈ T j) ∧ f g = x) :
      S.ncard = ∏ j, (T j).ncard := by as_aux_lemma =>
    let m (g : ∀ j, T j) : S := ⟨f (fun j => (g j).1), into _ (fun j => (g j).2)⟩
    have hi : Function.Injective m := by
      intro g h eq
      have he := inj _ _ (fun j => (g j).2) (fun j => (h j).2) (congrArg Subtype.val eq)
      exact funext (fun j => Subtype.ext (congrFun he j))
    have ho : Function.Surjective m := by
      rintro ⟨x,hx⟩
      obtain ⟨g,hg,he⟩ := onto x hx
      exact ⟨fun j => ⟨g j,hg j⟩, Subtype.ext he⟩
    exact (Nat.card_congr (Equiv.ofBijective m ⟨hi,ho⟩).symm).trans Nat.card_pi
  have groupCount (S : Set W) (T : ∀ j, Set (P.Q j).G)
      (eq : ∀ g : ∀ j, (P.Q j).G, groupMap g ∈ S ↔ ∀ j, g j ∈ T j) :
      S.ncard = ∏ j, (T j).ncard := by
    apply countPi S T groupMap (fun g => (eq g).mpr) (fun _ _ _ _ e => groupMap.injective e)
    intro w hw
    exact ⟨groupMap.symm w, (eq _).mp (by simpa only [groupMap.apply_symm_apply] using hw), groupMap.apply_symm_apply _⟩

  let c (j : Fin P.r) := coxC (P.Q j).chi
  have gc : groupMap c = coxC χ := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext; intro x
    exact projExt _ _ fun j => (pAction c j x).trans (cAction j x).symm
  have fs (u : ∀ j, (P.Q j).G) (x : B →₀ ℝ) : x ∈ fixSp cs (groupMap u) ↔
      ∀ j, q j x ∈ fixSp (P.Q j).cs (u j) := by
    simp only [HXPRINTBR.mem_fix]
    refine ⟨fun h j => (pAction u j x).symm.trans (congrArg (q j) h), ?_⟩
    exact fun h => projExt _ _ fun j => (pAction u j x).trans (h j)
  have rankFix (u : ∀ j, (P.Q j).G) : Module.finrank ℝ (fixSp cs (groupMap u)) =
      ∑ j, Module.finrank ℝ (fixSp (P.Q j).cs (u j)) := by as_aux_lemma =>
    let T : fixSp cs (groupMap u) →ₗ[ℝ] (∀ j, fixSp (P.Q j).cs (u j)) :=
      { toFun := fun x j => ⟨q j x.1, (fs u x.1).mp x.2 j⟩
        map_add' := fun x y => funext fun j => Subtype.ext (map_add (q j) x.1 y.1)
        map_smul' := fun r x => funext fun j => Subtype.ext (map_smul (q j) r x.1) }
    have hi : Function.Injective T := fun x y e => Subtype.ext (projExt _ _ fun j =>
      congrArg Subtype.val (congrFun e j))
    have ho : Function.Surjective T := by
      intro y
      let x := ∑ j, E j (y j).1
      have hq (j) : q j x = (y j).1 := qSum (fun j => (y j).1) j
      exact ⟨⟨x, (fs u x).mpr (fun j => hq j ▸ (y j).2)⟩, funext fun j => Subtype.ext (hq j)⟩
    letI (j : Fin P.r) : Module.Free ℝ (fixSp (P.Q j).cs (u j)) := by
      exact Module.Free.of_divisionRing ℝ ↥(fixSp (P.Q j).cs (u j))
    letI (j : Fin P.r) : Module.Finite ℝ (fixSp (P.Q j).cs (u j)) := inferInstance
    exact (LinearEquiv.ofBijective T ⟨hi,ho⟩).finrank_eq.trans (Module.finrank_pi_fintype ℝ)
  have dimB : Fintype.card B = ∑ j, Fintype.card (P.Q j).B := by
    let i (k : Σ j, (P.Q j).B) := P.e k.1 k.2
    have hi : Function.Injective i := by
      rintro ⟨j,a⟩ ⟨k,b⟩ e
      by_cases h : j=k
      · subst k; obtain rfl := blocks.e_inj j e; rfl
      · exact (blocks.e_ne h a b e).elim
    have ho : Function.Surjective i := fun x => by
      obtain ⟨j,b,he⟩ := blocks.cov x
      exact ⟨⟨j,b⟩,he⟩
    exact (Fintype.card_congr (Equiv.ofBijective i ⟨hi,ho⟩)).symm.trans Fintype.card_sigma
  have len (u : ∀ j, (P.Q j).G) : reflLen cs (groupMap u) =
      ∑ j, reflLen (P.Q j).cs (u j) := by
    have each (j) : reflLen (P.Q j).cs (u j) + Module.finrank ℝ (fixSp (P.Q j).cs (u j)) =
        Fintype.card (P.Q j).B := F9.carter_reflLength_add_finrank_ker _ _
    have e : reflLen cs (groupMap u) + Module.finrank ℝ (fixSp cs (groupMap u)) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker _ _
    rw [rankFix, dimB, ← funext each, Finset.sum_add_distrib] at e
    omega
  have ord (u : ∀ j, (P.Q j).G) : absOrd cs (groupMap u) (coxC χ) ↔
      ∀ j, absOrd (P.Q j).cs (u j) (c j) := by
    rw [← gc]
    simp only [absOrd, ← map_inv, ← map_mul, len, ← Finset.sum_add_distrib, Pi.mul_apply, Pi.inv_apply]
    constructor
    · intro h j
      have le (k) : reflLen (P.Q k).cs (c k) ≤ reflLen (P.Q k).cs (u k) + reflLen (P.Q k).cs ((u k)⁻¹ * c k) := by
        simpa only [mul_inv_cancel_left] using length_mul_le (P.Q k).cs (u k) ((u k)⁻¹ * c k)
      by_contra ne
      exact (ne_of_lt (Finset.sum_lt_sum (fun k _ => le k) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (le j) (Ne.symm ne)⟩)) h.symm
    · intro h; exact Finset.sum_congr rfl fun j _ => h j
  have wx (u : ∀ j, (P.Q j).G) : (P2T1.cardWX cs (fixSp cs (groupMap u)) : ℚ) =
      ∏ j, (P2T1.cardWX (P.Q j).cs (fixSp (P.Q j).cs (u j)) : ℚ) := by as_aux_lemma =>
    have e := groupCount {a | ∀ x ∈ fixSp cs (groupMap u), σ a x = x}
        (fun j => {a | ∀ y ∈ fixSp (P.Q j).cs (u j), rep j a y = y}) (fun g => by
      constructor
      · intro h j y hy
        have hx := (fs u (E j y)).mpr ((testBlock _ j y).mpr hy)
        have eq := (pAction g j (E j y)).symm.trans (congrArg (q j) (h _ hx))
        simpa only [qE] using eq
      · intro h x hx
        exact projExt _ _ fun j => (pAction g j x).trans (h j _ ((fs u x).mp hx j)))
    unfold P2T1.cardWX
    exact_mod_cast e
  have inc (u g : ∀ j, (P.Q j).G) : translate cs (groupMap g) (fixSp cs (groupMap u)) ≤ X ↔
      ∀ j, translate (P.Q j).cs (g j) (fixSp (P.Q j).cs (u j)) ≤ Z j := by
    simp only [conjugate_fix, ← map_mul, ← map_inv]
    constructor
    · intro h j y hy
      have he := (fs (g*u*g⁻¹) (E j y)).mpr ((testBlock _ j y).mpr hy)
      simpa only [qE] using (splitX _).mp (h he) j
    · intro h x hx
      exact (splitX x).mpr (fun j => h j ((fs _ x).mp hx j))
  let f (j : Fin P.r) (u g : (P.Q j).G) : ℚ :=
    if absOrd (P.Q j).cs u (c j) ∧ translate (P.Q j).cs g (fixSp (P.Q j).cs u) ≤ Z j
    then 1 / (P2T1.cardWX (P.Q j).cs (fixSp (P.Q j).cs u) : ℚ) else 0
  have term (u g : ∀ j, (P.Q j).G) :
      (if absOrd cs (groupMap u) (coxC χ) ∧ translate cs (groupMap g) (fixSp cs (groupMap u)) ≤ X
        then (1:ℚ) / P2T1.cardWX cs (fixSp cs (groupMap u)) else 0) = ∏ j, f j (u j) (g j) := by
    rw [ord, inc, wx]
    simp only [f, Finset.prod_ite_zero, Finset.mem_univ, true_implies, forall_and, Finset.prod_div_distrib,
      Finset.prod_const_one]
    split_ifs <;> rfl
  have kin : intervalMark cs (coxC χ) X = ∏ j, intervalMark (P.Q j).cs (c j) (Z j) := by
    rw [double_mark]
    calc _ = ∑ u : ∀ j, (P.Q j).G, ∑ g : ∀ j, (P.Q j).G, ∏ j, f j (u j) (g j) := by
               rw [← groupMap.toEquiv.sum_comp]
               apply Finset.sum_congr rfl; intro u _
               rw [← groupMap.toEquiv.sum_comp]
               exact Finset.sum_congr rfl fun g _ => term u g
         _ = ∑ u : ∀ j, (P.Q j).G, ∏ j, ∑ g, f j (u j) g := by
               exact Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun j => f j (u j))).symm
         _ = ∏ j, ∑ u, ∑ g, f j u g := (Fintype.prod_sum (fun j u => ∑ g, f j u g)).symm
         _ = _ := Finset.prod_congr rfl (fun j _ => (double_mark (P.Q j).cs (c j) (Z j)).symm)
  let D (j : Fin P.r) := reflsOf (P.Q j).cs (⊥ : Submodule ℝ ((P.Q j).B →₀ ℝ))
  let C (j : Fin P.r) := P.iota j '' D j
  have mapsRefl (j) (a : (P.Q j).G) (ha : a ∈ D j) : P.iota j a ∈ reflsOf cs ⊥ := by
    obtain ⟨w,b,rfl⟩ := ha.1
    rw [map_mul, map_mul, map_inv, blocks.gen]
    exact ⟨(cs.isReflection_simple _).conj _, bot_le⟩
  have cross (j k : Fin P.r) (ne : j ≠ k) (a : (P.Q j).G) (b : (P.Q k).G) :
      P.iota j a * P.iota k b = P.iota k b * P.iota j a := by
    rw [← atomEq, ← atomEq, ← map_mul, ← map_mul]
    apply congrArg groupMap
    funext l
    by_cases e : l = j
    · subst l
      simp only [Pi.mul_apply, atOther _ _ ne, one_mul, mul_one]
    · simp only [Pi.mul_apply, atOther _ _ e, one_mul, mul_one]
  have chainMem (j) {x y : W} (e : Relation.EqvGen (linked cs ⊥) x y) : x ∈ C j ↔ y ∈ C j := by
    have step {s t} (h : linked cs ⊥ s t) (hs : s ∈ C j) : t ∈ C j := by
      obtain ⟨a,ha,rfl⟩ := hs
      obtain ⟨k,b,hb,rfl⟩ := reflectBlock t h.2.1.1
      by_cases ne : j = k
      · subst k
        exact ⟨b,⟨hb,bot_le⟩,rfl⟩
      · exact (h.2.2 (cross j k ne a b)).elim
    induction e with
    | rel x y h => exact ⟨step h, step ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have classEq (j) (a : (P.Q j).G) (ha : a ∈ D j) :
      C j = {t | t ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) (P.iota j a) t} := by
    let s := (P.Q j).cs
    obtain ⟨u,_,hu⟩ := (isComp_bot_iff s (P.Q j).irr _).mpr rfl
    have conn (b : (P.Q j).G) (hb : b ∈ D j) : Relation.EqvGen (linked s ⊥) u b :=
      (show b ∈ {c | c ∈ reflsOf s ⊥ ∧ Relation.EqvGen (linked s ⊥) u c} from hu ▸ hb).2
    have transConn {p q : (P.Q j).G} (e : Relation.EqvGen (linked s ⊥) p q) :
        Relation.EqvGen (linked cs ⊥) (P.iota j p) (P.iota j q) := by
      induction e with
      | rel x y h =>
        refine .rel _ _ ⟨mapsRefl _ _ h.1,mapsRefl _ _ h.2.1,?_⟩
        rw [← map_mul, ← map_mul]
        exact (iInj j).ne h.2.2
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨mapsRefl _ _ hb, transConn (.trans _ _ _ (.symm _ _ (conn a ha)) (conn b hb))⟩
    · intro h
      exact (chainMem _ h.2).mp ⟨a,ha,rfl⟩
  have representative (j : Fin P.r) : ∃ b : (P.Q j).B, (P.Q j).cs.simple b ∈ D j :=
    ⟨(P.Q j).irr.1.some, (P.Q j).cs.isReflection_simple _, bot_le⟩
  have component (j) : IsComp cs ⊥ (C j) := by
    obtain ⟨b,hb⟩ := representative j
    exact ⟨_, mapsRefl j _ hb, classEq j _ hb⟩
  have allComp (S : Set W) : IsComp cs ⊥ S ↔ S ∈ Finset.univ.image C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨j,a,ha,rfl⟩ := reflectBlock t ht.1
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,classEq j a ⟨ha,bot_le⟩⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact component j
  have injC : Function.Injective C := by
    intro j k eq
    by_contra ne
    obtain ⟨b,hb⟩ := representative j
    obtain ⟨a,_,ea⟩ := (show P.iota j ((P.Q j).cs.simple b) ∈ C k from eq ▸ ⟨_,hb,rfl⟩)
    rw [← atomEq, ← atomEq] at ea
    have ec := congrFun (groupMap.injective ea) j
    rw [atOther _ _ ne, atSelf] at ec
    have el := congrArg (P.Q j).cs.length ec
    simp only [CoxeterSystem.length_one,CoxeterSystem.length_simple] at el
    exact Nat.zero_ne_one el
  let lift (j : Fin P.r) (A : Submodule ℝ ((P.Q j).B →₀ ℝ)) := A.comap (q j)

  have factor (j : Fin P.r) : coxNumC cs (C j) = (P2L2.hC (P.Q j).chi : ℚ) ∧
      dimXC cs (C j) X = Module.finrank ℝ (Z j) := by as_aux_lemma =>
    have surj : Function.Surjective (q j) := fun y => ⟨E j y,qE j y⟩
    let d := Module.finrank ℝ (LinearMap.ker (q j))
    have size : Fintype.card B = Fintype.card (P.Q j).B + d := by
      have h := (q j).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_finsupp_self, Module.finrank_finsupp_self] at h
      exact h.symm
    have rank (A) : Module.finrank ℝ (lift j A) = Module.finrank ℝ A + d := by
      let p := lift j A
      let f := (q j).domRestrict p
      have hr : LinearMap.range f = A := (LinearMap.range_domRestrict p (q j)).trans (Submodule.map_comap_eq_of_surjective surj A)
      have hk : (LinearMap.ker f).map p.subtype = LinearMap.ker (q j) := by
        rw [show LinearMap.ker f = (LinearMap.ker (q j)).comap p.subtype from rfl,
          Submodule.map_comap_subtype, inf_of_le_right (LinearMap.ker_le_comap _)]
      have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥p) (V₂ := (P.Q j).B →₀ ℝ) f
      rw [hr, ← Submodule.finrank_map_subtype_eq p (LinearMap.ker f), hk] at h
      exact h.symm
    have inter (S : Set (P.Q j).G) : interH cs (P.iota j '' S) = lift j (interH (P.Q j).cs S) := by
      ext x
      change x ∈ interH cs (P.iota j '' S) ↔ q j x ∈ interH (P.Q j).cs S
      simp only [interH, Submodule.mem_iInf, Set.forall_mem_image, liftFix]
    have fixed (a : (P.Q j).G) : X ≤ PRINTBR.fixSp cs (P.iota j a) ↔ Z j ≤ PRINTBR.fixSp (P.Q j).cs a := by
      refine ⟨fun h y hy => ?_, fun h x hx => (liftFix _ _ _).mpr (h ((splitX x).mp hx j))⟩
      simpa only [qE] using (liftFix j a (E j y)).mp (h hy)
    have pc (S : Set (P.Q j).G) : PC cs (P.iota j '' S) X = lift j (PC (P.Q j).cs S (Z j)) := by
      have hs : {t | t ∈ P.iota j '' S ∧ X ≤ PRINTBR.fixSp cs t} =
          P.iota j '' {a | a ∈ S ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a} := by
        ext t
        exact ⟨fun ⟨⟨a,ha,he⟩,ht⟩ => ⟨a,⟨ha,(fixed a).mp (he.symm ▸ ht)⟩,he⟩,
          fun ⟨a,⟨ha,hf⟩,he⟩ => ⟨⟨a,ha,he⟩,he ▸ (fixed a).mpr hf⟩⟩
      rw [PC, hs, inter, PC]

    obtain ⟨hn,hd⟩ := transport_parameters cs (P.Q j).cs (P.iota j) (iInj j) (lift j) d size rank inter X (Z j) pc (D j)
    exact ⟨hn.trans (coxNumC_all_reflections _ (P.Q j).irr (P.Q j).chi),
      hd.trans (dimXC_all_reflections _ (P.Q j).chi (flatZ j))⟩
  rw [kin]
  unfold componentMoment
  rw [if_pos bot_le]
  unfold componentWeight
  rw [finprod_cond_eq_prod_of_cond_iff _ (fun {S} _ => allComp S), Finset.prod_image injC.injOn]
  apply Finset.prod_congr rfl
  intro j _
  change intervalMark (P.Q j).cs (c j) (Z j) = (1 + coxNumC cs (C j)) ^ dimXC cs (C j) X
  rw [(factor j).1, (factor j).2]
  exact factorMark (P.Q j).cs (P.Q j).chi (P.Q j).irr
    (Fintype.card_le_of_injective _ (blocks.e_inj j)) _ (flatZ j)

private theorem sum_over_embedding {A D : Type} [Fintype A] [Fintype D] (φ : A → D)
    (hφ : Function.Injective φ) (f : D → ℚ) (outside : ∀ b ∉ Set.range φ, f b = 0) :
    ∑ b, f b = ∑ a, f (φ a) := by
  classical
  calc _ = ∑ b ∈ Finset.univ.image φ, f b := by
             symm; apply Finset.sum_subset (Finset.subset_univ _)
             intro b _ hb
             apply outside b
             rintro ⟨a,rfl⟩
             exact hb (Finset.mem_image_of_mem φ (Finset.mem_univ a))
       _ = _ := Finset.sum_image hφ.injOn

private theorem pointwise_sum (F : FlatSpace) :
    (P2T1.cardWX cs F : ℚ) = ∑ g : W, if F ≤ fixSp cs g then 1 else 0 := by
  rw [cardWX_sum]
  apply Finset.sum_congr rfl; intro g _
  have he : (∀ x ∈ F, HXPRINTBR.sg cs g x = x) ↔ F ≤ fixSp cs g :=
    ⟨fun h _ hx => HXPRINTBR.mem_fix.mpr (h _ hx), fun h _ hx => HXPRINTBR.mem_fix.mp (h hx)⟩
  simp only [he]

private theorem weight_under_embedding
    {K H : Type} [Fintype K] [Group H] [Fintype H] {D : CoxeterMatrix K}
    (small : CoxeterSystem D H) (φ : H →* W) (hφ : Function.Injective φ)
    (base X : FlatSpace) (Z : Submodule ℝ (K →₀ ℝ))
    (img : ∀ t, t ∈ reflsOf cs base ↔ ∃ a : H, small.IsReflection a ∧ φ a = t)
    (factor : ∀ C : Set H, coxNumC cs (φ '' C) = coxNumC small C ∧
      dimXC cs (φ '' C) X = dimXC small C Z) :
    componentWeight cs base X (fun C => 1 + coxNumC cs C) =
      componentWeight small ⊥ Z (fun C => 1 + coxNumC small C) := by
  classical
  let imageC (C : Set H) := φ '' C
  have imgInj : Function.Injective imageC := Set.image_injective.mpr hφ
  have reflMap (a : H) : a ∈ reflsOf small ⊥ ↔ φ a ∈ reflsOf cs base := by
    rw [img]
    exact ⟨fun h => ⟨a, h.1, rfl⟩, fun ⟨b,hb,he⟩ => ⟨hφ he ▸ hb, bot_le⟩⟩
  have linkedMap (a b : H) : linked small ⊥ a b ↔ linked cs base (φ a) (φ b) := by
    simp only [linked, ← reflMap, ← map_mul, hφ.ne_iff]
  have classMap (a b : H) : Relation.EqvGen (linked small ⊥) a b ↔
      Relation.EqvGen (linked cs base) (φ a) (φ b) := by as_aux_lemma =>
    constructor
    · intro h
      induction h with
      | rel _ _ hh => exact .rel _ _ ((linkedMap _ _).mp hh)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
    · have pull {x y : W} (h : Relation.EqvGen (linked cs base) x y) :
          (x ∈ Set.range φ ↔ y ∈ Set.range φ) ∧
          ∀ a b : H, φ a = x → φ b = y → Relation.EqvGen (linked small ⊥) a b := by
        induction h with
        | rel x y hh =>
          obtain ⟨p,_,hp⟩ := (img x).mp hh.1
          obtain ⟨q,_,hq⟩ := (img y).mp hh.2.1
          exact ⟨⟨fun _ => ⟨q,hq⟩, fun _ => ⟨p,hp⟩⟩,
            fun a b ha hb => .rel _ _ ((linkedMap _ _).mpr (ha.symm ▸ hb.symm ▸ hh))⟩
        | refl x => exact ⟨Iff.rfl, fun a b ha hb => hφ (ha.trans hb.symm) ▸ Relation.EqvGen.refl _⟩
        | symm _ _ _ ih => exact ⟨ih.1.symm, fun a b ha hb => .symm _ _ (ih.2 b a hb ha)⟩
        | trans _ y _ _ _ ih ij =>
          refine ⟨ih.1.trans ij.1, fun a b ha hb => ?_⟩
          obtain ⟨m,hm⟩ := ih.1.mp ⟨a,ha⟩
          exact .trans _ _ _ (ih.2 a m ha hm) (ij.2 m b hm hb)
      exact fun h => (pull h).2 a b rfl rfl
  have cluster (a : H) : imageC {b | b ∈ reflsOf small ⊥ ∧
        Relation.EqvGen (linked small ⊥) a b} =
      {t | t ∈ reflsOf cs base ∧ Relation.EqvGen (linked cs base) (φ a) t} := by
    ext t
    constructor
    · rintro ⟨b,⟨hb,he⟩,rfl⟩
      exact ⟨(reflMap b).mp hb, (classMap a b).mp he⟩
    · rintro ⟨ht,he⟩
      obtain ⟨b,hb,rfl⟩ := (img t).mp ht
      exact ⟨b, ⟨⟨hb,bot_le⟩, (classMap a b).mpr he⟩, rfl⟩
  have components (C : Set W) : IsComp cs base C ↔
      ∃ D : Set H, IsComp small ⊥ D ∧ imageC D = C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (img t).mp ht
      exact ⟨_, ⟨a,⟨ha,bot_le⟩,rfl⟩, cluster a⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨φ a, (reflMap a).mp ha, cluster a⟩

  let S := Finset.univ.filter (IsComp small ⊥)
  have eq (C) : IsComp cs base C ↔ C ∈ S.image imageC := by simpa [S] using components C
  unfold componentWeight
  rw [finprod_cond_eq_prod_of_cond_iff _ (fun {C} _ => eq C),
      finprod_cond_eq_prod_of_cond_iff _ (fun {C} _ => (show IsComp small ⊥ C ↔ C ∈ S by simp [S])),
      Finset.prod_image imgInj.injOn]
  apply Finset.prod_congr rfl; intro C _
  change (1 + coxNumC cs (φ '' C)) ^ dimXC cs (φ '' C) X = _
  rw [(factor C).1, (factor C).2]

set_option maxHeartbeats 1500000 in
private theorem embedding_evaluation
    {K H : Type} [Fintype K] [Group H] [Fintype H] {D : CoxeterMatrix K}
    (small : CoxeterSystem D H) (χ' : F16.Bicolouring small) (φ : H →* W)
    (hφ : Function.Injective φ) (J : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hJ : Function.Injective J)
    (base : FlatSpace) (fixes : ∀ a : H, base ≤ fixSp cs (φ a))
    (onto : ∀ w : W, base ≤ fixSp cs w → w ∈ Set.range φ)
    (repr : ∀ a y, HXPRINTBR.sg cs (φ a) (J y) = J (HXPRINTBR.sg small a y))
    (refl : ∀ a, cs.IsReflection (φ a) ↔ small.IsReflection a)
    (decomp : ∀ x, ∃ b ∈ base, ∃ y, x = b + J y)
    (axis : ∀ y, J y ∈ base → y = 0)
    (smaller : ∀ Z, P2T1.IsFlat small Z → intervalMark small (coxC χ') Z = componentMoment small ⊥ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    (∑ u : H, ∑ p : H, if absOrd small u (coxC χ') ∧ translate cs (φ p) (fixSp cs (φ u)) ≤ X
      then (1:ℚ) / P2T1.cardWX cs (fixSp cs (φ u)) else 0) = componentMoment cs base X := by
  classical
  have move (p u : H) : translate cs (φ p) (fixSp cs (φ u)) = fixSp cs (φ (p*u*p⁻¹)) := by
    rw [conjugate_fix, map_mul, map_mul, map_inv]
  by_cases hbase : base ≤ X
  swap
  · rw [componentMoment, if_neg hbase]
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro p _
    exact if_neg (fun h => hbase ((fixes (p*u*p⁻¹)).trans ((move p u) ▸ h.2)))
  let Z := X.comap J
  let lift (A : Submodule ℝ (K →₀ ℝ)) := base ⊔ A.map J
  have lm (A) (b) (hb : b ∈ base) (y) : b + J y ∈ lift A ↔ y ∈ A := by
    constructor
    · intro hx
      obtain ⟨w,hw,_,⟨z,hz,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
      have e : J (y-z) = w-b := by rw [map_sub]; linear_combination (norm := abel) -he
      have hzero := axis (y-z) (e ▸ base.sub_mem hw hb)
      exact sub_eq_zero.mp hzero ▸ hz
    · intro hy
      exact Submodule.mem_sup.mpr ⟨b,hb,J y,⟨y,hy,rfl⟩,rfl⟩
  have ord (A D) : lift A ≤ lift D ↔ A ≤ D := by
    constructor
    · intro h y hy
      exact (lm D 0 base.zero_mem y).mp (h ((lm A 0 base.zero_mem y).mpr hy))
    · intro h
      exact sup_le_sup_left (Submodule.map_mono h) _
  have liftInj : Function.Injective lift := fun A D e =>
    le_antisymm ((ord _ _).mp e.le) ((ord _ _).mp e.ge)
  have liftX : X = lift Z := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [lm _ _ hb]
    change b + J y ∈ X ↔ J y ∈ X
    exact ⟨fun h => by simpa using X.sub_mem h (hbase hb), fun h => X.add_mem (hbase hb) h⟩
  have fixLift (a : H) : fixSp cs (φ a) = lift (fixSp small a) := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [lm _ _ hb, HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, map_add,
      HXPRINTBR.mem_fix.mp (fixes a hb), repr, add_right_inj, hJ.eq_iff]
  have img (t : W) : t ∈ reflsOf cs base ↔ ∃ a : H, small.IsReflection a ∧ φ a = t := by
    constructor
    · rintro ⟨hr,hb⟩
      obtain ⟨a,rfl⟩ := onto t hb
      exact ⟨a,(refl a).mp hr,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(refl a).mpr ha, fixes a⟩
  have flatZ : P2T1.IsFlat small Z := by as_aux_lemma =>
    obtain ⟨A,hA,hXA⟩ := hX
    have each (t) (ht : t ∈ A) : t ∈ reflsOf cs base :=
      ⟨hA t ht, hbase.trans (hXA ▸ iInf_le_of_le t (iInf_le _ ht))⟩
    let S := Finset.univ.filter (fun a : H => φ a ∈ A)
    refine ⟨S, fun a ha => (refl a).mp (hA _ (Finset.mem_filter.mp ha).2), ?_⟩
    apply liftInj
    rw [← liftX]
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [hXA,lm _ _ hb]
    simp only [Submodule.mem_iInf]
    refine ⟨fun h a ha => (lm _ _ hb _).mp ((fixLift a) ▸ h (φ a) (Finset.mem_filter.mp ha).2), ?_⟩
    intro h t ht
    obtain ⟨a,_,rfl⟩ := (img t).mp (each t ht)
    rw [fixLift, lm _ _ hb]
    exact h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have wx (a : H) : (P2T1.cardWX cs (fixSp cs (φ a)) : ℚ) = P2T1.cardWX small (fixSp small a) := by
    rw [pointwise_sum, pointwise_sum]
    rw [sum_over_embedding φ hφ _ (by
      intro w hw
      exact if_neg (fun h => hw (onto w ((fixes a).trans h))))]
    exact Finset.sum_congr rfl (fun w _ => by simp only [fixLift, ord])
  have count : (∑ u : H, ∑ p : H, if absOrd small u (coxC χ') ∧ translate cs (φ p) (fixSp cs (φ u)) ≤ X
      then (1:ℚ) / P2T1.cardWX cs (fixSp cs (φ u)) else 0) = intervalMark small (coxC χ') Z := by
    rw [double_mark]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro p _
    rw [move, conjugate_fix, wx, fixLift, liftX, ord]
  let d := Module.finrank ℝ base
  have rank (A) : Module.finrank ℝ (lift A) = Module.finrank ℝ A + d := by
    have disj : Disjoint base (A.map J) := by
      rw [Submodule.disjoint_def]
      rintro _ hb ⟨y,_,rfl⟩
      rw [axis y hb, map_zero]
    have e := Submodule.finrank_sup_add_finrank_inf_eq base (A.map J)
    rw [disj.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective J hJ A).finrank_eq] at e
    exact e.trans (Nat.add_comm ..)
  have size : Fintype.card B = Fintype.card K + d := by
    have top : lift ⊤ = ⊤ := top_unique (by
      intro x _
      obtain ⟨b,hb,y,rfl⟩ := decomp x
      exact (lm _ _ hb _).mpr Submodule.mem_top)
    have hh := rank (⊤ : Submodule ℝ (K →₀ ℝ))
    rw [top] at hh
    simpa only [finrank_top, Module.finrank_finsupp_self] using hh
  have inter (A : Set H) : interH cs (φ '' A) = lift (interH small A) := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    simp only [interH, lm _ _ hb, Submodule.mem_iInf, Set.forall_mem_image, fixLift, lm _ _ hb]
  have pc (A : Set H) : PC cs (φ '' A) X = lift (PC small A Z) := by
    have hs : {t | t ∈ φ '' A ∧ X ≤ fixSp cs t} = φ '' {a | a ∈ A ∧ Z ≤ fixSp small a} := by
      ext t
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,ht⟩
        exact ⟨a,⟨ha,(ord _ _).mp (by rwa [← liftX, ← fixLift])⟩,rfl⟩
      · rintro ⟨a,⟨ha,hf⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩, by rw [fixLift,liftX,ord]; exact hf⟩
    rw [PC, hs, inter, PC]
  rw [count, smaller Z flatZ, componentMoment, componentMoment, if_pos bot_le, if_pos hbase]
  exact (weight_under_embedding cs small φ hφ base X Z img
    (transport_parameters cs small φ hφ lift d size rank inter X Z pc)).symm

private theorem average_right {H : Type} [Fintype H] [Nonempty H] (r : H → W) (f : W → ℚ) :
    (∑ g : W, f g) = ∑ g : W, (∑ p : H, f (g*r p)) / (Fintype.card H : ℚ) := by
  classical
  rw [← Finset.sum_div, eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H))), Finset.sum_comm]
  have eq (p : H) : ∑ g : W, f (g*r p) = ∑ g : W, f g := Equiv.sum_comp (Equiv.mulRight (r p)) f
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 1600000 in
theorem standard_interval_mark [DecidableEq B] (K : Finset B)
    (χ' : F16.Bicolouring (F13.Para.paraSystem cs (K : Set B))) (z : W)
    (smaller : ∀ Z, P2T1.IsFlat (F13.Para.paraSystem cs (K : Set B)) Z →
      intervalMark (F13.Para.paraSystem cs (K : Set B)) (coxC χ') Z =
        componentMoment (F13.Para.paraSystem cs (K : Set B)) ⊥ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    let v := z * ((coxC χ' : F13.parabolic cs (K : Set B)) : W) * z⁻¹
    intervalMark cs v X = ∑ g : W,
      componentMoment cs (translate cs g (fixSp cs v)) X / P2T1.cardWX cs (fixSp cs v) := by
  classical
  let H := F13.parabolic cs (K : Set B)
  let small := F13.Para.paraSystem cs (K : Set B)
  let c : H := coxC χ'
  let E := F13.Para.embed (K : Set B)
  let Y := fixSp cs (c:W)
  let σ := HXPRINTBR.sg cs
  have hE : Function.Injective E := F13.Para.embed_injective _
  have act (u : H) (y) : σ (u:W) (E y) = E (HXPRINTBR.sg small u y) :=
    F49.BaseApi.transport_apply cs small Subtype.val (fun _ _ => rfl) H.subtype
      (F13.Para.paraSystem_simple cs _) u y
  have ord0 (u b : H) : absOrd cs (u:W) (b:W) ↔ absOrd small u b := by
    change absOrd cs (H.subtype u) (H.subtype b) ↔ _
    have len0 (a : H) : reflLen cs (H.subtype a) = reflLen small a := length_in_parabolic cs _ a
    simp only [absOrd, ← map_inv, ← map_mul, len0]
  have gen (i : B) (hi : i ∈ K) : Y ≤ fixSp cs (cs.simple i) := by
    let j : (K : Set B) := ⟨i,hi⟩
    have he : ((small.simple j : H) : W) = cs.simple i := F13.Para.paraSystem_simple cs _ j
    rw [← he]
    exact fix_antitone cs ((ord0 _ _).mpr ((F48.Ncc.ncc small χ').2 _ (small.isReflection_simple j)))
  have word (L : List B) (hl : ∀ i ∈ L, i ∈ K) : Y ≤ fixSp cs (cs.wordProd L) := by
    induction L with
    | nil => intro x _; exact HXPRINTBR.fix_one cs x
    | cons i L ih =>
      have hs := gen i (hl i List.mem_cons_self)
      have ht := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      intro x hx
      apply HXPRINTBR.mem_fix.mpr
      rw [CoxeterSystem.wordProd_cons, HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (ht hx), HXPRINTBR.mem_fix.mp (hs hx)]
  obtain ⟨ω,hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have crit (w : W) : (∀ i ∈ (K : Set B)ᶜ, F9.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i) ↔ w ∈ H := by
    change (∀ i ∈ (K : Set B)ᶜ, F9.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i) ↔ w ∈ F9.parabolic cs (K : Set B)
    simpa only [compl_compl] using F9.Glue.fixer_fundamentalWeights cs hω (K : Set B)ᶜ w
  have par (w : W) : w ∈ H ↔ Y ≤ fixSp cs w := by
    constructor
    · intro hw
      obtain ⟨L,hL,rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw
      exact word L hL
    · intro h
      apply (crit w).mp
      intro i hi
      exact HXPRINTBR.mem_fix.mp (h (HXPRINTBR.mem_fix.mpr ((crit c).mpr c.2 i hi)))
  have axis0 (y) (hy : E y ∈ Y) : y = 0 := by
    have e : y ∈ fixSp small c := HXPRINTBR.mem_fix.mpr (hE ((act c y).symm.trans (HXPRINTBR.mem_fix.mp hy)))
    rw [HXPRINTBR.fix_c_bot small χ'] at e
    exact e
  have allVec (x : B →₀ ℝ) : ∃ b ∈ Y, ∃ y, x = b + E y := by
    have disj : Disjoint Y (LinearMap.range E) := by
      rw [Submodule.disjoint_def]
      rintro _ hb ⟨y,rfl⟩
      rw [axis0 y hb, map_zero]
    have top : Y ⊔ LinearMap.range E = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have d := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.range E)
      have hd : reflLen cs (c:W) + Module.finrank ℝ Y = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
      have hc : reflLen cs (c:W) = Fintype.card (K:Set B) := (length_in_parabolic cs _ c).trans
        (show reflLen small c = Fintype.card (K:Set B) from F48.Ncc.reflLength_cox small χ')
      rw [disj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hE, Module.finrank_finsupp_self] at d
      rw [Module.finrank_finsupp_self]
      omega
    obtain ⟨b,hb,_,⟨y,rfl⟩,e⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ LinearMap.range E from top ▸ Submodule.mem_top)
    exact ⟨b,hb,y,e.symm⟩
  let φ (s : W) : H →* W := (MulAut.conj s).toMonoidHom.comp H.subtype
  let J (s : W) := (σ s).comp E
  let base (s : W) := translate cs s Y
  have φinj (s : W) : Function.Injective (φ s) := (MulAut.conj s).injective.comp Subtype.val_injective
  have Jinj (s : W) : Function.Injective (J s) := (Function.LeftInverse.injective (HXPRINTBR.sg_inv_sg cs s)).comp hE
  have tr (s : W) (a : H) : fixSp cs (φ s a) = translate cs s (fixSp cs (a:W)) :=
    (conjugate_fix cs s _).symm
  have fbase (s : W) (a : H) : base s ≤ fixSp cs (φ s a) := by
    rw [tr]; exact Submodule.map_mono ((par _).mp a.2)
  have onto (s w : W) (h : base s ≤ fixSp cs w) : w ∈ Set.range (φ s) := by
    let p := s⁻¹*w*s
    have eq : s*p*s⁻¹ = w := by dsimp [p]; group
    have hp : p ∈ H := (par p).mpr (by
      intro x hx
      have hh := h (show σ s x ∈ base s from Submodule.mem_map_of_mem hx)
      rw [← eq] at hh
      simpa only [σ, HXPRINTBR.sg_inv_sg] using (conj_fix_mem cs s p (σ s x)).mp hh)
    exact ⟨⟨p,hp⟩,eq⟩
  have repr (s : W) (a : H) (y) : σ (φ s a) (J s y) = J s (HXPRINTBR.sg small a y) := by
    change HXPRINTBR.sg cs (s*(a:W)*s⁻¹) (HXPRINTBR.sg cs s (E y)) = σ s (E (HXPRINTBR.sg small a y))
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul]
    exact congrArg (σ s) (act a y)
  have length (s : W) (a : H) : reflLen cs (φ s a) = reflLen small a :=
    (HXPRINTBR.reflLen_conj cs s (a:W)).trans (length_in_parabolic cs _ a)
  have reflLen1 {I G : Type} [Group G] {N : CoxeterMatrix I} (S : CoxeterSystem N G) (w : G) :
      S.IsReflection w ↔ reflLen S w = 1 := by
    refine ⟨F48.RlApi.reflLength_of_isReflection S, fun hw => ?_⟩
    obtain ⟨l, hl, h, hep⟩ := F48.RlApi.exists_list_reflLength S w
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hl.trans hw)
    simpa only [← hep, List.prod_singleton] using h a List.mem_cons_self
  have refl (s : W) (a : H) : cs.IsReflection (φ s a) ↔ small.IsReflection a := by
    rw [reflLen1, reflLen1, length]
  have ord (s : W) (a b : H) : absOrd cs (φ s a) (φ s b) ↔ absOrd small a b := by
    simp only [absOrd, ← map_inv, ← map_mul, length]
  have decomp (s : W) (x : B →₀ ℝ) : ∃ b ∈ base s, ∃ y, x = b + J s y := by
    obtain ⟨b,hb,y,e⟩ := allVec (σ s⁻¹ x)
    exact ⟨σ s b, Submodule.mem_map_of_mem hb, y, by
      simpa only [J, LinearMap.comp_apply, σ, HXPRINTBR.sg_sg_inv, map_add] using congrArg (σ s) e⟩
  have axis (s : W) (y) (h : J s y ∈ base s) : y = 0 := by
    apply axis0
    simpa only [J, LinearMap.comp_apply, σ, HXPRINTBR.sg_inv_sg] using (mem_translate_iff cs s _ Y).mp h
  have wx (s : W) (u : H) : (P2T1.cardWX cs (fixSp cs (φ s u)) : ℚ) = P2T1.cardWX cs (fixSp cs (u:W)) := by
    rw [tr, cardWX_translate]
  let f (u : H) (g : W) : ℚ := if absOrd small u c ∧ translate cs g (fixSp cs (u:W)) ≤ X
      then 1 / P2T1.cardWX cs (fixSp cs (u:W)) else 0
  have evaluate (s : W) : (∑ u : H, ∑ a : H, f u (s*(a:W))) = componentMoment cs (base s) X := by
    rw [← embedding_evaluation cs small χ' (φ s) (φinj s) (J s) (Jinj s) (base s) (fbase s) (onto s)
      (repr s) (refl s) (decomp s) (axis s) smaller X hX]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a _
    have e : φ s a * s = s*(a:W) := by change (s*(a:W)*s⁻¹)*s = _; group
    rw [wx, tr, ← translate_mul, e]
  have cFix : fixSp cs (φ z c) = base z := tr z c
  have denom : (P2T1.cardWX cs (fixSp cs (φ z c)) : ℚ) = Fintype.card H := by
    rw [cFix, pointwise_sum]
    rw [sum_over_embedding (φ z) (φinj z) _ (by
      intro w hw
      exact if_neg (fun h => hw (onto z w h)))]
    simp only [ite_eq_left (fbase z _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have left : intervalMark cs (φ z c) X = ∑ u : H, ∑ g : W, f u (g*z) := by
    rw [double_mark, sum_over_embedding (φ z) (φinj z) _ (by
      intro w hw
      apply Finset.sum_eq_zero
      intro g _
      exact if_neg (fun ⟨ho,_⟩ => hw (onto z w (cFix ▸ fix_antitone cs ho)))) ]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro g _
    rw [ord, wx, tr, ← translate_mul]
  change intervalMark cs (φ z c) X = _
  have rs (g : W) : translate cs g (fixSp cs (φ z c)) = base (g*z) := by rw [tr, ← translate_mul]
  calc _ = ∑ u : H, ∑ s : W, f u s := by
             rw [left]; exact Finset.sum_congr rfl (fun u _ => Equiv.sum_comp (Equiv.mulRight z) (f u))
       _ = ∑ u : H, ∑ s : W, (∑ p : H, f u (s*(p:W))) / (Fintype.card H : ℚ) :=
             Finset.sum_congr rfl (fun u _ => average_right (fun p : H => (p:W)) (f u))
       _ = ∑ s : W, (∑ u : H, ∑ p : H, f u (s*(p:W))) / (Fintype.card H : ℚ) := by
             rw [Finset.sum_comm]; simp_rw [Finset.sum_div]
       _ = ∑ s : W, componentMoment cs (base s) X / (Fintype.card H : ℚ) := by simp_rw [evaluate]
       _ = ∑ g : W, componentMoment cs (translate cs g (fixSp cs (φ z c))) X / P2T1.cardWX cs (fixSp cs (φ z c)) := by
             simp_rw [denom,rs]
             exact (Equiv.sum_comp (Equiv.mulRight z) (fun s => componentMoment cs (base s) X / (Fintype.card H : ℚ))).symm

/-- The one-step comparison on proper principal intervals suffices for all
chain lengths. Only the original-system, smaller-dimension case of induction
is needed to propagate the comparison. -/
theorem chainSplit_of_interval_counts [DecidableEq B] [DecidableEq W]
    (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat)
    (hX : 0 < Module.finrank ℝ X.1)
    (intervals : ∀ v : P2L2.NCt χ, 0 < Module.finrank ℝ (fixSp cs v.val) →
      Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X.1 →
      (lowerCount cs χ X.1 v : ℚ) * stabilizerIndex cs X.1 =
        ∑ Y : Flat, if P2L2.SameType cs Y.1 (fixSp cs v.val)
          then stabilizerIndex cs Y.1 * flatStep cs μ Y X else 0)
    (a : ℕ)
    (smaller : ∀ Y : Flat, Module.finrank ℝ Y.1 < Module.finrank ℝ X.1 →
      P2T1.Kpos cs χ Y.1 a * P2T1.cardN cs Y.1 =
        P2T1.chiX cs μ Y.1 ((a : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs Y.1) :
    let D (n : ℕ) := P2T1.Kpos cs χ X.1 n * P2T1.cardN cs X.1 -
      P2T1.chiX cs μ X.1 ((n : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X.1
    D (a + 1) = D a + D 1 := by
  classical
  let t : ℤ := (a : ℤ) * P2L2.hC χ + 1
  let mid (Y : FlatSpace) := 0 < Module.finrank ℝ Y ∧ Module.finrank ℝ Y < Module.finrank ℝ X.1
  let col (v : P2L2.NCt χ) : ℚ := ((P2L2.zeta1 χ ^ a) v (ncTop cs χ) : ℤ)
  let coeff (Y : Flat) := stabilizerIndex cs Y.1 * flatStep cs μ Y X
  have match_dim {Y Z : FlatSpace} (ht : P2L2.SameType cs Y Z) : mid Y ↔ mid Z := by
    simp only [mid, sameType_finrank cs ht]
  have middle : ((P2T1.Kpos cs χ X.1 (a+1) - P2T1.Kpos cs χ X.1 a -
          P2T1.Kpos cs χ X.1 1 : ℤ) : ℚ) * stabilizerIndex cs X.1 =
      (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) - P2T1.chiX cs μ X.1 t -
        P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) := by
    rw [Kpos_strict_middle cs χ X.1 hX a, Int.cast_sum, Finset.sum_mul,
      chi_strict_middle cs χ hirr hμ X hX t]
    calc
      _ = ∑ v : P2L2.NCt χ, ∑ Y : Flat,
          if mid Y.1 ∧ P2L2.SameType cs Y.1 (fixSp cs v.val) then coeff Y * col v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : mid (fixSp cs v.val)
        · rw [if_pos hv, Int.cast_mul, mul_right_comm, intervals v hv.1 hv.2, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro Y _
          by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.val)
          · simp [h, (match_dim h).mpr hv, coeff, col]
          · simp [h]
        · rw [if_neg hv, Int.cast_zero, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro Y _
          exact if_neg (fun h => hv ((match_dim h.2).mp h.1))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Y _
        by_cases hy : mid Y.1
        · rw [if_pos hy, ← normalize_count cs Y.1 (smaller Y hy.2),
            Kpos_column cs χ Y.1 a (ncTop cs χ) rfl, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _
          by_cases ht : P2L2.SameType cs Y.1 (fixSp cs v.val)
          · simp [hy, ht, coeff, col]; ring
          · simp [ht]
        · rw [if_neg hy]
          apply Finset.sum_eq_zero
          intro v _
          exact if_neg (fun h => hy h.1)
  rw [stabilizerIndex, ← mul_div_assoc, div_eq_iff (cardWX_ne_zero cs X.1)] at middle
  have integral :
      (P2T1.Kpos cs χ X.1 (a+1) - P2T1.Kpos cs χ X.1 a - P2T1.Kpos cs χ X.1 1) *
        P2T1.cardN cs X.1 =
      (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) - P2T1.chiX cs μ X.1 t -
        P2T1.chiX cs μ X.1 (1 + P2L2.hC χ)) * P2T1.cardWX cs X.1 := by exact_mod_cast middle
  dsimp only
  have hs : ((a+1 : ℕ) : ℤ) * P2L2.hC χ + 1 = t + P2L2.hC χ := by dsimp [t]; push_cast; ring
  rw [hs]
  simp only [Nat.cast_one, one_mul, add_comm (P2L2.hC χ : ℤ) 1]
  change _ = (P2T1.Kpos cs χ X.1 a * _ - P2T1.chiX cs μ X.1 t * _) + _
  linarith only [integral]

end OneStep

end FlatKernel

end HXP2CSAux

theorem P2CS.unitProof_P2CS : P2CS.UNIT_P2CS := by
  classical
  intro B W _ _ _ _ _ M cs χ hirr hr μ hμ X hflat hk ih
  dsimp only
  intro a ha
  refine HXP2CSAux.FlatKernel.chainSplit_of_interval_counts cs χ hirr hμ ⟨X, hflat⟩
    (by change 0 < Module.finrank ℝ X; omega) ?_ a
    (fun Y hY => ih B W M cs χ hirr μ hμ Y.1 Y.2 (Or.inr ⟨rfl, hY⟩) a ha)
  intro v hpos hlt
  apply HXP2CSAux.FlatKernel.interval_counts_of_marks cs χ hμ ⟨X,hflat⟩ v
  intro F _
  obtain ⟨K,χ',z,hv,hd⟩ := HXP2CSAux.parabolic_endpoint cs χ v
  rw [hv]
  refine HXP2CSAux.FlatKernel.standard_interval_mark cs K χ' z ?_ F.1 F.2
  intro Z hZ
  refine HXP2CSAux.FlatKernel.product_mark (F13.Para.paraSystem cs (K : Set B)) χ' ?_ Z hZ
  intro I G _ _ _ _ _ M' small colouring irreducible rank Z' flatZ'
  refine HXP2CSAux.FlatKernel.full_mark_of_first_count small colouring ?_ Z' flatZ'
  intro ν hν A hA
  have hc : Fintype.card (K : Set B) = K.card := Fintype.card_coe K
  have lower : Fintype.card I < Fintype.card B := by omega
  simpa only [Nat.cast_one, one_mul] using
    ih I G M' small colouring irreducible ν hν A hA (Or.inl lower) 1 (by decide)

namespace P2CSBridge

theorem bridge_reflsOf : @HXP2CSAux.FlatKernel.reflsOf = @P2L1F.reflsOf := rfl

theorem bridge_linked : @HXP2CSAux.FlatKernel.linked = @P2L1F.linked := rfl

theorem bridge_IsComp : @HXP2CSAux.FlatKernel.IsComp = @P2L1F.IsComp := rfl

theorem bridge_interH : @HXP2CSAux.FlatKernel.interH = @P2L1F.interH := rfl

theorem bridge_rankC : @HXP2CSAux.FlatKernel.rankC = @P2L1F.rankC := rfl

theorem bridge_coxNumC : @HXP2CSAux.FlatKernel.coxNumC = @P2L1F.coxNumC := rfl

theorem bridge_PC : @HXP2CSAux.FlatKernel.PC = @P2L1F.PC := rfl

theorem bridge_dimXC : @HXP2CSAux.FlatKernel.dimXC = @P2L1F.dimXC := rfl

theorem bridge_IsCFlat : @HXP2CSAux.FlatKernel.IsCFlat = @P2L1F.IsCFlat := rfl

theorem bridge_Bm : @HXP2CSAux.FlatKernel.Bm = @P2L1F.Bm := rfl

end P2CSBridge
