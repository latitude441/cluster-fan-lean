/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.Printbr

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2INT

/-- The reflection length in `W' = W_Y`, `Y = Fix(v)`: the least `k` such that `x` is a product of `k` reflections of `W`
that fix `Fix(v)` pointwise. -/
noncomputable def reflLenY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v x : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧
    (∀ t ∈ l, cs.IsReflection t ∧ PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs t) ∧ l.prod = x}

/-- The absolute order of `W' = W_Fix(v)`: `ℓ'(u) + ℓ'(u⁻¹ w) = ℓ'(w)`. -/
def absOrdY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v u w : W) : Prop :=
  reflLenY cs v u + reflLenY cs v (u⁻¹ * w) = reflLenY cs v w

def INTAB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (v : W), v ∈ PRINTBR.NC cs χ →
    (∀ x : W, PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs x → reflLenY cs v x = PRINTBR.reflLen cs x) ∧
    (∀ u : W, PRINTBR.absOrd cs u v → PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs u) ∧
    (∀ u : W, PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs u → (PRINTBR.absOrd cs u v ↔ absOrdY cs v u v))

def UNIT_P2INT : Prop := INTAB

end P2INT

namespace HXP2INTAux

open PRINTBR

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- If two elements fix a subspace pointwise, so does their left quotient. -/
theorem le_fixSp_inv_mul {Y : Submodule ℝ (B →₀ ℝ)} {u w : W}
    (hu : Y ≤ fixSp cs u) (hw : Y ≤ fixSp cs w) : Y ≤ fixSp cs (u⁻¹ * w) := by
  intro z hz
  apply HXPRINTBR.mem_fix.mpr
  rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (hw hz)]
  simpa only [HXPRINTBR.mem_fix.mp (hu hz)] using HXPRINTBR.sg_inv_sg cs u z

variable [Fintype B] [Finite W]

/-- Carter's dimension formula forces the fixed space of a length-additive product
to be the intersection of the two fixed spaces. The lower bound alone suffices. -/
theorem fixSp_mul_eq_inf_of_reflLen_add_le (a b : W)
    (h : reflLen cs a + reflLen cs b ≤ reflLen cs (a * b)) :
    fixSp cs (a * b) = fixSp cs a ⊓ fixSp cs b := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    apply HXPRINTBR.mem_fix.mpr
    rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hz.2, HXPRINTBR.mem_fix.mp hz.1]
  · have carter (w : W) : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs w
    have ha := carter a
    have hb := carter b
    have hab := carter (a * b)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs a) (fixSp cs b)
    have hsup : Module.finrank ℝ (fixSp cs a ⊔ fixSp cs b : Submodule ℝ (B →₀ ℝ)) ≤
        Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using (fixSp cs a ⊔ fixSp cs b).finrank_le
    omega

/-- Below `v`, the fixed spaces of an element and its complement intersect in `Fix(v)`. -/
theorem fixSp_eq_inf_of_absOrd {u v : W} (h : absOrd cs u v) :
    fixSp cs v = fixSp cs u ⊓ fixSp cs (u⁻¹ * v) := by
  have hadd : reflLen cs u + reflLen cs (u⁻¹ * v) ≤ reflLen cs (u * (u⁻¹ * v)) := by
    rw [mul_inv_cancel_left]
    exact le_of_eq h
  simpa only [mul_inv_cancel_left] using fixSp_mul_eq_inf_of_reflLen_add_le cs u (u⁻¹ * v) hadd

/-- A vector is fixed by a reduced reflection product exactly when every factor fixes it. -/
theorem mem_fixSp_prod_iff_of_reduced (l : List W) (href : ∀ t ∈ l, cs.IsReflection t)
    (hlen : reflLen cs l.prod = l.length) (z : B →₀ ℝ) :
    z ∈ fixSp cs l.prod ↔ ∀ t ∈ l, z ∈ fixSp cs t := by
  induction l with
  | nil => simp [HXPRINTBR.fix_one]
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp href
    have hhead : reflLen cs t ≤ 1 :=
      F9.Carter.reflLength_le_length cs [t] (List.forall_mem_singleton.mpr ht) (by simp)
    have htail : reflLen cs l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l hl rfl
    have hprod : reflLen cs (t * l.prod) ≤ reflLen cs l.prod + 1 :=
      F9.Carter.reflLength_mul_le cs ht l.prod
    simp only [List.prod_cons, List.length_cons] at hlen
    have hred : reflLen cs l.prod = l.length := by omega
    have hadd : reflLen cs t + reflLen cs l.prod ≤ reflLen cs (t * l.prod) := by omega
    rw [List.prod_cons, fixSp_mul_eq_inf_of_reflLen_add_le cs t l.prod hadd, Submodule.mem_inf,
      ih hl hred, List.forall_mem_cons]

/-- A pointwise stabilizer contains all factors of an ambient shortest factorization of `x`. -/
theorem exists_reduced_factorization_fixing {v x : W} (hx : fixSp cs v ≤ fixSp cs x) :
    ∃ l : List W, l.length = reflLen cs x ∧
      (∀ t ∈ l, cs.IsReflection t ∧ fixSp cs v ≤ fixSp cs t) ∧ l.prod = x := by
  obtain ⟨l, hlen, href, rfl⟩ := F9.Carter.exists_list_reflLength cs x
  refine ⟨l, hlen, ?_, rfl⟩
  intro t ht
  refine ⟨href t ht, ?_⟩
  intro z hz
  exact (mem_fixSp_prod_iff_of_reduced cs l href hlen.symm z).mp (hx hz) t ht

/-- Restricting the reflecting factors to the stabilizer preserves length there. -/
theorem reflLenY_eq_of_fixSp_le {v x : W} (hx : fixSp cs v ≤ fixSp cs x) :
    P2INT.reflLenY cs v x = reflLen cs x := by
  have hex := exists_reduced_factorization_fixing cs hx
  unfold P2INT.reflLenY
  apply le_antisymm
  · exact Nat.sInf_le hex
  · refine le_csInf ⟨reflLen cs x, hex⟩ ?_
    rintro k ⟨l, rfl, ht, hp⟩
    exact F9.Carter.reflLength_le_length cs l (fun t h => (ht t h).1) hp

/-- The two absolute orders agree for any two elements in the pointwise stabilizer. -/
theorem absOrd_iff_absOrdY_of_fixSp_le {v u w : W}
    (hu : fixSp cs v ≤ fixSp cs u) (hw : fixSp cs v ≤ fixSp cs w) :
    absOrd cs u w ↔ P2INT.absOrdY cs v u w := by
  unfold absOrd P2INT.absOrdY
  rw [reflLenY_eq_of_fixSp_le cs hu, reflLenY_eq_of_fixSp_le cs (le_fixSp_inv_mul cs hu hw),
    reflLenY_eq_of_fixSp_le cs hw]

end HXP2INTAux

theorem P2INT.unitProof_P2INT : P2INT.UNIT_P2INT := by
  intro B W _ _ _ _ M cs _ v _
  refine ⟨fun x hx => HXP2INTAux.reflLenY_eq_of_fixSp_le cs hx, ?_, ?_⟩
  · intro u h
    exact (HXP2INTAux.fixSp_eq_inf_of_absOrd cs h).le.trans inf_le_left
  · intro u hu
    exact HXP2INTAux.absOrd_iff_absOrdY_of_fixSp_le cs hu le_rfl
