/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg3n

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6H34T

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The first display of Theorem B for the types `H₃` and `H₄`: every bicoloured system whose Coxeter matrix is, after a relabelling of the nodes, `H₃` or `H₄`, every element `u`. -/
def UNIT_P6H34T : Prop :=
  ∀ (Q : CoxFactor),
    ((∃ e : Q.B ≃ Fin 3, ∀ i j : Q.B, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) ∨
      (∃ e : Q.B ≃ Fin 4, ∀ i j : Q.B, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))) →
    ∀ u : Q.G, LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) =
      (-1 : ℤ) ^ Fintype.card Q.B * LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u)

end P6H34T

namespace HXP6H34TAux

open Finset F1 F16 F18
set_option Elab.async false
set_option synthInstance.maxSize 1024
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

private abbrev Coeff := ℤ × ℤ
private abbrev Vec (n : ℕ) := Fin n → Coeff
private abbrev Mat (n : ℕ) := Fin n → Vec n

private def cadd (x y : Coeff) : Coeff := (x.1 + y.1, x.2 + y.2)
private def cneg (x : Coeff) : Coeff := (-x.1, -x.2)
private def csub (x y : Coeff) : Coeff := (x.1 - y.1, x.2 - y.2)
private def cmul (x y : Coeff) : Coeff :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private def nonnegative (x : Coeff) : Prop :=
  let d := 2 * x.1 + x.2
  if 0 ≤ d then 0 ≤ x.2 ∨ 5 * x.2 ^ 2 ≤ d ^ 2
  else 0 ≤ x.2 ∧ d ^ 2 ≤ 5 * x.2 ^ 2

private instance (x : Coeff) : Decidable (nonnegative x) := by
  unfold nonnegative
  infer_instance

private def vneg {n : ℕ} (v : Vec n) : Vec n := fun i => cneg (v i)
private def vsub {n : ℕ} (v w : Vec n) : Vec n := fun i => csub (v i) (w i)
private def scale {n : ℕ} (a : Coeff) (v : Vec n) : Vec n := fun i => cmul a (v i)
private def simpleV {n : ℕ} (i : Fin n) : Vec n := fun j => if j = i then (1, 0) else (0, 0)

private def gramTwice {n : ℕ} (i j : Fin n) : Coeff :=
  if i = j then (2, 0)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if max i.val j.val = n - 1 then (0, -1) else (-1, 0)
  else (0, 0)

private def withCoeff {A : Type} : Coeff → (Coeff → A) → A
  | (.ofNat a, .ofNat b), f => f (.ofNat a, .ofNat b)
  | (.ofNat a, .negSucc b), f => f (.ofNat a, .negSucc b)
  | (.negSucc a, .ofNat b), f => f (.negSucc a, .ofNat b)
  | (.negSucc a, .negSucc b), f => f (.negSucc a, .negSucc b)

private theorem withCoeff_eq {A : Type} (z : Coeff) (f : Coeff → A) : withCoeff z f = f z := by
  rcases z with ⟨a, b⟩
  cases a <;> cases b <;> rfl

private def reflect {n : ℕ} (i : Fin n) (v : Vec n) : Vec n :=
  withCoeff (csub (v i) (∑ j : Fin n, cmul (gramTwice i j) (v j))) fun x j =>
    if j = i then x else v j

private theorem reflect_eq {n : ℕ} (i : Fin n) (v : Vec n) :
    reflect i v = vsub v (scale (∑ j : Fin n, cmul (gramTwice i j) (v j)) (simpleV i)) := by
  unfold reflect
  rw [withCoeff_eq]
  funext j
  by_cases h : j = i
  · subst j
    simp [vsub, scale, simpleV, cmul]
  · ext <;> simp [h, vsub, scale, simpleV, cmul, csub]

private def wordMove {n : ℕ} (w : List (Fin n)) (v : Vec n) : Vec n :=
  w.foldr reflect v

private def wordMat {n : ℕ} (w : List (Fin n)) : Mat n :=
  fun j => wordMove w (simpleV j)

private def powerWord {n : ℕ} (w : List (Fin n)) (k : ℕ) : List (Fin n) :=
  (List.replicate k w).flatten

private def move {n : ℕ} (g : Mat n) (v : Vec n) : Vec n :=
  fun i => ∑ j : Fin n, cmul (v j) (g j i)

private def black {n : ℕ} (first : Bool) (i : Fin n) : Bool :=
  if i.val % 2 = 0 then first else !first

private def colourWord (n : ℕ) (first b : Bool) : List (Fin n) :=
  (List.finRange n).filter (fun i => black first i == b)

private def cox {n : ℕ} (first : Bool) (v : Vec n) : Vec n :=
  wordMove (colourWord n first true ++ colourWord n first false) v

private abbrev posSimple {n : ℕ} (first : Bool) (a : Vec n) (b : Bool) : Prop :=
  ∃ i, black first i = b ∧ a = simpleV i

private abbrev negSimple {n : ℕ} (first : Bool) (a : Vec n) (b : Bool) : Prop :=
  ∃ i, black first i = b ∧ a = vneg (simpleV i)

private def rotate {n : ℕ} (first : Bool) (a : Vec n) : Vec n :=
  if posSimple first a false then vneg a
  else if negSimple first a true then vneg a else cox first a

private def reverseRoot {n : ℕ} (first : Bool) (a : Vec n) : Vec n :=
  if negSimple first a false then a
  else if ∃ i, black first i = true ∧ (a = simpleV i ∨ a = vneg (simpleV i)) then vneg a
  else wordMove (colourWord n first true) a

private def rootStep {n : ℕ} (first sr : Bool) (a : Vec n) : Vec n :=
  reverseRoot first (if sr then rotate first a else a)

private def halfCoxeter (n : ℕ) : ℕ := if n = 3 then 5 else 15

private def allRoots (n : ℕ) : Finset (Vec n) :=
  ((univ : Finset (Fin n)) ×ˢ range (2 * halfCoxeter n)).image fun p =>
    (cox true)^[p.2] (simpleV p.1)

private def labels (n : ℕ) : Finset (Vec n) :=
  ((allRoots n).filter fun a => ∀ i, nonnegative (a i)) ∪ univ.image (fun i => vneg (simpleV i))

private def pointTwice {n : ℕ} (first : Bool) (a : Vec n) : Vec n :=
  fun j => ∑ k ∈ range (halfCoxeter n), ((cox first)^[k] a) j

private abbrev compatible {n : ℕ} (first : Bool) (a b : Vec n) : Prop :=
  ∃ k : Fin (halfCoxeter n + 1), ∃ i : Fin n,
    (rotate first)^[k.val] a = vneg (simpleV i) ∧ ((rotate first)^[k.val] b) i = (0, 0)

private def reflection (sr : Bool) : Refl := if sr then .SR else .S

private def localOrbits {A : Type} [DecidableEq A] (T : A → A) (s : Finset A) : Finset (Finset A) :=
  s.powerset.filter fun a => a.Nonempty ∧ a.image T = a ∧
    ∀ t ∈ a.powerset, t.Nonempty → t.image T = t → t = a

private def orbitSum {A : Type} [DecidableEq A] (T : A → A) (Z : Finset (Finset A)) : ℤ :=
  ∑ s ∈ Z, -((-1 : ℤ) ^ (localOrbits T s).card)

private noncomputable def evalC (x : Coeff) : ℝ := x.1 + x.2 * Real.goldenRatio

private theorem eval_add (x y : Coeff) : evalC (cadd x y) = evalC x + evalC y := by
  simp only [evalC, cadd, Int.cast_add]
  ring

private theorem eval_sub (x y : Coeff) : evalC (csub x y) = evalC x - evalC y := by
  simp only [evalC, csub, Int.cast_sub]
  ring

private theorem eval_neg (x : Coeff) : evalC (cneg x) = -evalC x := by
  simp only [evalC, cneg, Int.cast_neg]
  ring

private theorem eval_mul (x y : Coeff) : evalC (cmul x y) = evalC x * evalC y := by
  simp only [evalC, cmul, Int.cast_add, Int.cast_mul]
  linear_combination -((x.2 : ℝ) * (y.2 : ℝ)) * Real.goldenRatio_sq

private theorem eval_inj : Function.Injective evalC := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  change (a : ℝ) + b * Real.goldenRatio = c + d * Real.goldenRatio at h
  by_cases hb : b = d
  · subst d
    have ha : (a : ℝ) = c := by linarith
    exact Prod.ext (by exact_mod_cast ha) rfl
  · exfalso
    have hbd : (b : ℝ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
    have hirr : Irrational (Real.sqrt 5) := by
      simpa using Nat.Prime.irrational_sqrt Nat.prime_five
    apply hirr.ne_rat (((2 : ℚ) * (c - a) - (b - d)) / (b - d))
    push_cast
    apply (eq_div_iff hbd).2
    rw [show Real.goldenRatio = (1 + Real.sqrt 5) / 2 from rfl] at h
    linear_combination 2 * h

private theorem eval_nonnegative (x : Coeff) : 0 ≤ evalC x ↔ nonnegative x := by
  let d : ℤ := 2 * x.1 + x.2
  let z : ℝ := x.2 * Real.sqrt 5
  have hzsq : z ^ 2 = 5 * (x.2 : ℝ) ^ 2 := by
    change ((x.2 : ℝ) * Real.sqrt 5) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), mul_comm]
  have he : 2 * evalC x = (d : ℝ) + z := by
    simp only [evalC, d, z, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [show Real.goldenRatio = (1 + Real.sqrt 5) / 2 from rfl]
    ring
  change 0 ≤ evalC x ↔ if 0 ≤ d then 0 ≤ x.2 ∨ 5 * x.2 ^ 2 ≤ d ^ 2
    else 0 ≤ x.2 ∧ d ^ 2 ≤ 5 * x.2 ^ 2
  by_cases hd : 0 ≤ d <;> by_cases hb : 0 ≤ x.2
  · have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
    have hb' : 0 ≤ (x.2 : ℝ) := by exact_mod_cast hb
    have hz : 0 ≤ z := mul_nonneg hb' (Real.sqrt_nonneg _)
    simp [hd, hb]
    linarith only [he, hd', hz]
  · have hd' : 0 ≤ (d : ℝ) := by exact_mod_cast hd
    have hb' : (x.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
    have hz : 0 ≤ -z := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb' (Real.sqrt_nonneg _))
    have hcmp : 5 * x.2 ^ 2 ≤ d ^ 2 ↔ (-z) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [neg_sq, hzsq]
      exact_mod_cast Iff.rfl
    rw [ite_eq_left hd, or_iff_right hb, hcmp, sq_le_sq₀ hz hd']
    constructor <;> intro h <;> linarith only [he, h]
  · have hd' : (d : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hd))
    have hb' : 0 ≤ (x.2 : ℝ) := by exact_mod_cast hb
    have hz : 0 ≤ z := mul_nonneg hb' (Real.sqrt_nonneg _)
    have hcmp : d ^ 2 ≤ 5 * x.2 ^ 2 ↔ (-(d : ℝ)) ^ 2 ≤ z ^ 2 := by
      rw [neg_sq, hzsq]
      exact_mod_cast Iff.rfl
    rw [ite_eq_right hd, and_iff_right hb, hcmp, sq_le_sq₀ (neg_nonneg.mpr hd') hz]
    constructor <;> intro h <;> linarith only [he, h]
  · have hd' : (d : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hd)
    have hb' : (x.2 : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (lt_of_not_ge hb))
    have hz : z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb' (Real.sqrt_nonneg _)
    simp [hd, hb]
    linarith only [he, hd', hz]

private theorem eval_zero : evalC (0, 0) = 0 := by norm_num [evalC]
private theorem eval_one : evalC (1, 0) = 1 := by norm_num [evalC]

private theorem eval_sum {ι : Type} (s : Finset ι) (v : ι → Coeff) :
    evalC (∑ i ∈ s, v i) = ∑ i ∈ s, evalC (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [sum_empty]
      exact eval_zero
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      exact eval_add _ _

section Representation

variable {n : ℕ} {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
  (e : B ≃ Fin n)

private noncomputable def decode (v : Vec n) : B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => evalC (v (e i))

private theorem decode_apply (v : Vec n) (i : B) : decode e v i = evalC (v (e i)) := rfl

private theorem decode_inj : Function.Injective (decode e) := by
  intro v w h
  funext i
  exact eval_inj (by simpa only [decode_apply, Equiv.apply_symm_apply]
    using DFunLike.congr_fun h (e.symm i))

private theorem decode_simple (i : Fin n) : decode e (simpleV i) = simpleRoot (e.symm i) := by
  ext j
  simp only [decode_apply, simpleV, simpleRoot]
  by_cases h : e j = i
  · have hj : e.symm i = j := e.symm_apply_eq.mpr h.symm
    simp [h, hj, eval_one]
  · have hj : e.symm i ≠ j := fun h' => h (e.eq_symm_apply.mp h'.symm)
    simp [h, hj, eval_zero]

private theorem decode_sub (v w : Vec n) : decode e (vsub v w) = decode e v - decode e w := by
  ext i
  simp only [decode_apply, vsub, eval_sub, Finsupp.sub_apply]

private theorem decode_neg (v : Vec n) : decode e (vneg v) = -decode e v := by
  ext i
  simp only [decode_apply, vneg, eval_neg, Finsupp.neg_apply]

private theorem decode_scale (a : Coeff) (v : Vec n) : decode e (scale a v) = evalC a • decode e v := by
  ext i
  simp only [decode_apply, scale, eval_mul, Finsupp.smul_apply, smul_eq_mul]

private theorem decode_sum {ι : Type} (s : Finset ι) (v : ι → Vec n) :
    decode e (fun j => ∑ i ∈ s, v i j) = ∑ i ∈ s, decode e (v i) := by
  ext j
  simp only [decode_apply, Finsupp.finsetSum_apply, eval_sum]

private theorem decode_decomp (v : Vec n) :
    decode e v = ∑ i : Fin n, evalC (v i) • simpleRoot (e.symm i) := by
  classical
  ext j
  rw [decode_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single (e j)]
  · simp [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]
  · intro i _ hij
    have h : e.symm i ≠ j := fun hj => hij (e.symm_apply_eq.mp hj)
    simp [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, h]
  · simp

private theorem hcos5 : Real.cos (Real.pi / 5) = Real.goldenRatio / 2 := by
  rw [Real.cos_pi_div_five, show Real.goldenRatio = (1 + Real.sqrt 5) / 2 from rfl]
  ring

private theorem gram_h3 (i j : Fin 3) :
    evalC (gramTwice i j) = 2 * -Real.cos (Real.pi / (CoxeterMatrix.H₃ i j : ℝ)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [gramTwice, evalC, CoxeterMatrix.H₃, Matrix.of_apply, Real.cos_pi_div_two,
      Real.cos_pi_div_three, hcos5, -Real.cos_pi_div_five] <;> ring

private theorem gram_h4 (i j : Fin 4) :
    evalC (gramTwice i j) = 2 * -Real.cos (Real.pi / (CoxeterMatrix.H₄ i j : ℝ)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [gramTwice, evalC, CoxeterMatrix.H₄, Matrix.of_apply, Real.cos_pi_div_two,
      Real.cos_pi_div_three, hcos5, -Real.cos_pi_div_five] <;> ring

private theorem decode_reflect (cs : CoxeterSystem M W)
    (hgram : ∀ i j : Fin n, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (M (e.symm i) (e.symm j) : ℝ)))
    (i : Fin n) (v : Vec n) :
    cs.geometricRepresentation (cs.simple (e.symm i)) (decode e v) = decode e (reflect i v) := by
  classical
  rw [Glue.geometricRepresentation_simple_apply, reflect_eq, decode_sub, decode_scale, decode_simple]
  congr 2
  rw [eval_sum]
  simp only [eval_mul, hgram]
  unfold F16.CoxeterMatrix.geometricForm simpleRoot
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp only [decode_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_bijective e e.bijective (by simp) ?_
  intro j _
  simp only [Equiv.symm_apply_apply]
  ring

private theorem decode_word (cs : CoxeterSystem M W)
    (hgram : ∀ i j : Fin n, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (M (e.symm i) (e.symm j) : ℝ)))
    (w : List (Fin n)) (v : Vec n) :
    cs.geometricRepresentation (cs.wordProd (w.map e.symm)) (decode e v) =
      decode e (wordMove w v) := by
  induction w with
  | nil => simp [wordMove, cs.wordProd_nil]
  | cons i w ih =>
      rw [List.map_cons, cs.wordProd_cons, Glue.geometricRepresentation_mul_apply, ih]
      exact decode_reflect e cs hgram i (wordMove w v)

omit [Fintype B] in
private theorem wordProd_power (cs : CoxeterSystem M W) (w : List (Fin n)) (k : ℕ) :
    cs.wordProd ((powerWord w k).map e.symm) = cs.wordProd (w.map e.symm) ^ k := by
  induction k with
  | zero => simp [powerWord]
  | succ k ih =>
      simp only [powerWord, List.replicate_succ, List.flatten_cons, List.map_append,
        cs.wordProd_append, pow_succ']
      exact congrArg (cs.wordProd (w.map e.symm) * ·) ih

private def Represents (cs : CoxeterSystem M W) (u : W) (g : Mat n) : Prop :=
  ∀ i, cs.geometricRepresentation u (simpleRoot (e.symm i)) = decode e (g i)

private theorem represents_word (cs : CoxeterSystem M W)
    (hgram : ∀ i j : Fin n, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (M (e.symm i) (e.symm j) : ℝ))) (w : List (Fin n)) :
    Represents e cs (cs.wordProd (w.map e.symm)) (wordMat w) := by
  intro i
  rw [wordMat, ← decode_simple e i, decode_word e cs hgram]

private theorem represents_move (cs : CoxeterSystem M W) {u : W} {g : Mat n}
    (h : Represents e cs u g) (v : Vec n) :
    cs.geometricRepresentation u (decode e v) = decode e (move g v) := by
  rw [decode_decomp e v, map_sum]
  unfold move
  rw [decode_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, h i]
  exact (decode_scale e _ _).symm

private theorem represents_unique (cs : CoxeterSystem M W) {u v : W} {g : Mat n}
    (hu : Represents e cs u g) (hv : Represents e cs v g) : u = v := by
  apply Glue.geometricRepresentation_injective cs
  apply (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).ext
  intro i
  change cs.geometricRepresentation u (simpleRoot i) = cs.geometricRepresentation v (simpleRoot i)
  simpa only [Equiv.symm_apply_apply] using (hu (e i)).trans (hv (e i)).symm

end Representation

/-- A face of the orbit complex has one vertex per minimal invariant subface
of its union. This calculation uses only the subsets of that union. -/
private theorem orbit_sum_bridge {A V : Type} [DecidableEq A] [LinearOrder V]
    (Y : Finset (Finset V)) (T : V → V) (hY : IsComplex Y)
    (f : A → V) (hf : Function.Injective f) (D : A → A) (Z : Finset (Finset A))
    (hZ : Y.filter (fun s => s.image T = s) = Z.image (Finset.image f))
    (hD : ∀ s ∈ Z, ∀ a ∈ s, T (f a) = f (D a)) :
    LCTRE.rchi (orbitC Y T) = orbitSum D Z := by
  classical
  let L (s : Finset A) := ((atoms Y T).filter fun a => a ⊆ s.image f).map (AtomOf.emb V)
  have hi := Finset.image_injective hf
  have hmem (s : Finset A) (hs : s ∈ Z) : s.image f ∈ Y ∧ (s.image f).image T = s.image f := by
    have h := mem_image_of_mem (Finset.image f) hs
    rw [← hZ] at h
    exact (mem_filter (p := fun s : Finset V => s.image T = s)).mp h
  have hUnion (s : Finset A) (hs : s ∈ Z) : (L s).biUnion AtomOf.val = s.image f :=
    (OrbitApi.biUnion_map_emb _).trans
      (F16.biUnion_atoms_of_invariant _ _ hY _ (hmem s hs).1 (hmem s hs).2)
  have hLift (s : Finset A) (hs : s ∈ Z) : L s ∈ orbitC Y T :=
    OrbitApi.mem_orbitC_iff.mpr ⟨map_subset_map.mpr (filter_subset _ _), hUnion s hs ▸ (hmem s hs).1⟩
  obtain ⟨hU,hiU⟩ := F16.orbitC_faces Y T hY
  have him : Z.image L = orbitC Y T := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr hLift
    · intro a ha
      have hm := mem_image_of_mem (fun a : Finset (AtomOf V) => a.biUnion AtomOf.val) ha
      rw [hU,hZ] at hm
      obtain ⟨s,hs,he⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨s,hs,hiU (hLift s hs) ha ((hUnion s hs).trans he)⟩
  have hiL : Set.InjOn L ↑Z := fun a ha b hb he => hi
    ((hUnion a ha).symm.trans ((congrArg (fun a : Finset (AtomOf V) => a.biUnion AtomOf.val) he).trans
      (hUnion b hb)))
  have hCard (s : Finset A) (hs : s ∈ Z) : (L s).card = (localOrbits D s).card := by
    have hfix (a : Finset A) (ha : a ⊆ s) : (a.image f).image T = a.image f ↔ a.image D = a := by
      have he : (a.image f).image T = (a.image D).image f := by
        rw [image_image, image_image]
        exact image_congr fun v hv => hD s hs v (ha hv)
      rw [he, hi.eq_iff]
    have hy (a : Finset A) (ha : a ⊆ s) : a.image f ∈ Y :=
      hY.2 _ (hmem s hs).1 _ (image_subset_image ha)
    have hm (a : Finset A) (ha : a ⊆ s) :
        a.image f ∈ atoms Y T ↔ a ∈ localOrbits D s := by
      rw [OrbitApi.mem_atoms_iff, localOrbits, mem_filter, mem_powerset]
      constructor
      · rintro ⟨-, han, haf, hmin⟩
        refine ⟨ha, image_nonempty.mp han, (hfix _ ha).mp haf, ?_⟩
        intro b hb hbn hbf
        have hba := mem_powerset.mp hb
        exact hi (hmin _ (hy _ (hba.trans ha)) (image_subset_image hba) (image_nonempty.mpr hbn)
          ((hfix _ (hba.trans ha)).mpr hbf))
      · rintro ⟨-, han, haf, hmin⟩
        refine ⟨hy _ ha, image_nonempty.mpr han, (hfix _ ha).mpr haf, ?_⟩
        intro b _ hb hbn hbf
        obtain ⟨a', ha', rfl⟩ := subset_image_iff.mp hb
        exact congrArg (Finset.image f) (hmin _ (mem_powerset.mpr ha') (image_nonempty.mp hbn)
          ((hfix _ (ha'.trans ha)).mp hbf))
    have hb : (localOrbits D s).image (Finset.image f) = (atoms Y T).filter (fun a => a ⊆ s.image f) := by
      ext a
      constructor
      · rintro hh
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hh
        have hbs := mem_powerset.mp (mem_filter.mp hb).1
        exact mem_filter.mpr ⟨(hm b hbs).mpr hb, image_subset_image hbs⟩
      · rintro hh
        obtain ⟨hat, has⟩ := mem_filter.mp hh
        obtain ⟨b, hb, rfl⟩ := subset_image_iff.mp has
        exact mem_image.mpr ⟨b, (hm b hb).mp hat, rfl⟩
    simp only [L, card_map, ← hb, card_image_of_injective _ hi]
  unfold LCTRE.rchi orbitSum
  rw [← him, sum_image hiL]
  exact sum_congr rfl fun s hs => by rw [hCard s hs]

private theorem vertex_point_ne_zero (Q : CoxFactor) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : v.pt ≠ 0 := by
  obtain ⟨ha, u, hu⟩ := (F44.Vert.mem_verts_cpf Q.cs Q.chi v).mp hv
  intro he
  rw [he] at hu
  have hx := congrArg (Q.cs.geometricRepresentation u⁻¹) hu
  rw [map_zero, ← Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
    Glue.geometricRepresentation_one_apply] at hx
  have hr := F44.Bridge.xv_sub Q.cs Q.chi v.root
  rw [← hx, map_zero, sub_zero] at hr
  exact Glue.root_ne_zero Q.cs (F44.Vert.mem_roots_of_mem_aPos Q.cs ha) hr.symm

private theorem rchi_of_noFixedSquare (Q : CoxFactor) (F : Refl) (u : Q.G)
    (hNo : ∀ x, Q.cs.geometricRepresentation (u ^ 2) x = x → x = 0) :
    LCTRE.rchi (Kfw Q.cs Q.chi F u) = -1 := by
  classical
  let T := Tmap Q.chi F u
  have hF := F44.jvtgt_of (fun P => F44.OptApi.levelsL1_at P.cs P.irr P.chi) Q F
  have hSquare (v : CPFVtx Q.B) (hv : v ∈ verts (cpf Q.cs Q.chi)) :
      T (T v) = act Q.cs (u ^ 2) v := by
    have h1 := F44.Vert.act_mem_verts Q.cs Q.chi u hv
    have h2 := F44.Vert.act_mem_verts Q.cs Q.chi u h1
    change Fx Q.chi F (act Q.cs u (Fx Q.chi F (act Q.cs u v))) = _
    rw [← hF.2.1 u _ h1, hF.2.2 _ h2]
    cases v
    simp only [act, pow_two, Glue.geometricRepresentation_mul_apply]
  have he (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) (hT : s.image T = s) : s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hVert := F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv
    have htv := OrbitApi.mem_of_image_eq hT (OrbitApi.mem_of_image_eq hT hv)
    obtain ⟨f, _, w, hf⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).mp hs
    have hinj : Set.InjOn CPFVtx.root (↑s : Set (CPFVtx Q.B)) := by
      intro a ha d hd had
      obtain ⟨x, -, rfl⟩ := (hf a).mp ha
      obtain ⟨y, -, rfl⟩ := (hf d).mp hd
      change x = y at had
      rw [had]
    have h2v : T (T v) = v := hinj htv hv (by rw [hSquare v hVert]; rfl)
    have hpt : Q.cs.geometricRepresentation (u ^ 2) v.pt = v.pt :=
      congrArg CPFVtx.pt ((hSquare v hVert).symm.trans h2v)
    exact vertex_point_ne_zero Q hVert (hNo _ hpt)
  have hat : atoms (cpf Q.cs Q.chi) T = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hcpf, hne, hfix, _⟩ := OrbitApi.mem_atoms_iff.mp hs
    exact hne.ne_empty (he s hcpf hfix)
  have ho : orbitC (cpf Q.cs Q.chi) T = {∅} := by
    ext A
    rw [OrbitApi.mem_orbitC_iff, hat, map_empty, subset_empty, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by rw [h, biUnion_empty]; exact (cpf_isComplex Q.cs Q.chi).1⟩⟩
  change LCTRE.rchi (orbitC (cpf Q.cs Q.chi) T) = -1
  rw [ho]
  simp [LCTRE.rchi]

private theorem rchi_simpIso {V V' : Type} [LinearOrder V] [LinearOrder V']
    {X : Finset (Finset V)} {Y : Finset (Finset V')} (h : F16.SimpIso X Y) :
    LCTRE.rchi X = LCTRE.rchi Y := by
  change F11.SimpIso X Y at h
  obtain ⟨e, he⟩ := h
  obtain ⟨hface, honto⟩ := F11.isSimpIsoMap_faces X Y e he
  unfold LCTRE.rchi
  refine Finset.sum_bij (fun A _ => F11.imageFace X Y e A)
    (fun A hA => (hface A hA).1) ?_ ?_ ?_
  · intro A hA B hB hab
    simp only [F11.imageFace, Finset.map_inj] at hab
    simpa only [F11.Iso.map_subtype_of_subset (he.1 A hA),
      F11.Iso.map_subtype_of_subset (he.1 B hB)] using
      congrArg (Finset.map (Function.Embedding.subtype (· ∈ F11.verts X))) hab
  · intro B hB
    obtain ⟨A, hA, hab⟩ := honto B hB
    exact ⟨A, hA, hab⟩
  · intro A hA
    rw [(hface A hA).2]

private theorem act_apply_mul (Q : CoxFactor) (g u : Q.G) (v : CPFVtx Q.B) :
    act Q.cs g (act Q.cs u v) = act Q.cs (g * u) v := by
  rcases v with ⟨a, x⟩
  simp only [act, Glue.geometricRepresentation_mul_apply]

private theorem act_inv_act (Q : CoxFactor) (g : Q.G) (v : CPFVtx Q.B) :
    act Q.cs g⁻¹ (act Q.cs g v) = v := by
  rw [act_apply_mul, inv_mul_cancel]
  cases v
  simp [act]

private theorem rchi_conj (Q : CoxFactor) (F : Refl) (g u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi F (g * u * g⁻¹)) = LCTRE.rchi (Kfw Q.cs Q.chi F u) := by
  classical
  let Y := cpf Q.cs Q.chi
  have hY : IsComplex Y := cpf_isComplex Q.cs Q.chi
  have hF := F44.jvtgt_of (fun P => F44.OptApi.levelsL1_at P.cs P.irr P.chi) Q F
  have hmap : Set.MapsTo (Tmap Q.chi F u) ↑(verts Y) ↑(verts Y) :=
    fun v hv => hF.1.1.1 (F44.Vert.act_mem_verts Q.cs Q.chi u hv)
  have hbij : Set.BijOn (act Q.cs g) ↑(verts Y) ↑(verts Y) := by
    refine ⟨fun v hv => F44.Vert.act_mem_verts Q.cs Q.chi g hv, ?_, ?_⟩
    · exact (Function.LeftInverse.injective (act_inv_act Q g)).injOn
    · intro v hv
      exact ⟨act Q.cs g⁻¹ v, F44.Vert.act_mem_verts Q.cs Q.chi g⁻¹ hv,
        by simpa only [inv_inv] using act_inv_act Q g⁻¹ v⟩
  have hfaces (s : Finset (CPFVtx Q.B)) (_ : s ⊆ verts Y) :
      s ∈ Y ↔ s.image (act Q.cs g) ∈ Y := by
    refine ⟨fun hs => CpfApi.act_mem_cpf Q.cs Q.chi s hs g, ?_⟩
    intro hs
    have h := CpfApi.act_mem_cpf Q.cs Q.chi _ hs g⁻¹
    rwa [Finset.image_image, show act Q.cs g⁻¹ ∘ act Q.cs g = id from
      funext (act_inv_act Q g), Finset.image_id] at h
  have hcomm (v : CPFVtx Q.B) (hv : v ∈ verts Y) :
      act Q.cs g (Tmap Q.chi F u v) = Tmap Q.chi F (g * u * g⁻¹) (act Q.cs g v) := by
    change act Q.cs g (Fx Q.chi F (act Q.cs u v)) =
      Fx Q.chi F (act Q.cs (g * u * g⁻¹) (act Q.cs g v))
    rw [← hF.2.1 g (act Q.cs u v) (F44.Vert.act_mem_verts Q.cs Q.chi u hv),
      act_apply_mul, act_apply_mul, mul_assoc (g * u), inv_mul_cancel, mul_one]
  exact (rchi_simpIso (F43.orbitC_transport Y Y _ _ _ hY hY hmap hbij hfaces hcomm)).symm

section FiniteModel

private def groupCodes {n : ℕ} (words : List (List (Fin n))) : Finset (Mat n) :=
  (words.map wordMat).toFinset

private def leftSimple {n : ℕ} (i : Fin n) (g : Mat n) : Mat n := fun j => reflect i (g j)

private theorem group_sound (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n)
    (hg : ∀ i j : Fin n, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
    {words : List (List (Fin n))} {g : Mat n} (h : g ∈ groupCodes words) :
    ∃ u : Q.G, Represents e Q.cs u g := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact ⟨_, represents_word e Q.cs hg w⟩

private theorem group_complete (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n)
    (hg : ∀ i j : Fin n, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
    {words : List (List (Fin n))} (h1 : [] ∈ words)
    (hc : ∀ g ∈ groupCodes words, ∀ i, leftSimple i g ∈ groupCodes words) (u : Q.G) :
    ∃ g ∈ groupCodes words, Represents e Q.cs u g := by
  induction u using Q.cs.simple_induction_left with
  | one =>
      refine ⟨wordMat [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[], h1, rfl⟩), ?_⟩
      exact represents_word e Q.cs hg []
  | mul_simple_left w i ih =>
      obtain ⟨g, hmem, hw⟩ := ih
      refine ⟨leftSimple (e i) g, hc g hmem (e i), ?_⟩
      intro j
      rw [Glue.geometricRepresentation_mul_apply, hw j]
      simpa only [leftSimple, Equiv.symm_apply_apply] using decode_reflect e Q.cs hg (e i) (g j)

private def h3cosets : List (List (Fin 3)) :=
  [[], [0], [1, 0], [2, 1, 0], [1, 2, 1, 0], [0, 1, 2, 1, 0], [2, 1, 2, 1, 0],
    [2, 0, 1, 2, 1, 0], [1, 2, 0, 1, 2, 1, 0], [2, 1, 2, 0, 1, 2, 1, 0],
    [1, 2, 1, 2, 0, 1, 2, 1, 0], [0, 1, 2, 1, 2, 0, 1, 2, 1, 0]]

private def h3words : List (List (Fin 3)) :=
  h3cosets.flatMap fun a => (List.range 5).flatMap fun k =>
    let w := powerWord ([1, 2] : List (Fin 3)) k
    [a ++ w, a ++ 1 :: w]

-- `maxHeartbeats 0` in this file marks finite checks that the kernel evaluates (`decide +kernel`).
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h3_group_closed : ∀ g ∈ groupCodes h3words, ∀ i,
    leftSimple i g ∈ groupCodes h3words := by
  decide +kernel

private theorem h3_word_nil : [] ∈ h3words := by decide

private theorem h3_gram (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) :
    ∀ i j : Fin 3, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)) := by
  intro i j
  simpa only [hm, Equiv.apply_symm_apply] using gram_h3 i j

private theorem h3_colours (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) (i : Fin 3) :
    Q.chi.colour (e.symm i) = black (Q.chi.colour (e.symm 0)) i := by
  have h01 : (coxeterGraph Q.M).Adj (e.symm 0) (e.symm 1) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (e.symm.injective h), Or.inl ?_⟩
    rw [hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    decide
  have h12 : (coxeterGraph Q.M).Adj (e.symm 1) (e.symm 2) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (by decide : (1 : Fin 3) ≠ 2) (e.symm.injective h), Or.inl ?_⟩
    rw [hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    decide
  have h1 := Glue.colour_ne_of_adj Q.chi h01
  have h2 := Glue.colour_ne_of_adj Q.chi h12
  fin_cases i <;> dsimp [black] <;>
    cases h0 : Q.chi.colour (e.symm 0) <;> cases h1' : Q.chi.colour (e.symm 1) <;>
    cases h2' : Q.chi.colour (e.symm 2) <;> simp_all

variable (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n) (b : Bool)
  (hg : ∀ i j : Fin n, evalC (gramTwice i j) =
    2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black b i)

include hb in
private theorem colour_prod (c : Bool) :
    Q.chi.prod c = Q.cs.wordProd ((colourWord n b c).map e.symm) := by
  classical
  let l := (colourWord n b c).map e.symm
  have hp : (univ.filter fun i => Q.chi.colour i = c) = l.toFinset := by
    ext i
    simp only [mem_filter, mem_univ, true_and, l, List.mem_toFinset, List.mem_map, colourWord,
      List.mem_filter, List.mem_finRange, beq_iff_eq]
    constructor
    · intro hi
      exact ⟨e i, by rwa [← hb, Equiv.symm_apply_apply], e.symm_apply_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hb j).trans hj
  have hn : l.Nodup :=
    ((List.nodup_finRange n).filter _).map e.symm.injective
  exact (Finset.noncommProd_congr (f := Q.cs.simple) (g := Q.cs.simple) hp
    (fun _ _ => rfl) _).trans (Finset.noncommProd_toFinset l Q.cs.simple _ hn)

include hg hb in
private theorem cox_decode (v : Vec n) :
    Q.cs.geometricRepresentation (Q.chi.prod true * Q.chi.prod false) (decode e v) =
      decode e (cox b v) := by
  rw [cox, ← decode_word e Q.cs hg, List.map_append, Q.cs.wordProd_append,
    ← colour_prod Q e b hb true, ← colour_prod Q e b hb false]

include hb in
private theorem pos_decode (a : Vec n) (c : Bool) :
    (∃ i, Q.chi.colour i = c ∧ decode e a = simpleRoot i) ↔ posSimple b a c := by
  rw [e.exists_congr_left]
  exact exists_congr fun i => by rw [hb, ← decode_simple e i, (decode_inj e).eq_iff]

include hb in
private theorem neg_decode (a : Vec n) (c : Bool) :
    (∃ i, Q.chi.colour i = c ∧ decode e a = -simpleRoot i) ↔ negSimple b a c := by
  rw [e.exists_congr_left]
  exact exists_congr fun i => by
    rw [hb, ← decode_simple e i, ← decode_neg, (decode_inj e).eq_iff]

include hg hb in
private theorem rotate_decode (a : Vec n) :
    Rphi Q.chi (decode e a) = decode e (rotate b a) := by
  classical
  simp only [Rphi, rotate, pos_decode Q e b hb, neg_decode Q e b hb]
  split_ifs <;> first | exact (decode_neg e _).symm | exact cox_decode Q e b hg hb _

include hg hb in
private theorem reverse_decode (a : Vec n) :
    Sphi Q.chi (decode e a) = decode e (reverseRoot b a) := by
  classical
  have he : (∃ i, Q.chi.colour i = true ∧ (decode e a = simpleRoot i ∨
      decode e a = -simpleRoot i)) ↔
      ∃ i, black b i = true ∧ (a = simpleV i ∨ a = vneg (simpleV i)) := by
    rw [e.exists_congr_left]
    exact exists_congr fun i => by
      rw [hb, ← decode_simple e i, ← decode_neg]
      simp only [(decode_inj e).eq_iff]
  simp only [Sphi, reverseRoot, neg_decode Q e b hb, he]
  split_ifs
  · rfl
  · exact (decode_neg e _).symm
  · rw [colour_prod Q e b hb, decode_word e Q.cs hg]

include hg in
private theorem allRoots_decode
    (h1 : ∀ i : Fin n, simpleV i ∈ allRoots n)
    (hc : ∀ a ∈ allRoots n, ∀ i, reflect i a ∈ allRoots n) :
    roots Q.cs = ↑((allRoots n).image (decode e)) := by
  classical
  ext x
  constructor
  · rintro ⟨w, i, rfl⟩
    have hx (w : Q.G) :
        ∃ a ∈ allRoots n, Q.cs.geometricRepresentation w (simpleRoot i) = decode e a := by
      induction w using Q.cs.simple_induction_left with
      | one =>
          exact ⟨simpleV (e i), h1 _, by
            rw [Glue.geometricRepresentation_one_apply, decode_simple, Equiv.symm_apply_apply]⟩
      | mul_simple_left w j ih =>
          obtain ⟨a, ha, hw⟩ := ih
          refine ⟨reflect (e j) a, hc a ha _, ?_⟩
          rw [Glue.geometricRepresentation_mul_apply, hw]
          simpa only [Equiv.symm_apply_apply] using decode_reflect e Q.cs hg (e j) a
    obtain ⟨a, ha, hwa⟩ := hx w
    exact mem_image.mpr ⟨a, ha, hwa.symm⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨i, k⟩, -, rfl⟩ := mem_image.mp ha
    let w := colourWord n true true ++ colourWord n true false
    have h (k : ℕ) : decode e ((cox true)^[k] (simpleV i)) =
        Q.cs.geometricRepresentation (Q.cs.wordProd (w.map e.symm) ^ k) (simpleRoot (e.symm i)) := by
      induction k with
      | zero => simp [decode_simple]
      | succ k ih =>
          rw [Function.iterate_succ_apply', pow_succ', Glue.geometricRepresentation_mul_apply, ← ih]
          exact (decode_word e Q.cs hg w _).symm
    exact ⟨_, e.symm i, (h k).symm⟩

private theorem labels_decode
    (hr : roots Q.cs = ↑((allRoots n).image (decode e))) :
    aPos Q.cs = (labels n).image (decode e) := by
  classical
  have hp (v : Vec n) : IsNonneg (decode e v) ↔ ∀ j, nonnegative (v j) := by
    constructor
    · intro h j
      exact (eval_nonnegative _).mp (by simpa only [decode_apply, Equiv.apply_symm_apply] using h (e.symm j))
    · intro h j
      exact (eval_nonnegative _).mpr (h (e j))
  ext x
  rw [CpfApi.mem_aPos]
  simp only [positiveRoots, Set.mem_ofPred_eq, hr, labels, mem_image, mem_union, mem_filter, mem_univ,
    true_and, Finset.mem_coe]
  constructor
  · rintro (⟨⟨v, hv, rfl⟩, hx⟩ | ⟨i, rfl⟩)
    · exact ⟨v, Or.inl ⟨hv, (hp v).mp hx⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨e i, rfl⟩, by rw [decode_neg, decode_simple, Equiv.symm_apply_apply]⟩
  · rintro ⟨v, (⟨hv, hx⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨⟨v, hv, rfl⟩, (hp v).mpr hx⟩
    · exact Or.inr ⟨e.symm i, by rw [decode_neg, decode_simple]⟩

include hg hb in
private theorem compatible_decode
    (hperiod : ∀ a ∈ labels n, (rotate b)^[halfCoxeter n + 1] a = a)
    {a d : Vec n} (ha : a ∈ labels n) (hd : d ∈ labels n) :
    Compat Q.chi (decode e a) (decode e d) ↔ compatible b a d := by
  have hs : Function.Semiconj (decode e) (rotate b) (Rphi Q.chi) :=
    fun a => (rotate_decode Q e b hg hb a).symm
  have test (k : ℕ) :
      (∃ i, (Rphi Q.chi)^[k] (decode e a) = -simpleRoot i ∧ ((Rphi Q.chi)^[k] (decode e d)) i = 0) ↔
        ∃ i, (rotate b)^[k] a = vneg (simpleV i) ∧ ((rotate b)^[k] d) i = (0, 0) := by
    rw [e.exists_congr_left]
    simp only [← hs.iterate_right k a, ← hs.iterate_right k d, ← decode_simple e,
      ← decode_neg, (decode_inj e).eq_iff, decode_apply, Equiv.apply_symm_apply]
    exact exists_congr fun i => and_congr_right fun _ => by
      rw [← eval_zero, eval_inj.eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    have pa : Function.IsPeriodicPt (rotate b) (halfCoxeter n + 1) a := hperiod a ha
    have pd : Function.IsPeriodicPt (rotate b) (halfCoxeter n + 1) d := hperiod d hd
    refine ⟨⟨k % (halfCoxeter n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, ?_⟩
    simpa only [pa.iterate_mod_apply, pd.iterate_mod_apply] using (test k).1 hk
  · rintro ⟨k, hk⟩
    exact ⟨k.val, (test k.val).2 hk⟩

private noncomputable def decodePoint (v : Vec n) : Q.B →₀ ℝ := (1 / 2 : ℝ) • decode e v

include hg hb in
private theorem point_decode
    (hp : ∀ a ∈ labels n, vsub (pointTwice b a) (cox b (pointTwice b a)) = fun j => cadd (a j) (a j))
    {a : Vec n} (ha : a ∈ labels n) :
    xv Q.chi (decode e a) = decodePoint Q e (pointTwice b a) := by
  apply (F44.Bridge.xv_eq_iff Q.cs Q.chi _ _).2
  rw [decodePoint, map_smul, cox_decode Q e b hg hb, ← smul_sub, ← decode_sub, hp _ ha]
  ext j
  simp only [Finsupp.smul_apply, decode_apply, eval_add, smul_eq_mul]
  ring

end FiniteModel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h3_roots_closed : ∀ a ∈ allRoots 3, ∀ i, reflect i a ∈ allRoots 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem h3_roots_start : ∀ i : Fin 3, simpleV i ∈ allRoots 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h3_rotate_period (b : Bool) :
    ∀ a ∈ labels 3, (rotate b)^[halfCoxeter 3 + 1] a = a := by
  cases b <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h3_point_relation (b : Bool) :
    ∀ a ∈ labels 3, vsub (pointTwice b a) (cox b (pointTwice b a)) =
      fun j => cadd (a j) (a j) := by
  cases b <;> decide +kernel

private def stableLabels (n : ℕ) (b sr : Bool) : Finset (Finset (Vec n)) :=
  (range (n + 1)).biUnion fun k => ((labels n).powersetCard k).filter fun t =>
    t.image (rootStep b sr) = t ∧ ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible b a d

private abbrev Vertex (n : ℕ) := Vec n × Vec n

private def liftFace {n : ℕ} (b : Bool) (t : Finset (Vec n)) (g : Mat n) : Finset (Vertex n) :=
  t.image fun a => (a, move g (pointTwice b a))

private def step {n : ℕ} (b sr : Bool) (u : Mat n) (v : Vertex n) : Vertex n :=
  (rootStep b sr v.1, if negSimple b v.1 sr then move u v.2 else vneg (move u v.2))

private def fixed {n : ℕ} (words : List (List (Fin n))) (b sr : Bool) (u : Mat n) :
    Finset (Finset (Vertex n)) :=
  (stableLabels n b sr).biUnion fun t =>
    ((groupCodes words).filter fun g => (liftFace b t g).image (step b sr u) = liftFace b t g).image
      (liftFace b t)

section LiftedFaces

variable (Q : CoxFactor) {n : ℕ} (e : Q.B ≃ Fin n) (b : Bool)
  (hg : ∀ i j : Fin n, evalC (gramTwice i j) =
    2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black b i)
  (hl : aPos Q.cs = (labels n).image (decode e))
  (hperiod : ∀ a ∈ labels n, (rotate b)^[halfCoxeter n + 1] a = a)
  (hp : ∀ a ∈ labels n, vsub (pointTwice b a) (cox b (pointTwice b a)) = fun j => cadd (a j) (a j))
  (words : List (List (Fin n))) (h1 : [] ∈ words)
  (hc : ∀ g ∈ groupCodes words, ∀ i, leftSimple i g ∈ groupCodes words)

include hg hb hl hperiod in
private theorem cluster_decode (t : Finset (Vec n)) :
    t.image (decode e) ∈ gammaC Q.chi ↔
      t ⊆ labels n ∧ ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible b a d := by
  classical
  rw [CpfApi.mem_gammaC_iff, hl]
  simp only [image_subset_image_iff (decode_inj e), forall_mem_image, ne_eq, (decode_inj e).eq_iff]
  exact and_congr_right fun ht => forall₂_congr fun a ha => forall₂_congr fun d hd =>
    imp_congr_right fun _ => compatible_decode Q e b hg hb hperiod (ht ha) (ht hd)

include hg hb hl hperiod in
private theorem stable_iff (sr : Bool) (t : Finset (Vec n)) :
    t ∈ stableLabels n b sr ↔
      t.image (decode e) ∈ gammaC Q.chi ∧ t.image (rootStep b sr) = t := by
  classical
  simp only [stableLabels, mem_biUnion, mem_range, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨k, -, ⟨ht, -⟩, hfix, hcomp⟩
    exact ⟨(cluster_decode Q e b hg hb hl hperiod t).2 ⟨ht, hcomp⟩, hfix⟩
  · rintro ⟨ht, hfix⟩
    have hcard := (F60.gamma_pure Q.cs Q.chi _ ht).1
    rw [card_image_of_injective _ (decode_inj e), Fintype.card_congr e, Fintype.card_fin] at hcard
    have hd := (cluster_decode Q e b hg hb hl hperiod t).1 ht
    exact ⟨t.card, Nat.lt_succ_of_le hcard, ⟨hd.1, rfl⟩, hfix, hd.2⟩

private noncomputable def toVertex (v : Vertex n) : CPFVtx Q.B :=
  ⟨decode e v.1, decodePoint Q e v.2⟩

private theorem toVertex_inj : Function.Injective (toVertex Q e) := by
  intro v w h
  apply Prod.ext (decode_inj e (congrArg CPFVtx.root h))
  apply decode_inj e
  have hx : (1 / 2 : ℝ) • decode e v.2 = (1 / 2 : ℝ) • decode e w.2 := congrArg CPFVtx.pt h
  simpa [smul_smul] using congrArg (fun a : Q.B →₀ ℝ => (2 : ℝ) • a) hx

include hg hb hl hp in
private theorem lift_decode (t : Finset (Vec n)) (ht : t.image (decode e) ∈ gammaC Q.chi)
    (u : Q.G) (g : Mat n) (hr : Represents e Q.cs u g) :
    (t.image (decode e)).image (fun a =>
      (⟨a, Q.cs.geometricRepresentation u (xv Q.chi a)⟩ : CPFVtx Q.B)) =
      (liftFace b t g).image (toVertex Q e) := by
  classical
  have hsub : t ⊆ labels n := by
    have h := ((CpfApi.mem_gammaC_iff Q.chi _).1 ht).1
    rwa [hl, image_subset_image_iff (decode_inj e)] at h
  rw [liftFace, image_image, image_image]
  apply Finset.image_congr
  intro a ha
  simp only [Function.comp_apply, point_decode Q e b hg hb hp (hsub ha),
    toVertex, decodePoint, map_smul, represents_move e Q.cs hr]

include hg hb hl hp h1 hc in
private theorem cpf_decode (s : Finset (CPFVtx Q.B)) :
    s ∈ cpf Q.cs Q.chi ↔ ∃ t : Finset (Vec n), t.image (decode e) ∈ gammaC Q.chi ∧
      ∃ g ∈ groupCodes words, (liftFace b t g).image (toVertex Q e) = s := by
  classical
  unfold cpf
  simp only [mem_image, mem_product, mem_univ, and_true]
  constructor
  · rintro ⟨⟨f, u⟩, hf, rfl⟩
    have hsub := ((CpfApi.mem_gammaC_iff Q.chi f).1 hf).1
    rw [hl] at hsub
    obtain ⟨t, -, rfl⟩ := subset_image_iff.mp hsub
    obtain ⟨g, hmem, hu⟩ := group_complete Q e hg h1 hc u
    exact ⟨t, hf, g, hmem, (lift_decode Q e b hg hb hl hp t hf u g hu).symm⟩
  · rintro ⟨t, ht, g, hmem, rfl⟩
    obtain ⟨u, hu⟩ := group_sound Q e hg hmem
    exact ⟨(t.image (decode e), u), ht, lift_decode Q e b hg hb hl hp t ht u g hu⟩

include hg hb in
private theorem step_decode (sr : Bool) (u : Q.G) (g : Mat n) (hr : Represents e Q.cs u g)
    (v : Vertex n) (hv : toVertex Q e v ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi (reflection sr) u (toVertex Q e v) = toVertex Q e (step b sr g v) := by
  classical
  have h := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  cases sr
  · change Sx Q.chi _ = _
    rw [F44.sx_eq Q.cs Q.chi _ h]
    simp only [act, toVertex, step, rootStep, Bool.false_eq_true, ite_false, reverse_decode Q e b hg hb,
      neg_decode Q e b hb, decodePoint, map_smul, represents_move e Q.cs hr]
    split_ifs <;> simp [decode_neg, smul_neg]
  · change SRx Q.chi _ = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi) _ h).2]
    simp only [act, toVertex, step, rootStep, ite_true, rotate_decode Q e b hg hb,
      reverse_decode Q e b hg hb, neg_decode Q e b hb, decodePoint, map_smul, represents_move e Q.cs hr]
    split_ifs <;> simp [decode_neg, smul_neg]

include hg hb hl hperiod hp h1 hc in
private theorem fixed_decode (sr : Bool) (u : Q.G) (g : Mat n) (hr : Represents e Q.cs u g) :
    (cpf Q.cs Q.chi).filter (fun s => s.image (Tmap Q.chi (reflection sr) u) = s) =
      (fixed words b sr g).image (Finset.image (toVertex Q e)) := by
  classical
  have hd := cpf_decode Q e b hg hb hl hp words h1 hc
  have hst := stable_iff Q e b hg hb hl hperiod sr
  have step_lift (t : Finset (Vec n)) (ht : t.image (decode e) ∈ gammaC Q.chi)
      (p : Mat n) (hmem : p ∈ groupCodes words) :
      ((liftFace b t p).image (toVertex Q e)).image (Tmap Q.chi (reflection sr) u) =
        ((liftFace b t p).image (step b sr g)).image (toVertex Q e) := by
    have hface := (hd _).2 ⟨t, ht, p, hmem, rfl⟩
    rw [image_image, image_image]
    exact Finset.image_congr fun v hv => step_decode Q e b hg hb sr u g hr v
      (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hface (mem_image_of_mem _ hv))
  ext s
  constructor
  · intro hs
    obtain ⟨hface, hf⟩ := mem_filter.mp hs
    obtain ⟨t, ht, p, hmem, rfl⟩ := (hd s).1 hface
    rw [step_lift t ht p hmem] at hf
    have he := image_injective (toVertex_inj Q e) hf
    have hfix := congrArg (Finset.image Prod.fst) he
    have htf : t.image (rootStep b sr) = t := by
      simpa [liftFace, image_image, Function.comp_def, step] using hfix
    exact mem_image.mpr ⟨_, mem_biUnion.mpr ⟨t, (hst t).2 ⟨ht, htf⟩,
      mem_image.mpr ⟨p, mem_filter.mpr ⟨hmem, he⟩, rfl⟩⟩, rfl⟩
  · intro hs
    obtain ⟨s', hs', rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht, hfs⟩ := mem_biUnion.mp hs'
    obtain ⟨p, hmem, rfl⟩ := mem_image.mp hfs
    obtain ⟨hpg, hpf⟩ := mem_filter.mp hmem
    have htc := ((hst t).1 ht).1
    exact mem_filter.mpr ⟨(hd _).2 ⟨t, htc, p, hpg, rfl⟩,
      by rw [step_lift t htc p hpg, hpf]⟩

include hg hb hl hperiod hp h1 hc in
private theorem rchi_decode (sr : Bool) (u : Q.G) (g : Mat n) (hr : Represents e Q.cs u g) :
    LCTRE.rchi (Kfw Q.cs Q.chi (reflection sr) u) =
      orbitSum (step b sr g) (fixed words b sr g) := by
  have hf := fixed_decode Q e b hg hb hl hperiod hp words h1 hc sr u g hr
  refine orbit_sum_bridge _ _ (cpf_isComplex Q.cs Q.chi) _ (toVertex_inj Q e) _ _ hf ?_
  intro s hs a ha
  have hm := mem_image_of_mem (Finset.image (toVertex Q e)) hs
  rw [← hf] at hm
  exact step_decode Q e b hg hb sr u g hr a
    (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi (mem_filter.mp hm).1 (mem_image_of_mem _ ha))

end LiftedFaces

private def h3representative (i : Fin 10) : List (Fin 3) :=
  ![[], [2], [2, 1], [2, 0], [1, 0], [2, 1, 0], [2, 1, 2, 1], [2, 1, 2, 1, 0],
    [2, 1, 2, 1, 0, 1, 2, 1, 0], powerWord [2, 1, 0] 5] i

private def h3conjugators : List (Fin 10 × List (Fin 3)) :=
  (List.finRange 10).flatMap fun i =>
    let words := if i = 0 ∨ i = 9 then [[]] else h3words.filter fun w => w.length % 2 == 0
    words.map fun w => (i, w)

private def h3conjugateCode (p : Fin 10 × List (Fin 3)) : Mat 3 :=
  wordMat (p.2 ++ h3representative p.1 ++ p.2.reverse)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h3_conjugate_cover :
    ((h3words.map wordMat).all fun g => (h3conjugators.map h3conjugateCode).contains g) = true := by
  decide +kernel

private theorem h3_class_representative (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) (u : Q.G) :
    ∃ (i : Fin 10) (w : Q.G),
      u = w * Q.cs.wordProd ((h3representative i).map e.symm) * w⁻¹ := by
  have hg := h3_gram Q e hm
  obtain ⟨g, hmem, hu⟩ := group_complete Q e hg h3_word_nil h3_group_closed u
  have h := List.all_eq_true.mp h3_conjugate_cover g (List.mem_toFinset.mp hmem)
  have hh : g ∈ h3conjugators.map h3conjugateCode := by simpa using h
  obtain ⟨⟨i, w⟩, -, hw⟩ := List.mem_map.mp hh
  change wordMat (w ++ h3representative i ++ w.reverse) = g at hw
  have hr := represents_word e Q.cs hg (w ++ h3representative i ++ w.reverse)
  rw [hw] at hr
  refine ⟨i, Q.cs.wordProd (w.map e.symm), ?_⟩
  simpa only [List.map_append, List.map_reverse, Q.cs.wordProd_append, Q.cs.wordProd_reverse] using
    represents_unique e Q.cs hu hr

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h3_rep_counts (i : Fin 10) :
    let g := wordMat (h3representative i)
    orbitSum (step false false g) (fixed h3words false false g) +
      orbitSum (step false true g) (fixed h3words false true g) = 0 := by
  revert i
  decide +kernel

private theorem h3_one_colour (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) (hcolour : Q.chi.colour (e.symm 0) = false)
    (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = (-1 : ℤ) ^ Fintype.card Q.B *
      LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) := by
  have hg := h3_gram Q e hm
  have hb : ∀ i, Q.chi.colour (e.symm i) = black false i := by
    intro i
    simpa only [hcolour] using h3_colours Q e hm i
  have hl := labels_decode Q e (allRoots_decode Q e hg h3_roots_start h3_roots_closed)
  obtain ⟨i, w, rfl⟩ := h3_class_representative Q e hm u
  rw [rchi_conj Q .S, rchi_conj Q .SR]
  have hr := represents_word e Q.cs hg (h3representative i)
  have hCount := rchi_decode Q e false hg hb hl (h3_rotate_period false) (h3_point_relation false)
    h3words h3_word_nil h3_group_closed
  have hS := hCount false _ _ hr
  have hSR := hCount true _ _ hr
  change LCTRE.rchi (Kfw Q.cs Q.chi Refl.S _) = _ at hS
  change LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR _) = _ at hSR
  rw [hS, hSR, Fintype.card_congr e, Fintype.card_fin]
  norm_num
  linarith only [h3_rep_counts i]

-- This proof needs the older, weaker transparency check of isDefEq.
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rchi_swap (Q : CoxFactor) (F F' : Refl) (hF : F ≠ F') (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi F u) =
      LCTRE.rchi (Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi F' u) := by
  have hd : F18.IsColDiag Q 1 := ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hs := (F62.cswap_piece Q F F' hF u 1 hd).2
  have h₁ := congrArg LCTRE.rchi (F18.RkPiece.piece_some_one Q F u)
  have h₂ := congrArg LCTRE.rchi (F18.RkPiece.piece_some_one (F62.qSwap Q) F' u)
  exact h₁.symm.trans ((rchi_simpIso hs).trans h₂)

-- This proof needs the older, weaker transparency check of isDefEq.
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem h3_equality (Q : CoxFactor) (e : Q.B ≃ Fin 3)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₃ (e i) (e j)) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi Refl.S u) = (-1 : ℤ) ^ Fintype.card Q.B *
      LCTRE.rchi (Kfw Q.cs Q.chi Refl.SR u) := by
  cases hc : Q.chi.colour (e.symm 0)
  · exact h3_one_colour Q e hm hc u
  · have hfalse : (F62.qSwap Q).chi.colour (e.symm 0) = false := by
      change (!Q.chi.colour (e.symm 0)) = false
      simp [hc]
    have h := h3_one_colour (F62.qSwap Q) e hm hfalse u
    have hS := rchi_swap Q .S .SR (by intro h; cases h) u
    have hSR := rchi_swap Q .SR .S (by intro h; cases h) u
    have h' := hSR.trans (h.trans (congrArg (fun x : ℤ => (-1 : ℤ) ^ Fintype.card Q.B * x) hS.symm))
    rw [Fintype.card_congr e, Fintype.card_fin] at h' ⊢
    norm_num at h' ⊢
    linarith only [h']

private def detCoeff3 (A : Mat 3) : Coeff :=
  cadd (csub
    (cmul (A 0 0) (csub (cmul (A 1 1) (A 2 2)) (cmul (A 1 2) (A 2 1))))
    (cmul (A 0 1) (csub (cmul (A 1 0) (A 2 2)) (cmul (A 1 2) (A 2 0)))))
    (cmul (A 0 2) (csub (cmul (A 1 0) (A 2 1)) (cmul (A 1 1) (A 2 0))))

private def detCoeff4 (A : Mat 4) : Coeff :=
  ∑ i : Fin 4, cmul (if i.val % 2 = 0 then (1, 0) else (-1, 0))
    (cmul (A i 0) (detCoeff3 (fun a d => A (i.succAbove a) d.succ)))

private theorem eval_detCoeff3 (A : Mat 3) :
    evalC (detCoeff3 A) = Matrix.det (Matrix.of (fun i j => evalC (A i j))) := by
  rw [Matrix.det_fin_three (Matrix.of _)]
  simp only [Matrix.of_apply, detCoeff3, eval_add, eval_sub, eval_mul]
  ring

private theorem eval_detCoeff4 (A : Mat 4) :
    evalC (detCoeff4 A) = Matrix.det (Matrix.of (fun i j => evalC (A i j))) := by
  rw [detCoeff4, eval_sum, Matrix.det_succ_column_zero (Matrix.of _)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul, eval_detCoeff3, Matrix.of_apply]
  have hs : evalC (if i.val % 2 = 0 then (1, 0) else (-1, 0)) = (-1 : ℝ) ^ i.val := by
    fin_cases i <;> norm_num [evalC]
  have hminor : Matrix.of (fun a d : Fin 3 => evalC (A (i.succAbove a) d.succ)) =
      (Matrix.of (fun a d : Fin 4 => evalC (A a d))).submatrix i.succAbove Fin.succ := by
    ext a d
    rfl
  rw [hs, mul_assoc, hminor]

private def squareDifference (w : List (Fin 4)) : Mat 4 :=
  fun i j => csub (wordMat (powerWord w 2) j i) (simpleV j i)

private theorem h4_square_det_noFixed (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
    (w : List (Fin 4)) (hd : detCoeff4 (squareDifference w) ≠ (0, 0))
    (x : Q.B →₀ ℝ)
    (hx : Q.cs.geometricRepresentation (Q.cs.wordProd (w.map e.symm) ^ 2) x = x) : x = 0 := by
  classical
  let b := (Finsupp.basisSingleOne : Module.Basis Q.B ℝ (Q.B →₀ ℝ)).reindex e
  let L : Module.End ℝ (Q.B →₀ ℝ) := Q.cs.geometricRepresentation (Q.cs.wordProd (w.map e.symm) ^ 2) - 1
  have hL : LinearMap.toMatrix b b L = Matrix.of (fun i j => evalC (squareDifference w i j)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.of_apply]
    dsimp only [b]
    rw [Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    change L (simpleRoot (e.symm j)) (e.symm i) = _
    have hg : ∀ i j : Fin 4, evalC (gramTwice i j) =
        2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)) := by
      intro i j
      simpa only [hm, Equiv.apply_symm_apply] using gram_h4 i j
    have h := represents_word e Q.cs hg (powerWord w 2) j
    rw [wordProd_power] at h
    change (Q.cs.geometricRepresentation _ (simpleRoot (e.symm j)) (e.symm i) -
      simpleRoot (e.symm j) (e.symm i)) = _
    rw [h, ← decode_simple e j]
    simp only [squareDifference, eval_sub, decode_apply, Equiv.apply_symm_apply]
  have hdet : (LinearMap.toMatrix b b L).det ≠ 0 := by
    rw [hL, ← eval_detCoeff4, ← eval_zero]
    exact fun h => hd (eval_inj h)
  have hzero : L x = 0 := by simp only [L, LinearMap.sub_apply, Module.End.one_apply, hx, sub_self]
  have hmvec : (LinearMap.toMatrix b b L).mulVec (b.repr x) = 0 := by
    rw [LinearMap.toMatrix_mulVec_repr, hzero, map_zero, Finsupp.coe_zero]
  have hr := Matrix.eq_zero_of_mulVec_eq_zero hdet hmvec
  apply b.repr.injective
  rw [map_zero]
  ext i
  exact congrFun hr i

private def h4representative (i : Fin 34) : List (Fin 4) :=
  ![[],
    [3],
    [2, 3],
    [1, 3],
    [1, 2],
    [1, 2, 3],
    [0, 2, 3],
    [0, 1, 3],
    [0, 1, 2],
    [2, 3, 2, 3],
    [0, 1, 2, 3],
    [1, 2, 3, 2, 3],
    [0, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 3],
    [1, 0, 2, 1, 2, 3, 2, 3],
    [1, 2, 3, 2, 1, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 2, 3, 2, 3],
    [1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 0, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3],
    [0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3, 2, 3, 2, 3]] i

private def h4EmptyClasses : Finset (Fin 34) :=
  {10, 13, 14, 16, 17, 18, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_empty_class_certificate :
    ∀ i ∈ h4EmptyClasses, detCoeff4 (squareDifference (h4representative i)) ≠ (0, 0) := by
  decide +kernel

private theorem h4_empty_classes (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
    (F : Refl) (i : Fin 34) (hi : i ∈ h4EmptyClasses) (g : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi F (g * Q.cs.wordProd ((h4representative i).map e.symm) * g⁻¹)) = -1 := by
  rw [rchi_conj Q F]
  exact rchi_of_noFixedSquare Q F _
    (h4_square_det_noFixed Q e hm _ (h4_empty_class_certificate i hi))

private theorem h4_gram (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) :
    ∀ i j : Fin 4, evalC (gramTwice i j) =
      2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)) := by
  intro i j
  simpa only [hm, Equiv.apply_symm_apply] using gram_h4 i j

private def dihedralWords4 (i j : Fin 4) (m : ℕ) : List (List (Fin 4)) :=
  (List.range m).flatMap fun k =>
    let w := powerWord [i,j] k
    [w, i :: w]

private def capNodes (k : Fin 6) : Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0,2}, {1,3}] k

private def capStabWords (k : Fin 6) : List (List (Fin 4)) :=
  ![h3words.map (List.map Fin.succ),
    ([[], [0]] : List (List (Fin 4))).flatMap (fun v => (dihedralWords4 2 3 5).map (v ++ ·)),
    ([[], [3]] : List (List (Fin 4))).flatMap (fun v => (dihedralWords4 0 1 3).map (v ++ ·)),
    ([[], [0], [1,0], [2,1,0]] : List (List (Fin 4))).flatMap
      (fun v => (dihedralWords4 1 2 3).map (v ++ ·)),
    [[], [1], [3], [1,3]],
    [[], [0], [2], [0,2]]] k

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_identity_parabolics (k : Fin 6) :
    [] ∈ capStabWords k ∧
    (∀ w ∈ capStabWords k, ∀ i ∈ w, i ∉ capNodes k) ∧
    (∀ g ∈ groupCodes (capStabWords k), ∀ i : Fin 4, i ∉ capNodes k →
      leftSimple i g ∈ groupCodes (capStabWords k)) ∧
    (groupCodes (capStabWords k)).card = ![120,20,12,24,4,4] k := by
  fin_cases k <;> decide +kernel

private theorem h4_parabolic_card (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (k : Fin 6) :
    Nat.card (parabolic Q.cs {i | e i ∉ capNodes k}) = ![120,20,12,24,4,4] k ∧
    ∀ u ∈ parabolic Q.cs {i | e i ∉ capNodes k}, ∃ w ∈ capStabWords k,
      u = Q.cs.wordProd (w.map e.symm) := by
  classical
  let P := parabolic Q.cs {i | e i ∉ capNodes k}
  let A := groupCodes (capStabWords k)
  obtain ⟨h₁, hletters, hclosed, hcard⟩ := h4_identity_parabolics k
  have hg := h4_gram Q e hm
  have sound (g : A) : ∃ v : P, Represents e Q.cs v.1 g.1 := by
    obtain ⟨w, hw, he⟩ := List.mem_map.mp (List.mem_toFinset.mp g.property)
    have hp : Q.cs.wordProd (w.map e.symm) ∈ P := by
      apply (Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).2
      refine ⟨_, ?_, rfl⟩
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      simpa only [Set.mem_setOf_eq, Equiv.apply_symm_apply] using hletters w hw j hj
    exact ⟨⟨_, hp⟩, he ▸ represents_word e Q.cs hg w⟩
  choose f hf using sound
  have complete (w : List Q.B) (hw : ∀ i ∈ w, e i ∉ capNodes k) :
      ∃ g ∈ A, Represents e Q.cs (Q.cs.wordProd w) g := by
    induction w with
    | nil =>
        exact ⟨wordMat [], List.mem_toFinset.mpr (List.mem_map.mpr ⟨[],h₁,rfl⟩),
          represents_word e Q.cs hg []⟩
    | cons i w ih =>
        obtain ⟨g, hmem, hr⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
        refine ⟨leftSimple (e i) g, hclosed g hmem _ (hw i (by simp)), ?_⟩
        intro j
        rw [Q.cs.wordProd_cons, Glue.geometricRepresentation_mul_apply, hr j]
        simpa only [Equiv.symm_apply_apply, leftSimple] using decode_reflect e Q.cs hg (e i) (g j)
  have hi : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    funext j
    apply decode_inj e
    rw [← hf g j, ← hf h j, he]
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨w, hw, he⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 v.property
    obtain ⟨g, hm', hr⟩ := complete w hw
    rw [he] at hr
    exact ⟨⟨g, hm'⟩, Subtype.ext (represents_unique e Q.cs (hf ⟨g,hm'⟩) hr)⟩
  constructor
  · exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans
      (by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard)
  · intro u hu
    obtain ⟨l,hl,rfl⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 hu
    obtain ⟨g,hm',hr⟩ := complete l hl
    obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm')
    have hr' := represents_word e Q.cs hg w
    rw [he] at hr'
    exact ⟨w,hw,represents_unique e Q.cs hr hr'⟩

private theorem no_opposite_points (Q : CoxFactor) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) {v w : CPFVtx Q.B} (hv : v ∈ s) (hw : w ∈ s) :
    w.pt ≠ -v.pt := by
  obtain ⟨f, hf, z, hz⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).1 hs
  obtain ⟨a, ha, rfl⟩ := (hz v).1 hv
  obtain ⟨b, hb, rfl⟩ := (hz w).1 hw
  intro he
  change Q.cs.geometricRepresentation z (xv Q.chi b) =
    -Q.cs.geometricRepresentation z (xv Q.chi a) at he
  rw [← map_neg] at he
  have h := Glue.geometricRepresentation_apply_injective Q.cs z he
  have hli := (F72.full_face_fix Q.cs Q.irr Q.chi f hf).1
  by_cases hab : a = b
  · subst b
    have hzero : (2 : ℝ) • xv Q.chi a = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg.mpr h]
    exact hli.ne_zero ⟨a,ha⟩ ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  · let i : (↑f : Type) := ⟨a, ha⟩
    let j : (↑f : Type) := ⟨b, hb⟩
    have hij : j ∈ ({i} : Set (↑f : Type))ᶜ := fun he => hab (congrArg Subtype.val he).symm
    apply hli.notMem_span i
    have hj := Submodule.subset_span (R := ℝ)
      (Set.mem_image_of_mem (fun t : (↑f : Type) => xv Q.chi t.1) hij)
    change xv Q.chi b ∈ _ at hj
    rw [h] at hj
    simpa only [neg_neg] using (Submodule.neg_mem _ hj)

private theorem identity_step (Q : CoxFactor) (sr : Bool) (v : CPFVtx Q.B)
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    ((∃ i, Q.chi.colour i = sr ∧ v.root = -simpleRoot i) →
      Tmap Q.chi (reflection sr) 1 v = v) ∧
    ((¬∃ i, Q.chi.colour i = sr ∧ v.root = -simpleRoot i) →
      (Tmap Q.chi (reflection sr) 1 v).pt = -v.pt) := by
  classical
  cases sr
  · simp only [Tmap, F18.RkPiece.act_one_apply, reflection, Bool.false_eq_true, if_false, Fx,
      F44.sx_eq Q.cs Q.chi v hv]
    constructor
    · intro h
      simp [Sphi, h]
    · intro h
      simp [h]
  · simp only [Tmap, F18.RkPiece.act_one_apply, reflection, if_true, Fx,
      (F44.rx_eq Q.cs Q.chi (F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi) v hv).2]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := h
      have h' : ∃ j, Q.chi.colour j = true ∧ v.root = -simpleRoot j := ⟨i,hi,he⟩
      rw [if_pos h', he, F44.Vert.srphi_neg_black Q.chi hi, ← he]
    · intro h
      simp [h]

private theorem identity_stable_iff (Q : CoxFactor) (sr : Bool) {s : Finset (CPFVtx Q.B)}
    (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (Tmap Q.chi (reflection sr) 1) = s ↔
      ∀ v ∈ s, ∃ i, Q.chi.colour i = sr ∧ v.root = -simpleRoot i := by
  constructor
  · intro he v hv
    by_contra h
    exact no_opposite_points Q hs hv (OrbitApi.mem_of_image_eq he hv)
      ((identity_step Q sr v (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv)).2 h)
  · intro h
    calc
      _ = s.image id := Finset.image_congr (fun v hv =>
        (identity_step Q sr v (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs hv)).1 (h v hv))
      _ = s := Finset.image_id

private noncomputable def capFace (Q : CoxFactor) (I : Finset Q.B) (g : Q.G) :
    Finset (CPFVtx Q.B) :=
  I.image fun i => (⟨-simpleRoot i, Q.cs.geometricRepresentation g (xv Q.chi (-simpleRoot i))⟩ : CPFVtx Q.B)

private noncomputable def capFamily (Q : CoxFactor) (I : Finset Q.B) : Finset (Finset (CPFVtx Q.B)) :=
  letI := Fintype.ofFinite Q.G
  univ.image (capFace Q I)

private theorem mem_capFamily (Q : CoxFactor) (I : Finset Q.B) (s : Finset (CPFVtx Q.B)) :
    s ∈ capFamily Q I ↔ ∃ g, capFace Q I g = s := by
  classical
  simp [capFamily]

private theorem capFace_roots (Q : CoxFactor) (I : Finset Q.B) (g : Q.G) :
    (capFace Q I g).image CPFVtx.root = I.image (fun i => -(simpleRoot i : Q.B →₀ ℝ)) := by
  simp [capFace, image_image, Function.comp_def]

private theorem capFace_card (Q : CoxFactor) (I : Finset Q.B) (g : Q.G) :
    (capFace Q I g).card = I.card := by
  apply card_image_of_injective
  intro a d he
  exact F44.Vert.simpleRoot_injective (neg_injective (congrArg CPFVtx.root he))

private theorem capFace_mem (Q : CoxFactor) (I : Finset Q.B) (g : Q.G) :
    capFace Q I g ∈ cpf Q.cs Q.chi := by
  classical
  let f := I.image (fun i => -(simpleRoot i : Q.B →₀ ℝ))
  have hf : f ∈ gammaC Q.chi := by
    apply (CpfApi.mem_gammaC_iff Q.chi f).2
    constructor
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (CpfApi.mem_aPos Q.cs _).2 (Or.inr ⟨i,rfl⟩)
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact F44.Bridge.compat_neg_neg Q.cs Q.irr Q.chi (fun h => hab (h ▸ rfl))
  apply (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).2
  refine ⟨f,hf,g,?_⟩
  intro v
  simp [capFace, f]

private theorem capFace_eq_iff (Q : CoxFactor) (I : Finset Q.B) (g h : Q.G) :
    capFace Q I g = capFace Q I h ↔ ∀ i ∈ I,
      Q.cs.geometricRepresentation g (xv Q.chi (-simpleRoot i)) =
      Q.cs.geometricRepresentation h (xv Q.chi (-simpleRoot i)) := by
  constructor
  · intro he i hi
    have hv := mem_image_of_mem
      (fun t => (⟨-simpleRoot t, Q.cs.geometricRepresentation g (xv Q.chi (-simpleRoot t))⟩ : CPFVtx Q.B)) hi
    change _ ∈ capFace Q I g at hv
    rw [he] at hv
    obtain ⟨j, _, hj⟩ := mem_image.mp hv
    have hji := F44.Vert.simpleRoot_injective (neg_injective (congrArg CPFVtx.root hj))
    subst j
    exact (congrArg CPFVtx.pt hj).symm
  · intro he
    exact image_congr fun i hi => congrArg (CPFVtx.mk (-simpleRoot i)) (he i hi)

private theorem capFamily_card_mul (Q : CoxFactor) (I : Finset Q.B) (b : Bool)
    (hb : ∀ i ∈ I, Q.chi.colour i = b) :
    (capFamily Q I).card * Nat.card (parabolic Q.cs (↑I : Set Q.B)ᶜ) = Nat.card Q.G := by
  classical
  let P := parabolic Q.cs (↑I : Set Q.B)ᶜ
  obtain ⟨ω, hω⟩ := F59.BaseApi.exists_isFundWt Q.cs
  let d : Q.G := if b then 1 else Q.chi.prod false
  let c : ℝ := if b then -(1 / 2) else 1 / 2
  have hc : c ≠ 0 := by cases b <;> norm_num [c]
  have hx (i : Q.B) (hi : i ∈ I) (g : Q.G) :
      Q.cs.geometricRepresentation (g * d⁻¹) (xv Q.chi (-simpleRoot i)) =
      c • Q.cs.geometricRepresentation g (ω i) := by
    cases b
    · have hw : xv Q.chi (-simpleRoot i) =
          Q.cs.geometricRepresentation (Q.chi.prod false) ((1 / 2 : ℝ) • ω i) :=
        ((F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).2 i (hb i hi)).2.2
      rw [hw, ← Glue.geometricRepresentation_mul_apply]
      simp [d, c, mul_assoc]
    · have hb' : xv Q.chi (-simpleRoot i) = -((1 / 2 : ℝ) • ω i) :=
        ((F41.xv_simpleRoot Q.cs (⟨Q.chi.colour, Q.chi.comm⟩ : F41.Bicolouring Q.cs) ω hω).1 i (hb i hi)).2
      rw [hb']
      simp [d, c]
  let f (g : Q.G) : ↑(capFamily Q I) :=
    ⟨capFace Q I (g * d⁻¹), (mem_capFamily Q I _).2 ⟨_,rfl⟩⟩
  have hker (x y : Q.G) : f x = f y ↔ x⁻¹ * y ∈ P := by
    rw [Subtype.ext_iff]
    change capFace Q I (x * d⁻¹) = capFace Q I (y * d⁻¹) ↔ _
    rw [capFace_eq_iff, ← F59.BaseApi.fixer_fundWt Q.cs hω (I : Set Q.B)]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [hx i hi, hx i hi]
    have hs (v w : Q.B →₀ ℝ) : c • v = c • w ↔ v = w := by
      constructor
      · intro h
        simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using congrArg (c⁻¹ • ·) h
      · exact congrArg _
    rw [hs]
    constructor
    · intro he
      rw [Glue.geometricRepresentation_mul_apply, ← he, ← Glue.geometricRepresentation_mul_apply,
        inv_mul_cancel, Glue.geometricRepresentation_one_apply]
    · intro he
      have he' := congrArg (Q.cs.geometricRepresentation x) he
      simpa only [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left] using he'.symm
  let m : Q.G ⧸ P → ↑(capFamily Q I) :=
    Quotient.lift f (fun x y h => (hker x y).2 (QuotientGroup.leftRel_apply.mp h))
  have hi : Function.Injective m := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hker x y).1 h))
  have hs : Function.Surjective m := by
    rintro ⟨s, h⟩
    obtain ⟨g, rfl⟩ := (mem_capFamily Q I s).1 h
    exact ⟨Quotient.mk _ (g * d), Subtype.ext (by simp [m, f, mul_assoc])⟩
  have hidx : P.index = (capFamily Q I).card := (Nat.card_congr (Equiv.ofBijective m ⟨hi,hs⟩)).trans
    (by simp only [Nat.card_eq_fintype_card, Fintype.card_coe])
  exact hidx ▸ P.index_mul_card

private theorem identity_fixed_faces (Q : CoxFactor) (b : Bool) :
    (cpf Q.cs Q.chi).filter (fun s => s.image (Tmap Q.chi (reflection b) 1) = s) =
    ((univ.filter (fun i => Q.chi.colour i = b)).powerset).biUnion (capFamily Q) := by
  classical
  ext s
  constructor
  · intro hh
    obtain ⟨hs, hT⟩ := mem_filter.mp hh
    have hcol := (identity_stable_iff Q b hs).1 hT
    obtain ⟨f, hf, g, h⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).1 hs
    let I := (univ.filter (fun i => Q.chi.colour i = b)).filter (fun i => -simpleRoot i ∈ f)
    refine mem_biUnion.mpr ⟨I, mem_powerset.mpr (filter_subset _ _), (mem_capFamily Q I s).2 ⟨g, ?_⟩⟩
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact (h _).2 ⟨_,(mem_filter.mp hi).2,rfl⟩
    · intro hv
      obtain ⟨a,ha,he⟩ := (h v).1 hv
      obtain ⟨i,hi,hr⟩ := hcol v hv
      have hea : a = -simpleRoot i := (congrArg CPFVtx.root he).trans hr
      subst a
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,ha⟩,he⟩
  · intro hh
    obtain ⟨I, hI, hs⟩ := mem_biUnion.mp hh
    obtain ⟨g,rfl⟩ := (mem_capFamily Q I s).1 hs
    have hf := capFace_mem Q I g
    refine mem_filter.mpr ⟨hf,(identity_stable_iff Q b hf).2 ?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨i,(mem_filter.mp (mem_powerset.mp hI hi)).2,rfl⟩

private theorem localOrbits_id {V : Type} [DecidableEq V] (s : Finset V) :
    (localOrbits id s).card = s.card := by
  have he : localOrbits id s = s.image (fun v => {v}) := by
    ext t
    simp only [localOrbits, mem_filter, mem_powerset, Finset.image_id, true_and, and_true, true_implies]
    constructor
    · rintro ⟨ht,hn,hmin⟩
      obtain ⟨v,hv⟩ := hn
      exact mem_image.mpr ⟨v,ht hv,hmin {v} (singleton_subset_iff.mpr hv) (singleton_nonempty v)⟩
    · intro ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      refine ⟨singleton_subset_iff.mpr hv,singleton_nonempty _,?_⟩
      intro t ht hn
      exact (eq_singleton_iff_nonempty_unique_mem.mpr ⟨hn, fun a ha => mem_singleton.mp (ht ha)⟩)
  rw [he,card_image_of_injective]
  intro a b h
  simpa only [singleton_inj] using h

private theorem rchi_identity_sum (Q : CoxFactor) (b : Bool) :
    LCTRE.rchi (Kfw Q.cs Q.chi (reflection b) 1) =
    ∑ I ∈ (univ.filter (fun i => Q.chi.colour i = b)).powerset,
      (capFamily Q I).card * -((-1 : ℤ) ^ I.card) := by
  classical
  let Y := cpf Q.cs Q.chi
  let T := Tmap Q.chi (reflection b) 1
  let Z := Y.filter fun s => s.image T = s
  have hZ : Y.filter (fun s => s.image T = s) = Z.image (Finset.image id) := by
    have hi : Finset.image (id : CPFVtx Q.B → _) = id := funext fun _ => Finset.image_id
    rw [hi, Finset.image_id]
  have h := orbit_sum_bridge Y T (cpf_isComplex Q.cs Q.chi) id Function.injective_id id Z hZ
    (by
      intro s hs v hv
      have hs' := mem_filter.mp hs
      exact (identity_step Q b v (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi hs'.1 hv)).1
        ((identity_stable_iff Q b hs'.1).1 hs'.2 v hv))
  change LCTRE.rchi (orbitC Y T) = _
  rw [h, orbitSum]
  have hfixed := identity_fixed_faces Q b
  change Z = _ at hfixed
  have hd (I J : Finset Q.B) (hn : I ≠ J) : Disjoint (capFamily Q I) (capFamily Q J) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨g, rfl⟩ := (mem_capFamily Q I s).1 hs
    obtain ⟨h, he⟩ := (mem_capFamily Q J _).1 ht
    have he' := congrArg (Finset.image CPFVtx.root) he
    simp only [capFace_roots] at he'
    exact hn ((Finset.image_injective
      (neg_injective.comp (F44.Vert.simpleRoot_injective (B := Q.B)))) he').symm
  rw [hfixed, Finset.sum_biUnion (fun I _ J _ hn => hd I J hn)]
  apply sum_congr rfl
  intro I _
  calc
    _ = ∑ _s ∈ capFamily Q I, -((-1 : ℤ) ^ I.card) := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨g,rfl⟩ := (mem_capFamily Q I s).1 hs
      rw [localOrbits_id, capFace_card]
    _ = _ := by simp

private theorem capFamily_empty (Q : CoxFactor) : capFamily Q ∅ = {∅} := by
  ext s
  rw [mem_capFamily, mem_singleton]
  simp [capFace, eq_comm]

private theorem identity_pair_sum (Q : CoxFactor) (b : Bool) (p q : Q.B) (hpq : p ≠ q)
    (hcol : univ.filter (fun i => Q.chi.colour i = b) = {p,q}) :
    LCTRE.rchi (Kfw Q.cs Q.chi (reflection b) 1) = -1 +
      (capFamily Q {p}).card + (capFamily Q {q}).card - (capFamily Q {p,q}).card := by
  classical
  have hpower : ({p,q} : Finset Q.B).powerset = {∅,{p},{q},{p,q}} := by
    conv_lhs => rw [powerset_insert, ← insert_empty_eq q, powerset_insert, powerset_empty]
    ext t
    simp [or_comm, or_left_comm, or_assoc]
  rw [rchi_identity_sum, hcol, hpower]
  have hn1 : ({p} : Finset Q.B) ≠ {p,q} := by
    intro h
    have hq : q ∈ ({p} : Finset Q.B) := h.symm ▸ (mem_insert_of_mem (mem_singleton_self q) : q ∈ ({p,q} : Finset Q.B))
    exact hpq (mem_singleton.mp hq).symm
  have hn2 : ({q} : Finset Q.B) ≠ {p,q} := by
    intro h
    have hq : p ∈ ({q} : Finset Q.B) := h.symm ▸ (mem_insert_self p {q})
    exact hpq (mem_singleton.mp hq)
  have h0 : (∅ : Finset Q.B) ∉ ({{p},{q},{p,q}} : Finset (Finset Q.B)) := by
    simp only [mem_insert, mem_singleton]
    exact fun h => h.elim (singleton_nonempty p).ne_empty.symm
      (fun h => h.elim (singleton_nonempty q).ne_empty.symm (insert_nonempty p {q}).ne_empty.symm)
  have hp : ({p} : Finset Q.B) ∉ ({{q},{p,q}} : Finset (Finset Q.B)) := by
    simp only [mem_insert, mem_singleton, singleton_inj]
    exact fun h => h.elim hpq hn1
  have hq : ({q} : Finset Q.B) ∉ ({{p,q}} : Finset (Finset Q.B)) := by
    simpa only [mem_singleton] using hn2
  rw [Finset.sum_insert h0, Finset.sum_insert hp, Finset.sum_insert hq, Finset.sum_singleton]
  simp [hpq, capFamily_empty] <;> ring

private theorem h4_colours (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (i : Fin 4) :
    Q.chi.colour (e.symm i) = black (Q.chi.colour (e.symm 0)) i := by
  have h01 : (coxeterGraph Q.M).Adj (e.symm 0) (e.symm 1) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (by decide : (0 : Fin 4) ≠ 1) (e.symm.injective h), Or.inl ?_⟩
    rw [hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    decide
  have h12 : (coxeterGraph Q.M).Adj (e.symm 1) (e.symm 2) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (by decide : (1 : Fin 4) ≠ 2) (e.symm.injective h), Or.inl ?_⟩
    rw [hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    decide
  have h23 : (coxeterGraph Q.M).Adj (e.symm 2) (e.symm 3) := by
    rw [coxeterGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h => (by decide : (2 : Fin 4) ≠ 3) (e.symm.injective h), Or.inl ?_⟩
    rw [hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    decide
  have h1 := Glue.colour_ne_of_adj Q.chi h01
  have h2 := Glue.colour_ne_of_adj Q.chi h12
  have h3 := Glue.colour_ne_of_adj Q.chi h23
  fin_cases i <;> dsimp [black] <;>
    cases h0 : Q.chi.colour (e.symm 0) <;> cases h1' : Q.chi.colour (e.symm 1) <;>
    cases h2' : Q.chi.colour (e.symm 2) <;> cases h3' : Q.chi.colour (e.symm 3) <;> simp_all

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_roots_certificate :
    (∀ i : Fin 4, simpleV i ∈ allRoots 4) ∧
      (∀ a ∈ allRoots 4, ∀ i, reflect i a ∈ allRoots 4) := by
  decide +kernel

private def h4Path (i : Fin 4) : List (Fin 4) :=
  ![[], [0,1], [1,2,0,1], [2,3,2,3,1,2,0,1]] i

private theorem h4_simple_path (i : Fin 4) : wordMove (h4Path i) (simpleV 0) = simpleV i := by
  fin_cases i <;> decide +kernel

private def h4Pairing (v : Vec 4) (i : Fin 4) : Coeff :=
  ∑ j : Fin 4, cmul (gramTwice i j) (v j)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_chamber_root_certificate :
    (allRoots 4).card = 120 ∧ ∃ v ∈ allRoots 4, ∀ i : Fin 4,
      nonnegative (h4Pairing v i) ∧ (h4Pairing v i = (0,0) ↔ i ≠ 0) := by
  decide +kernel

private theorem h4_pairing_decode (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (v : Vec 4) (i : Fin 4) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e.symm i)) (decode e v) =
      evalC (h4Pairing v i) := by
  classical
  rw [h4Pairing, eval_sum]
  simp only [eval_mul, h4_gram Q e hm]
  unfold F16.CoxeterMatrix.geometricForm simpleRoot
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  simp only [decode_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_bijective e e.bijective (by simp) ?_
  intro j _
  simp only [Equiv.symm_apply_apply]
  ring

private theorem h4_chamber_and_order (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) :
    ∃ x ∈ roots Q.cs, (∀ g : Q.G, Q.cs.geometricRepresentation g x = x ↔
       g ∈ parabolic Q.cs {i | e i ∉ capNodes 0}) ∧ Nat.card Q.G = 14400 := by
  classical
  let A := (allRoots 4).image (decode e)
  let P := parabolic Q.cs {i | e i ∉ capNodes 0}
  have hg := h4_gram Q e hm
  have hr := allRoots_decode Q e hg h4_roots_certificate.1 h4_roots_certificate.2
  obtain ⟨hsize,v,hv,hform⟩ := h4_chamber_root_certificate
  let x := decode e v
  have hx : x ∈ roots Q.cs := by rw [hr]; exact mem_image_of_mem _ hv
  have heval (i : Q.B) :
      2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = evalC (h4Pairing v (e i)) := by
    simpa only [Equiv.symm_apply_apply] using h4_pairing_decode Q e hm v (e i)
  have hch : x ∈ F8.closedChamber Q.M := by
    intro i
    have h := (eval_nonnegative _).2 (hform (e i)).1
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x
    linarith [heval i]
  have hwall : F8.wallIndices Q.M x = {i | e i ∉ capNodes 0} := by
    ext i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 ↔ _
    have hh : evalC (h4Pairing v (e i)) = 0 ↔ e i ≠ 0 := by
      rw [← eval_zero, eval_inj.eq_iff]
      exact (hform (e i)).2
    simpa [capNodes, ← heval i] using hh
  have hstab (g : Q.G) : Q.cs.geometricRepresentation g x = x ↔ g ∈ P := by
    have h := F8.fix_iff_mem_parabolic Q.cs hch g
    rw [hwall] at h
    exact h
  have reach (y : Q.B →₀ ℝ) (hy : y ∈ roots Q.cs) :
      ∃ g : Q.G, Q.cs.geometricRepresentation g (simpleRoot (e.symm 0)) = y := by
    obtain ⟨w,i,rfl⟩ := hy
    refine ⟨w * Q.cs.wordProd ((h4Path (e i)).map e.symm),?_⟩
    rw [Glue.geometricRepresentation_mul_apply, ← decode_simple e 0, decode_word e Q.cs hg,
      h4_simple_path, decode_simple, Equiv.symm_apply_apply]
  obtain ⟨g,hg'⟩ := reach x hx
  have him (w : Q.G) : Q.cs.geometricRepresentation w x ∈ A := by
    change _ ∈ (↑A : Set (Q.B →₀ ℝ))
    rw [show (↑A : Set (Q.B →₀ ℝ)) = roots Q.cs from hr.symm, ← hg',
      ← Glue.geometricRepresentation_mul_apply]
    exact ⟨_,_,rfl⟩
  let f (w : Q.G) : ↑A := ⟨_, him w⟩
  have hker (a b : Q.G) : f a = f b ↔ a⁻¹ * b ∈ P := by
    rw [← hstab, Subtype.ext_iff]
    change Q.cs.geometricRepresentation a x = Q.cs.geometricRepresentation b x ↔ _
    constructor
    · intro he
      rw [Glue.geometricRepresentation_mul_apply, ← he, ← Glue.geometricRepresentation_mul_apply,
        inv_mul_cancel, Glue.geometricRepresentation_one_apply]
    · intro he
      have hh := congrArg (Q.cs.geometricRepresentation a) he
      simpa only [← Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left] using hh.symm
  let m : Q.G ⧸ P → ↑A := Quotient.lift f (fun a b h =>
    (hker a b).2 (QuotientGroup.leftRel_apply.mp h))
  have hi : Function.Injective m := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact fun h => Quotient.sound (QuotientGroup.leftRel_apply.mpr ((hker a b).1 h))
  have hs : Function.Surjective m := by
    rintro ⟨y,hy⟩
    have hyr : y ∈ roots Q.cs := by rw [hr]; exact hy
    obtain ⟨z,hz⟩ := reach y hyr
    refine ⟨Quotient.mk _ (z*g⁻¹),Subtype.ext ?_⟩
    change Q.cs.geometricRepresentation (z*g⁻¹) x = y
    rw [← hg', ← Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right, hz]
  have hindex : P.index = 120 := (Nat.card_congr (Equiv.ofBijective m ⟨hi,hs⟩)).trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, ← hsize]
    exact card_image_of_injective _ (decode_inj e))
  have horder := P.index_mul_card
  rw [hindex, show Nat.card P = 120 from (h4_parabolic_card Q e hm 0).1] at horder
  exact ⟨x,hx,hstab,horder.symm⟩

private theorem h4_group_order (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) : Nat.card Q.G = 14400 := by
  obtain ⟨_,_,_,h⟩ := h4_chamber_and_order Q e hm
  exact h

private def h4RootWords : List (List (Fin 4)) :=
  (List.finRange 4).flatMap (fun i => (List.range 30).map (fun k =>
    powerWord (colourWord 4 true true ++ colourWord 4 true false) k ++ h4Path i))

private theorem h4_word_counts : h4RootWords.length = 120 ∧ (capStabWords 0).length = 120 := by
  decide +kernel

private theorem h4_word_cover (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) :
    ∃ d ∈ h4RootWords, ∀ u : Q.G, ∃ t ∈ h4RootWords, ∃ h ∈ capStabWords 0,
      u = Q.cs.wordProd ((t ++ d.reverse ++ h).map e.symm) := by
  classical
  have hg := h4_gram Q e hm
  have hr := allRoots_decode Q e hg h4_roots_certificate.1 h4_roots_certificate.2
  let cw := colourWord 4 true true ++ colourWord 4 true false
  have hp (i : Fin 4) (k : ℕ) :
      Q.cs.geometricRepresentation (Q.cs.wordProd (cw.map e.symm) ^ k) (decode e (simpleV i)) =
        decode e ((cox true)^[k] (simpleV i)) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Glue.geometricRepresentation_mul_apply, ih, Function.iterate_succ_apply']
        exact decode_word e Q.cs hg cw _
  have realize (y : Q.B →₀ ℝ) (hy : y ∈ roots Q.cs) :
      ∃ w ∈ h4RootWords, Q.cs.geometricRepresentation (Q.cs.wordProd (w.map e.symm))
        (simpleRoot (e.symm 0)) = y := by
    rw [hr] at hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨i,k⟩,hik,rfl⟩ := mem_image.mp hv
    have hk : k < 30 := mem_range.mp (mem_product.mp hik).2
    refine ⟨powerWord cw k ++ h4Path i, List.mem_flatMap.mpr
      ⟨i, by simp, List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩,?_⟩
    rw [List.map_append, Q.cs.wordProd_append, Glue.geometricRepresentation_mul_apply, ← decode_simple e 0,
      decode_word e Q.cs hg, h4_simple_path, wordProd_power, hp]
  obtain ⟨x,hx,hstab,_⟩ := h4_chamber_and_order Q e hm
  obtain ⟨d,hd,hxd⟩ := realize x hx
  refine ⟨d,hd,?_⟩
  intro u
  have hux : Q.cs.geometricRepresentation u x ∈ roots Q.cs := by
    rw [← hxd, ← Glue.geometricRepresentation_mul_apply]
    exact ⟨_,_,rfl⟩
  obtain ⟨t,ht,hut⟩ := realize _ hux
  let z := Q.cs.wordProd (t.map e.symm) * (Q.cs.wordProd (d.map e.symm))⁻¹
  have hz : Q.cs.geometricRepresentation z x = Q.cs.geometricRepresentation u x := by
    change Q.cs.geometricRepresentation (_ * _) x = _
    conv_lhs => rw [← hxd, ← Glue.geometricRepresentation_mul_apply, inv_mul_cancel_right]
    exact hut
  have hmem := (hstab (z⁻¹ * u)).1 (by
    rw [Glue.geometricRepresentation_mul_apply, ← hz, ← Glue.geometricRepresentation_mul_apply,
      inv_mul_cancel, Glue.geometricRepresentation_one_apply])
  obtain ⟨h,hh,he⟩ := (h4_parabolic_card Q e hm 0).2 _ hmem
  refine ⟨t,ht,h,hh,?_⟩
  simp only [List.map_append, List.map_reverse, Q.cs.wordProd_append, Q.cs.wordProd_reverse]
  change u = z * _
  rw [← he, mul_inv_cancel_left]

private theorem h4_identity_values (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) :
    LCTRE.rchi (Kfw Q.cs Q.chi .S 1) = -2281 ∧ LCTRE.rchi (Kfw Q.cs Q.chi .SR 1) = -2281 := by
  classical
  let c := Q.chi.colour (e.symm 0)
  let I (k : Fin 6) := (capNodes k).image e.symm
  have evenCol : univ.filter (fun i => Q.chi.colour i = c) = I 4 := by
    ext i
    rcases e.symm.surjective i with ⟨j,rfl⟩
    simp only [mem_filter, mem_univ, true_and, h4_colours Q e hm j, I, e.symm.injective.mem_finset_image]
    fin_cases j <;> cases hc : Q.chi.colour (e.symm 0) <;> simp [c, hc, capNodes, black]
  have oddCol : univ.filter (fun i => Q.chi.colour i = !c) = I 5 := by
    ext i
    rcases e.symm.surjective i with ⟨j,rfl⟩
    simp only [mem_filter, mem_univ, true_and, h4_colours Q e hm j, I, e.symm.injective.mem_finset_image]
    fin_cases j <;> cases hc : Q.chi.colour (e.symm 0) <;> simp [c, hc, capNodes, black]
  have ci (k : Fin 6) : (capFamily Q (I k)).card * ![120,20,12,24,4,4] k = Nat.card Q.G := by
    let b : Bool := if k = 1 ∨ k = 3 ∨ k = 5 then !c else c
    have hc : ∀ i ∈ I k, Q.chi.colour i = b := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [h4_colours Q e hm j]
      fin_cases k <;> fin_cases j <;> simp_all [c, b, black, capNodes]
    have h := capFamily_card_mul Q (I k) b hc
    have hset : ((I k : Finset Q.B) : Set Q.B)ᶜ = {i | e i ∉ capNodes k} := by
      ext i
      rw [← e.symm_apply_apply i]
      simp [I]
    rw [hset, (h4_parabolic_card Q e hm k).1] at h
    exact h
  have hpq (i j : Fin 4) (h : i ≠ j) : e.symm i ≠ e.symm j := fun he => h (e.symm.injective he)
  have h₁ := identity_pair_sum Q c _ _ (hpq 0 2 (by decide)) (by simpa [I,capNodes] using evenCol)
  have h₂ := identity_pair_sum Q (!c) _ _ (hpq 1 3 (by decide)) (by simpa [I,capNodes] using oddCol)
  have he : LCTRE.rchi (Kfw Q.cs Q.chi (reflection c) 1) = -2281 ∧
      LCTRE.rchi (Kfw Q.cs Q.chi (reflection (!c)) 1) = -2281 := by
    rw [h₁,h₂]
    have h (k : Fin 6) : ((capFamily Q (I k)).card : ℤ) * ((![120,20,12,24,4,4] k : ℕ) : ℤ) =
        (Nat.card Q.G : ℤ) := by exact_mod_cast ci k
    have z0 := h 0
    have z1 := h 1
    have z2 := h 2
    have z3 := h 3
    have z4 := h 4
    have z5 := h 5
    rw [h4_group_order Q e hm] at z0 z1 z2 z3 z4 z5
    norm_num [I,capNodes] at z0 z1 z2 z3 z4 z5
    constructor <;> linarith only [z0,z1,z2,z3,z4,z5]
  cases hc : c
  · simpa [hc, reflection] using he
  · simpa [hc, reflection] using he.symm

-- This proof needs the older, weaker transparency check of isDefEq.
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem h4_of_white (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (u : Q.G)
    (h : ∀ (P : CoxFactor) (p : P.B ≃ Fin 4),
      (∀ i j, P.M i j = CoxeterMatrix.H₄ (p i) (p j)) → P.chi.colour (p.symm 0) = false →
      ∀ w : P.G, LCTRE.rchi (Kfw P.cs P.chi .S w) = LCTRE.rchi (Kfw P.cs P.chi .SR w)) :
    LCTRE.rchi (Kfw Q.cs Q.chi .S u) = LCTRE.rchi (Kfw Q.cs Q.chi .SR u) := by
  cases hc : Q.chi.colour (e.symm 0)
  · exact h Q e hm hc u
  · have hfalse : (F62.qSwap Q).chi.colour (e.symm 0) = false := by
      change (!Q.chi.colour (e.symm 0)) = false
      simp [hc]
    have hs := h (F62.qSwap Q) e hm hfalse u
    exact (rchi_swap Q .S .SR (by intro he; cases he) u).trans
      (hs.symm.trans (rchi_swap Q .SR .S (by intro he; cases he) u).symm)

/-! ## `H₄` with node `0` white, every element at once

The `F ∘ u`-invariant faces of `CPF(W)` lie over the `F`-stable compatible root sets `f`.  Over `f` they are the faces
`g · F_f` (`F_f` the face of `f` lifted by `1`) with `g⁻¹ u g ∈ A_f`, `A_f = {v : F ∘ v fixes F_f}`, a coset of the
stabiliser of `F_f`.  Hence `#fixed(f) · |A_f| = ∑_{v ∈ A_f} #{g : g⁻¹ u g = v}`, and the reduced Euler characteristic
is a weighted sum of these class counts.  The cosets are listed through the parabolic subgroup fixing one dominant
point, and the weighted lists of `S` and of `SR` agree class by class (explicit conjugators). -/

section Counting

variable (Q : CoxFactor)

/-- The face of `CPF(W)` over the root set `f` lifted by `g`. -/
private noncomputable def liftR (f : Finset (Q.B →₀ ℝ)) (g : Q.G) : Finset (CPFVtx Q.B) :=
  f.image fun a => (⟨a, Q.cs.geometricRepresentation g (xv Q.chi a)⟩ : CPFVtx Q.B)

private theorem liftR_mem {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (g : Q.G) :
    liftR Q f g ∈ cpf Q.cs Q.chi :=
  (F44.Bridge.mem_cpf_iff Q.cs Q.chi _).2 ⟨f, hf, g, fun v => by simp only [liftR, mem_image]⟩

private theorem act_liftR (f : Finset (Q.B →₀ ℝ)) (h g : Q.G) :
    (liftR Q f g).image (act Q.cs h) = liftR Q f (h * g) := by
  unfold liftR
  rw [image_image]
  apply image_congr
  intro a _
  simp only [Function.comp_apply, act, Glue.geometricRepresentation_mul_apply]

private theorem liftR_eq_image (f : Finset (Q.B →₀ ℝ)) (g : Q.G) :
    liftR Q f g = (liftR Q f 1).image (act Q.cs g) := by
  rw [act_liftR, mul_one]

private theorem liftR_root (f : Finset (Q.B →₀ ℝ)) (g : Q.G) :
    (liftR Q f g).image CPFVtx.root = f := by
  unfold liftR
  rw [image_image]
  exact image_id'

private theorem act_injective (g : Q.G) : Function.Injective (act Q.cs g) :=
  Function.LeftInverse.injective (act_inv_act Q g)

private theorem tmap_act (F : Refl) (u g : Q.G) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F u (act Q.cs g v) = act Q.cs g (Tmap Q.chi F (g⁻¹ * u * g) v) := by
  have hF := F44.jvtgt_of (fun P => F44.OptApi.levelsL1_at P.cs P.irr P.chi) Q F
  change Fx Q.chi F (act Q.cs u (act Q.cs g v)) =
    act Q.cs g (Fx Q.chi F (act Q.cs (g⁻¹ * u * g) v))
  rw [← hF.2.1 g _ (F44.Vert.act_mem_verts Q.cs Q.chi _ hv), act_apply_mul, act_apply_mul,
    show g * (g⁻¹ * u * g) = u * g by group]

private theorem tmap_comp (F : Refl) (v w : Q.G) {x : CPFVtx Q.B}
    (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    Tmap Q.chi F v x = act Q.cs (v * w⁻¹) (Tmap Q.chi F w x) := by
  have hF := F44.jvtgt_of (fun P => F44.OptApi.levelsL1_at P.cs P.irr P.chi) Q F
  change Fx Q.chi F (act Q.cs v x) = act Q.cs (v * w⁻¹) (Fx Q.chi F (act Q.cs w x))
  rw [← hF.2.1 _ _ (F44.Vert.act_mem_verts Q.cs Q.chi _ hx), act_apply_mul, inv_mul_cancel_right]

private theorem image_tmap_liftR (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    (u g : Q.G) :
    (liftR Q f g).image (Tmap Q.chi F u) =
      ((liftR Q f 1).image (Tmap Q.chi F (g⁻¹ * u * g))).image (act Q.cs g) := by
  rw [liftR_eq_image Q f g, image_image, image_image]
  apply image_congr
  intro v hv
  exact tmap_act Q F u g (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi (liftR_mem Q hf 1) hv)

private theorem fixed_iff (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (u g : Q.G) :
    (liftR Q f g).image (Tmap Q.chi F u) = liftR Q f g ↔
      (liftR Q f 1).image (Tmap Q.chi F (g⁻¹ * u * g)) = liftR Q f 1 := by
  rw [image_tmap_liftR Q F hf u g, liftR_eq_image Q f g]
  exact (Finset.image_injective (act_injective Q g)).eq_iff

variable [Fintype Q.G] [DecidableEq Q.G]

/-- The `F ∘ u`-invariant faces over the root set `f`. -/
private noncomputable def fixedOver (F : Refl) (u : Q.G) (f : Finset (Q.B →₀ ℝ)) :
    Finset (Finset (CPFVtx Q.B)) :=
  ((univ : Finset Q.G).image (liftR Q f)).filter fun s => s.image (Tmap Q.chi F u) = s

/-- The stabiliser of the face over `f` lifted by `1`. -/
private noncomputable def stabR (f : Finset (Q.B →₀ ℝ)) : Finset Q.G :=
  univ.filter fun h => liftR Q f h = liftR Q f 1

/-- `A_f`: the elements `v` with `F ∘ v` fixing the face over `f` lifted by `1`. -/
private noncomputable def cosetA (F : Refl) (f : Finset (Q.B →₀ ℝ)) : Finset Q.G :=
  univ.filter fun v => (liftR Q f 1).image (Tmap Q.chi F v) = liftR Q f 1

/-- The number of `g` with `g⁻¹ u g = v`. -/
private def kap (u v : Q.G) : ℕ := (univ.filter fun g : Q.G => g⁻¹ * u * g = v).card

private theorem count_fixed (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi) (u : Q.G) :
    (fixedOver Q F u f).card * (stabR Q f).card =
      (univ.filter fun g : Q.G => g⁻¹ * u * g ∈ cosetA Q F f).card := by
  have hfil : (univ.filter fun g : Q.G => g⁻¹ * u * g ∈ cosetA Q F f) =
      univ.filter fun g : Q.G => (liftR Q f g).image (Tmap Q.chi F u) = liftR Q f g := by
    apply filter_congr
    intro g _
    simp only [cosetA, mem_filter, mem_univ, true_and]
    exact (fixed_iff Q F hf u g).symm
  rw [hfil]
  conv_rhs => rw [card_eq_sum_card_image (liftR Q f)]
  have himage : (univ.filter fun g : Q.G =>
      (liftR Q f g).image (Tmap Q.chi F u) = liftR Q f g).image (liftR Q f) = fixedOver Q F u f := by
    ext s
    simp only [mem_image, fixedOver, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, rfl⟩, hg⟩
    · rintro ⟨⟨g, rfl⟩, hfix⟩
      exact ⟨g, hfix, rfl⟩
  rw [himage]
  refine (Finset.sum_const_nat ?_).symm
  intro s hs
  simp only [fixedOver, mem_filter, mem_image, mem_univ, true_and] at hs
  obtain ⟨⟨g0, rfl⟩, hfix⟩ := hs
  have key : ∀ g : Q.G, liftR Q f g = liftR Q f g0 ↔ g0⁻¹ * g ∈ stabR Q f := by
    intro g
    simp only [stabR, mem_filter, mem_univ, true_and]
    rw [← act_liftR Q f g0⁻¹ g, show liftR Q f 1 = (liftR Q f g0).image (act Q.cs g0⁻¹) by
      rw [act_liftR, inv_mul_cancel]]
    exact (Finset.image_injective (act_injective Q g0⁻¹)).eq_iff.symm
  rw [filter_filter]
  apply Finset.card_nbij' (fun g => g0⁻¹ * g) (fun h => g0 * h)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    exact (key g).1 hg.2
  · intro h hh
    have hh' : h ∈ stabR Q f := hh
    have he : liftR Q f (g0 * h) = liftR Q f g0 := (key _).2 (by rwa [inv_mul_cancel_left])
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨by rw [he]; exact hfix, he⟩
  · intro g _
    simp
  · intro h _
    simp

private theorem cosetA_iff (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    {w : Q.G} (hw : w ∈ cosetA Q F f) (v : Q.G) :
    v ∈ cosetA Q F f ↔ v * w⁻¹ ∈ stabR Q f := by
  simp only [cosetA, stabR, mem_filter, mem_univ, true_and] at hw ⊢
  have h : (liftR Q f 1).image (Tmap Q.chi F v) = liftR Q f (v * w⁻¹) := by
    calc (liftR Q f 1).image (Tmap Q.chi F v)
        = ((liftR Q f 1).image (Tmap Q.chi F w)).image (act Q.cs (v * w⁻¹)) := by
          rw [image_image]
          apply image_congr
          intro x hx
          exact tmap_comp Q F v w (F44.Vert.mem_verts_of_mem_face Q.cs Q.chi (liftR_mem Q hf 1) hx)
      _ = liftR Q f (v * w⁻¹) := by rw [hw, act_liftR, mul_one]
  rw [h]

private theorem cosetA_card (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    {w : Q.G} (hw : w ∈ cosetA Q F f) :
    (cosetA Q F f).card = (stabR Q f).card := by
  apply Finset.card_nbij' (fun v => v * w⁻¹) (fun h => h * w)
  · intro v hv
    exact (cosetA_iff Q F hf hw v).1 hv
  · intro h hh
    have hh' : h ∈ stabR Q f := hh
    exact (cosetA_iff Q F hf hw (h * w)).2 (by simpa only [mul_inv_cancel_right] using hh')
  · intro v _
    simp
  · intro h _
    simp

private theorem count_sum (A : Finset Q.G) (u : Q.G) :
    (univ.filter fun g : Q.G => g⁻¹ * u * g ∈ A).card = ∑ v ∈ A, kap Q u v := by
  rw [card_eq_sum_card_fiberwise (f := fun g : Q.G => g⁻¹ * u * g) (t := A)]
  · apply sum_congr rfl
    intro v hv
    unfold kap
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hv, h⟩
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    exact hg

private theorem kap_conj (u v q : Q.G) : kap Q u (q * v * q⁻¹) = kap Q u v := by
  unfold kap
  apply Finset.card_nbij' (fun g => g * q) (fun g => g * q⁻¹)
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    calc (g * q)⁻¹ * u * (g * q) = q⁻¹ * (g⁻¹ * u * g) * q := by group
      _ = v := by rw [hg]; group
  · intro g hg
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    calc (g * q⁻¹)⁻¹ * u * (g * q⁻¹) = q * (g⁻¹ * u * g) * q⁻¹ := by group
      _ = q * v * q⁻¹ := by rw [hg]
  · intro g _
    simp
  · intro g _
    simp

/-- `#fixed(f) · |A_f| = ∑_{v ∈ A_f} #{g : g⁻¹ u g = v}` when `A_f` is not empty. -/
private theorem count_main (F : Refl) {f : Finset (Q.B →₀ ℝ)} (hf : f ∈ gammaC Q.chi)
    {w : Q.G} (hw : w ∈ cosetA Q F f) (u : Q.G) :
    (fixedOver Q F u f).card * (cosetA Q F f).card = ∑ v ∈ cosetA Q F f, kap Q u v := by
  rw [cosetA_card Q F hf hw, count_fixed Q F hf u, count_sum]

end Counting

/-! ### A structure model of the reflection representation of `H₄` (fast kernel checks) and its bridge -/

private structure C2 where
  a : ℤ
  b : ℤ
deriving DecidableEq

private structure V4 where
  x0 : C2
  x1 : C2
  x2 : C2
  x3 : C2
deriving DecidableEq

private def C2.add (x y : C2) : C2 := ⟨x.a + y.a, x.b + y.b⟩
private def C2.sub (x y : C2) : C2 := ⟨x.a - y.a, x.b - y.b⟩
private def C2.phi (x : C2) : C2 := ⟨x.b, x.a + x.b⟩

/-- The simple reflection `s_i` of `H₄` (the edge `2 - 3` carries `φ`) on coefficient vectors. -/
private def rf (i : ℕ) (v : V4) : V4 :=
  match i with
  | 0 => ⟨C2.sub v.x1 v.x0, v.x1, v.x2, v.x3⟩
  | 1 => ⟨v.x0, C2.sub (C2.add v.x0 v.x2) v.x1, v.x2, v.x3⟩
  | 2 => ⟨v.x0, v.x1, C2.sub (C2.add v.x1 (C2.phi v.x3)) v.x2, v.x3⟩
  | _ => ⟨v.x0, v.x1, v.x2, C2.sub (C2.phi v.x2) v.x3⟩

private def fwm (w : List ℕ) (v : V4) : V4 := w.foldr rf v

private def ofV (v : V4) : Vec 4 := fun j =>
  match j.val with
  | 0 => (v.x0.a, v.x0.b)
  | 1 => (v.x1.a, v.x1.b)
  | 2 => (v.x2.a, v.x2.b)
  | _ => (v.x3.a, v.x3.b)

private theorem ofV_injective : Function.Injective ofV := by
  intro v w h
  have h0 : (v.x0.a, v.x0.b) = (w.x0.a, w.x0.b) := congrFun h 0
  have h1 : (v.x1.a, v.x1.b) = (w.x1.a, w.x1.b) := congrFun h 1
  have h2 : (v.x2.a, v.x2.b) = (w.x2.a, w.x2.b) := congrFun h 2
  have h3 : (v.x3.a, v.x3.b) = (w.x3.a, w.x3.b) := congrFun h 3
  rcases v with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  rcases w with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩
  simp only [Prod.mk.injEq] at h0 h1 h2 h3
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨rfl, rfl⟩ := h3
  rfl

private theorem rf_bridge (i : Fin 4) (v : V4) : ofV (rf i.val v) = reflect i (ofV v) := by
  rw [reflect_eq]
  funext j
  fin_cases i <;> fin_cases j <;> refine Prod.ext ?_ ?_ <;>
    simp +decide [rf, ofV, vsub, scale, simpleV, cmul, csub, gramTwice, Fin.sum_univ_four, C2.sub,
      C2.add, C2.phi] <;> ring

private theorem fwm_bridge (w : List (Fin 4)) (v : V4) :
    ofV (fwm (w.map Fin.val) v) = wordMove w (ofV v) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show ofV (rf i.val (fwm (w.map Fin.val) v)) = reflect i (wordMove w (ofV v))
    rw [rf_bridge, ih]

private theorem vneg_vneg {n : ℕ} (v : Vec n) : vneg (vneg v) = v := by
  funext i
  simp [vneg, cneg]

/-- The target of the condition at the label `a`: `ε_a · 2x_{σ a}`. -/
private def tgt (sr : Bool) (a : Vec 4) : Vec 4 :=
  if negSimple false a sr then pointTwice false (rootStep false sr a)
  else vneg (pointTwice false (rootStep false sr a))

/-- The model face over a stable label set is fixed by `step` iff each label satisfies its condition. -/
private theorem step_fixed_iff (sr : Bool) (t : Finset (Vec 4)) (ht : t.image (rootStep false sr) = t)
    (M : Mat 4) (hI : ∀ x : Vec 4, move (wordMat []) x = x) :
    (liftFace false t (wordMat [])).image (step false sr M) = liftFace false t (wordMat []) ↔
      ∀ a ∈ t, move M (pointTwice false a) = tgt sr a := by
  have hL : liftFace false t (wordMat []) = t.image fun a => (a, pointTwice false a) := by
    unfold liftFace
    simp only [hI]
  rw [hL, image_image]
  constructor
  · intro h a ha
    have hm : step false sr M (a, pointTwice false a) ∈ t.image (fun a => (a, pointTwice false a)) := by
      rw [← h]
      exact mem_image_of_mem _ ha
    obtain ⟨b, -, hbe⟩ := mem_image.mp hm
    simp only [step, Prod.mk.injEq] at hbe
    obtain ⟨h1, h2⟩ := hbe
    unfold tgt
    by_cases hn : negSimple false a sr
    · rw [if_pos hn] at h2 ⊢
      rw [← h1, h2]
    · rw [if_neg hn] at h2 ⊢
      rw [← h1, h2, vneg_vneg]
  · intro h
    calc t.image ((step false sr M) ∘ fun a => (a, pointTwice false a))
        = t.image (fun a => (rootStep false sr a, pointTwice false (rootStep false sr a))) := by
          apply image_congr
          intro a ha
          have ha' := h a ha
          simp only [Function.comp_apply, step]
          unfold tgt at ha'
          by_cases hn : negSimple false a sr
          · rw [if_pos hn] at ha' ⊢
            rw [ha']
          · rw [if_neg hn] at ha' ⊢
            rw [ha', vneg_vneg]
      _ = (t.image (rootStep false sr)).image (fun b => (b, pointTwice false b)) := by
          rw [image_image]
          rfl
      _ = t.image (fun b => (b, pointTwice false b)) := by rw [ht]

section CosetH4

variable (Q : CoxFactor) (e : Q.B ≃ Fin 4)
  (hg : ∀ i j : Fin 4, evalC (gramTwice i j) =
    2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))

include hg in
private theorem move_one (x : Vec 4) : move (wordMat []) x = x := by
  apply decode_inj e
  rw [← represents_move e Q.cs (represents_word e Q.cs hg []) x]
  simp [Glue.geometricRepresentation_one_apply]

include hg in
private theorem move_wordMat (l : List (Fin 4)) (x : Vec 4) : move (wordMat l) x = wordMove l x := by
  apply decode_inj e
  rw [← represents_move e Q.cs (represents_word e Q.cs hg l) x, decode_word e Q.cs hg]

include hg in
private theorem exists_represents (v : Q.G) : ∃ M : Mat 4, Represents e Q.cs v M := by
  induction v using Q.cs.simple_induction_left with
  | one =>
      exact ⟨wordMat [], by simpa using represents_word e Q.cs hg []⟩
  | mul_simple_left w i ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨leftSimple (e i) M, ?_⟩
      intro j
      rw [Glue.geometricRepresentation_mul_apply, hM j]
      simpa only [leftSimple, Equiv.symm_apply_apply] using decode_reflect e Q.cs hg (e i) (M j)

private theorem represents_mat_unique {v : Q.G} {M M' : Mat 4} (h : Represents e Q.cs v M)
    (h' : Represents e Q.cs v M') : M = M' := by
  funext j
  exact decode_inj e ((h j).symm.trans (h' j))

variable [Fintype Q.G] [DecidableEq Q.G]
  (hb : ∀ i, Q.chi.colour (e.symm i) = black false i)
  (hl : aPos Q.cs = (labels 4).image (decode e))
  (hperiod : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a)
  (hp : ∀ a ∈ labels 4, vsub (pointTwice false a) (cox false (pointTwice false a)) =
    fun j => cadd (a j) (a j))

include hg hb hl hperiod hp in
/-- Membership in `A_f` through any matrix of `v`: the condition at every label of `t`. -/
private theorem memA_iff (sr : Bool) {t : Finset (Vec 4)} (ht : t ∈ stableLabels 4 false sr)
    (v : Q.G) (M : Mat 4) (hr : Represents e Q.cs v M) :
    v ∈ cosetA Q (reflection sr) (t.image (decode e)) ↔
      ∀ a ∈ t, move M (pointTwice false a) = tgt sr a := by
  have hst := (stable_iff Q e false hg hb hl hperiod sr t).1 ht
  have h1 : Represents e Q.cs 1 (wordMat []) := by simpa using represents_word e Q.cs hg []
  have hlift := lift_decode Q e false hg hb hl hp t hst.1 1 (wordMat []) h1

  have hface : liftR Q (t.image (decode e)) 1 = (liftFace false t (wordMat [])).image (toVertex Q e) :=
    hlift
  simp only [cosetA, mem_filter, mem_univ, true_and]
  rw [hface, image_image]
  have hstep : (liftFace false t (wordMat [])).image (Tmap Q.chi (reflection sr) v ∘ toVertex Q e) =
      ((liftFace false t (wordMat [])).image (step false sr M)).image (toVertex Q e) := by
    rw [image_image]
    apply image_congr
    intro x hx
    have hmem : toVertex Q e x ∈ verts (cpf Q.cs Q.chi) := by
      apply F44.Vert.mem_verts_of_mem_face Q.cs Q.chi (liftR_mem Q hst.1 1)
      rw [hface]
      exact mem_image_of_mem _ hx
    exact step_decode Q e false hg hb sr v M hr x hmem
  rw [hstep, (Finset.image_injective (toVertex_inj Q e)).eq_iff]
  exact step_fixed_iff sr t hst.2 M (move_one Q e hg)

end CosetH4

/-! ### The reduced Euler characteristic as a sum over the stable label sets -/

section Decomp

variable (Q : CoxFactor)

/-- The root map of `F ∘ u` (it does not depend on `u`). -/
private noncomputable def rootF (sr : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  if sr then Sphi Q.chi (Rphi Q.chi a) else Sphi Q.chi a

private theorem tmap_root (sr : Bool) (u : Q.G) (v : CPFVtx Q.B) :
    (Tmap Q.chi (reflection sr) u v).root = rootF Q sr v.root := by
  cases sr <;> rfl

private theorem localOrbits_card_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (T : A → A) (D : B → B) (π : A → B) (s : Finset A) (hπ : Set.InjOn π ↑s)
    (hc : ∀ a ∈ s, π (T a) = D (π a)) (hs : s.image T = s) :
    (localOrbits T s).card = (localOrbits D (s.image π)).card := by
  have hT : ∀ a ∈ s, T a ∈ s := fun a ha => hs ▸ mem_image_of_mem T ha
  have hinj : ∀ X ⊆ s, ∀ Y ⊆ s, X.image π = Y.image π → X = Y := by
    intro X hX Y hY h
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, hab⟩ := mem_image.mp (h ▸ mem_image_of_mem π ha)
      rwa [← hπ (hY hb) (hX ha) hab]
    · intro ha
      obtain ⟨b, hb, hab⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem π ha)
      rwa [← hπ (hX hb) (hY ha) hab]
  have himg : ∀ X ⊆ s, (X.image π).image D = (X.image T).image π := by
    intro X hX
    rw [image_image, image_image]
    exact image_congr fun a ha => (hc a (hX ha)).symm
  have hfix : ∀ X ⊆ s, ((X.image π).image D = X.image π ↔ X.image T = X) := by
    intro X hX
    rw [himg X hX]
    constructor
    · intro h
      refine hinj _ ?_ _ hX h
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact hT b (hX hb)
    · intro h
      rw [h]
  have heq : localOrbits D (s.image π) = (localOrbits T s).image (Finset.image π) := by
    ext Z
    simp only [localOrbits, mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hZ, hne, hZf, hmin⟩
      obtain ⟨X, hX, rfl⟩ := subset_image_iff.mp hZ
      refine ⟨X, ⟨hX, image_nonempty.mp hne, (hfix X hX).1 hZf, ?_⟩, rfl⟩
      intro Y hY hYne hYf
      have hYs := hY.trans hX
      exact hinj _ hYs _ hX (hmin _ (image_subset_image hY) (image_nonempty.mpr hYne)
        ((hfix Y hYs).2 hYf))
    · rintro ⟨X, ⟨hX, hne, hXf, hmin⟩, rfl⟩
      refine ⟨image_subset_image hX, image_nonempty.mpr hne, (hfix X hX).2 hXf, ?_⟩
      intro Z hZ hZne hZf
      obtain ⟨Y, hY, rfl⟩ := subset_image_iff.mp hZ
      have hYs := hY.trans hX
      rw [hmin Y hY (image_nonempty.mp hZne) ((hfix Y hYs).1 hZf)]
  rw [heq, card_image_of_injOn]
  intro X hX Y hY h
  exact hinj X (mem_powerset.mp (mem_filter.mp hX).1) Y (mem_powerset.mp (mem_filter.mp hY).1) h

private theorem rchi_fixed_sum (F : Refl) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi F u) =
      orbitSum (Tmap Q.chi F u) ((cpf Q.cs Q.chi).filter fun s => s.image (Tmap Q.chi F u) = s) := by
  change LCTRE.rchi (orbitC (cpf Q.cs Q.chi) (Tmap Q.chi F u)) = _
  refine orbit_sum_bridge _ _ (cpf_isComplex Q.cs Q.chi) id Function.injective_id _ _ ?_ ?_
  · ext s
    simp
  · intro _ _ _ _
    rfl

variable [Fintype Q.G] [DecidableEq Q.G] (e : Q.B ≃ Fin 4)
  (hg : ∀ i j : Fin 4, evalC (gramTwice i j) =
    2 * -Real.cos (Real.pi / (Q.M (e.symm i) (e.symm j) : ℝ)))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black false i)
  (hl : aPos Q.cs = (labels 4).image (decode e))
  (hperiod : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a)

include hg hb in
private theorem rootF_decode (sr : Bool) (a : Vec 4) :
    rootF Q sr (decode e a) = decode e (rootStep false sr a) := by
  cases sr
  · simp only [rootF, rootStep, Bool.false_eq_true, ite_false]
    exact reverse_decode Q e false hg hb a
  · simp only [rootF, rootStep, ite_true]
    rw [rotate_decode Q e false hg hb a]
    exact reverse_decode Q e false hg hb _

include hg hb hl hperiod in
/-- `χ̃(K(F, u)) = ∑_t -(-1)^{o(t)} · #fixed(t)` over the stable label sets `t`. -/
private theorem rchi_decomp (sr : Bool) (u : Q.G) :
    LCTRE.rchi (Kfw Q.cs Q.chi (reflection sr) u) =
      ∑ t ∈ stableLabels 4 false sr, -((-1 : ℤ) ^ (localOrbits (rootStep false sr) t).card) *
        ((fixedOver Q (reflection sr) u (t.image (decode e))).card : ℤ) := by
  have hst := stable_iff Q e false hg hb hl hperiod sr
  -- the invariant faces, over the stable label sets
  have hdecomp : (cpf Q.cs Q.chi).filter (fun s => s.image (Tmap Q.chi (reflection sr) u) = s) =
      (stableLabels 4 false sr).biUnion fun t => fixedOver Q (reflection sr) u (t.image (decode e)) := by
    ext s
    simp only [mem_filter, mem_biUnion, fixedOver, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hs, hinv⟩
      obtain ⟨f, hf, g, hsg⟩ := (F44.Bridge.mem_cpf_iff Q.cs Q.chi s).1 hs
      have hseq : s = liftR Q f g := by
        ext v
        rw [hsg v]
        simp only [liftR, mem_image]
      have hsub := ((CpfApi.mem_gammaC_iff Q.chi f).1 hf).1
      rw [hl] at hsub
      obtain ⟨t, -, rfl⟩ := subset_image_iff.mp hsub
      refine ⟨t, (hst t).2 ⟨hf, ?_⟩, ⟨g, hseq.symm⟩, hinv⟩
      have hr := congrArg (Finset.image CPFVtx.root) hinv
      rw [image_image, hseq, liftR_root] at hr
      have hr2 : (t.image (decode e)).image (rootF Q sr) = t.image (decode e) := by
        calc (t.image (decode e)).image (rootF Q sr)
            = ((liftR Q (t.image (decode e)) g).image CPFVtx.root).image (rootF Q sr) := by
              rw [liftR_root]
          _ = (liftR Q (t.image (decode e)) g).image (CPFVtx.root ∘ Tmap Q.chi (reflection sr) u) := by
              rw [image_image]
              apply image_congr
              intro v _
              exact (tmap_root Q sr u v).symm
          _ = t.image (decode e) := hr
      apply image_injective (decode_inj e)
      rw [image_image]
      conv_rhs => rw [← hr2]
      rw [image_image]
      apply image_congr
      intro a _
      exact (rootF_decode Q e hg hb sr a).symm
    · rintro ⟨t, ht, ⟨g, rfl⟩, hinv⟩
      exact ⟨liftR_mem Q ((hst t).1 ht).1 g, hinv⟩
  have hdisj : Set.PairwiseDisjoint (↑(stableLabels 4 false sr) : Set (Finset (Vec 4)))
      (fun t => fixedOver Q (reflection sr) u (t.image (decode e))) := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro s h₁ h₂
    simp only [fixedOver, mem_filter, mem_image, mem_univ, true_and] at h₁ h₂
    obtain ⟨⟨g₁, rfl⟩, -⟩ := h₁
    obtain ⟨⟨g₂, hg₂⟩, -⟩ := h₂
    apply hne
    apply image_injective (decode_inj e)
    rw [← liftR_root Q (t₁.image (decode e)) g₁, ← hg₂, liftR_root]
  rw [rchi_fixed_sum, hdecomp]
  unfold orbitSum
  rw [sum_biUnion hdisj]
  apply sum_congr rfl
  intro t ht
  have hstt := (hst t).1 ht
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro s hs
  simp only [fixedOver, mem_filter, mem_image, mem_univ, true_and] at hs
  obtain ⟨⟨g, rfl⟩, hinv⟩ := hs
  congr 2
  have hinjR : Set.InjOn (CPFVtx.root (B := Q.B))
      (↑(liftR Q (t.image (decode e)) g) : Set (CPFVtx Q.B)) := by
    intro x hx y hy hxy
    simp only [liftR, coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    change a = b at hxy
    subst hxy
    rfl
  rw [localOrbits_card_map (Tmap Q.chi (reflection sr) u) (rootF Q sr) CPFVtx.root _ hinjR
      (fun v _ => tmap_root Q sr u v) hinv,
    liftR_root, localOrbits_card_map (rootStep false sr) (rootF Q sr) (decode e) t
      (Set.injOn_of_injective (decode_inj e)) (fun a _ => (rootF_decode Q e hg hb sr a).symm) hstt.2]

end Decomp

/-! ### The dominant points and their stabilisers -/

/-- Twice a dominant point of each of the four types (`capNodes k = {k}`: the walls are the other nodes). -/
private def domV (k : Fin 6) : Vec 4 :=
  ![![(4, 4), (6, 8), (8, 12), (6, 10)], ![(6, 8), (12, 16), (16, 24), (12, 20)],
    ![(8, 12), (16, 24), (24, 36), (18, 30)], ![(6, 10), (12, 20), (18, 30), (16, 24)],
    simpleV 0, simpleV 0] k

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem dom_cert : ∀ k : Fin 6, k.val < 4 → ∀ i : Fin 4,
    nonnegative (h4Pairing (domV k) i) ∧ (h4Pairing (domV k) i = (0, 0) ↔ i ∉ capNodes k) := by
  decide +kernel

private theorem dom_stab (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (k : Fin 6) (hk : k.val < 4) (g : Q.G)
    (hfix : Q.cs.geometricRepresentation g (decode e (domV k)) = decode e (domV k)) :
    ∃ w ∈ capStabWords k, g = Q.cs.wordProd (w.map e.symm) := by
  have hcert := dom_cert k hk
  have hpair (i : Q.B) : 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (decode e (domV k)) =
      evalC (h4Pairing (domV k) (e i)) := by
    simpa only [Equiv.symm_apply_apply] using h4_pairing_decode Q e hm (domV k) (e i)
  have hch : decode e (domV k) ∈ F8.closedChamber Q.M := by
    intro i
    have h := (eval_nonnegative _).2 (hcert (e i)).1
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (decode e (domV k))
    linarith [hpair i]
  have hwall : F8.wallIndices Q.M (decode e (domV k)) = {i | e i ∉ capNodes k} := by
    ext i
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (decode e (domV k)) = 0 ↔ _
    have hh : evalC (h4Pairing (domV k) (e i)) = 0 ↔ e i ∉ capNodes k := by
      rw [← eval_zero, eval_inj.eq_iff]
      exact (hcert (e i)).2
    simp only [Set.mem_setOf_eq]
    rw [← hh, ← hpair i]
    constructor <;> intro h <;> linarith
  have hpar := (F8.fix_iff_mem_parabolic Q.cs hch g).1 hfix
  rw [hwall] at hpar
  exact (h4_parabolic_card Q e hm k).2 g hpar

section Cosets

variable (Q : CoxFactor) [Fintype Q.G] [DecidableEq Q.G] (e : Q.B ≃ Fin 4)
  (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black false i)
  (hl : aPos Q.cs = (labels 4).image (decode e))
  (hperiod : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a)
  (hp : ∀ a ∈ labels 4, vsub (pointTwice false a) (cox false (pointTwice false a)) =
    fun j => cadd (a j) (a j))

/-- The group element of a word in the `Fin 4` labels. -/
private noncomputable def wd (l : List (Fin 4)) : Q.G := Q.cs.wordProd (l.map e.symm)

private theorem wd_append (l r : List (Fin 4)) : wd Q e (l ++ r) = wd Q e l * wd Q e r := by
  simp only [wd, List.map_append, Q.cs.wordProd_append]

private theorem wd_reverse (l : List (Fin 4)) : wd Q e l.reverse = (wd Q e l)⁻¹ := by
  simp only [wd, List.map_reverse, Q.cs.wordProd_reverse]

include hm hb hl hperiod hp in
/-- The coset `A_t`, listed through the stabiliser of the dominant point of one label `a₀ ∈ t`. -/
private theorem cosetA_eq (sr : Bool) {t : Finset (Vec 4)} (ht : t ∈ stableLabels 4 false sr)
    {a0 : Vec 4} (ha0 : a0 ∈ t) (k : Fin 6) (hk : k.val < 4) (h0 y : List (Fin 4))
    (P : List (List (Fin 4)))
    (H1 : wordMove h0 (domV k) = pointTwice false a0)
    (H2 : wordMove h0 (wordMove y (domV k)) = tgt sr a0)
    (H3 : ∀ w ∈ capStabWords k, (∀ a ∈ t, wordMove (h0 ++ y ++ w ++ h0.reverse) (pointTwice false a) =
      tgt sr a) → w ∈ P)
    (H4 : ∀ w ∈ P, ∀ a ∈ t, wordMove (h0 ++ y ++ w ++ h0.reverse) (pointTwice false a) = tgt sr a) :
    cosetA Q (reflection sr) (t.image (decode e)) =
      (P.map fun w => wd Q e (h0 ++ y ++ w ++ h0.reverse)).toFinset := by
  have hg := h4_gram Q e hm
  ext v
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · intro hv
    obtain ⟨M, hM⟩ := exists_represents Q e hg v
    have hc := (memA_iff Q e hg hb hl hperiod hp sr ht v M hM).1 hv a0 ha0
    have hdec := congrArg (decode e) hc
    rw [← represents_move e Q.cs hM, ← H1, ← H2, ← decode_word e Q.cs hg, ← decode_word e Q.cs hg,
      ← decode_word e Q.cs hg] at hdec
    set d := decode e (domV k)
    set H := Q.cs.wordProd (h0.map e.symm)
    set Y := Q.cs.wordProd (y.map e.symm)
    have hfix : Q.cs.geometricRepresentation ((H * Y)⁻¹ * v * H) d = d := by
      rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hdec,
        ← Glue.geometricRepresentation_mul_apply Q.cs H Y, ← Glue.geometricRepresentation_mul_apply,
        inv_mul_cancel, Glue.geometricRepresentation_one_apply]
    obtain ⟨w, hw, hwe⟩ := dom_stab Q e hm k hk _ hfix
    have hv' : v = wd Q e (h0 ++ y ++ w ++ h0.reverse) := by
      rw [wd_append, wd_append, wd_append, wd_reverse]
      change v = H * Y * Q.cs.wordProd (w.map e.symm) * H⁻¹
      rw [← hwe]
      group
    refine ⟨w, H3 w hw ?_, hv'.symm⟩
    intro a ha
    have hr := represents_word e Q.cs hg (h0 ++ y ++ w ++ h0.reverse)
    change Represents e Q.cs (wd Q e (h0 ++ y ++ w ++ h0.reverse)) _ at hr
    rw [← hv'] at hr
    have h2 := (memA_iff Q e hg hb hl hperiod hp sr ht v _ hr).1 hv a ha
    rwa [move_wordMat Q e hg] at h2
  · rintro ⟨w, hw, rfl⟩
    have hr := represents_word e Q.cs hg (h0 ++ y ++ w ++ h0.reverse)
    refine (memA_iff Q e hg hb hl hperiod hp sr ht _ _ hr).2 ?_
    intro a ha
    rw [move_wordMat Q e hg]
    exact H4 w hw a ha

end Cosets

/-! ### Records: one stable label set with the data listing its coset -/

private def eV (j : Fin 4) : V4 :=
  match j.val with
  | 0 => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 1 => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 2 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | _ => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

private theorem ofV_eV (j : Fin 4) : ofV (eV j) = simpleV j := by
  funext i
  fin_cases j <;> fin_cases i <;> rfl

/-- The images of the four simple roots under a word, in the structure model. -/
private def fmat (w : List (Fin 4)) : V4 × V4 × V4 × V4 :=
  (fwm (w.map Fin.val) (eV 0), fwm (w.map Fin.val) (eV 1), fwm (w.map Fin.val) (eV 2),
    fwm (w.map Fin.val) (eV 3))

private theorem fmat_iff (l r : List (Fin 4)) : fmat l = fmat r ↔ wordMat l = wordMat r := by
  have hj : ∀ (w : List (Fin 4)) (j : Fin 4), ofV (fwm (w.map Fin.val) (eV j)) = wordMat w j := by
    intro w j
    rw [fwm_bridge, ofV_eV]
    rfl
  constructor
  · intro h
    simp only [fmat, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    funext j
    rw [← hj l j, ← hj r j]
    fin_cases j
    · exact congrArg ofV h0
    · exact congrArg ofV h1
    · exact congrArg ofV h2
    · exact congrArg ofV h3
  · intro h
    have hh (j : Fin 4) : fwm (l.map Fin.val) (eV j) = fwm (r.map Fin.val) (eV j) :=
      ofV_injective (by rw [hj, hj, h])
    simp only [fmat, hh]

private theorem rf_invol (i : ℕ) (v : V4) : rf i (rf i v) = v := by
  rcases v with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  rcases i with _ | _ | _ | i <;> simp [rf, C2.sub, C2.add, C2.phi]

private theorem fwm_append (l r : List ℕ) (v : V4) : fwm (l ++ r) v = fwm l (fwm r v) := by
  simp [fwm, List.foldr_append]

private theorem fwm_rev_cancel (l : List ℕ) (v : V4) : fwm l.reverse (fwm l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, fwm_append]
    show fwm l.reverse (rf a (rf a (fwm l v))) = v
    rw [rf_invol, ih]

private theorem fwm_cancel_rev (l : List ℕ) (v : V4) : fwm l (fwm l.reverse v) = v := by
  simpa using fwm_rev_cancel l.reverse v

private theorem cond_fast (h0 y w : List (Fin 4)) (A B : V4) :
    wordMove (h0 ++ y ++ w ++ h0.reverse) (ofV A) = ofV B ↔
      fwm (w.map Fin.val) (fwm (h0.reverse.map Fin.val) A) =
        fwm ((y.reverse ++ h0.reverse).map Fin.val) B := by
  rw [← fwm_bridge, ofV_injective.eq_iff]
  simp only [List.map_append, List.map_reverse, fwm_append]
  constructor
  · intro h
    rw [← h, fwm_rev_cancel, fwm_rev_cancel]
  · intro h
    rw [h, fwm_cancel_rev, fwm_cancel_rev]

private theorem wordMove_append {n : ℕ} (l r : List (Fin n)) (v : Vec n) :
    wordMove (l ++ r) v = wordMove l (wordMove r v) := by
  simp [wordMove, List.foldr_append]

/-- A stable label set `t` (`labs`) with the data that lists its coset `A_t`: `rho = -(-1)^o`, `c = 120/|A_t|`,
the type `k` of the chosen label `a0`, words `h0`, `y` (`h0 · y` carries the dominant point to the target of `a0`),
the entries `(a, 2x_a, target, transported 2x_a, transported target)` and the passing parabolic words `w`, each with a
class index and a conjugator. -/
private structure HRec where
  labs : List (Vec 4)
  rho : ℤ
  c : ℕ
  k : Fin 6
  a0 : Vec 4
  A0 : V4
  B0 : V4
  h0 : List (Fin 4)
  y : List (Fin 4)
  ent : List (Vec 4 × V4 × V4 × V4 × V4)
  pass : List (List (Fin 4) × ℕ × List (Fin 4))
/-- The class representatives (one shortest word per conjugacy class met). -/
private def repW (j : ℕ) : List (Fin 4) :=
  ([[], [0], [1, 0], [2, 0], [3, 2], [2, 1, 0], [3, 1, 0], [3, 2, 0], [3, 2, 1], [3, 2, 1, 0], [3, 2, 3, 2], [3, 2, 3, 2, 0], [3, 2, 3, 2, 1], [3, 2, 3, 2, 1, 0], [3, 2, 3, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 3, 1, 2, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0], [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0, 1, 0]] : List (List (Fin 4))).getD j []

/-- The 14 records of the label map S (data, checked below by kernel reduction). -/
private def recF0 : HRec where
  labs := [![(0, 0), (0, 1), (0, 2), (1, 1)]]
  rho := 1
  c := 1
  k := 0
  a0 := ![(0, 0), (0, 1), (0, 2), (1, 1)]
  A0 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩
  B0 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (0, 1), (0, 2), (1, 1)], ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩)]
  pass := [([], 1, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2], 3, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3], 7, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 2, 3], 3, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3], 11, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 2, 3, 2, 3], 3, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3, 2, 3], 11, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 2, 3, 2, 3, 2, 3], 3, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3, 2, 3, 2, 3], 7, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1], 3, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2], 6, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([1, 2, 3], 21, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([1, 2, 2, 3], 19, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3], 24, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([1, 2, 2, 3, 2, 3], 6, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([1, 2, 3, 2, 3, 2, 3], 24, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([1, 2, 2, 3, 2, 3, 2, 3], 7, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 2, 3, 2, 3], 21, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 7, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 1], 6, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 1, 2], 3, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 1, 2, 3], 7, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 1, 2, 2, 3], 21, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1, 0]),
    ([2, 1, 2, 3, 2, 3], 7, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 1, 2, 2, 3, 2, 3], 24, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([2, 1, 2, 3, 2, 3, 2, 3], 6, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 1, 2, 2, 3, 2, 3, 2, 3], 24, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 19, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 21, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([3, 2, 1], 21, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([3, 2, 1, 2], 7, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 1, 2, 3], 3, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([3, 2, 1, 2, 2, 3], 6, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 2, 1, 2, 3, 2, 3], 21, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([3, 2, 1, 2, 2, 3, 2, 3], 19, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 2, 1, 2, 3, 2, 3, 2, 3], 24, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 6, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 24, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 7, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 3, 2, 1], 7, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 3, 2, 1, 2], 21, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 1, 2, 3], 7, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 3, 2, 1, 2, 2, 3], 24, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 3, 2, 1, 2, 3, 2, 3], 6, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3], 24, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 19, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 21, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 6, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 1], 3, [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 1, 2], 19, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 1, 2, 3], 24, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 2, 3, 2, 1, 2, 2, 3], 11, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3], 30, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 6, [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 30, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 6, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 24, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 11, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([3, 2, 3, 2, 1], 24, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([3, 2, 3, 2, 1, 2], 7, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 3, 2, 1, 2, 3], 21, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([3, 2, 3, 2, 1, 2, 2, 3], 7, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3], 3, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3], 6, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 21, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 19, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 24, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 6, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 1, 2, 3, 2, 1], 11, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 1, 2, 3, 2, 1, 2], 24, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([3, 1, 2, 3, 2, 1, 2, 3], 19, [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3], 3, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 11, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 24, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 6, [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 30, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 6, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 30, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0]),
    ([2, 3, 1, 2, 3, 2, 1], 24, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2], 11, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3], 30, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 2, 1, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 6, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 30, [2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 6, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 24, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 11, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 19, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1], 6, [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2], 30, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 11, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 24, [3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 19, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 3, [3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 11, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 24, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 6, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 30, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1], 30, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 6, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 30, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 6, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 24, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 11, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 3, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 19, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 24, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 11, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1], 19, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 21, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 19, [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 21, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 19, [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 30, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 19, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 33, []),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 19, [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 30, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0])]

private def recF1 : HRec where
  labs := [![(0, 2), (1, 3), (2, 4), (2, 3)]]
  rho := 1
  c := 10
  k := 2
  a0 := ![(0, 2), (1, 3), (2, 4), (2, 3)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  y := [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  ent := [(![(0, 2), (1, 3), (2, 4), (2, 3)], ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([], 3, [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0], 12, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([0, 1], 3, [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0, 0, 1], 12, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([0, 1, 0, 1], 3, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0, 0, 1, 0, 1], 19, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3], 19, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 0], 24, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([3, 0, 1], 19, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 0, 0, 1], 24, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([3, 0, 1, 0, 1], 19, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 0, 0, 1, 0, 1], 33, [])]

private def recF2 : HRec where
  labs := [![(-1, 0), (0, 0), (0, 0), (0, 0)]]
  rho := 1
  c := 1
  k := 0
  a0 := ![(-1, 0), (0, 0), (0, 0), (0, 0)]
  A0 := ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩
  B0 := ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩
  h0 := [0]
  y := []
  ent := [(![(-1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩)]
  pass := [([], 0, []),
    ([2], 1, [1, 2, 0, 1]),
    ([2, 3], 4, [2]),
    ([2, 2, 3], 1, [2, 3, 2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 3], 10, [2]),
    ([2, 2, 3, 2, 3], 1, [3, 1, 2, 0, 1]),
    ([2, 3, 2, 3, 2, 3], 10, []),
    ([2, 2, 3, 2, 3, 2, 3], 1, [2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 3, 2, 3, 2, 3], 4, []),
    ([2, 2, 3, 2, 3, 2, 3, 2, 3], 1, [3, 2, 3, 1, 2, 0, 1]),
    ([1], 1, [0, 1]),
    ([1, 2], 2, [0, 1, 2, 0]),
    ([1, 2, 3], 8, [3, 1]),
    ([1, 2, 2, 3], 3, [0, 1, 2, 3, 2, 3]),
    ([1, 2, 3, 2, 3], 12, [3, 1]),
    ([1, 2, 2, 3, 2, 3], 2, [3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 3, 2, 3], 12, [1]),
    ([1, 2, 2, 3, 2, 3, 2, 3], 4, [3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 2, 3, 2, 3], 8, [1]),
    ([1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 4, [1, 2, 1]),
    ([2, 1], 2, [0, 1, 2]),
    ([2, 1, 2], 1, [2, 0, 1]),
    ([2, 1, 2, 3], 4, [3, 1]),
    ([2, 1, 2, 2, 3], 8, [3]),
    ([2, 1, 2, 3, 2, 3], 4, [2, 3, 1, 2, 1]),
    ([2, 1, 2, 2, 3, 2, 3], 12, [2, 1]),
    ([2, 1, 2, 3, 2, 3, 2, 3], 2, [2, 3, 0, 1, 2, 0]),
    ([2, 1, 2, 2, 3, 2, 3, 2, 3], 12, [2, 3, 1]),
    ([2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [0, 1, 2, 3, 1, 2, 3]),
    ([2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 8, [1, 2]),
    ([3, 2, 1], 8, []),
    ([3, 2, 1, 2], 4, [1]),
    ([3, 2, 1, 2, 3], 1, [3, 2, 0, 1]),
    ([3, 2, 1, 2, 2, 3], 2, [3, 0, 1, 2]),
    ([3, 2, 1, 2, 3, 2, 3], 8, [3, 1, 2]),
    ([3, 2, 1, 2, 2, 3, 2, 3], 3, [3, 0, 1, 2, 3, 1, 2, 3]),
    ([3, 2, 1, 2, 3, 2, 3, 2, 3], 12, [2, 3, 2]),
    ([3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 2, [3, 2, 3, 0, 1, 2, 0]),
    ([3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 12, [2, 3]),
    ([3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 4, [1, 2, 3, 2, 1]),
    ([2, 3, 2, 1], 4, [2, 1]),
    ([2, 3, 2, 1, 2], 8, [2]),
    ([2, 3, 2, 1, 2, 3], 4, [3, 2, 3, 2, 1]),
    ([2, 3, 2, 1, 2, 2, 3], 12, [3]),
    ([2, 3, 2, 1, 2, 3, 2, 3], 2, [2, 3, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3], 12, [3, 2]),
    ([2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 3, [2, 3, 0, 1, 2, 3, 1, 2, 3]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 8, [2, 3, 1, 2]),
    ([2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 2, [2, 3, 0, 1, 2]),
    ([2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 1, [2, 3, 2, 0, 1]),
    ([1, 2, 3, 2, 1], 1, [3, 1, 2, 3, 1, 2, 0, 1]),
    ([1, 2, 3, 2, 1, 2], 3, [0, 1, 2, 3, 0, 1, 2, 3]),
    ([1, 2, 3, 2, 1, 2, 3], 12, [1, 2, 1]),
    ([1, 2, 3, 2, 1, 2, 2, 3], 10, [3, 1]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3], 15, [3, 1]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 2, [3, 1, 2, 3, 0, 1, 2]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 15, [1, 2]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 2, [2, 3, 1, 2, 3, 0, 1, 2]),
    ([1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 12, [1, 2]),
    ([1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 10, [1, 2, 1]),
    ([3, 2, 3, 2, 1], 12, []),
    ([3, 2, 3, 2, 1, 2], 4, [2, 3, 2, 1]),
    ([3, 2, 3, 2, 1, 2, 3], 8, [3, 2]),
    ([3, 2, 3, 2, 1, 2, 2, 3], 4, [3, 2, 1]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3], 1, [3, 2, 3, 2, 0, 1]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3], 2, [3, 2, 3, 0, 1, 2]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 8, [2, 3, 2]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 12, [2]),
    ([3, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 2, [2, 3, 2, 3, 0, 1, 2]),
    ([3, 1, 2, 3, 2, 1], 10, [1]),
    ([3, 1, 2, 3, 2, 1, 2], 12, [1, 2, 3]),
    ([3, 1, 2, 3, 2, 1, 2, 3], 3, [3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3], 1, [1, 2, 3, 1, 2, 0, 1]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 10, [3, 1, 2, 1]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 12, [3, 1, 2]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 2, [3, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 15, [3, 1, 2]),
    ([3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 2, [1, 2, 3, 0, 1, 2]),
    ([3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 15, [1]),
    ([2, 3, 1, 2, 3, 2, 1], 12, [1, 2, 3, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2], 10, [2, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3], 15, [3]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 2, [1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 15, [2, 3, 1, 2]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 2, [1, 2, 3, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 12, [2, 3, 1, 2]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 10, [2, 3, 1, 2, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 1, [1, 2, 3, 2, 0, 1]),
    ([2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [2, 3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([3, 2, 3, 1, 2, 3, 2, 1], 2, [3, 1, 2, 3, 0, 1, 2, 0]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2], 15, []),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 10, [3, 2, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 12, [1, 2, 3, 2]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 3, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 1, [3, 1, 2, 3, 2, 0, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 10, [1, 2, 3, 2, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 12, [3, 2, 3, 1, 2]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 2, [1, 2, 3, 2, 3, 0, 1, 2]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 15, [2, 3, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1], 15, [2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 2, [2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 15, [3, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 2, [1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 12, [3, 1, 2, 3, 1, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 10, [3, 2, 3, 2, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 1, [2, 3, 1, 2, 3, 2, 0, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 12, [1, 2, 3, 1, 2]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 10, [2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1], 3, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 8, [1, 2, 3, 2]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 3, [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 8, [1, 2, 3, 1, 2]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 3, [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 15, [1, 2, 3, 1, 2]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 3, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 19, []),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 15, [1, 2, 3, 2])]

private def recF3 : HRec where
  labs := [![(0, 0), (0, 0), (-1, 0), (0, 0)]]
  rho := 1
  c := 10
  k := 2
  a0 := ![(0, 0), (0, 0), (-1, 0), (0, 0)]
  A0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  B0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  h0 := [2]
  y := []
  ent := [(![(0, 0), (0, 0), (-1, 0), (0, 0)], ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([], 0, []),
    ([0], 1, []),
    ([0, 1], 2, [0]),
    ([0, 0, 1], 1, [0, 1]),
    ([0, 1, 0, 1], 2, []),
    ([0, 0, 1, 0, 1], 1, [1]),
    ([3], 1, [2, 3, 2, 3, 1, 2, 0, 1]),
    ([3, 0], 3, [2, 3, 2, 3]),
    ([3, 0, 1], 6, [0]),
    ([3, 0, 0, 1], 3, [0, 1, 2, 3, 2, 3]),
    ([3, 0, 1, 0, 1], 6, []),
    ([3, 0, 0, 1, 0, 1], 3, [1, 2, 3, 2, 3])]

private def recF4 : HRec where
  labs := [![(0, 0), (0, 1), (0, 2), (1, 1)], ![(0, 2), (1, 3), (2, 4), (2, 3)]]
  rho := -1
  c := 30
  k := 2
  a0 := ![(0, 2), (1, 3), (2, 4), (2, 3)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  y := [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  ent := [(![(0, 0), (0, 1), (0, 2), (1, 1)], ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 2), (1, 3), (2, 4), (2, 3)], ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([], 3, [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0, 0, 1, 0, 1], 19, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3], 19, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([3, 0, 0, 1, 0, 1], 33, [])]

private def recF5 : HRec where
  labs := [![(0, 0), (0, 1), (0, 2), (1, 1)], ![(-1, 0), (0, 0), (0, 0), (0, 0)]]
  rho := -1
  c := 30
  k := 0
  a0 := ![(0, 0), (0, 1), (0, 2), (1, 1)]
  A0 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩
  B0 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (0, 1), (0, 2), (1, 1)], ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(-1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩)]
  pass := [([], 1, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 1, 2], 3, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 19, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0])]

private def recF6 : HRec where
  labs := [![(0, 1), (0, 1), (0, 1), (0, 1)], ![(0, 1), (0, 1), (0, 1), (1, 0)]]
  rho := 1
  c := 30
  k := 0
  a0 := ![(0, 1), (0, 1), (0, 1), (0, 1)]
  A0 := ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩
  B0 := ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩
  h0 := [1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 1), (0, 1), (0, 1), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩, ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (0, 1), (0, 1), (1, 0)], ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -8⟩, ⟨-4, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-4, -8⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩)]
  pass := [([], 3, [0, 1, 2, 3, 2, 3, 1]),
    ([2, 2, 3], 5, [0, 1, 2, 3, 2, 3, 0, 1]),
    ([1], 5, [0, 1, 2, 3, 2, 3, 1]),
    ([1, 2, 2, 3], 3, [0, 1, 2, 3, 2, 3, 0, 1])]

private def recF7 : HRec where
  labs := [![(0, 1), (0, 1), (1, 1), (1, 1)], ![(0, 1), (1, 1), (1, 1), (0, 1)]]
  rho := 1
  c := 12
  k := 0
  a0 := ![(0, 1), (0, 1), (1, 1), (1, 1)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩
  h0 := [1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 1), (0, 1), (1, 1), (1, 1)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 2⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -2⟩⟩, ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 6⟩⟩, ⟨⟨2, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩, ⟨4, 6⟩⟩)]
  pass := [([1, 2], 3, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 2, 3, 2, 3], 8, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]),
    ([2, 1, 2], 8, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([3, 2, 1, 2], 3, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 15, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]),
    ([2, 3, 2, 1, 2], 15, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([3, 2, 3, 2, 1, 2], 3, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([3, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 19, [0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0])]

private def recF8 : HRec where
  labs := [![(1, 0), (0, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)]]
  rho := 1
  c := 12
  k := 0
  a0 := ![(1, 0), (0, 0), (0, 0), (0, 0)]
  A0 := ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  B0 := ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  h0 := [1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨-2, -4⟩, ⟨-2, -6⟩, ⟨-4, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩)]
  pass := [([1, 2, 3, 2, 3, 1, 2, 3, 2, 1], 1, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 3, [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 7, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 3, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 11, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 3, [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 11, [1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 7, [1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1])]

private def recF9 : HRec where
  labs := [![(-1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0), (0, 0)]]
  rho := -1
  c := 30
  k := 2
  a0 := ![(0, 0), (0, 0), (-1, 0), (0, 0)]
  A0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  B0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  h0 := [2]
  y := []
  ent := [(![(-1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 0), (0, 0), (-1, 0), (0, 0)], ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([], 0, []),
    ([0, 0, 1, 0, 1], 1, [1]),
    ([3], 1, [2, 3, 2, 3, 1, 2, 0, 1]),
    ([3, 0, 0, 1, 0, 1], 3, [1, 2, 3, 2, 3])]

private def recF10 : HRec where
  labs := [![(0, 1), (0, 1), (1, 1), (1, 1)], ![(0, 1), (1, 1), (1, 1), (0, 1)], ![(0, 2), (1, 3), (2, 4), (2, 3)]]
  rho := -1
  c := 60
  k := 2
  a0 := ![(0, 2), (1, 3), (2, 4), (2, 3)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  y := [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2]
  ent := [(![(0, 1), (0, 1), (1, 1), (1, 1)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 2⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -2⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 2), (1, 3), (2, 4), (2, 3)], ⟨⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 4⟩, ⟨0, 0⟩⟩, ⟨⟨0, -2⟩, ⟨0, 0⟩, ⟨-2, -4⟩, ⟨0, 0⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([], 3, [2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([3], 19, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0])]

private def recF11 : HRec where
  labs := [![(1, 0), (0, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0), (0, 0)]]
  rho := -1
  c := 60
  k := 2
  a0 := ![(0, 0), (0, 0), (-1, 0), (0, 0)]
  A0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  B0 := ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩
  h0 := [2]
  y := []
  ent := [(![(1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 0), (0, 0), (-1, 0), (0, 0)], ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨22, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩)]
  pass := [([0], 1, []),
    ([3, 0], 3, [2, 3, 2, 3])]

private def recF12 : HRec where
  labs := [![(0, 1), (0, 1), (0, 1), (0, 1)], ![(0, 1), (0, 1), (0, 1), (1, 0)], ![(0, 1), (0, 1), (1, 1), (1, 1)], ![(0, 1), (1, 1), (1, 1), (0, 1)]]
  rho := -1
  c := 120
  k := 0
  a0 := ![(0, 1), (0, 1), (0, 1), (0, 1)]
  A0 := ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩
  B0 := ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩
  h0 := [1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 1), (0, 1), (0, 1), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩, ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (0, 1), (0, 1), (1, 0)], ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -8⟩, ⟨-4, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-4, -8⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩),
    (![(0, 1), (0, 1), (1, 1), (1, 1)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 2⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨2, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩, ⟨4, 6⟩⟩, ⟨⟨2, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩, ⟨4, 6⟩⟩),
    (![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -2⟩⟩, ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩⟩, ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩⟩)]
  pass := [([], 3, [0, 1, 2, 3, 2, 3, 1])]

private def recF13 : HRec where
  labs := [![(0, 1), (0, 1), (0, 1), (0, 1)], ![(0, 1), (0, 1), (0, 1), (1, 0)], ![(1, 0), (0, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)]]
  rho := -1
  c := 120
  k := 0
  a0 := ![(0, 1), (0, 1), (0, 1), (0, 1)]
  A0 := ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩
  B0 := ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩
  h0 := [1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 1), (0, 1), (0, 1), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 6⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩, ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (0, 1), (0, 1), (1, 0)], ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -8⟩, ⟨-4, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-4, -8⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩),
    (![(1, 0), (0, 0), (0, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩)]
  pass := [([], 3, [0, 1, 2, 3, 2, 3, 1])]

private def recF : List HRec := [recF0, recF1, recF2, recF3, recF4, recF5, recF6, recF7, recF8, recF9, recF10, recF11, recF12, recF13]

private def goodF : Finset (Vec 4) := {![(0, 0), (0, 1), (0, 2), (1, 1)], ![(0, 1), (0, 1), (0, 1), (0, 1)], ![(0, 1), (0, 1), (0, 1), (1, 0)], ![(0, 1), (0, 1), (1, 1), (1, 1)], ![(0, 1), (1, 1), (1, 1), (0, 1)], ![(0, 2), (1, 3), (2, 4), (2, 3)], ![(1, 0), (0, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(-1, 0), (0, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (-1, 0), (0, 0)]}

/-- The 16 records of the label map SR (data, checked below by kernel reduction). -/
private def recT0 : HRec where
  labs := [![(0, 1), (0, 2), (1, 3), (2, 2)]]
  rho := 1
  c := 6
  k := 1
  a0 := ![(0, 1), (0, 2), (1, 3), (2, 2)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  ent := [(![(0, 1), (0, 2), (1, 3), (2, 2)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩)]
  pass := [([], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2], 8, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]),
    ([2, 3], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 2, 3], 8, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 2, 3, 2, 3], 15, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 2, 3, 2, 3, 2, 3], 19, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 3, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 2, 3, 2, 3, 2, 3, 2, 3], 15, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]),
    ([0], 19, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2], 21, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 0, 1]),
    ([0, 2, 3], 19, [3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2, 2, 3], 21, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0, 1]),
    ([0, 2, 3, 2, 3], 19, [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2, 2, 3, 2, 3], 30, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([0, 2, 3, 2, 3, 2, 3], 19, [2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2, 2, 3, 2, 3, 2, 3], 33, []),
    ([0, 2, 3, 2, 3, 2, 3, 2, 3], 19, [1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2, 2, 3, 2, 3, 2, 3, 2, 3], 30, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 0])]

private def recT1 : HRec where
  labs := [![(1, 1), (2, 2), (2, 3), (2, 2)]]
  rho := 1
  c := 5
  k := 3
  a0 := ![(1, 1), (2, 2), (2, 3), (2, 2)]
  A0 := ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨4, 6⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-2, -2⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  y := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  ent := [(![(1, 1), (2, 2), (2, 3), (2, 2)], ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨4, 6⟩, ⟨2, 2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩)]
  pass := [([], 3, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1], 19, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2], 24, [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([1, 1, 2], 5, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 1, 2], 24, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([1, 1, 2, 1, 2], 5, [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0], 5, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([0, 1], 24, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([0, 1, 2], 19, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 1, 1, 2], 3, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0, 1, 2, 1, 2], 5, [3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([0, 1, 1, 2, 1, 2], 24, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([1, 0], 24, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([1, 0, 1], 5, [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1, 0, 1, 2], 24, [2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0]),
    ([1, 0, 1, 1, 2], 5, [2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1, 0, 1, 2, 1, 2], 3, [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 0, 1, 1, 2, 1, 2], 19, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 0], 19, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 0, 1], 24, [3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]),
    ([2, 1, 0, 1, 2], 19, [2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 0, 1, 1, 2], 24, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 0]),
    ([2, 1, 0, 1, 2, 1, 2], 19, [3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 0, 1, 1, 2, 1, 2], 33, [])]

private def recT2 : HRec where
  labs := [![(0, 0), (-1, 0), (0, 0), (0, 0)]]
  rho := 1
  c := 6
  k := 1
  a0 := ![(0, 0), (-1, 0), (0, 0), (0, 0)]
  A0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  B0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  h0 := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := []
  ent := [(![(0, 0), (-1, 0), (0, 0), (0, 0)], ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩)]
  pass := [([], 0, []),
    ([2], 1, [1, 2, 0, 1]),
    ([2, 3], 4, [2]),
    ([2, 2, 3], 1, [2, 3, 2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 3], 10, [2]),
    ([2, 2, 3, 2, 3], 1, [3, 1, 2, 0, 1]),
    ([2, 3, 2, 3, 2, 3], 10, []),
    ([2, 2, 3, 2, 3, 2, 3], 1, [2, 3, 1, 2, 0, 1]),
    ([2, 3, 2, 3, 2, 3, 2, 3], 4, []),
    ([2, 2, 3, 2, 3, 2, 3, 2, 3], 1, [3, 2, 3, 1, 2, 0, 1]),
    ([0], 1, []),
    ([0, 2], 3, []),
    ([0, 2, 3], 7, [2]),
    ([0, 2, 2, 3], 3, [2, 3, 2, 3]),
    ([0, 2, 3, 2, 3], 11, [2]),
    ([0, 2, 2, 3, 2, 3], 3, [3]),
    ([0, 2, 3, 2, 3, 2, 3], 11, []),
    ([0, 2, 2, 3, 2, 3, 2, 3], 3, [2, 3]),
    ([0, 2, 3, 2, 3, 2, 3, 2, 3], 7, []),
    ([0, 2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [3, 2, 3])]

private def recT3 : HRec where
  labs := [![(0, 0), (0, 0), (0, 0), (-1, 0)]]
  rho := 1
  c := 5
  k := 3
  a0 := ![(0, 0), (0, 0), (0, 0), (-1, 0)]
  A0 := ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩
  B0 := ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩
  h0 := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  y := []
  ent := [(![(0, 0), (0, 0), (0, 0), (-1, 0)], ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩)]
  pass := [([], 0, []),
    ([1], 1, [0, 1]),
    ([1, 2], 2, [0, 1, 2, 0]),
    ([1, 1, 2], 1, [1, 2, 0, 1]),
    ([1, 2, 1, 2], 2, [0, 1, 2]),
    ([1, 1, 2, 1, 2], 1, [2, 0, 1]),
    ([0], 1, []),
    ([0, 1], 2, [0]),
    ([0, 1, 2], 5, [2, 0]),
    ([0, 1, 1, 2], 3, []),
    ([0, 1, 2, 1, 2], 5, [0]),
    ([0, 1, 1, 2, 1, 2], 2, [2, 0]),
    ([1, 0], 2, []),
    ([1, 0, 1], 1, [1]),
    ([1, 0, 1, 2], 2, [1, 2, 0]),
    ([1, 0, 1, 1, 2], 5, [2]),
    ([1, 0, 1, 2, 1, 2], 3, [1]),
    ([1, 0, 1, 1, 2, 1, 2], 5, [0, 1]),
    ([2, 1, 0], 5, []),
    ([2, 1, 0, 1], 2, [1, 2]),
    ([2, 1, 0, 1, 2], 1, [2, 1]),
    ([2, 1, 0, 1, 1, 2], 2, [2]),
    ([2, 1, 0, 1, 2, 1, 2], 5, [1]),
    ([2, 1, 0, 1, 1, 2, 1, 2], 3, [0, 1])]

private def recT4 : HRec where
  labs := [![(0, 0), (0, 0), (0, 1), (0, 1)], ![(0, 0), (0, 0), (1, 0), (0, 1)]]
  rho := 1
  c := 20
  k := 0
  a0 := ![(0, 0), (0, 0), (0, 1), (0, 1)]
  A0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩
  B0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  h0 := [1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (0, 0), (0, 1), (0, 1)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 0), (0, 0), (1, 0), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨6, 8⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-2, -2⟩, ⟨0, -2⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩)]
  pass := [([3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 1, [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1]),
    ([3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 3, [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 6, [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 6, [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1])]

private def recT5 : HRec where
  labs := [![(0, 0), (1, 0), (1, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)]]
  rho := 1
  c := 12
  k := 0
  a0 := ![(0, 0), (1, 0), (1, 0), (0, 0)]
  A0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩
  B0 := ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  h0 := [3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (1, 0), (1, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩, ⟨⟨-2, -4⟩, ⟨-2, -6⟩, ⟨-4, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩)]
  pass := [([1, 2, 3, 2, 3, 1, 2, 3, 2, 1], 1, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 3, [3, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 7, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 3, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 11, [1, 2, 3, 2, 3, 1, 2, 3, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 3, [2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 11, [1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 7, [1, 2, 3, 2, 3, 1, 2, 3, 1, 2, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1])]

private def recT6 : HRec where
  labs := [![(0, 0), (1, 0), (1, 1), (1, 1)], ![(1, 0), (1, 0), (1, 1), (1, 1)]]
  rho := 1
  c := 20
  k := 0
  a0 := ![(0, 0), (1, 0), (1, 1), (1, 1)]
  A0 := ⟨⟨2, 2⟩, ⟨4, 4⟩, ⟨6, 8⟩, ⟨4, 6⟩⟩
  B0 := ⟨⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩
  h0 := [1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨2, 2⟩, ⟨4, 4⟩, ⟨6, 8⟩, ⟨4, 6⟩⟩, ⟨⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩⟩, ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨0, 2⟩⟩)]
  pass := [([2, 3], 12, [0, 1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 2, 3], 3, [0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1, 2, 3], 3, [3, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1, 2, 2, 3], 12, [0, 1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([2, 1, 2, 3], 19, [3, 0, 1, 2, 3, 2, 1, 0]),
    ([2, 1, 2, 2, 3], 3, [0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1])]

private def recT7 : HRec where
  labs := [![(0, 1), (0, 2), (1, 3), (2, 2)], ![(1, 1), (2, 2), (2, 3), (2, 2)]]
  rho := -1
  c := 30
  k := 1
  a0 := ![(0, 1), (0, 2), (1, 3), (2, 2)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  ent := [(![(0, 1), (0, 2), (1, 3), (2, 2)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩),
    (![(1, 1), (2, 2), (2, 3), (2, 2)], ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨4, 6⟩, ⟨2, 2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 28⟩, ⟨14, 24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 28⟩, ⟨14, 24⟩⟩)]
  pass := [([], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([2, 2, 3, 2, 3, 2, 3], 19, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0], 19, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([0, 2, 2, 3, 2, 3, 2, 3], 33, [])]

private def recT8 : HRec where
  labs := [![(0, 1), (1, 1), (1, 1), (0, 1)], ![(1, 0), (1, 1), (1, 1), (0, 1)]]
  rho := 1
  c := 12
  k := 0
  a0 := ![(0, 1), (1, 1), (1, 1), (0, 1)]
  A0 := ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩
  B0 := ⟨⟨-2, -2⟩, ⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-2, -4⟩⟩
  h0 := [1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [1, 2, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-2, -4⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 1), (1, 1), (0, 1)], ⟨⟨2, 2⟩, ⟨2, 4⟩, ⟨4, 6⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩, ⟨4, 6⟩⟩)]
  pass := [([1, 2, 3, 2, 3, 1, 2, 3, 2, 1], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2], 8, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 8, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3], 15, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 19, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3], 3, [1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3, 2, 3], 15, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 0])]

private def recT9 : HRec where
  labs := [![(0, 0), (-1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (-1, 0)]]
  rho := -1
  c := 30
  k := 1
  a0 := ![(0, 0), (-1, 0), (0, 0), (0, 0)]
  A0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  B0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  h0 := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := []
  ent := [(![(0, 0), (-1, 0), (0, 0), (0, 0)], ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩),
    (![(0, 0), (0, 0), (0, 0), (-1, 0)], ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨16, 28⟩, ⟨14, 22⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨16, 28⟩, ⟨14, 22⟩⟩)]
  pass := [([], 0, []),
    ([2, 2, 3], 1, [2, 3, 2, 3, 1, 2, 0, 1]),
    ([0], 1, []),
    ([0, 2, 2, 3], 3, [2, 3, 2, 3])]

private def recT10 : HRec where
  labs := [![(0, 0), (0, 0), (0, 1), (0, 1)], ![(0, 0), (0, 0), (1, 0), (0, 1)], ![(0, 0), (-1, 0), (0, 0), (0, 0)]]
  rho := -1
  c := 60
  k := 1
  a0 := ![(0, 0), (-1, 0), (0, 0), (0, 0)]
  A0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  B0 := ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩
  h0 := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := []
  ent := [(![(0, 0), (0, 0), (0, 1), (0, 1)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩),
    (![(0, 0), (0, 0), (1, 0), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨6, 8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-4, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩),
    (![(0, 0), (-1, 0), (0, 0), (0, 0)], ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨-6, -8⟩, ⟨-12, -16⟩, ⟨-16, -24⟩, ⟨-12, -20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩)]
  pass := [([2, 2, 3, 2, 3], 1, [3, 1, 2, 0, 1]),
    ([0, 2, 2, 3, 2, 3], 3, [3])]

private def recT11 : HRec where
  labs := [![(0, 0), (1, 0), (1, 0), (0, 0)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (-1, 0)]]
  rho := -1
  c := 60
  k := 3
  a0 := ![(0, 0), (0, 0), (0, 0), (-1, 0)]
  A0 := ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩
  B0 := ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩
  h0 := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  y := []
  ent := [(![(0, 0), (1, 0), (1, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩),
    (![(0, 0), (0, 0), (0, 0), (-1, 0)], ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨-6, -10⟩, ⟨-12, -20⟩, ⟨-18, -30⟩, ⟨-16, -24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩)]
  pass := [([2, 1, 0, 1, 2], 1, [2, 1]),
    ([2, 1, 0, 1, 1, 2, 1, 2], 3, [0, 1])]

private def recT12 : HRec where
  labs := [![(0, 0), (1, 0), (1, 1), (1, 1)], ![(0, 1), (0, 2), (1, 3), (2, 2)], ![(1, 0), (1, 0), (1, 1), (1, 1)]]
  rho := -1
  c := 60
  k := 1
  a0 := ![(0, 1), (0, 2), (1, 3), (2, 2)]
  A0 := ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  y := [1, 0, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1]
  ent := [(![(0, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨2, 2⟩, ⟨4, 4⟩, ⟨6, 8⟩, ⟨4, 6⟩⟩, ⟨⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (0, 2), (1, 3), (2, 2)], ⟨⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 6⟩, ⟨2, 2⟩⟩, ⟨⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩),
    (![(1, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨4, 8⟩⟩)]
  pass := [([], 3, [1, 2, 3, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1]),
    ([0], 19, [1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0])]

private def recT13 : HRec where
  labs := [![(0, 1), (1, 1), (1, 1), (0, 1)], ![(1, 0), (1, 1), (1, 1), (0, 1)], ![(1, 1), (2, 2), (2, 3), (2, 2)]]
  rho := -1
  c := 60
  k := 3
  a0 := ![(1, 1), (2, 2), (2, 3), (2, 2)]
  A0 := ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨4, 6⟩, ⟨2, 2⟩⟩
  B0 := ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-2, -2⟩⟩
  h0 := [1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  y := [3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3]
  ent := [(![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-2, -4⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 0), (1, 1), (1, 1), (0, 1)], ⟨⟨2, 2⟩, ⟨2, 4⟩, ⟨4, 6⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(1, 1), (2, 2), (2, 3), (2, 2)], ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨4, 6⟩, ⟨2, 2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-2, -2⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩)]
  pass := [([], 3, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 1]),
    ([1], 19, [3, 2, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 2, 1, 0])]

private def recT14 : HRec where
  labs := [![(0, 0), (0, 0), (0, 1), (0, 1)], ![(0, 0), (0, 0), (1, 0), (0, 1)], ![(0, 0), (1, 0), (1, 1), (1, 1)], ![(1, 0), (1, 0), (1, 1), (1, 1)]]
  rho := -1
  c := 120
  k := 0
  a0 := ![(0, 0), (0, 0), (0, 1), (0, 1)]
  A0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩
  B0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  h0 := [1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [3, 2, 1, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (0, 0), (0, 1), (0, 1)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩, ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 0), (0, 0), (1, 0), (0, 1)], ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 10⟩, ⟨6, 8⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -2⟩, ⟨-2, -2⟩, ⟨0, -2⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -6⟩, ⟨-6, -10⟩, ⟨-6, -8⟩⟩),
    (![(0, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨2, 2⟩, ⟨4, 4⟩, ⟨6, 8⟩, ⟨4, 6⟩⟩, ⟨⟨0, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨2, 2⟩, ⟨4, 4⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-2, -4⟩⟩),
    (![(1, 0), (1, 0), (1, 1), (1, 1)], ⟨⟨0, -2⟩, ⟨-2, -4⟩, ⟨-2, -4⟩, ⟨-2, -4⟩⟩, ⟨⟨-2, -2⟩, ⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨2, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨2, 6⟩, ⟨4, 8⟩, ⟨4, 6⟩⟩)]
  pass := [([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3, 2, 3, 2, 3], 3, [3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 1, 2, 3, 0, 1])]

private def recT15 : HRec where
  labs := [![(0, 0), (1, 0), (1, 0), (0, 0)], ![(0, 1), (1, 1), (1, 1), (0, 1)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(1, 0), (1, 1), (1, 1), (0, 1)]]
  rho := -1
  c := 120
  k := 0
  a0 := ![(0, 0), (1, 0), (1, 0), (0, 0)]
  A0 := ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩
  B0 := ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩
  h0 := [3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 3, 2, 1, 0, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  y := [1, 2, 3, 2, 1, 3, 2, 3, 2, 1, 0]
  ent := [(![(0, 0), (1, 0), (1, 0), (0, 0)], ⟨⟨-2, -4⟩, ⟨-4, -8⟩, ⟨-6, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨-4, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩),
    (![(0, 1), (1, 1), (1, 1), (0, 1)], ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, -2⟩, ⟨-2, -2⟩⟩, ⟨⟨-2, -2⟩, ⟨-2, -4⟩, ⟨-4, -6⟩, ⟨-2, -4⟩⟩, ⟨⟨2, 2⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨4, 8⟩⟩, ⟨⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩, ⟨2, 2⟩⟩),
    (![(1, 0), (1, 0), (0, 0), (0, 0)], ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨2, 4⟩, ⟨4, 8⟩, ⟨6, 12⟩, ⟨6, 10⟩⟩, ⟨⟨-2, -4⟩, ⟨-2, -6⟩, ⟨-4, -8⟩, ⟨-4, -6⟩⟩, ⟨⟨-2, -4⟩, ⟨-6, -8⟩, ⟨-8, -12⟩, ⟨-6, -10⟩⟩),
    (![(1, 0), (1, 1), (1, 1), (0, 1)], ⟨⟨2, 2⟩, ⟨2, 4⟩, ⟨4, 6⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 2⟩⟩, ⟨⟨0, 0⟩, ⟨2, 2⟩, ⟨2, 4⟩, ⟨2, 4⟩⟩, ⟨⟨0, 0⟩, ⟨-2, -2⟩, ⟨-2, -4⟩, ⟨-2, -2⟩⟩)]
  pass := [([1, 2, 3, 2, 3, 1, 2, 3, 2, 1, 2, 2, 3], 3, [1, 2, 3, 2, 3, 1, 2, 3, 0, 1])]

private def recT : List HRec := [recT0, recT1, recT2, recT3, recT4, recT5, recT6, recT7, recT8, recT9, recT10, recT11, recT12, recT13, recT14, recT15]

private def goodT : Finset (Vec 4) := {![(0, 0), (0, 0), (0, 1), (0, 1)], ![(0, 0), (0, 0), (1, 0), (0, 1)], ![(0, 0), (1, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (1, 1), (1, 1)], ![(0, 1), (0, 2), (1, 3), (2, 2)], ![(0, 1), (1, 1), (1, 1), (0, 1)], ![(1, 0), (1, 0), (0, 0), (0, 0)], ![(1, 0), (1, 0), (1, 1), (1, 1)], ![(1, 0), (1, 1), (1, 1), (0, 1)], ![(1, 1), (2, 2), (2, 3), (2, 2)], ![(0, 0), (-1, 0), (0, 0), (0, 0)], ![(0, 0), (0, 0), (0, 0), (-1, 0)]}

private def dK (k : Fin 6) : V4 := ![⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨6, 8⟩, ⟨12, 16⟩, ⟨16, 24⟩, ⟨12, 20⟩⟩, ⟨⟨8, 12⟩, ⟨16, 24⟩, ⟨24, 36⟩, ⟨18, 30⟩⟩, ⟨⟨6, 10⟩, ⟨12, 20⟩, ⟨18, 30⟩, ⟨16, 24⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩, ⟨⟨4, 4⟩, ⟨6, 8⟩, ⟨8, 12⟩, ⟨6, 10⟩⟩] k

/-! ### The checks of a record and its consequences -/

/-- The checks of one record (each by kernel reduction). -/
private def RecOK (sr : Bool) (r : HRec) : Prop :=
  r.k.val < 4 ∧ r.labs = r.ent.map (·.1) ∧ r.a0 ∈ r.labs ∧
  ofV r.A0 = pointTwice false r.a0 ∧ ofV r.B0 = tgt sr r.a0 ∧
  (∀ x ∈ r.ent, ofV x.2.1 = pointTwice false x.1 ∧ ofV x.2.2.1 = tgt sr x.1) ∧
  (∀ x ∈ r.ent, x.2.2.2.1 = fwm (r.h0.reverse.map Fin.val) x.2.1 ∧
    x.2.2.2.2 = fwm ((r.y.reverse ++ r.h0.reverse).map Fin.val) x.2.2.1) ∧
  ofV (dK r.k) = domV r.k ∧
  fwm (r.h0.map Fin.val) (dK r.k) = r.A0 ∧ fwm ((r.h0 ++ r.y).map Fin.val) (dK r.k) = r.B0 ∧
  (∀ w ∈ capStabWords r.k, (∀ x ∈ r.ent, fwm (w.map Fin.val) x.2.2.2.1 = x.2.2.2.2) →
    w ∈ r.pass.map (·.1)) ∧
  (∀ p ∈ r.pass, ∀ x ∈ r.ent, fwm (p.1.map Fin.val) x.2.2.2.1 = x.2.2.2.2) ∧
  (r.pass.map fun p => fmat p.1).Nodup ∧
  (∀ p ∈ r.pass, fmat (p.2.2 ++ repW p.2.1 ++ p.2.2.reverse) = fmat (r.y ++ p.1)) ∧
  r.c * r.pass.length = 120 ∧
  r.rho = -((-1 : ℤ) ^ (localOrbits (rootStep false sr) r.labs.toFinset).card)

private instance (sr : Bool) (r : HRec) : Decidable (RecOK sr r) := by
  unfold RecOK
  infer_instance

section Records

variable (Q : CoxFactor) [Fintype Q.G] [DecidableEq Q.G] (e : Q.B ≃ Fin 4)
  (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black false i)
  (hl : aPos Q.cs = (labels 4).image (decode e))
  (hperiod : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a)
  (hp : ∀ a ∈ labels 4, vsub (pointTwice false a) (cox false (pointTwice false a)) =
    fun j => cadd (a j) (a j))

include hm hb hl hperiod hp in
/-- A checked record lists its coset and pairs the class counts with the representatives. -/
private theorem rec_main (sr : Bool) (r : HRec) (hok : RecOK sr r)
    (ht : r.labs.toFinset ∈ stableLabels 4 false sr) (u : Q.G) :
    (cosetA Q (reflection sr) (r.labs.toFinset.image (decode e))).card = r.pass.length ∧
      ∑ v ∈ cosetA Q (reflection sr) (r.labs.toFinset.image (decode e)), kap Q u v =
        (r.pass.map fun p => kap Q u (wd Q e (repW p.2.1))).sum := by
  obtain ⟨hk, hlabs, ha0, hA0, hB0, hent, htr, hdK, hH1, hH2, hcomp, hsound, hnd, hconj, -, -⟩ := hok
  have hg := h4_gram Q e hm
  have hmemlab : ∀ a ∈ r.labs.toFinset, ∃ x ∈ r.ent, x.1 = a := by
    intro a ha
    rw [List.mem_toFinset, hlabs, List.mem_map] at ha
    exact ha
  -- the fast conditions are the conditions of `cosetA_eq`
  have hcond : ∀ w : List (Fin 4), (∀ a ∈ r.labs.toFinset,
      wordMove (r.h0 ++ r.y ++ w ++ r.h0.reverse) (pointTwice false a) = tgt sr a) ↔
      ∀ x ∈ r.ent, fwm (w.map Fin.val) x.2.2.2.1 = x.2.2.2.2 := by
    intro w
    constructor
    · intro h x hx
      have hxa : x.1 ∈ r.labs.toFinset := by
        rw [List.mem_toFinset, hlabs]
        exact List.mem_map_of_mem hx
      have h1 := h x.1 hxa
      rw [← (hent x hx).1, ← (hent x hx).2] at h1
      rw [(htr x hx).1, (htr x hx).2]
      exact (cond_fast r.h0 r.y w _ _).1 h1
    · intro h a ha
      obtain ⟨x, hx, rfl⟩ := hmemlab a ha
      rw [← (hent x hx).1, ← (hent x hx).2]
      apply (cond_fast r.h0 r.y w _ _).2
      rw [← (htr x hx).1, ← (htr x hx).2]
      exact h x hx
  have hH1' : wordMove r.h0 (domV r.k) = pointTwice false r.a0 := by
    rw [← hdK, ← fwm_bridge, hH1, hA0]
  have hH2' : wordMove r.h0 (wordMove r.y (domV r.k)) = tgt sr r.a0 := by
    rw [← wordMove_append, ← hdK, ← fwm_bridge, hH2, hB0]
  have hcos := cosetA_eq Q e hm hb hl hperiod hp sr ht (List.mem_toFinset.mpr ha0) r.k hk r.h0 r.y
    (r.pass.map (·.1)) hH1' hH2'
    (fun w hw hw' => hcomp w hw ((hcond w).1 hw'))
    (fun w hw => by
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hw
      exact (hcond p.1).2 (hsound p hp'))
  -- the listed elements are distinct
  have hinj : ∀ p ∈ r.pass, ∀ p' ∈ r.pass,
      wd Q e (r.h0 ++ r.y ++ p.1 ++ r.h0.reverse) = wd Q e (r.h0 ++ r.y ++ p'.1 ++ r.h0.reverse) →
        p = p' := by
    intro p hp p' hp' h
    simp only [wd_append, wd_reverse] at h
    have h' : wd Q e p.1 = wd Q e p'.1 := by
      have := congrArg (fun z => (wd Q e r.y)⁻¹ * (wd Q e r.h0)⁻¹ * z * wd Q e r.h0) h
      simpa [mul_assoc] using this
    have hm1 := represents_word e Q.cs hg p.1
    have hm2 := represents_word e Q.cs hg p'.1
    change Represents e Q.cs (wd Q e p.1) _ at hm1
    change Represents e Q.cs (wd Q e p'.1) _ at hm2
    rw [h'] at hm1
    have hmat := represents_mat_unique Q e hm1 hm2
    exact List.inj_on_of_nodup_map hnd hp hp' ((fmat_iff _ _).2 hmat)
  have hnodup : (r.pass.map fun p => wd Q e (r.h0 ++ r.y ++ p.1 ++ r.h0.reverse)).Nodup :=
    List.Nodup.map_on hinj (List.Nodup.of_map _ hnd)
  have hcos' : cosetA Q (reflection sr) (r.labs.toFinset.image (decode e)) =
      (r.pass.map fun p => wd Q e (r.h0 ++ r.y ++ p.1 ++ r.h0.reverse)).toFinset := by
    rw [hcos, List.map_map]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hcos', List.toFinset_card_of_nodup hnodup, List.length_map]
  · rw [hcos', List.sum_toFinset _ hnodup, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [Function.comp_apply]
    have hc1 : wd Q e (r.h0 ++ r.y ++ p.1 ++ r.h0.reverse) =
        wd Q e r.h0 * wd Q e (r.y ++ p.1) * (wd Q e r.h0)⁻¹ := by
      simp only [wd_append, wd_reverse, mul_assoc]
    have hc2 : wd Q e (r.y ++ p.1) =
        wd Q e p.2.2 * wd Q e (repW p.2.1) * (wd Q e p.2.2)⁻¹ := by
      have hm1 := represents_word e Q.cs hg (p.2.2 ++ repW p.2.1 ++ p.2.2.reverse)
      have hm2 := represents_word e Q.cs hg (r.y ++ p.1)
      rw [(fmat_iff _ _).1 (hconj p hp)] at hm1
      have := represents_unique e Q.cs hm1 hm2
      change wd Q e (p.2.2 ++ repW p.2.1 ++ p.2.2.reverse) = wd Q e (r.y ++ p.1) at this
      rw [← this, wd_append, wd_append, wd_reverse]
    rw [hc1, kap_conj, hc2, kap_conj]

end Records

/-! ### The stable label sets, the Euler characteristic per colouring, and the comparison -/

private theorem stable_eq (sr : Bool) (G : Finset (Vec 4))
    (hG : ∀ a ∈ labels 4, (rootStep false sr a = a ∨ compatible false a (rootStep false sr a)) → a ∈ G)
    (hGl : G ⊆ labels 4) (S : Finset (Finset (Vec 4)))
    (hS : (range 5).biUnion (fun k => (G.powersetCard k).filter fun t =>
      t.image (rootStep false sr) = t ∧ ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible false a d) = S) :
    stableLabels 4 false sr = S := by
  rw [← hS]
  ext t
  simp only [stableLabels, mem_biUnion, mem_range, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨k, hk, ⟨htl, hcard⟩, hstab, hcl⟩
    refine ⟨k, hk, ⟨?_, hcard⟩, hstab, hcl⟩
    intro a ha
    have hra : rootStep false sr a ∈ t := hstab ▸ mem_image_of_mem _ ha
    by_cases h : rootStep false sr a = a
    · exact hG a (htl ha) (Or.inl h)
    · exact hG a (htl ha) (Or.inr (hcl a ha _ hra (Ne.symm h)))
  · rintro ⟨k, hk, ⟨htG, hcard⟩, hstab, hcl⟩
    exact ⟨k, hk, ⟨htG.trans hGl, hcard⟩, hstab, hcl⟩

/-- The weighted class counts of a list of records. -/
private def aggR (recs : List HRec) (j : ℕ) : ℤ :=
  (recs.map fun r => r.rho * (r.c : ℤ) * ((r.pass.filter fun p => p.2.1 = j).length : ℤ)).sum

private theorem sum_pass (P : List (List (Fin 4) × ℕ × List (Fin 4))) (m : ℕ) (K : ℕ → ℤ)
    (hP : ∀ p ∈ P, p.2.1 < m) :
    (P.map fun p => K p.2.1).sum = ∑ j ∈ range m, ((P.filter fun p => p.2.1 = j).length : ℤ) * K j := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.map_cons, List.sum_cons, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))]
    have hp := hP p (List.mem_cons_self ..)
    have hsplit : ∀ j ∈ range m, (((p :: P).filter fun q => q.2.1 = j).length : ℤ) * K j =
        (if p.2.1 = j then K j else 0) + ((P.filter fun q => q.2.1 = j).length : ℤ) * K j := by
      intro j _
      by_cases h : p.2.1 = j
      · simp [List.filter_cons, h]
        ring
      · simp [List.filter_cons, h]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq (range m) p.2.1 K, if_pos (mem_range.mpr hp)]

private theorem sum_recs (recs : List HRec) (m : ℕ) (K : ℕ → ℤ)
    (hm : ∀ r ∈ recs, ∀ p ∈ r.pass, p.2.1 < m) :
    (recs.map fun r => r.rho * (r.c : ℤ) * (r.pass.map fun p => K p.2.1).sum).sum =
      ∑ j ∈ range m, aggR recs j * K j := by
  induction recs with
  | nil => simp [aggR]
  | cons r recs ih =>
    rw [List.map_cons, List.sum_cons, ih (fun r' hr' => hm r' (List.mem_cons_of_mem _ hr')),
      sum_pass r.pass m K (hm r (List.mem_cons_self ..)), mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [aggR, List.map_cons, List.sum_cons]
    ring

section PerColouring

variable (Q : CoxFactor) [Fintype Q.G] [DecidableEq Q.G] (e : Q.B ≃ Fin 4)
  (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j))
  (hb : ∀ i, Q.chi.colour (e.symm i) = black false i)
  (hl : aPos Q.cs = (labels 4).image (decode e))
  (hperiod : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a)
  (hp : ∀ a ∈ labels 4, vsub (pointTwice false a) (cox false (pointTwice false a)) =
    fun j => cadd (a j) (a j))

include hm hb hl hperiod hp in
/-- `120 · χ̃(K(F, u)) = -120 + ∑_records rho · c · ∑_passing #{g : g⁻¹ u g = rep}`. -/
private theorem rchi_formula (sr : Bool) (recs : List HRec)
    (hST : stableLabels 4 false sr = insert ∅ (recs.map fun r => r.labs.toFinset).toFinset)
    (hnd : (recs.map fun r => r.labs.toFinset).Nodup)
    (hne : ∀ r ∈ recs, r.labs ≠ [])
    (hrec : ∀ r ∈ recs, RecOK sr r) (u : Q.G) :
    120 * LCTRE.rchi (Kfw Q.cs Q.chi (reflection sr) u) =
      -120 + (recs.map fun r => r.rho * (r.c : ℤ) *
        (r.pass.map fun p => (kap Q u (wd Q e (repW p.2.1)) : ℤ)).sum).sum := by
  have hg := h4_gram Q e hm
  have hnot : (∅ : Finset (Vec 4)) ∉ (recs.map fun r => r.labs.toFinset).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rintro ⟨r, hr, he⟩
    apply hne r hr
    rcases hlr : r.labs with _ | ⟨a, l⟩
    · rfl
    · exfalso
      have ha : a ∈ r.labs.toFinset := by
        rw [List.mem_toFinset, hlr]
        exact List.mem_cons_self ..
      rw [he] at ha
      exact Finset.notMem_empty a ha
  rw [rchi_decomp Q e hg hb hl hperiod sr u, hST, sum_insert hnot, List.sum_toFinset _ hnd]
  have hempty : (fixedOver Q (reflection sr) u ((∅ : Finset (Vec 4)).image (decode e))).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨∅, ?_⟩
    ext s
    simp only [fixedOver, mem_filter, mem_image, mem_univ, true_and, mem_singleton, image_empty, liftR]
    constructor
    · rintro ⟨⟨_, rfl⟩, -⟩
      rfl
    · rintro rfl
      exact ⟨⟨1, rfl⟩, image_empty _⟩
  have hlo : localOrbits (rootStep false sr) (∅ : Finset (Vec 4)) = ∅ := by
    simp [localOrbits]
  rw [hempty, hlo, mul_add, List.map_map]
  refine congrArg₂ (· + ·) (by simp) ?_
  · rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrho⟩ := hrec r hr
    have hst : r.labs.toFinset ∈ stableLabels 4 false sr := by
      rw [hST]
      exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hr))
    obtain ⟨hcard, hsum⟩ := rec_main Q e hm hb hl hperiod hp sr r (hrec r hr) hst u
    have hsf := (stable_iff Q e false hg hb hl hperiod sr _).1 hst
    have hpos : 0 < r.pass.length := by
      rcases Nat.eq_zero_or_pos r.pass.length with h | h
      · rw [h] at hc
        simp at hc
      · exact h
    obtain ⟨w, hw⟩ : (cosetA Q (reflection sr) (r.labs.toFinset.image (decode e))).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact hpos
    have hmain := count_main Q (reflection sr) hsf.1 hw u
    rw [hcard, hsum] at hmain
    have hmain' : ((fixedOver Q (reflection sr) u (r.labs.toFinset.image (decode e))).card : ℤ) *
        (r.pass.length : ℤ) = (r.pass.map fun p => (kap Q u (wd Q e (repW p.2.1)) : ℤ)).sum := by
      have h2 := congrArg (Nat.cast : ℕ → ℤ) hmain
      simpa only [Nat.cast_mul, Nat.cast_list_sum, List.map_map, Function.comp_def] using h2
    have hc' : (r.c : ℤ) * (r.pass.length : ℤ) = 120 := by exact_mod_cast hc
    rw [← hmain', ← hrho, ← hc']
    ring

end PerColouring
/-! ### The kernel checks of the data -/

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_period : ∀ a ∈ labels 4, (rotate false)^[halfCoxeter 4 + 1] a = a := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem h4_points : ∀ a ∈ labels 4, vsub (pointTwice false a) (cox false (pointTwice false a)) =
    fun j => cadd (a j) (a j) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF0_ok : RecOK false recF0 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF1_ok : RecOK false recF1 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF2_ok : RecOK false recF2 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF3_ok : RecOK false recF3 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF4_ok : RecOK false recF4 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF5_ok : RecOK false recF5 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF6_ok : RecOK false recF6 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF7_ok : RecOK false recF7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF8_ok : RecOK false recF8 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF9_ok : RecOK false recF9 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF10_ok : RecOK false recF10 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF11_ok : RecOK false recF11 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF12_ok : RecOK false recF12 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF13_ok : RecOK false recF13 := by
  decide +kernel

private theorem recF_ok : ∀ r ∈ recF, RecOK false r := by
  intro r hr
  simp only [recF, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [recF0_ok, recF1_ok, recF2_ok, recF3_ok, recF4_ok, recF5_ok, recF6_ok, recF7_ok, recF8_ok, recF9_ok, recF10_ok, recF11_ok, recF12_ok, recF13_ok]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem goodF_cover : ∀ a ∈ labels 4,
    (rootStep false false a = a ∨ compatible false a (rootStep false false a)) → a ∈ goodF := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem goodF_sub : goodF ⊆ labels 4 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF_enum : (range 5).biUnion (fun k => (goodF.powersetCard k).filter fun t =>
    t.image (rootStep false false) = t ∧ ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible false a d) =
      insert ∅ (recF.map fun r => r.labs.toFinset).toFinset := by
  decide +kernel

private theorem recF_st : stableLabels 4 false false = insert ∅ (recF.map fun r => r.labs.toFinset).toFinset :=
  stable_eq false goodF goodF_cover goodF_sub _ recF_enum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recF_nd : (recF.map fun r => r.labs.toFinset).Nodup ∧ (∀ r ∈ recF, r.labs ≠ []) ∧
    ∀ r ∈ recF, ∀ p ∈ r.pass, p.2.1 < 34 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT0_ok : RecOK true recT0 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT1_ok : RecOK true recT1 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT2_ok : RecOK true recT2 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT3_ok : RecOK true recT3 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT4_ok : RecOK true recT4 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT5_ok : RecOK true recT5 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT6_ok : RecOK true recT6 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT7_ok : RecOK true recT7 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT8_ok : RecOK true recT8 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT9_ok : RecOK true recT9 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT10_ok : RecOK true recT10 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT11_ok : RecOK true recT11 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT12_ok : RecOK true recT12 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT13_ok : RecOK true recT13 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT14_ok : RecOK true recT14 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT15_ok : RecOK true recT15 := by
  decide +kernel

private theorem recT_ok : ∀ r ∈ recT, RecOK true r := by
  intro r hr
  simp only [recT, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [recT0_ok, recT1_ok, recT2_ok, recT3_ok, recT4_ok, recT5_ok, recT6_ok, recT7_ok, recT8_ok, recT9_ok, recT10_ok, recT11_ok, recT12_ok, recT13_ok, recT14_ok, recT15_ok]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem goodT_cover : ∀ a ∈ labels 4,
    (rootStep false true a = a ∨ compatible false a (rootStep false true a)) → a ∈ goodT := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem goodT_sub : goodT ⊆ labels 4 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT_enum : (range 5).biUnion (fun k => (goodT.powersetCard k).filter fun t =>
    t.image (rootStep false true) = t ∧ ∀ a ∈ t, ∀ d ∈ t, a ≠ d → compatible false a d) =
      insert ∅ (recT.map fun r => r.labs.toFinset).toFinset := by
  decide +kernel

private theorem recT_st : stableLabels 4 false true = insert ∅ (recT.map fun r => r.labs.toFinset).toFinset :=
  stable_eq true goodT goodT_cover goodT_sub _ recT_enum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem recT_nd : (recT.map fun r => r.labs.toFinset).Nodup ∧ (∀ r ∈ recT, r.labs ≠ []) ∧
    ∀ r ∈ recT, ∀ p ∈ r.pass, p.2.1 < 34 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem agg_eq : ∀ j ∈ range 34, aggR recF j = aggR recT j := by
  decide +kernel

/-- **`H₄`, node `0` white, every element**: `χ̃(K(S, u)) = χ̃(K(SR, u))`. -/
private theorem h4_white_all (Q : CoxFactor) (e : Q.B ≃ Fin 4)
    (hm : ∀ i j, Q.M i j = CoxeterMatrix.H₄ (e i) (e j)) (hc : Q.chi.colour (e.symm 0) = false)
    (u : Q.G) : LCTRE.rchi (Kfw Q.cs Q.chi .S u) = LCTRE.rchi (Kfw Q.cs Q.chi .SR u) := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  have hg := h4_gram Q e hm
  have hb : ∀ i, Q.chi.colour (e.symm i) = black false i := fun i => by
    simpa only [hc] using h4_colours Q e hm i
  have hroot := allRoots_decode Q e hg h4_roots_certificate.1 h4_roots_certificate.2
  have hl := labels_decode Q e hroot
  have hS := rchi_formula Q e hm hb hl h4_period h4_points false recF recF_st recF_nd.1 recF_nd.2.1
    recF_ok u
  have hT := rchi_formula Q e hm hb hl h4_period h4_points true recT recT_st recT_nd.1 recT_nd.2.1
    recT_ok u
  have e1 := sum_recs recF 34 (fun j => (kap Q u (wd Q e (repW j)) : ℤ)) recF_nd.2.2
  have e2 := sum_recs recT 34 (fun j => (kap Q u (wd Q e (repW j)) : ℤ)) recT_nd.2.2
  have e3 : ∑ j ∈ range 34, aggR recF j * (kap Q u (wd Q e (repW j)) : ℤ) =
      ∑ j ∈ range 34, aggR recT j * (kap Q u (wd Q e (repW j)) : ℤ) :=
    sum_congr rfl fun j hj => by rw [agg_eq j hj]
  have e4 : (120 : ℤ) * LCTRE.rchi (Kfw Q.cs Q.chi (reflection false) u) =
      120 * LCTRE.rchi (Kfw Q.cs Q.chi (reflection true) u) := by
    rw [hS, hT]
    try simp only at e1 e2
    rw [e1, e2, e3]
  exact (mul_right_inj' (by norm_num : (120 : ℤ) ≠ 0)).1 e4

end HXP6H34TAux

theorem P6H34T.unitProof_P6H34T : P6H34T.UNIT_P6H34T := by
  intro Q h u
  rcases h with ⟨e, hm⟩ | ⟨e, hm⟩
  · exact HXP6H34TAux.h3_equality Q e hm u
  · letI : Fintype Q.B := Q.instFintype
    rw [Fintype.card_congr e, Fintype.card_fin]
    norm_num
    exact HXP6H34TAux.h4_of_white Q e hm u (fun P p hp hc w => HXP6H34TAux.h4_white_all P p hp hc w)
