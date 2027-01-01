/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.StepsTwo.P2hds
public import Library.StepsTwo.P2int
public import Library.StepsTwo.P2bjv
public import Library.Steps.P2l7nh

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L7W

open F1 F16

/-- The pointwise stabiliser `W_Y` of a subspace `Y`, as a set of `W`. -/
def stabY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {u | Y ≤ PRINTBR.fixSp cs u}

open Classical in
/-- `c` is a Coxeter element of the reflection group `W_Y`: -/
def IsCoxY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (c : W) : Prop :=
  ∃ (D : Finset (B →₀ ℝ)) (l : List (B →₀ ℝ)) (ts : List W),
    P2BJV.IsSimpleSysOf cs (stabY cs Y) D ∧ l.Nodup ∧ l.toFinset = D ∧
      List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l ts ∧ c = ts.prod

open Classical in
/-- `K(W_Y, X; a)` read at the Coxeter element `c` of `W_Y`: the number of multichains `w_1 ≤' ... -/
noncomputable def KY {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ))
    (a : ℕ) (ha : 1 ≤ a) (Y : Submodule ℝ (B →₀ ℝ)) (c : W) : ℤ :=
  (({f : Fin a → W | (∀ i, Y ≤ PRINTBR.fixSp cs (f i)) ∧ (∀ i j, i ≤ j → P2INT.absOrdY cs c (f i) (f j)) ∧
      (∀ i, P2INT.absOrdY cs c (f i) c) ∧ P2L2.SameType cs X (PRINTBR.fixSp cs (f ⟨0, ha⟩))}.ncard : ℕ) : ℤ)

/-- The row: Lemma 7 of the second paper with `K(W_Y, X; a)` for `W_Y` as a reflection group with a Coxeter element of its own. -/
def UNIT_P2L7W : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (R : Finset (Submodule ℝ (B →₀ ℝ))),
    (∀ Y ∈ R, P2T1.IsFlat cs Y) → (∀ Z, P2T1.IsFlat cs Z → ∃! Y, Y ∈ R ∧ P2L2.SameType cs Y Z) →
    ∀ a b : ℕ, ∀ ha : 1 ≤ a, 1 ≤ b →
      (∀ Y ∈ R, ∃ c : W, IsCoxY cs Y c) ∧
      ∀ cY : Submodule ℝ (B →₀ ℝ) → W, (∀ Y ∈ R, IsCoxY cs Y (cY Y)) →
        P2T1.Kpos cs χ X (a + b) = ∑ Y ∈ R, KY cs X a ha Y (cY Y) * P2T1.Kpos cs χ Y b

end P2L7W

namespace HXP2L7WAux

open F1 F16 PRINTBR HXPRINTBR

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem mem_fix_conjugated (g w : W) (x : B →₀ ℝ) :
    sg cs g x ∈ fixSp cs (g * w * g⁻¹) ↔ x ∈ fixSp cs w := by
  simp only [mem_fix, sg_mul, sg_inv_sg]
  constructor
  · intro h
    simpa only [sg_inv_sg] using congrArg (sg cs g⁻¹) h
  · exact congrArg (sg cs g)

private theorem fixSp_conjugated (g w : W) :
    fixSp cs (g * w * g⁻¹) = (fixSp cs w).map (sg cs g) := by
  ext z
  constructor
  · intro hz
    refine ⟨sg cs g⁻¹ z, (mem_fix_conjugated cs g w _).mp ?_, sg_sg_inv cs g z⟩
    rwa [sg_sg_inv]
  · rintro ⟨x, hx, rfl⟩
    exact (mem_fix_conjugated cs g w x).mpr hx

section Finite

variable [Finite W]

/-- A word of distinct simple reflections is reduced for reflection length. -/
private theorem reflLen_distinct_word (l : List B) (hl : l.Nodup) :
    reflLen cs (cs.wordProd l) = l.length := by
  classical
  have hroot (j : Fin l.length) :
      F9.IsPosRootOf cs (cs.simple (l.get j)) (F16.simpleRoot (l.get j)) := by
    refine ⟨⟨F16.Glue.simpleRoot_mem_roots cs _, ?_⟩, 1, l.get j,
      F16.Glue.geometricRepresentation_one_apply cs _, by simp⟩
    intro k
    simp only [F16.simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hsimple : LinearIndependent ℝ (fun i : B => (F16.simpleRoot i : B →₀ ℝ)) := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := B)).linearIndependent
  have h := (F9.carter_reduced_iff_linearIndependent cs _ _ hroot).mpr
    (hsimple.comp l.get (List.nodup_iff_injective_get.mp hl))
  have hprod : (List.ofFn (fun j : Fin l.length => cs.simple (l.get j))).prod = cs.wordProd l := by
    rw [CoxeterSystem.wordProd]
    conv_rhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  rw [hprod] at h
  exact h

private theorem distinct_word_fixed_iff [Fintype B] (l : List B) (hl : l.Nodup) (x : B →₀ ℝ) :
    x ∈ fixSp cs (cs.wordProd l) ↔ ∀ i ∈ l, x ∈ fixSp cs (cs.simple i) := by
  have href : ∀ t ∈ l.map cs.simple, cs.IsReflection t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
    exact cs.isReflection_simple i
  have hlen : reflLen cs (l.map cs.simple).prod = (l.map cs.simple).length := by
    rw [← CoxeterSystem.wordProd, List.length_map]
    exact reflLen_distinct_word cs l hl
  simpa only [CoxeterSystem.wordProd, List.forall_mem_map] using
    HXP2INTAux.mem_fixSp_prod_iff_of_reduced cs (l.map cs.simple) href hlen x

private theorem subword_absOrd {l m : List B} (hsub : l.Sublist m) (hm : m.Nodup) :
    absOrd cs (cs.wordProd l) (cs.wordProd m) := by
  induction hsub with
  | slnil =>
    simp [absOrd, cs.wordProd_nil, show reflLen cs 1 = 0 from F9.Carter.reflLength_one cs]
  | @cons l m i hsub ih =>
    have hm' : m.Nodup := (List.nodup_cons.mp hm).2
    refine HXP2HDSAux.absOrd_trans (ih hm') ?_
    unfold absOrd
    rw [reflLen_distinct_word cs m hm', reflLen_distinct_word cs (i :: m) hm, cs.wordProd_cons,
      show (cs.wordProd m)⁻¹ * (cs.simple i * cs.wordProd m) =
        (cs.wordProd m)⁻¹ * cs.simple i * ((cs.wordProd m)⁻¹)⁻¹ by group,
      HXPRINTBR.reflLen_conj, P2HITRAux.reflLen_simple cs i, List.length_cons]
  | @cons_cons l m i hsub ih =>
    have hm' : m.Nodup := (List.nodup_cons.mp hm).2
    have hl' := hm'.sublist hsub
    have hl := hm.sublist (hsub.cons_cons i)
    have h := ih hm'
    unfold absOrd at h ⊢
    rw [reflLen_distinct_word cs l hl', reflLen_distinct_word cs m hm'] at h
    rw [reflLen_distinct_word cs _ hl, reflLen_distinct_word cs _ hm,
      cs.wordProd_cons, cs.wordProd_cons,
      show (cs.simple i * cs.wordProd l)⁻¹ * (cs.simple i * cs.wordProd m) =
        (cs.wordProd l)⁻¹ * cs.wordProd m by group]
    simp only [List.length_cons]
    omega

variable [Fintype B]

/-- The orbit of a flat contains the fixed space of a noncrossing element. -/
private theorem flat_from_nc (χ : F16.Bicolouring cs) {Y : Submodule ℝ (B →₀ ℝ)}
    (hY : P2T1.IsFlat cs Y) : ∃ (v : P2L2.NCt χ) (g : W), fixSp cs (g * v.1 * g⁻¹) = Y := by
  classical
  obtain ⟨x, hx, hgeneric⟩ := P2PARABAux.exists_generic cs Y
  obtain ⟨h, hdom⟩ := P2PARABAux.exists_dom cs x
  let form := F16.CoxeterMatrix.geometricForm M
  let J : Set B := {i | form (F16.simpleRoot i) (sg cs h x) = 0}
  obtain ⟨l, hl, hlprod⟩ := P2BJVPAux.coxC_std χ
  let m := l.filter (fun i => decide (i ∈ J))
  have hsub : m.Sublist l := List.filter_sublist
  have hm : m.Nodup := hl.1.sublist hsub
  have hmem (i : B) : i ∈ m ↔ i ∈ J := by simp [m, hl.2 i]
  have hv : cs.wordProd m ∈ PRINTBR.NC cs χ := by
    change absOrd cs (cs.wordProd m) (coxC χ)
    rw [hlprod]
    exact subword_absOrd cs hsub hl.1
  refine ⟨⟨cs.wordProd m, hv⟩, h⁻¹, ?_⟩
  ext z
  change z ∈ fixSp cs (h⁻¹ * cs.wordProd m * (h⁻¹)⁻¹) ↔ z ∈ Y
  have hconj : sg cs h z ∈ fixSp cs (cs.wordProd m) ↔
      z ∈ fixSp cs (h⁻¹ * cs.wordProd m * (h⁻¹)⁻¹) := by
    simpa only [show h * (h⁻¹ * cs.wordProd m * (h⁻¹)⁻¹) * h⁻¹ = cs.wordProd m by group]
      using mem_fix_conjugated cs h (h⁻¹ * cs.wordProd m * (h⁻¹)⁻¹) z
  rw [← hconj, distinct_word_fixed_iff cs m hm]
  constructor
  · intro hz
    obtain ⟨A, _, rfl⟩ := hY
    simp only [Submodule.mem_iInf]
    intro t ht
    have hxfix : x ∈ fixSp cs t := by
      simp only [Submodule.mem_iInf] at hx
      exact hx t ht
    have htfix : sg cs (h * t * h⁻¹) (sg cs h x) = sg cs h x :=
      mem_fix.mp ((mem_fix_conjugated cs h t x).mpr hxfix)
    have hpar : h * t * h⁻¹ ∈ F16.parabolic cs J :=
      P2PARABAux.stab_dom cs _ hdom _ _ rfl htfix
    have hle : F16.parabolic cs J ≤ P2PARABAux.fixer cs ({sg cs h z} : Set (B →₀ ℝ)) := by
      unfold F16.parabolic
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact mem_fix.mp (hz i ((hmem i).mpr hi))
    have hfix : sg cs (h * t * h⁻¹) (sg cs h z) = sg cs h z :=
      hle hpar _ (Set.mem_singleton _)
    exact (mem_fix_conjugated cs h t z).mp (mem_fix.mpr hfix)
  · intro hz i hi
    have hp (y : B →₀ ℝ) : form (sg cs h⁻¹ (F16.simpleRoot i)) y =
        form (F16.simpleRoot i) (sg cs h y) := by
      change F16.CoxeterMatrix.geometricForm M (sg cs h⁻¹ (F16.simpleRoot i)) y = _
      rw [← F16.Glue.geometricForm_geometricRepresentation cs h, sg_sg_inv]
    have hi0 : form (F16.simpleRoot i) (sg cs h x) = 0 := (hmem i).mp hi
    have hzero := hgeneric h⁻¹ i ((hp x).trans hi0) z hz
    have hf : form (F16.simpleRoot i) (sg cs h z) = 0 := (hp z).symm.trans hzero
    apply mem_fix.mpr
    change F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (sg cs h z) = _
    rw [F16.Glue.geometricRepresentation_simple_apply, show
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (sg cs h z) = 0 from hf]
    simp

omit [Fintype B] in
private theorem exists_cox_of_fixed {Y : Submodule ℝ (B →₀ ℝ)} {w : W}
    (hw : fixSp cs w = Y) : ∃ c, P2L7W.IsCoxY cs Y c := by
  classical
  subst Y
  obtain ⟨D, hD, -⟩ := P2SSYSAux.ssys cs w
  have chooseReflections (l : List (B →₀ ℝ)) (hl : ∀ β ∈ l, β ∈ D) :
      ∃ ts : List W, List.Forall₂ (fun β t => F16.IsRootReflection cs β t) l ts := by
    induction l with
    | nil => exact ⟨[], List.Forall₂.nil⟩
    | cons β l ih =>
      obtain ⟨ts, hts⟩ := ih (fun γ hγ => hl γ (List.mem_cons_of_mem _ hγ))
      obtain ⟨_, t, -, hβt⟩ := hD.1 (hl β List.mem_cons_self)
      exact ⟨t :: ts, List.Forall₂.cons hβt hts⟩
  obtain ⟨ts, hts⟩ := chooseReflections D.toList (fun β hβ => Finset.mem_toList.mp hβ)
  exact ⟨ts.prod, D, D.toList, ts, hD, Finset.nodup_toList _, by simp, hts, rfl⟩

end Finite

private theorem commuting_leaf [Finite W] (s : Finset B) (hs : s.Nonempty) :
    ∃ i ∈ s, Set.Subsingleton {j | j ∈ s ∧ ¬ Commute (cs.simple i) (cs.simple j)} := by
  classical
  let A (i j : B) := F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot j)
  have hentry {i j : B} (hij : i ≠ j) :
      A i j ≤ 0 ∧ (¬ Commute (cs.simple i) (cs.simple j) → A i j ≤ -(1 / 2)) := by
    have h2 : 2 ≤ M i j := by
      have h0 := F16.Glue.coxeterMatrix_ne_zero cs i j
      have h1 := M.off_diagonal i j hij
      omega
    have hcos (n : ℝ) (hn : 1 ≤ n) (hnM : n ≤ (M i j : ℝ)) :
        Real.cos (Real.pi / n) ≤ Real.cos (Real.pi / (M i j : ℝ)) := by
      have hn0 : 0 < n := by linarith
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (div_nonneg Real.pi_pos.le (hn0.trans_le hnM).le)
        (div_le_self Real.pi_pos.le hn)
        (div_le_div_of_nonneg_left Real.pi_pos.le hn0 hnM)
    dsimp only [A]
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    constructor
    · have h := hcos 2 (by norm_num) (by exact_mod_cast h2)
      rw [Real.cos_pi_div_two] at h
      exact neg_nonpos.mpr h
    · intro hn
      have hne : M i j ≠ 2 := by
        intro he
        apply hn
        have h := cs.simple_mul_simple_pow i j
        rw [he, pow_two] at h
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        simpa only [mul_inv_rev, cs.inv_simple] using eq_inv_of_mul_eq_one_right h
      have h3 : 3 ≤ M i j := by omega
      have h := hcos 3 (by norm_num) (by exact_mod_cast h3)
      rw [Real.cos_pi_div_three] at h
      exact neg_le_neg h
  let z : B →₀ ℝ := ∑ i ∈ s, F16.simpleRoot i
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    have hzi : z i = 1 := by
      simp [z, Finset.sum_apply', F16.simpleRoot, Finsupp.single_apply, hi]
    intro hzero
    simp [hzero] at hzi
  have hsum : 0 < ∑ i ∈ s, ∑ j ∈ s, A i j := by
    rw [Finset.sum_comm]
    simpa only [z, A, map_sum, LinearMap.sum_apply] using F16.Glue.geometricForm_pos cs z hz
  obtain ⟨i, hi, hrow⟩ : ∃ i ∈ s, 0 < ∑ j ∈ s, A i j := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos h)) hsum
  refine ⟨i, hi, ?_⟩
  intro j hj k hk
  by_contra hjk
  have hij : i ≠ j := by
    rintro rfl
    exact hj.2 (Commute.refl _)
  have hik : i ≠ k := by
    rintro rfl
    exact hk.2 (Commute.refl _)
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj.1⟩
  have hk' : k ∈ (s.erase i).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hik.symm, hk.1⟩⟩
  have hrest : ∑ b ∈ ((s.erase i).erase j).erase k, A i b ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    have hbi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
    exact (hentry hbi.symm).1
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj',
    ← Finset.sum_erase_add _ _ hk'] at hrow
  have hdiag : A i i = 1 := F16.Glue.geometricForm_simpleRoot_self i
  linarith [(hentry hij).2 hj.2, (hentry hik).2 hk.2]

/-- A leaf can be moved past its commuting neighbours, using a rotation if its
single noncommuting neighbour follows it. -/
private theorem move_leaf_to_back {A : Type*} [DecidableEq B] (C : B → B → Prop)
    (f : List B → A) {s : Finset B}
    (swap : ∀ (p q : List B) (a b : B), C a b →
      f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
    (rotate : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
      f (p ++ q) = f (q ++ p))
    {a : B} (ha : a ∈ s) (hleaf : Set.Subsingleton {b | b ∈ s ∧ ¬ C a b})
    (p q : List B) (hnd : (p ++ q).Nodup) (hsub : ∀ b ∈ p ++ q, b ∈ s.erase a) :
    f (p ++ a :: q) = f ((p ++ q) ++ [a]) := by
  have slide (l : List B) (hl : ∀ b ∈ l, C a b) (pre post : List B) :
      f (pre ++ [a] ++ l ++ post) = f (pre ++ l ++ [a] ++ post) := by
    induction l generalizing pre with
    | nil => simp
    | cons b l ih =>
      calc
        f (pre ++ [a] ++ (b :: l) ++ post) = f (pre ++ [b] ++ [a] ++ l ++ post) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            swap pre (l ++ post) a b (hl b List.mem_cons_self)
        _ = f (pre ++ (b :: l) ++ [a] ++ post) := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (pre ++ [b])
  classical
  by_cases hq : ∀ b ∈ q, C a b
  · simpa only [List.append_assoc, List.singleton_append, List.append_nil] using
      slide q hq p []
  · push Not at hq
    obtain ⟨c, hcq, hcn⟩ := hq
    have hp : ∀ b ∈ p, C a b := by
      intro b hbp
      by_contra hbn
      have hbs := Finset.mem_of_mem_erase (hsub b (List.mem_append_left q hbp))
      have hcs := Finset.mem_of_mem_erase (hsub c (List.mem_append_right p hcq))
      exact (List.nodup_append.mp hnd).2.2 b hbp c hcq (hleaf ⟨hbs, hbn⟩ ⟨hcs, hcn⟩)
    have han : a ∉ p ++ q := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
    have hsub' : ∀ b ∈ [a] ++ (p ++ q), b ∈ s := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact Finset.mem_of_mem_erase (hsub b hb)
    calc
      f (p ++ a :: q) = f ([a] ++ (p ++ q)) := by
        simpa only [List.nil_append, List.append_assoc, List.singleton_append, List.cons_append] using
          (slide p hp [] q).symm
      _ = f ((p ++ q) ++ [a]) :=
        rotate [a] (p ++ q) (List.nodup_cons.mpr ⟨han, hnd⟩) hsub'

/-- Two orders of a common support give conjugate products of simple reflections. -/
private theorem distinct_words_conjugate [Finite W] {l m : List B} {J : Set B}
    (hl : l.Nodup) (hm : m.Nodup) (hlJ : ∀ i, i ∈ l ↔ i ∈ J) (hmJ : ∀ i, i ∈ m ↔ i ∈ J) :
    IsConj (cs.wordProd l) (cs.wordProd m) := by
  classical
  let C (i j : B) := Commute (cs.simple i) (cs.simple j)
  let F (l : List B) := ConjClasses.mk (cs.wordProd l)
  have compare (s : Finset B) :
      ∀ (f : List B → ConjClasses W)
        (_ : ∀ (p q : List B) (a b : B), C a b →
          f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
        (_ : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
          f (p ++ q) = f (q ++ p))
        (r t : List B), r.Nodup → t.Nodup →
        (∀ b, b ∈ r ↔ b ∈ s) → (∀ b, b ∈ t ↔ b ∈ s) → f r = f t := by
    refine Finset.strongInductionOn s ?_
    intro s ih f swap rotate r t hr ht hrS htS
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hleaf⟩ := commuting_leaf cs s hs
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hrS a).mpr ha)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ((htS a).mpr ha)
      have erase (x y : List B) (hn : (x ++ a :: y).Nodup)
          (hxy : ∀ b, b ∈ x ++ a :: y ↔ b ∈ s) :
          (x ++ y).Nodup ∧ (∀ b, b ∈ x ++ y ↔ b ∈ s.erase a) := by
        have hp : List.Perm (x ++ a :: y) (a :: (x ++ y)) := List.perm_middle
        obtain ⟨han, hn'⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hn)
        refine ⟨hn', fun b => ?_⟩
        have hh : b = a ∨ b ∈ x ++ y ↔ b ∈ s :=
          List.mem_cons.symm.trans (hp.mem_iff.symm.trans (hxy b))
        exact ⟨fun hb => Finset.mem_erase.mpr ⟨fun he => han (he ▸ hb), hh.mp (Or.inr hb)⟩,
          fun hb => (hh.mpr (Finset.mem_of_mem_erase hb)).resolve_left (Finset.ne_of_mem_erase hb)⟩
      obtain ⟨hr', hsr⟩ := erase p q hr hrS
      obtain ⟨ht', hst⟩ := erase u v ht htS
      have swap' (x y : List B) (b c : B) (hc : C b c) :
          f ((x ++ [b, c] ++ y) ++ [a]) = f ((x ++ [c, b] ++ y) ++ [a]) := by
        simpa only [List.append_assoc] using swap x (y ++ [a]) b c hc
      have rotate' (x y : List B) (hn : (x ++ y).Nodup) (hsub : ∀ b ∈ x ++ y, b ∈ s.erase a) :
          f ((x ++ y) ++ [a]) = f ((y ++ x) ++ [a]) := by
        have han : a ∉ x ++ y := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
        have hn' : (x ++ (y ++ [a])).Nodup := by
          rw [← List.append_assoc]
          exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨han, hn⟩)
        have hsub' : ∀ b ∈ x ++ (y ++ [a]), b ∈ s := by
          intro b hb
          rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact Finset.mem_of_mem_erase (hsub b hb)
          · exact ha
        calc
          f ((x ++ y) ++ [a]) = f ((y ++ [a]) ++ x) := by
            simpa only [List.append_assoc] using rotate x (y ++ [a]) hn' hsub'
          _ = f ((y ++ x) ++ [a]) := by
            simpa only [List.append_assoc, List.singleton_append] using
              move_leaf_to_back C f swap rotate ha hleaf y x (List.nodup_append_comm.mp hn)
                (fun b hb => hsub b (List.perm_append_comm.mem_iff.mp hb))
      calc
        f (p ++ a :: q) = f ((p ++ q) ++ [a]) :=
          move_leaf_to_back C f swap rotate ha hleaf p q hr' (fun b hb => (hsr b).mp hb)
        _ = f ((u ++ v) ++ [a]) := ih (s.erase a) (Finset.erase_ssubset ha)
          (fun x => f (x ++ [a])) swap' rotate' (p ++ q) (u ++ v) hr' ht' hsr hst
        _ = f (u ++ a :: v) :=
          (move_leaf_to_back C f swap rotate ha hleaf u v ht' (fun b hb => (hst b).mp hb)).symm
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      have hn : ∀ r : List B, (∀ b, b ∈ r ↔ b ∈ s) → r = [] := by
        intro r hr
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        have hbs := (hr b).mp hb
        simp [he] at hbs
      rw [hn r hrS, hn t htS]
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  refine compare l.toFinset F ?_ ?_ l m hl hm (fun _ => List.mem_toFinset.symm)
    (fun i => (hmJ i).trans ((hlJ i).symm.trans List.mem_toFinset.symm))
  · intro p q i j hij
    have he : cs.wordProd [i, j] = cs.wordProd [j, i] := by
      simpa only [cs.wordProd_cons, cs.wordProd_nil, mul_one] using hij.eq
    simp only [F, cs.wordProd_append, he]
  · intro p q _ _
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    rw [cs.wordProd_append, cs.wordProd_append]
    refine isConj_iff.mpr ⟨(cs.wordProd p)⁻¹, ?_⟩
    group

private theorem stab_conjugated {Y : Submodule ℝ (B →₀ ℝ)} {g v : W}
    (hY : fixSp cs (g * v * g⁻¹) = Y) (t : W) :
    t ∈ P2L7W.stabY cs Y ↔ g⁻¹ * t * g ∈ PRINTBR.ncPar cs v := by
  change Y ≤ fixSp cs t ↔ fixSp cs v ≤ fixSp cs (g⁻¹ * t * g)
  rw [← hY, fixSp_conjugated cs g v]
  have ht (z : B →₀ ℝ) : sg cs g z ∈ fixSp cs t ↔ z ∈ fixSp cs (g⁻¹ * t * g) := by
    simpa only [show g * (g⁻¹ * t * g) * g⁻¹ = t by group] using
      mem_fix_conjugated cs g (g⁻¹ * t * g) z
  constructor
  · intro h z hz
    exact (ht z).mp (h ⟨z, hz, rfl⟩)
  · rintro h _ ⟨z, hz, rfl⟩
    exact (ht z).mpr (h hz)

private theorem stab_preserves_membership {Y : Submodule ℝ (B →₀ ℝ)} {p : W}
    (hp : p ∈ P2L7W.stabY cs Y) (x : B →₀ ℝ) : sg cs p x ∈ Y ↔ x ∈ Y := by
  change Y ≤ fixSp cs p at hp
  constructor
  · intro hx
    have he : sg cs p x = x := by
      simpa only [sg_inv_sg] using congrArg (sg cs p⁻¹) (mem_fix.mp (hp hx))
    rwa [he] at hx
  · intro hx
    rwa [mem_fix.mp (hp hx)]

/-- Pull a Coxeter word back along a presentation of the pointwise stabilizer. -/
private theorem word_of_cox [Finite W] {Y : Submodule ℝ (B →₀ ℝ)} {c : W}
    (hc : P2L7W.IsCoxY cs Y c) (g : W) (J : Set B)
    (hg : ∀ u : W, u ∈ P2L7W.stabY cs Y ↔ g⁻¹ * u * g ∈ F16.parabolic cs J) :
    ∃ p ∈ P2L7W.stabY cs Y, ∃ l : List B,
      l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ J) ∧ c = (p * g) * cs.wordProd l * (p * g)⁻¹ := by
  classical
  obtain ⟨D, roots, ts, hD, hnd, hroots, hts, hprod⟩ := hc
  obtain ⟨p, hp, hpD⟩ := P2SIMPTRAux.hsimptr cs g J _ hg D hD
  let root (i : B) := sg cs (p * g) (F16.simpleRoot i)
  have hinj : Function.Injective root := by
    intro i j hij
    apply Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0)
    change F16.simpleRoot i = F16.simpleRoot j
    simpa only [root, sg_inv_sg] using congrArg (sg cs (p * g)⁻¹) hij
  have hmem (β : B →₀ ℝ) : β ∈ roots ↔ ∃ i ∈ J, root i = β := by
    simpa only [← hroots, List.mem_toFinset] using hpD β
  obtain ⟨l, hlist, htsprod⟩ := P2BJVAux.conj_list cs (p * g) roots ts hts
    (fun β hβ => by obtain ⟨i, -, hi⟩ := (hmem β).mp hβ; exact ⟨i, hi⟩)
  change roots = l.map root at hlist
  rw [hlist] at hnd hmem
  refine ⟨p, hp, l, List.Nodup.of_map _ hnd, ?_, hprod.trans htsprod⟩
  intro i
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := (hmem (root i)).mp (List.mem_map.mpr ⟨i, hi, rfl⟩)
    exact hinj hji ▸ hj
  · intro hi
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp ((hmem (root i)).mpr ⟨i, hi, rfl⟩)
    exact hinj hji ▸ hj

/-- The Coxeter element of `W_Y` fixes exactly `Y` and is conjugate in `W` to
every noncrossing element with a fixed space of type `Y`. -/
private theorem coxtop_fixed_conjugate [Fintype B] [DecidableEq B] [Finite W]
    {χ : F16.Bicolouring cs} {Y : Submodule ℝ (B →₀ ℝ)} {c : W} (v : P2L2.NCt χ)
    (htype : P2L2.SameType cs Y (fixSp cs v.1)) (hc : P2L7W.IsCoxY cs Y c) :
    fixSp cs c = Y ∧ IsConj c v.1 := by
  obtain ⟨h, hh⟩ := htype
  change fixSp cs v.1 = Y.map (sg cs h) at hh
  have hY : fixSp cs (h⁻¹ * v.1 * (h⁻¹)⁻¹) = Y := by
    rw [fixSp_conjugated, hh, ← Submodule.map_comp]
    have he : (sg cs h⁻¹).comp (sg cs h) = LinearMap.id :=
      LinearMap.ext (sg_inv_sg cs h)
    rw [he, Submodule.map_id]
  obtain ⟨g, J, hg⟩ := P2PARABAux.hparab cs v.1
  have hpar (t : W) : t ∈ P2L7W.stabY cs Y ↔
      (h⁻¹ * g)⁻¹ * t * (h⁻¹ * g) ∈ F16.parabolic cs J := by
    rw [stab_conjugated cs hY t, hg,
      show g⁻¹ * ((h⁻¹)⁻¹ * t * h⁻¹) * g = (h⁻¹ * g)⁻¹ * t * (h⁻¹ * g) by group]
  have hb : P2BJV.HBJV cs χ :=
    (P2BJVH.unitProof_P2BJVH (P2HITC.unitProof_P2HITC P2HITK.unitProof_P2HITK.1)).2 B W M cs χ
  have hv : P2L7W.IsCoxY cs (fixSp cs v.1) v.1 := by
    obtain ⟨D, l, ts, hD, hl, hld, hts, hprod⟩ := hb v.1 v.2
    refine ⟨D, l, ts, hD, hl, ?_, hts, hprod⟩
    ext β
    have hmem := congrArg (fun E : Finset (B →₀ ℝ) => β ∈ E) hld
    simpa only [List.mem_toFinset] using Iff.of_eq hmem
  obtain ⟨p, hp, l, hl, hlJ, hcp⟩ := word_of_cox cs hc (h⁻¹ * g) J hpar
  obtain ⟨q, hq, m, hm, hmJ, hvq⟩ := word_of_cox cs hv g J hg
  have hlm (x : B →₀ ℝ) : x ∈ fixSp cs (cs.wordProd l) ↔ x ∈ fixSp cs (cs.wordProd m) := by
    rw [distinct_word_fixed_iff cs l hl, distinct_word_fixed_iff cs m hm]
    exact ⟨fun H i hi => H i ((hlJ i).mpr ((hmJ i).mp hi)),
      fun H i hi => H i ((hmJ i).mpr ((hlJ i).mp hi))⟩
  have hfixed (x : B →₀ ℝ) :
      sg cs (p * (h⁻¹ * g)) x ∈ fixSp cs c ↔ sg cs (p * (h⁻¹ * g)) x ∈ Y := by
    calc
      _ ↔ x ∈ fixSp cs (cs.wordProd l) := by
        rw [hcp, mem_fix_conjugated]
      _ ↔ x ∈ fixSp cs (cs.wordProd m) := hlm x
      _ ↔ sg cs (q * g) x ∈ fixSp cs v.1 := by
        rw [hvq, mem_fix_conjugated]
      _ ↔ sg cs g x ∈ fixSp cs v.1 := by
        rw [sg_mul]
        exact stab_preserves_membership cs hq _
      _ ↔ sg cs h⁻¹ (sg cs g x) ∈ Y := by
        rw [← hY]
        exact (mem_fix_conjugated cs h⁻¹ v.1 _).symm
      _ ↔ _ := by
        rw [sg_mul cs p, sg_mul cs h⁻¹]
        exact (stab_preserves_membership cs hp _).symm
  refine ⟨?_, ?_⟩
  · ext z
    simpa only [sg_sg_inv] using hfixed (sg cs (p * (h⁻¹ * g))⁻¹ z)
  · have hc' : IsConj (cs.wordProd l) c := isConj_iff.mpr ⟨_, hcp.symm⟩
    have hv' : IsConj (cs.wordProd m) v.1 := isConj_iff.mpr ⟨_, hvq.symm⟩
    exact hc'.symm.trans ((distinct_words_conjugate cs hl hm hlJ hmJ).trans hv')

section Counts

variable [Fintype B] [Finite W]

/-- The ambient absolute order can be used throughout a chain below `c`. -/
private theorem KY_eq_ambient (X : Submodule ℝ (B →₀ ℝ)) {a : ℕ} (ha : 1 ≤ a) (c : W) :
    P2L7W.KY cs X a ha (fixSp cs c) c =
      ({f : Fin a → W | (∀ i j, i ≤ j → absOrd cs (f i) (f j)) ∧
        (∀ i, absOrd cs (f i) c) ∧ P2L2.SameType cs X (fixSp cs (f ⟨0, ha⟩))}.ncard : ℤ) := by
  unfold P2L7W.KY
  apply congrArg (fun s : Set (Fin a → W) => (s.ncard : ℤ))
  ext f
  constructor
  · rintro ⟨hfix, hchain, htop, hstart⟩
    refine ⟨fun i j hij => (HXP2INTAux.absOrd_iff_absOrdY_of_fixSp_le cs (hfix i) (hfix j)).mpr
      (hchain i j hij), fun i => ?_, hstart⟩
    exact (HXP2INTAux.absOrd_iff_absOrdY_of_fixSp_le cs (hfix i) le_rfl).mpr (htop i)
  · rintro ⟨hchain, htop, hstart⟩
    have hfix (i : Fin a) : fixSp cs c ≤ fixSp cs (f i) :=
      (HXP2INTAux.fixSp_eq_inf_of_absOrd cs (htop i)).le.trans inf_le_left
    refine ⟨hfix, fun i j hij => (HXP2INTAux.absOrd_iff_absOrdY_of_fixSp_le cs (hfix i) (hfix j)).mp
      (hchain i j hij), fun i => ?_, hstart⟩
    exact (HXP2INTAux.absOrd_iff_absOrdY_of_fixSp_le cs (hfix i) le_rfl).mp (htop i)

private theorem KY_eq_of_conj (X : Submodule ℝ (B →₀ ℝ)) {a : ℕ} (ha : 1 ≤ a)
    {c d : W} (hcd : IsConj c d) :
    P2L7W.KY cs X a ha (fixSp cs c) c = P2L7W.KY cs X a ha (fixSp cs d) d := by
  simp only [KY_eq_ambient]
  apply congrArg (fun n : ℕ => (n : ℤ))
  obtain ⟨g, hg⟩ := isConj_iff.mp hcd
  subst d
  let S (w : W) := {f : Fin a → W | (∀ i j, i ≤ j → absOrd cs (f i) (f j)) ∧
    (∀ i, absOrd cs (f i) w) ∧ P2L2.SameType cs X (fixSp cs (f ⟨0, ha⟩))}
  let F (f : Fin a → W) (i : Fin a) := g * f i * g⁻¹
  have hF (f : Fin a → W) : F f ∈ S (g * c * g⁻¹) ↔ f ∈ S c := by
    simp only [S, F, Set.mem_ofPred_eq, HXP2HDSAux.absOrd_conj, HXP2HDSAux.sameType_conj_iff]
  have undo (w : W) : g⁻¹ * (g * w * g⁻¹) * g = w := by group
  change (S c).ncard = (S (g * c * g⁻¹)).ncard
  refine Set.ncard_congr (fun f _ => F f) (fun f hf => (hF f).mpr hf) ?_ ?_
  · intro f q _ _ h
    funext i
    simpa only [F, undo] using congrArg (fun k : Fin a → W => g⁻¹ * k i * g) h
  · intro q hq
    let f (i : Fin a) := g⁻¹ * q i * g
    have he : F f = q := by
      funext i
      dsimp [F, f]
      group
    exact ⟨f, (hF f).mp (he.symm ▸ hq), he⟩

end Counts

private theorem sum_over_cons {A : Type*} [Fintype A] {n : ℕ}
    (F : (Fin (n + 1) → A) → ℤ) :
    (∑ f, F f) = ∑ u : A, ∑ f : Fin n → A, F (Fin.cons u f) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => A)).sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem chain_after_cons {A : Type*} (r : A → A → Prop)
    (hrefl : ∀ u, r u u) (htrans : ∀ ⦃u w v⦄, r u w → r w v → r u v) {n : ℕ}
    (u v : A) (f : Fin (n + 1) → A) :
    let g : Fin (n + 2) → A := Fin.cons u f
    ((∀ i j, i ≤ j → r (g i) (g j)) ∧ (∀ i, r (g i) v)) ↔
      (∀ i j, i ≤ j → r (f i) (f j)) ∧ (∀ i, r (f i) v) ∧ r u (f 0) := by
  dsimp only
  constructor
  · rintro ⟨hchain, htop⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using hchain i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
    · intro i
      simpa only [Fin.cons_succ] using htop i.succ
    · simpa only [Fin.cons_zero, Fin.cons_succ] using
        hchain 0 (0 : Fin (n + 1)).succ (Fin.zero_le _)
  · rintro ⟨hchain, htop, hu⟩
    have hu_all (i : Fin (n + 1)) : r u (f i) :=
      htrans hu (hchain 0 i (Fin.zero_le _))
    refine ⟨?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          intro _
          simpa only [Fin.cons_zero] using hrefl u
        | succ j =>
          intro _
          simpa only [Fin.cons_zero, Fin.cons_succ] using hu_all j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          intro hij
          exact (not_le_of_gt (Fin.succ_pos i) hij).elim
        | succ j =>
          intro hij
          simpa only [Fin.cons_succ] using hchain i j (Fin.succ_le_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using htrans hu (htop 0)
      | succ i => simpa only [Fin.cons_succ] using htop i

open Classical in
/-- The weighted column sum counts bounded chains with the given first-member predicate. -/
private theorem column_counts_chains {A : Type*} [Fintype A] [DecidableEq A]
    (r : A → A → Prop) (hrefl : ∀ u, r u u)
    (htrans : ∀ ⦃u w v⦄, r u w → r w v → r u v)
    (Z : Matrix A A ℤ) (hZ : ∀ u w, Z u w = if r u w then 1 else 0)
    (v : A) (n : ℕ) (P : A → Prop) :
    (∑ u, if P u then (Z ^ (n + 1)) u v else 0) =
      ∑ f : Fin (n + 1) → A,
        if (∀ i j, i ≤ j → r (f i) (f j)) ∧ (∀ i, r (f i) v) ∧ P (f 0)
        then 1 else 0 := by
  classical
  induction n generalizing P with
  | zero =>
    rw [sum_over_cons]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → A)]
    by_cases hu : P u <;> simp [hZ, hrefl, hu]
  | succ n ih =>
    rw [sum_over_cons]
    simp only [pow_succ' Z (n + 1), Matrix.mul_apply, hZ]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : P u
    · rw [ite_eq_left hu]
      have hm :
          (∑ w : A, (if r u w then (1 : ℤ) else 0) * (Z ^ (n + 1)) w v) =
            ∑ w : A, if r u w then (Z ^ (n + 1)) w v else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : r u w <;> simp [hw]
      rw [hm, ih (r u)]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Fin.cons_zero, hu, and_true, chain_after_cons r hrefl htrans]
    · simp only [Fin.cons_zero, hu, ite_false, and_false, Finset.sum_const_zero]

section NoncrossingCounts

variable [Fintype B] [Fintype W] [DecidableEq W]

open Classical in
private theorem KY_at_noncrossing (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ))
    {a : ℕ} (ha : 1 ≤ a) (v : P2L2.NCt χ) :
    P2L7W.KY cs X a ha (fixSp cs v.1) v.1 =
      ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.1) then ((P2L2.zeta1 χ) ^ a) u v else 0 := by
  rw [KY_eq_ambient, HXP2HDSAux.heads_eq]
  cases a with
  | zero => omega
  | succ n =>
    have hrefl (u : W) : absOrd cs u u := by
      unfold absOrd
      rw [inv_mul_cancel, show reflLen cs 1 = 0 from F9.Carter.reflLength_one cs, add_zero]
    have htrans : ∀ ⦃u w v : W⦄, absOrd cs u w → absOrd cs w v → absOrd cs u v := by
      intro u w v h₁ h₂
      exact HXP2HDSAux.absOrd_trans h₁ h₂
    rw [column_counts_chains (absOrd cs) hrefl htrans (HXP2HDSAux.zW cs) (fun _ _ => rfl),
      Finset.sum_boole]
    have hzero : (⟨0, ha⟩ : Fin (n + 1)) = 0 := rfl
    rw [hzero, Set.ncard_eq_toFinset_card]
    apply congrArg (fun s : Finset (Fin (n + 1) → W) => (s.card : ℤ))
    ext f
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

private theorem KY_eq_kappa [DecidableEq B] (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ))
    {a : ℕ} (ha : 1 ≤ a) {Y : Submodule ℝ (B →₀ ℝ)} {c : W}
    (hY : P2T1.IsFlat cs Y) (hc : P2L7W.IsCoxY cs Y c) :
    P2L7W.KY cs X a ha Y c = P2HDS.kappaNC cs χ X a Y := by
  classical
  have hex : ∃ v : P2L2.NCt χ, P2L2.SameType cs Y (fixSp cs v.1) := by
    obtain ⟨v, g, hg⟩ := flat_from_nc cs χ hY
    refine ⟨v, g⁻¹, ?_⟩
    simpa only [hg, show g⁻¹ * (g * v.1 * g⁻¹) * (g⁻¹)⁻¹ = v.1 by group] using
      fixSp_conjugated cs g⁻¹ (g * v.1 * g⁻¹)
  obtain ⟨hfix, hconj⟩ := coxtop_fixed_conjugate cs hex.choose hex.choose_spec hc
  calc
    P2L7W.KY cs X a ha Y c = P2L7W.KY cs X a ha (fixSp cs c) c :=
      congrArg (fun Z => P2L7W.KY cs X a ha Z c) hfix.symm
    _ = P2L7W.KY cs X a ha (fixSp cs hex.choose.1) hex.choose.1 := KY_eq_of_conj cs X ha hconj
    _ = _ := by
      rw [KY_at_noncrossing cs χ, P2HDS.kappaNC, dite_eq_left hex]

end NoncrossingCounts

end HXP2L7WAux

theorem P2L7W.unitProof_P2L7W : P2L7W.UNIT_P2L7W := by
  intro B W _ _ _ _ _ M cs χ X R hR hrep a b ha hb
  constructor
  · intro Y hY
    obtain ⟨v, g, hg⟩ := HXP2L7WAux.flat_from_nc cs χ (hR Y hY)
    exact HXP2L7WAux.exists_cox_of_fixed cs hg
  · intro cY hC
    calc
      _ = ∑ Y ∈ R, P2HDS.kappaNC cs χ X a Y * P2T1.Kpos cs χ Y b :=
        P2L7NH.unitProof_P2L7NH B W M cs χ X R hR hrep a b ha hb
      _ = _ := by
        refine Finset.sum_congr rfl (fun Y hY => ?_)
        rw [HXP2L7WAux.KY_eq_kappa cs χ X ha (hR Y hY) (hC Y hY)]
