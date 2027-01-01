/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P2l7hc
public import Library.StepsTwo.P2hitk

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P2L7NH

open Finset F1 F16

/-- Lemma 7 of the second paper, `a, b ≥ 1`, with `K(W_Y, X; a) = kappaNC`, no hypothesis. -/
def UNIT_P2L7NH : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (X : Submodule ℝ (B →₀ ℝ)) (R : Finset (Submodule ℝ (B →₀ ℝ))),
    (∀ Y ∈ R, P2T1.IsFlat cs Y) → (∀ Z, P2T1.IsFlat cs Z → ∃! Y, Y ∈ R ∧ P2L2.SameType cs Y Z) →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      P2T1.Kpos cs χ X (a + b) = ∑ Y ∈ R, P2HDS.kappaNC cs χ X a Y * P2T1.Kpos cs χ Y b

end P2L7NH

namespace HXP2L7NHAux

open HXPRINTBR

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The orbit map transports the pointwise stabilizers of the two fixed spaces. -/
private theorem mem_ncPar_iff_of_fixSp_map {v w u : W}
    (h : PRINTBR.fixSp cs w = (PRINTBR.fixSp cs v).map (sg cs u)) (a : W) :
    a ∈ PRINTBR.ncPar cs w ↔ u⁻¹ * a * u ∈ PRINTBR.ncPar cs v := by
  change (PRINTBR.fixSp cs w ≤ PRINTBR.fixSp cs a) ↔
    (PRINTBR.fixSp cs v ≤ PRINTBR.fixSp cs (u⁻¹ * a * u))
  rw [h]
  constructor
  · intro ha x hx
    have hx' : sg cs u x ∈ (PRINTBR.fixSp cs v).map (sg cs u) := ⟨x, hx, rfl⟩
    have hf := mem_fix.mp (ha hx')
    apply mem_fix.mpr
    simp only [sg_mul, hf, sg_inv_sg]
  · intro ha y hy
    rcases hy with ⟨x, hx, rfl⟩
    apply mem_fix.mpr
    have hf := congrArg (sg cs u) (mem_fix.mp (ha hx))
    simpa only [sg_mul, sg_sg_inv] using hf

/-- A presentation of the pointwise stabilizer fixes the support of a Coxeter word for `v`. -/
private theorem exists_word_on_parabolic_support [Fintype B] [Finite W] {χ : F16.Bicolouring cs}
    (hBJV : P2BJV.HBJV cs χ) {v : W} (hv : v ∈ PRINTBR.NC cs χ) (g : W) (J : Set B)
    (hg : ∀ a : W, a ∈ PRINTBR.ncPar cs v ↔ g⁻¹ * a * g ∈ F16.parabolic cs J) :
    ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ J) ∧ IsConj (cs.wordProd l) v := by
  classical
  obtain ⟨D, roots, ts, hD, hnd, hroots, hts, hprod⟩ := hBJV v hv
  obtain ⟨p, -, hp⟩ := P2SIMPTRAux.hsimptr cs g J _ hg D hD
  let root (i : B) := sg cs (p * g) (F16.simpleRoot i)
  have hi : Function.Injective root := by
    intro i j hij
    apply Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0)
    change F16.simpleRoot i = F16.simpleRoot j
    simpa only [root, sg_inv_sg] using congrArg (sg cs (p * g)⁻¹) hij
  have hmem (β : B →₀ ℝ) : β ∈ roots ↔ ∃ i ∈ J, root i = β := by
    simpa only [← hroots, List.mem_toFinset] using hp β
  obtain ⟨l, hl, he⟩ := P2BJVAux.conj_list cs (p * g) roots ts hts
    (fun β hβ => by obtain ⟨i, -, hiβ⟩ := (hmem β).mp hβ; exact ⟨i, hiβ⟩)
  change roots = l.map root at hl
  rw [hl] at hnd hmem
  refine ⟨l, List.Nodup.of_map _ hnd, ?_, isConj_iff.mpr ⟨p * g, (hprod.trans he).symm⟩⟩
  intro i
  constructor
  · intro hil
    obtain ⟨j, hj, hji⟩ := (hmem (root i)).mp (List.mem_map.mpr ⟨i, hil, rfl⟩)
    exact hi hji ▸ hj
  · intro hiJ
    obtain ⟨j, hj, hji⟩ := List.mem_map.mp ((hmem (root i)).mpr ⟨i, hiJ, rfl⟩)
    exact hi hji ▸ hj

/-- Each nonempty set of simple generators contains one that fails to commute
with at most one generator in the set. -/
private theorem exists_simple_leaf [Finite W] (s : Finset B) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      ¬ Commute (cs.simple i) (cs.simple j) → ¬ Commute (cs.simple i) (cs.simple k) → j = k := by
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
  intro j hj k hk hjn hkn
  by_contra hjk
  have hij : i ≠ j := by
    rintro rfl
    exact hjn (Commute.refl _)
  have hik : i ≠ k := by
    rintro rfl
    exact hkn (Commute.refl _)
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hk' : k ∈ (s.erase i).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨hik.symm, hk⟩⟩
  have hrest : ∑ b ∈ ((s.erase i).erase j).erase k, A i b ≤ 0 := by
    apply Finset.sum_nonpos
    intro b hb
    have hbi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb))
    exact (hentry hbi.symm).1
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hj',
    ← Finset.sum_erase_add _ _ hk'] at hrow
  have hdiag : A i i = 1 := F16.Glue.geometricForm_simpleRoot_self i
  linarith [(hentry hij).2 hjn, (hentry hik).2 hkn]

private theorem slide_past_commuting_letters {α : Type*} (C : B → B → Prop) (f : List B → α)
    (swap : ∀ (p q : List B) (a b : B), C a b →
      f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
    (a : B) (l : List B) (hl : ∀ b ∈ l, C a b) (p q : List B) :
    f (p ++ [a] ++ l ++ q) = f (p ++ l ++ [a] ++ q) := by
  induction l generalizing p with
  | nil => simp
  | cons b l ih =>
    calc
      f (p ++ [a] ++ (b :: l) ++ q) = f (p ++ [b] ++ [a] ++ l ++ q) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          swap p (l ++ q) a b (hl b List.mem_cons_self)
      _ = f (p ++ (b :: l) ++ [a] ++ q) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (p ++ [b])

private theorem move_leaf_last {α : Type*} [DecidableEq B] (C : B → B → Prop)
    (f : List B → α) {s : Finset B}
    (swap : ∀ (p q : List B) (a b : B), C a b →
      f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
    (rotate : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
      f (p ++ q) = f (q ++ p))
    {a : B} (ha : a ∈ s) (hleaf : ∀ b ∈ s, ∀ c ∈ s, ¬ C a b → ¬ C a c → b = c)
    (p q : List B) (hnd : (p ++ q).Nodup) (hsub : ∀ b ∈ p ++ q, b ∈ s.erase a) :
    f (p ++ a :: q) = f ((p ++ q) ++ [a]) := by
  classical
  by_cases hq : ∀ b ∈ q, C a b
  · simpa only [List.append_assoc, List.singleton_append, List.append_nil] using
      slide_past_commuting_letters C f swap a q hq p []
  · push Not at hq
    obtain ⟨c, hcq, hcn⟩ := hq
    have hp : ∀ b ∈ p, C a b := by
      intro b hbp
      by_contra hbn
      have hbs := Finset.mem_of_mem_erase (hsub b (List.mem_append_left q hbp))
      have hcs := Finset.mem_of_mem_erase (hsub c (List.mem_append_right p hcq))
      exact (List.nodup_append.mp hnd).2.2 b hbp c hcq (hleaf b hbs c hcs hbn hcn)
    have han : a ∉ p ++ q := fun h => Finset.ne_of_mem_erase (hsub a h) rfl
    have hsub' : ∀ b ∈ [a] ++ (p ++ q), b ∈ s := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact Finset.mem_of_mem_erase (hsub b hb)
    calc
      f (p ++ a :: q) = f ([a] ++ (p ++ q)) := by
        simpa only [List.nil_append, List.append_assoc, List.singleton_append, List.cons_append] using
          (slide_past_commuting_letters C f swap a p hp [] q).symm
      _ = f ((p ++ q) ++ [a]) :=
        rotate [a] (p ++ q) (List.nodup_cons.mpr ⟨han, hnd⟩) hsub'

private theorem nodup_and_support_erasing [DecidableEq B] {s : Finset B} {a : B} {p q : List B}
    (hnd : (p ++ a :: q).Nodup) (h : ∀ b, b ∈ p ++ a :: q ↔ b ∈ s) :
    (p ++ q).Nodup ∧ (∀ b, b ∈ p ++ q ↔ b ∈ s.erase a) := by
  have hp : List.Perm (p ++ a :: q) (a :: (p ++ q)) := List.perm_middle
  obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hnd)
  refine ⟨hnd', fun b => ?_⟩
  have hh : b = a ∨ b ∈ p ++ q ↔ b ∈ s := List.mem_cons.symm.trans (hp.mem_iff.symm.trans (h b))
  exact ⟨fun hb => Finset.mem_erase.mpr ⟨fun he => ha (he ▸ hb), hh.mp (Or.inr hb)⟩,
    fun hb => (hh.mpr (Finset.mem_of_mem_erase hb)).resolve_left (Finset.ne_of_mem_erase hb)⟩

/-- Deleting a leaf reduces both the list comparison and the invariance
under rotation to the same statements on a smaller set. -/
private theorem invariant_under_support_order {α : Type*} [DecidableEq B] (C : B → B → Prop)
    (leaf : ∀ s : Finset B, s.Nonempty →
      ∃ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬ C a b → ¬ C a c → b = c) (s : Finset B) :
    ∀ (f : List B → α)
      (_ : ∀ (p q : List B) (a b : B), C a b →
        f (p ++ [a, b] ++ q) = f (p ++ [b, a] ++ q))
      (_ : ∀ p q : List B, (p ++ q).Nodup → (∀ b ∈ p ++ q, b ∈ s) →
        f (p ++ q) = f (q ++ p))
      (l m : List B), l.Nodup → m.Nodup →
      (∀ b, b ∈ l ↔ b ∈ s) → (∀ b, b ∈ m ↔ b ∈ s) → f l = f m := by
  refine Finset.strongInductionOn s ?_
  intro s ih f swap rotate l m hl hm hlS hmS
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hleaf⟩ := leaf s hs
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hlS a).mpr ha)
    obtain ⟨r, t, rfl⟩ := List.append_of_mem ((hmS a).mpr ha)
    obtain ⟨hl', hsl⟩ := nodup_and_support_erasing hl hlS
    obtain ⟨hm', hsm⟩ := nodup_and_support_erasing hm hmS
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
            move_leaf_last C f swap rotate ha hleaf y x (List.nodup_append_comm.mp hn)
              (fun b hb => hsub b (List.perm_append_comm.mem_iff.mp hb))
    calc
      f (p ++ a :: q) = f ((p ++ q) ++ [a]) :=
        move_leaf_last C f swap rotate ha hleaf p q hl' (fun b hb => (hsl b).mp hb)
      _ = f ((r ++ t) ++ [a]) := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun x => f (x ++ [a])) swap' rotate' (p ++ q) (r ++ t) hl' hm' hsl hsm
      _ = f (r ++ a :: t) :=
        (move_leaf_last C f swap rotate ha hleaf r t hm' (fun b hb => (hsm b).mp hb)).symm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    have hn : ∀ l : List B, (∀ b, b ∈ l ↔ b ∈ s) → l = [] := by
      intro l hl
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      have hbs := (hl b).mp hb
      simp [he] at hbs
    rw [hn l hlS, hn m hmS]

private theorem isConj_wordProd_of_same_support [Finite W] [DecidableEq B] {s : Finset B} {l m : List B}
    (hl : l.Nodup) (hm : m.Nodup)
    (hlS : ∀ i, i ∈ l ↔ i ∈ s) (hmS : ∀ i, i ∈ m ↔ i ∈ s) :
    IsConj (cs.wordProd l) (cs.wordProd m) := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mp
  refine invariant_under_support_order (fun a b => Commute (cs.simple a) (cs.simple b))
    (exists_simple_leaf cs) s (fun l => ConjClasses.mk (cs.wordProd l)) ?_ ?_ l m hl hm hlS hmS
  · intro p q i j hij
    have he : cs.wordProd [i, j] = cs.wordProd [j, i] := by
      simpa only [cs.wordProd_cons, cs.wordProd_nil, mul_one] using hij.eq
    simp only [cs.wordProd_append, he]
  · intro p q _ _
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    rw [cs.wordProd_append, cs.wordProd_append]
    refine isConj_iff.mpr ⟨(cs.wordProd p)⁻¹, ?_⟩
    group

/-- Noncrossing elements with fixed spaces in the same orbit are conjugate. -/
private theorem hconj [Fintype B] [DecidableEq B] [Finite W] (χ : F16.Bicolouring cs) :
    P2HDS.HCONJ cs χ := by
  classical
  intro v w hv hw htype
  have hBJV : P2BJV.HBJV cs χ :=
    (P2BJVH.unitProof_P2BJVH (P2HITC.unitProof_P2HITC P2HITK.unitProof_P2HITK.1)).2 B W M cs χ
  obtain ⟨u, hu⟩ := htype
  obtain ⟨g, J, hg⟩ := P2PARABAux.hparab cs v
  have hwJ (a : W) : a ∈ PRINTBR.ncPar cs w ↔ (u * g)⁻¹ * a * (u * g) ∈ F16.parabolic cs J := by
    rw [mem_ncPar_iff_of_fixSp_map cs hu a, hg]
    rw [show g⁻¹ * (u⁻¹ * a * u) * g = (u * g)⁻¹ * a * (u * g) by group]
  obtain ⟨l, hl, hlJ, hlv⟩ := exists_word_on_parabolic_support cs hBJV hv g J hg
  obtain ⟨m, hm, hmJ, hmw⟩ := exists_word_on_parabolic_support cs hBJV hw (u * g) J hwJ
  suffices IsConj (cs.wordProd l) (cs.wordProd m) by
    obtain ⟨k, hk⟩ := isConj_iff.mp (hlv.symm.trans (this.trans hmw))
    exact ⟨k, hk.symm⟩
  exact isConj_wordProd_of_same_support cs (s := l.toFinset) hl hm
    (fun i => List.mem_toFinset.symm)
    (fun i => (hmJ i).trans ((hlJ i).symm.trans List.mem_toFinset.symm))

end HXP2L7NHAux

theorem P2L7NH.unitProof_P2L7NH : P2L7NH.UNIT_P2L7NH := by
  intro B W _ _ _ _ _ M cs χ X R hR hrep a b ha hb
  exact P2L7HC.unitProof_P2L7HC B W M cs χ X R hR hrep a b ha hb
    (HXP2L7NHAux.hconj cs χ)
