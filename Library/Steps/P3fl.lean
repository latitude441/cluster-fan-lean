/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.P3rl

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3FL

open F1 F16 L84F P3RL
open scoped Classical

/-- `l` lists one `τ`-orbit of nodes, each node once. -/
def IsNodeOrbit {B : Type} (τ : Equiv.Perm B) (l : List B) : Prop := l.Nodup ∧ ∃ i ∈ l, ∀ j, j ∈ l ↔ ∃ k : ℕ, (τ ^ k) i = j

/-- **Lemma 9.10 (first and last letters).** `l` lists the orbit `O`, `s_O` is `cs.wordProd l`, and `c'` is a word of `s_O c s_O`. -/
def UNIT_P3FL : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (c : List B), IsCoxWord c →
    ∀ τ : Equiv.Perm B, (∀ i j, M (τ i) (τ j) = M i j) → cs.wordProd (c.map τ) = cs.wordProd c →
      (∀ P : Set (B →₀ ℝ), IsIdeal cs c P → P.Nonempty → MSTHM2.tw τ '' P = P →
        ∃ l : List B, IsNodeOrbit τ l ∧ NonAdj M l ∧ alph l ⊆ P ∧ (∃ r, IsCoxWord (l ++ r) ∧ cs.wordProd (l ++ r) = cs.wordProd c) ∧
          (∃ c' : List B, IsCoxWord c' ∧ cs.wordProd c' = cs.wordProd l * cs.wordProd c * cs.wordProd l) ∧
          ∀ c' : List B, IsCoxWord c' → cs.wordProd c' = cs.wordProd l * cs.wordProd c * cs.wordProd l →
            IsIdeal cs c' (gr cs (cs.wordProd l) '' (P \ alph l)) ∧
            ∀ Z : Set (B →₀ ℝ), IsFilter cs c Z → IsFilter cs c' (alph l ∪ gr cs (cs.wordProd l) '' (Z \ alph l))) ∧
      ∀ Z : Set (B →₀ ℝ), IsFilter cs c Z → Z.Nonempty → MSTHM2.tw τ '' Z = Z →
        ∃ l : List B, IsNodeOrbit τ l ∧ NonAdj M l ∧ alph l ⊆ Z ∧ (∃ r, IsCoxWord (r ++ l) ∧ cs.wordProd (r ++ l) = cs.wordProd c) ∧
          (∃ c' : List B, IsCoxWord c' ∧ cs.wordProd c' = cs.wordProd l * cs.wordProd c * cs.wordProd l) ∧
          ∀ c' : List B, IsCoxWord c' → cs.wordProd c' = cs.wordProd l * cs.wordProd c * cs.wordProd l →
            IsFilter cs c' (gr cs (cs.wordProd l) '' (Z \ alph l))

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem swp_prod (cs : CoxeterSystem M W) {c d : List B} (h : Swp M c d) : cs.wordProd c = cs.wordProd d := by
  induction h with
  | refl => rfl
  | step hst _ ih =>
    rw [← ih]; simp only [cs.wordProd_append, cs.wordProd_cons, ← mul_assoc]
    rw [mul_assoc _ (cs.simple _) (cs.simple _), (simple_comm cs hst).eq, ← mul_assoc]

theorem swp_mem {c d : List B} (h : Swp M c d) : c.Perm d := by
  induction h with
  | refl => exact List.Perm.refl _
  | step _ _ ih => exact (List.Perm.append_left _ (List.Perm.swap _ _ _)).trans ih

variable [Fintype B] [Finite W]

theorem two_of_cC (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (h : cC M i j = 0) : M i j = 2 := by
  by_contra hh
  refine (F9.Plane.cosMatrix_ne_zero_iff cs hij).2 hh ?_
  rw [F9.cosMatrix, Matrix.of_apply, ite_eq_right hij]
  unfold cC crd at h
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at h
  exact neg_eq_zero.1 ((mul_eq_zero.1 h).resolve_left two_ne_zero)

theorem last_of (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {i : B} (h : MSL.IsLast M c i) {j : B} (hb : Before c i j) (hij : i ≠ j) : M i j = 2 := by
  refine two_of_cC cs hij ?_
  have h1 := h.2 j
  rw [ite_eq_right (Ne.symm hij), eu_eq c hc.1, ite_eq_left (hc.2 j), sr_apply, ite_eq_right (Ne.symm hij), zero_add, Finset.sum_eq_single i] at h1
  · rwa [ite_eq_left hb, sr_apply, ite_eq_left rfl, mul_one] at h1
  · intro k _ hk; rw [sr_apply, ite_eq_right hk, mul_zero, ite_self]
  · intro hh; exact absurd (Finset.mem_univ i) hh

/-- The orbit of a last letter: all its nodes are last letters with simple roots in the filter, and the letters can be put at the end. -/
theorem last_orbit (cs : CoxeterSystem M W) {c : List B} (hc : IsCoxWord c) {τ : Equiv.Perm B} (hτ : ∀ i j, M (τ i) (τ j) = M i j)
    (hτc : cs.wordProd (c.map τ) = cs.wordProd c) {Z : Set (B →₀ ℝ)} (hZ : IsFilter cs c Z) (hne : Z.Nonempty) (hZτ : MSTHM2.tw τ '' Z = Z) :
    ∃ l : List B, IsNodeOrbit τ l ∧ NonAdj M l ∧ alph l ⊆ Z ∧ ∀ i ∈ l, MSL.IsLast M c i := by
  have hT := MSL.tws_full cs hc hτ hτc 1
  have hfin : Z.Finite := (F26.Glue.positiveRoots_finite cs).subset hZ.1
  have hF : MSTHM2.IsFil cs c hfin.toFinset := by
    refine ⟨fun x hx => ⟨hZ.1 (hfin.mem_toFinset.1 hx), fun i hi => absurd (hc.2 i) hi⟩, fun x hx y hy hxy hb => hfin.mem_toFinset.2 ?_⟩
    exact hZ.2 x (hfin.mem_toFinset.1 hx) y hy.1 hxy ((prec_iff hc x y).2 hb)
  obtain ⟨i₀, hi₀, hiZ⟩ := MSL.exists_last cs hc.1 hF (hfin.toFinset_nonempty.2 hne)
  have hall : ∀ k : ℕ, MSL.IsLast M c ((τ ^ k) i₀) ∧ simpleRoot ((τ ^ k) i₀) ∈ Z := fun k => by
    induction k with
    | zero => exact ⟨hi₀, hfin.mem_toFinset.1 hiZ⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨⟨hc.2 _, fun j => ?_⟩, by rw [← MSL.tw_simple, ← hZτ]; exact Set.mem_image_of_mem _ ih.2⟩
      obtain ⟨m, rfl⟩ := τ.surjective j
      rw [← MSL.tw_simple, hT.eu, ih.1.2 m]; simp only [τ.injective.eq_iff]
  have hl : ∀ j, j ∈ (Finset.univ.filter fun j => ∃ k : ℕ, (τ ^ k) i₀ = j).toList ↔ ∃ k : ℕ, (τ ^ k) i₀ = j := fun j => by simp
  have hlast : ∀ i ∈ (Finset.univ.filter fun j => ∃ k : ℕ, (τ ^ k) i₀ = j).toList, MSL.IsLast M c i := fun i hi => by
    obtain ⟨k, rfl⟩ := (hl i).1 hi; exact (hall k).1
  refine ⟨_, ⟨Finset.nodup_toList _, i₀, (hl _).2 ⟨0, rfl⟩, hl⟩, fun i hi j hj hij => two_of_cC cs hij (MSL.last_comm hc.1 (hlast i hi) (hlast j hj) hij), ?_, hlast⟩
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨k, rfl⟩ := (hl i).1 hi; exact (hall k).2

theorem filter_list {l c : List B} (hl : l.Nodup) (hc : IsCoxWord c) : (c.filter fun i => decide (i ∈ l)).Perm l :=
  (List.perm_ext_iff_of_nodup (hc.1.filter _) hl).2 fun i => by simp [hc.2 i]

omit [Finite W] in
theorem perm_prod (cs : CoxeterSystem M W) {l l' : List B} (h : l.Perm l') (hn : l.Nodup) (hO : NonAdj M l) : cs.wordProd l = cs.wordProd l' :=
  swp_prod cs (swp_perm h hO hn)

/-- The letters of `O` can be put at the end. -/
theorem word_end (cs : CoxeterSystem M W) {l c : List B} (hl : l.Nodup) (hO : NonAdj M l) (hc : IsCoxWord c) (h : ∀ i ∈ l, MSL.IsLast M c i) :
    ∃ r, IsCoxWord (r ++ l) ∧ cs.wordProd (r ++ l) = cs.wordProd c := by
  have h1 := swp_part (M := M) (fun i => i ∉ l) c fun x y hxy hx hy => by
    have hx' : x ∈ l := by simpa using hx
    exact last_of cs hc (h x hx') hxy fun e => hy (e ▸ hx')
  obtain ⟨r, v, h3, h2⟩ : ∃ r v, Swp M c (r ++ v) ∧ v.Perm l := ⟨_, _, h1, by
    have := filter_list hl hc
    simpa using this⟩
  refine ⟨r, cox_perm ((swp_mem h3).trans (List.Perm.append_left _ h2)) hc, ?_⟩
  rw [swp_prod cs h3, cs.wordProd_append, cs.wordProd_append, perm_prod cs h2 (h2.nodup_iff.2 hl) fun i hi j hj => hO i (h2.mem_iff.1 hi) j (h2.mem_iff.1 hj)]

theorem ideal_rev {cs : CoxeterSystem M W} {c : List B} (hc : IsCoxWord c) (hr : IsCoxWord c.reverse) {P : Set (B →₀ ℝ)} (h : IsIdeal cs c P) : IsFilter cs c.reverse P :=
  ⟨h.1, fun x hx y hy hxy hb => h.2 x hx y hy (Ne.symm hxy) ((prec_iff hc y x).2 ((MSL.bef_rev hc.1 x y).1 ((prec_iff hr x y).1 hb)))⟩

/-- What Lemma 9.9 gives for the positive roots outside `α_O`. -/
theorem refl_out (cs : CoxeterSystem M W) {l : List B} (hl : l.Nodup) (hO : NonAdj M l) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (hxl : x ∉ alph l)
    {c : List B} (hc : IsCoxWord c) :
    gr cs (cs.wordProd l) x ∈ positiveRoots cs ∧ gr cs (cs.wordProd l) x ∉ alph l := by
  have hsq : ∀ z, gr cs (cs.wordProd l) (gr cs (cs.wordProd l) z) = z := fun z => by rw [← gr_mul, sO_sq cs hl hO, gr_one]
  have hsi : ∀ i ∈ l, gr cs (cs.wordProd l) (simpleRoot i) = -simpleRoot i := fun i hi => by
    have h1 := aplus_eq cs hl hO (d := c) (fun i _ => hc.2 i) (a := -simpleRoot i) (Or.inr ⟨i, hc.2 i, rfl⟩)
    rw [MSL.mvs_neg_on cs hl hO.comm hi] at h1
    unfold aplus at h1
    rw [ite_eq_right (by rintro ⟨j, hj, e⟩; exact hj (nsr_inj e ▸ hi))] at h1
    rw [← hsq (-simpleRoot i), h1]
  have h2 : IsLab cs c (aplus cs l x) := by
    rw [aplus_eq cs hl hO (d := c) (fun i _ => hc.2 i) ((isLabel_iff hc).1 (Or.inl hx))]
    exact mvs_lab cs l (fun i _ => hc.2 i) x ((isLabel_iff hc).1 (Or.inl hx))
  have h3 : aplus cs l x = gr cs (cs.wordProd l) x := by
    unfold aplus; rw [ite_eq_right]; rintro ⟨i, _, e⟩; exact pos_not_nsr hx i e
  rw [h3] at h2
  refine ⟨?_, ?_⟩
  · rcases h2 with h2 | ⟨i, _, h2⟩
    · exact h2.1
    · exfalso
      by_cases hi : i ∈ l
      · refine hxl ⟨i, hi, ?_⟩
        rw [← hsq x, h2, map_neg, hsi i hi, neg_neg]
      · have h4 : x i = -1 := by
          rw [← hsq x, h2, gr_block cs hl hO, Finsupp.sub_apply, nsr_apply, ite_eq_left rfl, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
          intro j hj
          rw [Finsupp.smul_apply, sr_apply, ite_eq_right fun e => hi (by rw [e]; exact List.mem_toFinset.1 hj), smul_zero]
        have := hx.2 i
        linarith
  · rintro ⟨i, hi, e⟩
    exact pos_not_nsr hx i (by rw [← hsq x, e, hsi i hi])

theorem unitProof_P3FL : UNIT_P3FL := by
  intro B W _ M _ _ cs c hc τ hτ hτc
  constructor
  · intro P hP hne hPτ
    have hcr : IsCoxWord c.reverse := cox_perm (List.reverse_perm c).symm hc
    have hτr : cs.wordProd (c.reverse.map τ) = cs.wordProd c.reverse := by rw [List.map_reverse, cs.wordProd_reverse, cs.wordProd_reverse, hτc]
    obtain ⟨l, hl, hO, hlP, hlast⟩ := last_orbit cs hcr hτ hτr (ideal_rev hc hcr hP) hne hPτ
    have hfst : ∃ r, IsCoxWord (l ++ r) ∧ cs.wordProd (l ++ r) = cs.wordProd c := by
      obtain ⟨r, h1, h2⟩ := word_end cs hl.1 hO hcr hlast
      have h3 : (l ++ r.reverse).Perm (r ++ l) := List.perm_append_comm.trans ((List.reverse_perm r).append_right l)
      refine ⟨r.reverse, cox_perm h3.symm h1, ?_⟩
      have h4 : (cs.wordProd (r ++ l))⁻¹ = (cs.wordProd c.reverse)⁻¹ := by rw [h2]
      rw [← cs.wordProd_reverse, ← cs.wordProd_reverse, List.reverse_reverse, List.reverse_append, cs.wordProd_append, sO_rev cs hl.1 hO, ← cs.wordProd_append] at h4
      exact h4
    obtain ⟨r, h1, h2⟩ := hfst
    refine ⟨l, hl, hO, hlP, ⟨r, h1, h2⟩, ⟨_, rot_word cs hl.1 hO h1 h2⟩, fun c' hc' hcc' => ?_⟩
    obtain ⟨-, -, h3, h4⟩ := ((unitProof_P3RL B W M cs c hc).2 l hl.1 hO).2 ⟨r, h1, h2⟩ c' hc' hcc'
    have hsq : ∀ z, gr cs (cs.wordProd l) (gr cs (cs.wordProd l) z) = z := fun z => by rw [← gr_mul, sO_sq cs hl.1 hO, gr_one]
    have hout := fun x (hx : x ∈ positiveRoots cs) (h : x ∉ alph l) => refl_out cs hl.1 hO hx h hc
    have h5 : ∀ x ∈ positiveRoots cs, ∀ z ∈ positiveRoots cs, z ∉ alph l → x ∉ alph l → x ≠ gr cs (cs.wordProd l) z →
        gr cs (cs.wordProd l) x ≠ z ∧ (Prec M c' x (gr cs (cs.wordProd l) z) ↔ Prec M c (gr cs (cs.wordProd l) x) z) ∧
          (Prec M c' (gr cs (cs.wordProd l) z) x ↔ Prec M c z (gr cs (cs.wordProd l) x)) := fun x hx z hz hzl hxl hxz => by
      have hne : gr cs (cs.wordProd l) x ≠ z := fun e => hxz (by rw [← e, hsq])
      refine ⟨hne, ?_, ?_⟩
      · rw [h3 _ (hout x hx hxl).1 z hz hne (hout x hx hxl).2 hzl, hsq]
      · rw [h3 z hz _ (hout x hx hxl).1 (Ne.symm hne) hzl (hout x hx hxl).2, hsq]
    refine ⟨⟨?_, ?_⟩, fun Z hZ => ⟨?_, ?_⟩⟩
    · rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩; exact (hout z (hP.1 hz) hzl).1
    · rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩ x hx hxz hb
      have hxl : x ∉ alph l := by
        rintro ⟨i, hi, rfl⟩
        exact (h4 i hi _ (hout z (hP.1 hz) hzl).1 (Ne.symm hxz)).2 hb
      obtain ⟨h6, h7, -⟩ := h5 x hx z (hP.1 hz) hzl hxl hxz
      exact ⟨_, ⟨hP.2 z hz _ (hout x hx hxl).1 h6 (h7.1 hb), (hout x hx hxl).2⟩, hsq x⟩
    · rintro _ (⟨i, _, rfl⟩ | ⟨z, ⟨hz, hzl⟩, rfl⟩)
      · exact sr_pos cs i
      · exact (hout z (hZ.1 hz) hzl).1
    · intro x hx y hy hxy hb
      by_cases hyl : y ∈ alph l
      · exact Or.inl hyl
      rcases hx with ⟨i, hi, rfl⟩ | ⟨z, ⟨hz, hzl⟩, rfl⟩
      · exact absurd hb (h4 i hi y hy (Ne.symm hxy)).2
      · obtain ⟨h6, -, h7⟩ := h5 y hy z (hZ.1 hz) hzl hyl (Ne.symm hxy)
        exact Or.inr ⟨_, ⟨hZ.2 z hz _ (hout y hy hyl).1 (Ne.symm h6) (h7.1 hb), (hout y hy hyl).2⟩, hsq y⟩
  · intro Z hZ hne hZτ
    obtain ⟨l, hl, hO, hlZ, hlast⟩ := last_orbit cs hc hτ hτc hZ hne hZτ
    obtain ⟨r, h1, h2⟩ := word_end cs hl.1 hO hc hlast
    have h1' : IsCoxWord (l ++ r) := cox_perm List.perm_append_comm h1
    have hsq1 := sO_sq cs hl.1 hO
    have h2' : cs.wordProd (l ++ r) = cs.wordProd l * cs.wordProd c * cs.wordProd l := by
      rw [← h2, cs.wordProd_append, cs.wordProd_append, mul_assoc, mul_assoc, hsq1, mul_one]
    refine ⟨l, hl, hO, hlZ, ⟨r, h1, h2⟩, ⟨_, h1', h2'⟩, fun c' hc' hcc' => ?_⟩
    have hback : cs.wordProd c = cs.wordProd l * cs.wordProd c' * cs.wordProd l := by
      rw [hcc', mul_assoc, mul_assoc, hsq1, mul_one, ← mul_assoc, hsq1, one_mul]
    obtain ⟨-, -, h3, h4⟩ := ((unitProof_P3RL B W M cs c' hc').2 l hl.1 hO).2 ⟨r, h1', h2'.trans hcc'.symm⟩ c hc hback
    have hsq : ∀ z, gr cs (cs.wordProd l) (gr cs (cs.wordProd l) z) = z := fun z => by rw [← gr_mul, hsq1, gr_one]
    have hout := fun x (hx : x ∈ positiveRoots cs) (h : x ∉ alph l) => refl_out cs hl.1 hO hx h hc
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩; exact (hout z (hZ.1 hz) hzl).1
    · rintro _ ⟨z, ⟨hz, hzl⟩, rfl⟩ y hy hzy hb
      obtain ⟨hz1, hz2⟩ := hout z (hZ.1 hz) hzl
      have hyl : y ∉ alph l := by
        rintro ⟨i, hi, rfl⟩
        exact (h4 i hi _ hz1 hzy).1 hb
      have h6 := (h3 _ hz1 y hy hzy hz2 hyl).1 hb
      rw [hsq] at h6
      exact ⟨_, ⟨hZ.2 z hz _ (hout y hy hyl).1 (fun e => hzy (by rw [e, hsq])) h6, (hout y hy hyl).2⟩, hsq y⟩

end P3FL
