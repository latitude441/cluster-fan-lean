/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.V42whole
public import Mathlib
public import Library.Base016.Opt
public import Library.Base009.Bic
public import Library.Base081.MainOpt
public import Library.Base060.Gamma
public import Library.Base039.KindEquivSR
public import Library.Tools090.Main
public import Library.Steps.P6dualh
public import Library.Base049.ProdApi
public import Library.Base012.Kun
public import Library.Base004.TopUct
public import Library.Base011.Main
public import Library.Base004.RelChain
public import Library.Base002.JoinLinks
public import Library.Base044.JvS
public import Library.Base044.JvSR

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace PaperVII

noncomputable section

open F16

section Coxeter

variable {I W : Type} [Fintype I] [Group W] {M : CoxeterMatrix I}
  {cs : CoxeterSystem M W}

abbrev V (I : Type) := I →₀ ℝ

abbrev gram (M : CoxeterMatrix I) := F16.CoxeterMatrix.geometricForm M

abbrev actV (cs : CoxeterSystem M W) := F16.CoxeterSystem.geometricRepresentation cs

def gammaWall (χ : Bicolouring cs) : W := χ.prod false * χ.prod true

/-- The inverse of `1 - γ`. Here `xv` is the inverse of `1 - γ⁻¹`. -/
def wallInverse (χ : Bicolouring cs) (a : V I) : V I :=
  -actV cs (χ.prod true * χ.prod false) (xv χ a)

def wall (χ : Bicolouring cs) (a b : V I) : ℝ :=
  gram M (wallInverse χ a) b

/-- The paper's companion-paper point frame, `c_{J'} B* a`. -/
def point (χ : Bicolouring cs) (a : V I) : V I :=
  actV cs (χ.prod false) (xv χ a)

def length (M : CoxeterMatrix I) (a : V I) : ℝ := Real.sqrt (gram M a a)

/-- The alternating word of §2.1, at `m = 1`. The least slice agrees with the
unique positive slice in the irreducible range. -/
def position (χ : Bicolouring cs) (a : V I) : ℕ := by
  classical
  exact if ∃ i, χ.colour i = false ∧ a = -simpleRoot i then 0
    else if ∃ i, χ.colour i = true ∧ a = -simpleRoot i then χ.order + 1
    else sInf {s : ℕ | 1 ≤ s ∧ s ≤ χ.order ∧
      ∃ i, χ.colour i = (s % 2 == 1) ∧
        a = actV cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i)}

def WordCluster [Finite W] (χ : Bicolouring cs) (C : List (V I)) : Prop := by
  classical
  letI : LinearOrder (V I) := IsWellOrder.linearOrder WellOrderingRel
  exact C.Nodup ∧ C.Pairwise (fun a b => position χ a ≤ position χ b) ∧
    C.toFinset ∈ F1.facets (gammaC χ)

def prefixLength (χ : Bicolouring cs) (C : List (V I)) (a : V I) : ℕ := by
  classical
  exact Fintype.card I - (C.filter fun b => decide (position χ a + 2 ≤ position χ b)).length

def reflectionPrefix (cs : CoxeterSystem M W) (C : List (V I)) (k : ℕ) : W :=
  ((C.take k).map (rootRefl cs)).prod

def gVector (χ : Bicolouring cs) (C : List (V I)) (a : V I) : V I :=
  -actV cs (χ.prod false) (actV cs (reflectionPrefix cs C (prefixLength χ C a)) (wallInverse χ a))

def InWindow (χ : Bicolouring cs) (a b : V I) : Prop :=
  2 ≤ position χ b - position χ a ∧ position χ b - position χ a ≤ χ.order

/-- `fixedColour = false` gives `S` and `fixedColour = true` gives `SR`. -/
def reflectVertex (χ : Bicolouring cs) (fixedColour : Bool) (v : CPFVtx I) : CPFVtx I := by
  classical
  exact if ∃ i, χ.colour i = fixedColour ∧ v.root = -simpleRoot i then v
    else ⟨actV cs (χ.prod (!fixedColour)) v.root, -v.pt⟩

end Coxeter

section Chains

variable {A : Type} [LinearOrder A]

/-- Signed pushforward on oriented simplices. The sign counts inversions of the
image of the source simplex's increasing vertex list. -/
def pushChains (K : Finset (Finset A)) (d : ℤ) (f : A → A) :
    F1.Chains K d →ₗ[ℤ] F1.Chains K d := by
  classical
  exact Matrix.mulVecLin (fun t s => if (s.val.image f : Finset A) = t.val then
    (-1 : ℤ) ^ ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card
    else 0 : Matrix (F1.faces K d) (F1.faces K d) ℤ)

abbrev Cycles (K : Finset (Finset A)) (d : ℤ) := LinearMap.ker (F1.bd K d (d - 1))

abbrev Cocycles (K : Finset (Finset A)) (d : ℤ) := LinearMap.ker (F1.cobd K d (d + 1))

def homologyClass {K : Finset (Finset A)} {d : ℤ} (z : Cycles K d) : F1.homology K d :=
  Submodule.Quotient.mk z

def cohomologyClass {K : Finset (Finset A)} {d : ℤ} (z : Cocycles K d) : F1.cohomology K d :=
  Submodule.Quotient.mk z

end Chains

/-- The integral comparison uses explicit representatives in the two quotients.
The left chain map is induced by `uS`. On the right, cochains are pulled back
along the inverse `SR u⁻¹` of `uSR`. -/
def IntegralDuality {I W : Type} [Fintype I] [Group W] [Finite W]
    {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  letI := CPFVtx.linearOrder I
  let K := cpf cs χ
  let d : ℤ := (Fintype.card I : ℤ) - 1
  ∃ Φ : F1.cohomology K d ≃ₗ[ℤ] F1.homology K d,
    ∀ (u : W) (φ : Cocycles K d) (z : Cycles K d),
      Φ (cohomologyClass φ) = homologyClass z →
      ∃ (φ' : Cocycles K d) (z' : Cycles K d),
        (φ' : F1.Cochains K d) =
          (pushChains K d (reflectVertex χ true ∘ F16.act cs u⁻¹)).dualMap φ.val ∧
        (z' : F1.Chains K d) = pushChains K d (F16.act cs u ∘ reflectVertex χ false) z.val ∧
        homologyClass z' = ((-1 : ℤ) ^ Fintype.card I) • Φ (cohomologyClass φ')

/-- Question 6.5, with its final question read as the affirmative integral
isomorphism statement. The requested construction is a condition on the proof. -/
def Question6_5 : Prop :=
  ∀ (I W : Type) [Fintype I] [Group W] [Finite W]
    (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (χ : Bicolouring cs),
    (∀ (C : List (V I)), WordCluster χ C →
      (∀ a ∈ aPos cs, length M (gVector χ C a) = length M (point χ a)) ∧
      (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, InWindow χ a b →
        (gram M (point χ a) (point χ b) ≤ gram M (gVector χ C a) (gVector χ C b) ∧
          gram M (gVector χ C a) (gVector χ C b) ≤
            gram M (actV cs (gammaWall χ) (point χ a)) (point χ b)) ∧
        (gram M (actV cs (gammaWall χ) (point χ a)) (point χ b) -
            gram M (point χ a) (point χ b) =
              gram M (actV cs (gammaWall χ) (point χ a) - point χ a) (point χ b) ∧
          gram M (actV cs (gammaWall χ) (point χ a) - point χ a) (point χ b) = -wall χ a b) ∧
        (Compat χ a b → gram M (gVector χ C a) (gVector χ C b) =
          gram M (point χ a) (point χ b)))) ∧
    IntegralDuality χ

section Proof

variable {I W : Type} [Fintype I] [Group W] {M : CoxeterMatrix I}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs)

theorem vectorLength (C : List (V I)) (a : V I) :
    length M (gVector χ C a) = length M (point χ a) := by
  unfold length gVector wallInverse point
  simp only [map_neg, neg_neg, F16.Glue.geometricForm_geometricRepresentation]

/-- If the two cutoffs have the same action, their Gram entry is the lower endpoint. -/
theorem gram_of_equal_prefix (C : List (V I)) (a b : V I)
    (he : reflectionPrefix cs C (prefixLength χ C a) =
      reflectionPrefix cs C (prefixLength χ C b)) :
    gram M (gVector χ C a) (gVector χ C b) = gram M (point χ a) (point χ b) := by
  unfold gVector point wallInverse
  rw [he]
  simp only [map_neg, neg_neg, F16.Glue.geometricForm_geometricRepresentation]

variable [Finite W]

theorem inverseEquation (a : V I) : wallInverse χ a - actV cs (gammaWall χ) (wallInverse χ a) = a := by
  have hQ : χ.prod false * χ.prod false = 1 :=
    F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  have hP : χ.prod true * χ.prod true = 1 :=
    F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) true
  have h : gammaWall χ * (χ.prod true * χ.prod false) = 1 := by
    calc
      _ = χ.prod false * ((χ.prod true * χ.prod true) * χ.prod false) := by
        simp only [gammaWall, mul_assoc]
      _ = 1 := by rw [hP, one_mul, hQ]
  unfold wallInverse
  rw [map_neg, ← F16.Glue.geometricRepresentation_mul_apply, h,
    F16.Glue.geometricRepresentation_one_apply, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact (F16.Opt.one_sub_cox_bijective cs χ).2 a

theorem wall_eq_pair (a b : V I) : wall χ a b = gram M a (xv χ b) := by
  let c := χ.prod true * χ.prod false
  let x := xv χ a
  let y := xv χ b
  have ha : x - actV cs c x = a := (F16.Opt.one_sub_cox_bijective cs χ).2 a
  have hb : y - actV cs c y = b := (F16.Opt.one_sub_cox_bijective cs χ).2 b
  change gram M (-actV cs c x) b = gram M a y
  calc
    _ = gram M (-actV cs c x) (y - actV cs c y) := by rw [hb]
    _ = gram M (x - actV cs c x) y := by
      rw [LinearMap.map_neg₂, map_sub, F16.Glue.geometricForm_geometricRepresentation,
        LinearMap.map_sub₂]
      ring
    _ = _ := by rw [ha]

theorem gamma_point_sub (a : V I) :
    actV cs (gammaWall χ) (point χ a) - point χ a = -actV cs (χ.prod false) a := by
  change actV cs (χ.prod false * χ.prod true) (actV cs (χ.prod false) (xv χ a)) -
    actV cs (χ.prod false) (xv χ a) = _
  rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc,
    F16.Glue.geometricRepresentation_mul_apply, ← map_sub, ← neg_sub,
    (F16.Opt.one_sub_cox_bijective cs χ).2 a, map_neg]

theorem width (a b : V I) :
    (gram M (actV cs (gammaWall χ) (point χ a)) (point χ b) - gram M (point χ a) (point χ b) =
      gram M (actV cs (gammaWall χ) (point χ a) - point χ a) (point χ b)) ∧
    gram M (actV cs (gammaWall χ) (point χ a) - point χ a) (point χ b) = -wall χ a b := by
  constructor
  · rw [LinearMap.map_sub₂]
  · rw [gamma_point_sub, LinearMap.map_neg₂]
    unfold point
    rw [F16.Glue.geometricForm_geometricRepresentation, wall_eq_pair]

private def clusterSet {I : Type} (C : List (V I)) : Finset (V I) :=
  @List.toFinset (V I) (Classical.decEq _) C

private theorem toFinset_classical {A : Type} (L : List A) (d : DecidableEq A) :
    @List.toFinset A d L = @List.toFinset A (Classical.decEq _) L :=
  congrArg (fun d' : DecidableEq A => @List.toFinset A d' L) (Subsingleton.elim _ _)

theorem cluster_as_set {C : List (V I)} (hC : WordCluster χ C) :
    F81.IsCluster χ (clusterSet C) := by
  classical
  let : LinearOrder (V I) := IsWellOrder.linearOrder WellOrderingRel
  apply F1.Glue.mem_facets_iff.mp
  simpa only [clusterSet, toFinset_classical] using hC.2.2

theorem cluster_length {C : List (V I)} (hC : WordCluster χ C) :
    C.length = Fintype.card I := by
  classical
  have hset := cluster_as_set χ hC
  obtain ⟨D, hD, hCD, hc⟩ := (F60.Gamma.gamma_pure cs χ (clusterSet C) hset.1).2
  have he := hset.2 D hD hCD
  have hcard : (clusterSet C).card = C.length :=
    @List.toFinset_card_of_nodup (V I) (Classical.decEq _) C hC.1
  rw [← he, hcard] at hc
  exact hc

private theorem slice_iff (hirr : IsIrreducible M) (a : V I) {s : ℕ}
    (hs : 1 ≤ s) (ht : s ≤ χ.order) :
    (∃ i, χ.colour i = (s % 2 == 1) ∧
      a = actV cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i)) ↔
      a ∈ lev χ s := by
  have h := F39.KindEquivSR.lp_lev cs hirr χ (s - 1) (by omega) a
  rw [show s - 1 + 1 = s by omega] at h
  have hc : F39.KindEquivSR.lpCol true (s - 1) = (s % 2 == 1) := by
    unfold F39.KindEquivSR.lpCol
    by_cases he : Even (s - 1)
    · have hm : (s - 1) % 2 = 0 := Nat.even_iff.mp he
      have hs' : s % 2 = 1 := by omega
      simp [he, hs']
    · have hm : (s - 1) % 2 ≠ 0 := fun he' => he (Nat.even_iff.mpr he')
      have hs' : s % 2 = 0 := by omega
      simp [he, hs']
  simpa only [hc, F39.KindEquivSR.lpWord, Bool.not_true] using h.symm

theorem position_eq_level (hirr : IsIrreducible M) {a : V I} {p : ℕ}
    (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p) : position χ a = p := by
  classical
  have hzero := F16.RkVertex.mem_lev_zero χ a
  have htop := F39.KindEquivSR.lp_levtop cs hirr χ a
  unfold position
  split
  · rename_i hz
    exact F39.KindEquivSR.lp_unique cs hirr χ (by omega) (by omega) (hzero.mpr hz) ha
  · rename_i hz
    split
    · rename_i hs
      exact F39.KindEquivSR.lp_unique cs hirr χ (by omega) (by omega) (htop.mpr hs) ha
    · rename_i hs
      have hp0 : p ≠ 0 := fun he => hz (hzero.mp (he ▸ ha))
      have hpt : p ≠ χ.order + 1 := fun he => hs (htop.mp (he ▸ ha))
      have he : {s : ℕ | 1 ≤ s ∧ s ≤ χ.order ∧
          ∃ i, χ.colour i = (s % 2 == 1) ∧
            a = actV cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i)} = {p} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs0, hst, hrs⟩
          exact F39.KindEquivSR.lp_unique cs hirr χ (by omega) (by omega)
            ((slice_iff χ hirr a hs0 hst).mp hrs) ha
        · rintro rfl
          exact ⟨by omega, by omega, (slice_iff χ hirr a (by omega) (by omega)).mpr ha⟩
      rw [he, csInf_singleton]

theorem point_rotated (hirr : IsIrreducible M) {a : V I} {p : ℕ}
    (hp : p + 2 ≤ χ.order + 1) (ha : a ∈ lev χ p) :
    point χ (Rphi χ a) = actV cs (gammaWall χ) (point χ a) := by
  rw [HXT84.R_cox_low cs hirr χ hp ha]
  unfold point gammaWall
  rw [F39.KindEquivSR.xv_cox, ← F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]

theorem wall_zero_of_compatibility (hirr : IsIrreducible M) {a b : V I}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : InWindow χ a b) (hc : Compat χ a b) :
    wall χ a b = 0 := by
  obtain ⟨p, hp, hap⟩ := F39.KindEquivSR.lp_exists cs hirr χ ha
  obtain ⟨q, hq, hbq⟩ := F39.KindEquivSR.lp_exists cs hirr χ hb
  have hle : p ≤ q := by
    unfold InWindow at h
    rw [position_eq_level χ hirr (by omega) hap, position_eq_level χ hirr (by omega) hbq] at h
    omega
  have hsym := ((F49.compat_c1 cs χ).1 a ha b hb).mp hc
  rw [wall_eq_pair, F16.Glue.geometricForm_comm]
  exact HXT90.form_xv_eq_zero_of_compat cs χ (HXT62.cluster_pairwise cs hirr χ)
    hb ha hsym (by omega) hle hbq hap

/-- Reflections at the terminal negative slice fix the wall vector of a root
in the last positive slice. This also applies when a larger ambient Coxeter
number moves the terminal slice to the right. -/
theorem terminal_factors_fix (hirr : IsIrreducible M) {a : V I}
    (ha : a ∈ lev χ χ.order) (L : List (V I))
    (hL : ∀ b ∈ L, b ∈ lev χ (χ.order + 1)) :
    actV cs ((L.map (rootRefl cs)).prod) (wallInverse χ a) = wallInverse χ a := by
  have hCP := HXT62.cluster_pairwise cs hirr χ
  have hfix (b : V I) (hb : b ∈ lev χ (χ.order + 1)) :
      actV cs (rootRefl cs b) (wallInverse χ a) = wallInverse χ a := by
    have hne : b ≠ a := by
      intro he
      have h := F39.KindEquivSR.lp_unique cs hirr χ (by omega) (by omega) (he ▸ hb) ha
      omega
    have hz := HXT90.form_xv_eq_zero_of_lev_adj cs hirr χ hCP le_rfl (by omega) le_rfl hb ha hne
    have horth : gram M b (wallInverse χ a) = 0 := by
      rw [F16.Glue.geometricForm_comm, ← wall, wall_eq_pair, F16.Glue.geometricForm_comm]
      exact hz
    have hr := F48.RootApi.mem_roots_of_mem_aPos cs
      ((F72.Rot.levelsL1_of cs hirr χ).1 _ le_rfl hb)
    rw [F48.RootApi.rootRefl_apply cs hr, horth, mul_zero, zero_smul, sub_zero]
  induction L with
  | nil => exact F16.Glue.geometricRepresentation_one_apply cs _
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
      ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
    exact hfix b (hL b (List.mem_cons_self ..))

private theorem take_filtered_initial {A : Type} (pos : A → ℕ) (k : ℕ) (L : List A)
    (h : L.Pairwise (fun a b => pos a ≤ pos b)) :
    L.take (L.filter (fun a => decide (pos a ≤ k))).length =
      L.filter (fun a => decide (pos a ≤ k)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases hka : pos a ≤ k
    · simp [hka, ih ht]
    · have hn : (L.filter (fun b => decide (pos b ≤ k))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simpa only [decide_eq_true_eq] using fun hkb => hka ((ha b hb).trans hkb)
      simp [hka, hn]

private theorem filter_lengths {A : Type} (f : A → Bool) (L : List A) :
    (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases ha : f a <;> simp [ha] <;> omega

private theorem filter_boundary {A : Type} (pos : A → ℕ) (k : ℕ) (L : List A)
    (h : L.Pairwise (fun a b => pos a ≤ pos b)) :
    L.filter (fun a => decide (pos a ≤ k + 1)) =
      L.filter (fun a => decide (pos a ≤ k)) ++ L.filter (fun a => decide (pos a = k + 1)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    by_cases hk : pos a ≤ k
    · have hn : pos a ≠ k + 1 := by omega
      simp [hk, hn, Nat.le_succ_of_le hk, ih ht]
    · have hn : ((a :: L).filter (fun b => decide (pos b ≤ k))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hk
        · exact fun hkb => hk ((ha b hb).trans hkb)
      rw [hn, List.nil_append]
      apply List.filter_congr
      intro b hb
      have hb' : k < pos b := by
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := ha b hb
          omega
      exact decide_eq_decide.mpr (by omega)

private theorem prefix_filter {C : List (V I)} (hC : WordCluster χ C) (a : V I) :
    reflectionPrefix cs C (prefixLength χ C a) =
      ((C.filter (fun b => decide (position χ b ≤ position χ a + 1))).map (rootRefl cs)).prod := by
  let f := fun b : V I => decide (position χ a + 2 ≤ position χ b)
  have he : (fun b => !f b) = (fun b => decide (position χ b ≤ position χ a + 1)) := by
    funext b
    dsimp [f]
    rw [← decide_not]
    exact decide_eq_decide.mpr (by omega)
  have hn := filter_lengths f C
  rw [he] at hn
  have hlen : prefixLength χ C a =
      (C.filter (fun b => decide (position χ b ≤ position χ a + 1))).length := by
    change Fintype.card I - (C.filter f).length = _
    rw [← cluster_length χ hC, ← hn, Nat.add_sub_cancel_left]
  rw [hlen, reflectionPrefix, take_filtered_initial (position χ) _ C hC.2.1]

private theorem level_iff_position (hirr : IsIrreducible M) {a : V I} (ha : a ∈ aPos cs)
    {i : ℕ} (hi : i ≤ χ.order + 1) : position χ a = i ↔ a ∈ lev χ i := by
  refine ⟨fun h => ?_, position_eq_level χ hirr hi⟩
  obtain ⟨j, hj, haj⟩ := F39.KindEquivSR.lp_exists cs hirr χ ha
  have he := position_eq_level χ hirr (by omega) haj
  simpa only [← he, h] using haj

private theorem mem_cluster_labels {C : List (V I)} (hC : WordCluster χ C) {b : V I}
    (hb : b ∈ C) : b ∈ aPos cs := by
  have hset := (cluster_as_set χ hC).1
  have hm : b ∈ clusterSet C := by simpa only [clusterSet, List.mem_toFinset] using hb
  exact ((F16.CpfApi.mem_gammaC_iff χ (clusterSet C)).mp hset).1 hm

private theorem block_product (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ((C.filter (fun b => decide (position χ b = k))).map (rootRefl cs)).prod =
      F48.levProd χ (clusterSet C) k := by
  classical
  let L := C.filter (fun b => decide (position χ b = k))
  let T := ((clusterSet C).filter (fun b => b ∈ lev χ k)).toList
  have hperm : L.Perm T := by
    apply (List.perm_ext_iff_of_nodup (hC.1.filter _) (Finset.nodup_toList _)).mpr
    intro a
    simp only [clusterSet, List.mem_filter, decide_eq_true_eq, Finset.mem_toList,
      Finset.mem_filter, List.mem_toFinset]
    exact and_congr_right (fun ha => level_iff_position χ hirr (mem_cluster_labels χ hC ha) hk)
  have hcomm : (L.map (rootRefl cs)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have hx (x : V I) (hx : x ∈ L) : x ∈ lev χ k :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp (hperm.mem_iff.mp hx))).2
    exact (F48.levc cs χ (F72.Rot.levelsL1_of cs hirr χ) k hk a b (hx a ha) (hx b hb)).2
  exact (hperm.map (rootRefl cs)).prod_eq' hcomm

private theorem involutive_block (hirr : IsIrreducible M) (C : Finset (V I)) (k : ℕ)
    (hk : k ≤ χ.order + 1) : (F48.levProd χ C k)⁻¹ = F48.levProd χ C k := by
  classical
  let L := (C.filter (fun b => b ∈ lev χ k)).toList
  have hlev (x : V I) (hx : x ∈ L) : x ∈ lev χ k :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hcomm : (L.map (rootRefl cs)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    exact (F48.levc cs χ (F72.Rot.levelsL1_of cs hirr χ) k hk a b (hlev a ha) (hlev b hb)).2
  have hinv : ((L.map (rootRefl cs)).map (fun u => u⁻¹)) = L.map (rootRefl cs) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro b hb
    exact F48.RootApi.rootRefl_inv cs
      (F48.RootApi.mem_roots_of_mem_aPos cs ((F72.Rot.levelsL1_of cs hirr χ).1 k hk (hlev b hb)))
  change (L.map (rootRefl cs)).prod⁻¹ = (L.map (rootRefl cs)).prod
  calc
    _ = ((L.map (rootRefl cs)).map (fun u => u⁻¹)).prod⁻¹ := by rw [hinv]
    _ = (L.map (rootRefl cs)).reverse.prod := (List.prod_reverse_noncomm _).symm
    _ = _ := ((List.reverse_perm _).symm.prod_eq' hcomm).symm

private theorem cutoff_chain (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) (k : ℕ) (hk : k ≤ χ.order + 1) :
    ((C.filter (fun b => decide (position χ b ≤ k))).map (rootRefl cs)).prod =
      (F81.chainU χ (clusterSet C) k)⁻¹ := by
  induction k with
  | zero =>
    change _ = (HXT84.chainU χ (clusterSet C) 0)⁻¹
    rw [HXT84.chainU_zero cs χ, involutive_block χ hirr _ _ hk]
    simpa only [Nat.le_zero] using block_product χ hirr hC 0 hk
  | succ k ih =>
    change _ = (HXT84.chainU χ (clusterSet C) (k + 1))⁻¹
    rw [filter_boundary (position χ) k C hC.2.1, List.map_append, List.prod_append,
      ih (by omega), block_product χ hirr hC (k + 1) hk, HXT84.chainU_succ χ _ k hk,
      mul_inv_rev, involutive_block χ hirr _ _ hk]
    rfl

theorem prefix_transport (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) (a : V I) :
    reflectionPrefix cs C (prefixLength χ C a) =
      (F81.chainU χ (clusterSet C) (position χ a + 1))⁻¹ := by
  rw [prefix_filter χ hC]
  by_cases hcut : position χ a + 1 ≤ χ.order + 1
  · exact cutoff_chain χ hirr hC _ hcut
  have he : C.filter (fun b => decide (position χ b ≤ position χ a + 1)) =
      C.filter (fun b => decide (position χ b ≤ χ.order + 1)) := by
    apply List.filter_congr
    intro b hb
    obtain ⟨k, hk, hbk⟩ := F39.KindEquivSR.lp_exists cs hirr χ (mem_cluster_labels χ hC hb)
    have hp := position_eq_level χ hirr (by omega) hbk
    exact decide_eq_decide.mpr (by omega)
  rw [he, cutoff_chain χ hirr hC _ le_rfl]
  change (HXT84.chainU χ (clusterSet C) (χ.order + 1))⁻¹ =
    (HXT84.chainU χ (clusterSet C) (position χ a + 1))⁻¹
  rw [HXT84.chainU_top χ _ (position χ a + 1) (by omega)]

theorem gVector_transport (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) (a : V I) :
    gVector χ C a = actV cs (χ.prod false) (F81.labelY cs χ (clusterSet C) (position χ a) a) := by
  unfold gVector wallInverse F81.labelY F81.chainV
  rw [prefix_transport χ hirr hC a]
  simp only [map_neg, neg_neg, F16.Glue.geometricRepresentation_mul_apply]

end Proof

section Bruhat

variable {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)

private theorem positive_word_root (word : List I) (i : I) (hred : cs.IsReduced (word ++ [i])) :
    ∀ j, 0 ≤ actV cs (cs.wordProd word) (simpleRoot i) j := by
  have h := (F26.reduced_iff cs (word ++ [i])).mp hred word.length (by simp)
  have hi : (word ++ [i])[word.length]'(by simp) = i := by
    rw [List.getElem_append_right (by rfl)]
    simp
  rw [List.take_left, hi] at h
  exact h.2

private theorem right_inversion_signs {y r : W} (hr : cs.IsRightInversion y r) :
    ∃ v : W, ∃ i : I, r = v * cs.simple i * v⁻¹ ∧
      (∀ j, 0 ≤ actV cs v (simpleRoot i) j) ∧
      (∀ j, actV cs y (actV cs v (simpleRoot i)) j ≤ 0) := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced y
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp
    (F2.CoxParabolic.mem_rightInvSeq_of_isRightInversion cs word hr)
  have hk' : k < word.length := by simpa only [cs.length_rightInvSeq] using hk
  let i : I := word[k]
  let pre := word.take k
  let post := word.drop (k + 1)
  have htake : word.take (k + 1) = pre ++ [i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    rfl
  have hdrop : word.drop k = i :: post := List.drop_eq_getElem_cons hk'
  have hpre : cs.IsReduced (pre ++ [i]) := htake ▸ hred.take (k + 1)
  have hpost : cs.IsReduced (post.reverse ++ [i]) := by
    have h := (hred.drop k).reverse
    rwa [hdrop, List.reverse_cons] at h
  have hprod : cs.wordProd word = cs.wordProd pre * cs.simple i * cs.wordProd post := by
    have h := congrArg cs.wordProd (List.take_append_drop (k + 1) word).symm
    simpa only [htake, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, post] using h
  refine ⟨(cs.wordProd post)⁻¹, i, ?_, ?_, ?_⟩
  · rw [← hkr, cs.getElem_rightInvSeq word k hk', List.getElem?_eq_getElem hk']
    simp [i, post]
  · simpa only [cs.wordProd_reverse] using positive_word_root cs post.reverse i hpost
  · rw [← F16.Glue.geometricRepresentation_mul_apply, hprod]
    simp only [mul_assoc, mul_inv_cancel, mul_one,
      F16.Glue.geometricRepresentation_mul_simple_simpleRoot, Finsupp.neg_apply]
    intro j
    exact neg_nonpos.mpr (positive_word_root cs pre i hpre j)

/-- Pairing with dominant fundamental weights reverses Bruhat order. -/
theorem pairing_antitone [DecidableEq I] {ω : I → V I}
    (hω : F81.IsFundamentalWeights M ω) (i j : I) {x y : W} (hxy : F81.bruhatLE cs x y) :
    gram M (ω i) (actV cs y (ω j)) ≤ gram M (ω i) (actV cs x (ω j)) := by
  have step {u v : W} (h : HXT105.bruhatStep cs u v) :
      gram M (ω i) (actV cs v (ω j)) ≤ gram M (ω i) (actV cs u (ω j)) := by
    obtain ⟨r, href, rfl, hlen⟩ := h
    obtain ⟨w, a, rfl, hpos, hneg⟩ := right_inversion_signs cs ⟨href, hlen⟩
    have h₁ : 0 ≤ gram M (actV cs w (simpleRoot a)) (ω j) := by
      rw [F44.Orth.form_weight hω]
      exact hpos j
    have h₂ : gram M (ω i) (actV cs v (actV cs w (simpleRoot a))) ≤ 0 := by
      rw [F16.Glue.geometricForm_comm, F44.Orth.form_weight hω]
      exact hneg i
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_conj_apply, map_sub,
      map_smul, map_sub, map_smul, smul_eq_mul]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₁) h₂
    linarith only [hprod]
  have chain {u v : W} (h : HXT105.bruhatT cs u v) :
      gram M (ω i) (actV cs v (ω j)) ≤ gram M (ω i) (actV cs u (ω j)) := by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact (step hstep).trans ih
  obtain ⟨word, subword, hred, rfl, hsub, rfl⟩ := hxy
  exact chain (HXT105.subwordToChain cs word subword hred hsub)

variable [Fintype I] [Finite W] (χ : Bicolouring cs)

/-- The level-indexed Gram estimate before transport to a sorted list. -/
theorem levelGramBounds (hirr : IsIrreducible M) {C : Finset (V I)} (hC : F81.IsCluster χ C)
    {a b : V I} {p q : ℕ} (ha : a ∈ lev χ p) (hb : b ∈ lev χ q)
    (hpq : p + 2 ≤ q) (hq : q ≤ χ.order + 1) (hh : q ≤ p + χ.order) :
    gram M (point χ a) (point χ b) ≤ gram M (F81.labelY cs χ C p a) (F81.labelY cs χ C q b) ∧
      gram M (F81.labelY cs χ C p a) (F81.labelY cs χ C q b) ≤
        gram M (actV cs (gammaWall χ) (point χ a)) (point χ b) := by
  classical
  obtain ⟨i, hi, hai⟩ := (F81.hx84.1 cs hirr χ (by omega) a).mp ha
  obtain ⟨j, hj, hbj⟩ := (F81.hx84.1 cs hirr χ hq b).mp hb
  have hiR : χ.colour i = decide ((p + 2) % 2 = 1) := by
    simpa only [HXT84.colour_two] using hi
  have haR : Rphi χ a = F81.posRoot cs χ (p + 2) i := by
    rw [HXT84.R_cox_low cs hirr χ (hpq.trans hq) ha, hai, ← F81.PlugBru.posRoot_eq84 cs χ,
      HXT84.posRoot_two]
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let k := min (q + 2) (χ.order + 2)
  have hk : k ≤ p + 2 + χ.order := by dsimp [k]; omega
  have hktop : k ≤ χ.order + 2 := Nat.min_le_right ..
  have hbase (s : ℕ) (hs : s ≤ q) {a₀ : V I} (ha₀ : a₀ = F81.posRoot cs χ s i)
      (hi₀ : χ.colour i = decide (s % 2 = 1)) :
      gram M (point χ a₀) (point χ b) =
        (1 / 4 : ℝ) * gram M (ω i) (actV cs (F81.rhoProd cs χ (s + 2) k) (ω j)) := by
    have hw : actV cs (F81.rhoProd cs χ (s + 2) k) (ω j) =
        actV cs (F81.rhoProd cs χ s q) (ω j) := HXT88.window_action cs χ ω hω q s hs hq j hj
    rw [point, point, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_comm,
      hw, ha₀, hbj]
    exact F81.hx84.2.2.1 cs χ ω hω hs hj hi₀
  have hpair : gram M (F81.labelY cs χ C p a) (F81.labelY cs χ C q b) =
      (1 / 4 : ℝ) * gram M (ω i) (actV cs (F81.keptProd cs χ C (p + 2) k) (ω j)) := by
    rw [F16.Glue.geometricForm_comm, hai, hbj]
    exact F81.hx84.2.1 cs hirr χ ω hω C (by omega : p ≤ q) hq hj hi
  rw [← point_rotated χ hirr (hpq.trans hq) ha, hbase p (by omega) hai hi,
    hbase (p + 2) hpq haR hiR, hpair]
  have hsteinberg := F81.hx103 cs hirr χ
  have hlow := F81.hx85.1 cs χ hsteinberg C hk
  have hupp : F81.bruhatLE cs (F81.rhoProd cs χ (p + 2 + 2) k)
      (F81.keptProd cs χ C (p + 2) k) := by
    by_cases hlen : p + 2 + 2 ≤ k
    · have hfacet := F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89
        F81.hx103 F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122
        F81.hx123 F81.hx124 I W M cs hirr χ
      exact F81.hx85.2 cs χ hfacet hsteinberg (F81.hx89.1 cs)
        (F81.hx107 cs (F81.hx105 cs) (F81.hx106.1 cs)) C hC hlen hk hktop
    · have hempty : F81.rhoProd cs χ (p + 2 + 2) k = 1 :=
        HXT88.rhoProd_empty cs χ (p + 2 + 2) k (by omega)
      rw [hempty]
      obtain ⟨word, hred, hw⟩ := cs.exists_isReduced (F81.keptProd cs χ C (p + 2) k)
      exact ⟨word, [], hred, hw.symm, List.nil_sublist _, cs.wordProd_nil⟩
  exact ⟨mul_le_mul_of_nonneg_left (pairing_antitone cs hω i j hlow) (by norm_num),
    mul_le_mul_of_nonneg_left (pairing_antitone cs hω i j hupp) (by norm_num)⟩

theorem windowBounds_irreducible (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) {a b : V I} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hw : InWindow χ a b) :
    gram M (point χ a) (point χ b) ≤ gram M (gVector χ C a) (gVector χ C b) ∧
      gram M (gVector χ C a) (gVector χ C b) ≤
        gram M (actV cs (gammaWall χ) (point χ a)) (point χ b) := by
  obtain ⟨p, hp, hap⟩ := F39.KindEquivSR.lp_exists cs hirr χ ha
  obtain ⟨q, hq, hbq⟩ := F39.KindEquivSR.lp_exists cs hirr χ hb
  have hpa := position_eq_level χ hirr (by omega) hap
  have hqb := position_eq_level χ hirr (by omega) hbq
  unfold InWindow at hw
  rw [hpa, hqb] at hw
  rw [gVector_transport χ hirr hC a, gVector_transport χ hirr hC b, hpa, hqb,
    F16.Glue.geometricForm_geometricRepresentation]
  exact levelGramBounds cs χ hirr (cluster_as_set χ hC) hap hbq (by omega) (by omega) (by omega)

theorem windowCompatibility_irreducible (hirr : IsIrreducible M) {C : List (V I)}
    (hC : WordCluster χ C) {a b : V I} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hw : InWindow χ a b) (hc : Compat χ a b) :
    gram M (gVector χ C a) (gVector χ C b) = gram M (point χ a) (point χ b) := by
  have ⟨hl, hu⟩ := windowBounds_irreducible cs χ hirr hC ha hb hw
  have he := wall_zero_of_compatibility χ hirr ha hb hw hc
  have ⟨hw₁, hw₂⟩ := width χ a b
  linarith only [hl, hu, he, hw₁, hw₂]

end Bruhat

section Components

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs)

def supportedOn (A : Set I) : Submodule ℝ (V I) where
  carrier := {v | ∀ i ∉ A, v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun r x hx i hi => by simp [Finsupp.smul_apply, hx i hi]

/-- A partition without Coxeter edges across the cut. -/
def OrthogonalCut (M : CoxeterMatrix I) (A : Set I) : Prop :=
  ∀ i ∈ A, ∀ j ∉ A, M i j = 2

omit [Fintype I] in
private theorem cut_symmetric {A : Set I} (h : OrthogonalCut M A) : OrthogonalCut M Aᶜ := by
  intro i hi j hj
  rw [M.symmetric]
  exact h j (by simpa using hj) i hi

omit [Fintype I] in
private theorem simpleRoot_supported {A : Set I} {i : I} (hi : i ∈ A) :
    simpleRoot i ∈ supportedOn A := by
  classical
  intro j hj
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  simp [simpleRoot, hne]

omit [Fintype I] in
theorem cut_pairing_zero {A : Set I} (h : OrthogonalCut M A) {x y : V I}
    (hx : x ∈ supportedOn A) (hy : y ∈ supportedOn Aᶜ) : gram M x y = 0 := by
  change F8.CoxeterMatrix.geometricForm M x y = 0
  rw [F8.CH.form_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hiA : i ∈ A := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hi (hx i hn)
  suffices hiy : gram M (simpleRoot i) y = 0 by
    change x i * gram M (simpleRoot i) y = 0
    rw [hiy, mul_zero]
  rw [F16.Glue.geometricForm_comm]
  change F8.CoxeterMatrix.geometricForm M y (simpleRoot i) = 0
  rw [F8.CH.form_eq_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hjA : j ∉ A := by
    intro hj'
    exact Finsupp.mem_support_iff.mp hj (hy j (by simpa using hj'))
  change y j * gram M (simpleRoot j) (simpleRoot i) = 0
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, M.symmetric j i, h i hiA j hjA]
  simp

omit [Fintype I] [Finite W] in
private theorem act_supported {A : Set I} (h : OrthogonalCut M A) (u : W) :
    ∀ x ∈ supportedOn A, actV cs u x ∈ supportedOn A := by
  refine cs.simple_induction_left (p := fun u => ∀ x ∈ supportedOn A,
    actV cs u x ∈ supportedOn A) u ?_ ?_
  · intro x hx
    rwa [F16.Glue.geometricRepresentation_one_apply]
  · intro w i ih x hx
    have hy := ih x hx
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply]
    by_cases hi : i ∈ A
    · exact (supportedOn A).sub_mem hy ((supportedOn A).smul_mem _ (simpleRoot_supported hi))
    · have hroot : simpleRoot i ∈ supportedOn Aᶜ := simpleRoot_supported hi
      rw [cut_pairing_zero (cut_symmetric h) hroot (by simpa using hy), mul_zero, zero_smul, sub_zero]
      exact hy

private theorem inverse_supported {A : Set I} (h : OrthogonalCut M A) {a : V I}
    (ha : a ∈ supportedOn A) : xv χ a ∈ supportedOn A := by
  classical
  let c := χ.prod true * χ.prod false
  let x := xv χ a
  let p := x.filter (fun i => i ∈ A)
  let q := x.filter (fun i => i ∉ A)
  have hp : p ∈ supportedOn A := fun _ hi => Finsupp.filter_apply_neg (fun i => i ∈ A) x hi
  have hq : q ∈ supportedOn Aᶜ := fun _ hi => Finsupp.filter_apply_neg (fun i => i ∉ A) x hi
  have hsum : p + q = x := Finsupp.filter_add_filter_not x (fun i => i ∈ A)
  have hmove : (p - actV cs c p) + (q - actV cs c q) = a := by
    calc
      _ = (p + q) - actV cs c (p + q) := by rw [map_add]; abel
      _ = a := by rw [hsum]; exact (F16.Opt.one_sub_cox_bijective cs χ).2 a
  have hp' : p - actV cs c p ∈ supportedOn A :=
    (supportedOn A).sub_mem hp (act_supported (cs := cs) h c p hp)
  have hq' : q - actV cs c q ∈ supportedOn Aᶜ :=
    (supportedOn Aᶜ).sub_mem hq (act_supported (cs := cs) (cut_symmetric h) c q hq)
  have he : p - actV cs c p = a := by
    ext i
    by_cases hi : i ∈ A
    · have hz := hq' i (show i ∉ Aᶜ from fun hh => hh hi)
      simpa only [Finsupp.add_apply, hz, add_zero] using congrArg (fun v : V I => v i) hmove
    · exact (hp' i hi).trans (ha i hi).symm
  have hx : p = xv χ a := by
    apply (F16.Opt.one_sub_cox_bijective cs χ).1.1
    change p - actV cs c p = xv χ a - actV cs c (xv χ a)
    exact he.trans ((F16.Opt.one_sub_cox_bijective cs χ).2 a).symm
  exact hx ▸ hp

/-- Roots in different orthogonal parts give three zero pairings. -/
theorem cut_gram_zero {A : Set I} (h : OrthogonalCut M A) (C : List (V I)) {a b : V I}
    (ha : a ∈ supportedOn A) (hb : b ∈ supportedOn Aᶜ) :
    gram M (point χ a) (point χ b) = 0 ∧
      gram M (gVector χ C a) (gVector χ C b) = 0 ∧
      gram M (actV cs (gammaWall χ) (point χ a)) (point χ b) = 0 := by
  have point_mem {D : Set I} (hD : OrthogonalCut M D) {x : V I} (hx : x ∈ supportedOn D) :
      point χ x ∈ supportedOn D :=
    act_supported (cs := cs) hD _ _ (inverse_supported χ hD hx)
  have g_mem {D : Set I} (hD : OrthogonalCut M D) {x : V I} (hx : x ∈ supportedOn D) :
      gVector χ C x ∈ supportedOn D := by
    unfold gVector wallInverse
    exact (supportedOn D).neg_mem (act_supported (cs := cs) hD _ _
      (act_supported (cs := cs) hD _ _ ((supportedOn D).neg_mem
        (act_supported (cs := cs) hD _ _ (inverse_supported χ hD hx)))))
  have hpa := point_mem h ha
  have hpb := point_mem (cut_symmetric h) hb
  exact ⟨cut_pairing_zero h hpa hpb, cut_pairing_zero h (g_mem h ha) (g_mem (cut_symmetric h) hb),
    cut_pairing_zero h (act_supported (cs := cs) h _ _ hpa) hpb⟩

end Components

section Reflections

variable {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
  {cs : CoxeterSystem M W} (χ : Bicolouring cs)

open F39.KindEquivSR

omit [Finite W] in
private theorem tau_on_labels (b : Bool) (a : V I) :
    tau χ b a = if ∃ i, χ.colour i = !b ∧ a = -simpleRoot i then a
      else actV cs (χ.prod b) a := by
  classical
  unfold tau
  split_ifs with hfix hsimple
  · rfl
  · obtain ⟨i, hi, ha | ha⟩ := hsimple
    · rw [ha, prod_simpleRoot χ hi]
    · rw [ha, map_neg, prod_simpleRoot χ hi]
  · rfl

/-- The vertex formulas in the paper give the project-library actions on `CPF`. -/
theorem reflectVertex_actions (hirr : IsIrreducible M) (v : CPFVtx I)
    (hv : v ∈ @F16.verts _ (CPFVtx.linearOrder I) (cpf cs χ)) :
    reflectVertex χ false v = Fx χ Refl.S v ∧ reflectVertex χ true v = Fx χ Refl.SR v := by
  classical
  have ha := ((F44.Vert.mem_verts_cpf cs χ v).mp hv).1
  constructor
  · change reflectVertex χ false v = Sx χ v
    rw [F44.SLift.slift cs χ v hv, sphi_eq_tau, tau_on_labels χ]
    unfold reflectVertex
    rcases v with ⟨a, y⟩
    simp only [Bool.not_false, Bool.not_true]
    split_ifs <;> rfl
  · change reflectVertex χ true v = SRx χ v
    rw [(F44.RLift.rlift cs χ (F72.Rot.levelsL1_of cs hirr χ) v hv).2,
      sphi_rphi_eq_tau cs χ ha, tau_on_labels χ]
    unfold reflectVertex
    rcases v with ⟨a, y⟩
    simp only [Bool.not_false, Bool.not_true]
    split_ifs <;> rfl

end Reflections

section Products
open F1 F16
set_option maxHeartbeats 1800000

/-- A top-degree comparison on representatives. The first action pushes cycles forward.
The second acts on cochains by pullback. The scalar records the twist. -/
def TopPair {A U : Type} [LinearOrder A] (K : Finset (Finset A)) (p : ℤ)
    (a : U → Bool → A → A) (c : ℤ) : Prop :=
  ∃ L : F1.Cochains K p →ₗ[ℤ] Cycles K p,
    Function.Surjective L ∧ LinearMap.ker L = LinearMap.range (F1.cobd K (p - 1) p) ∧
    ∀ u φ, pushChains K p (a u false) (L φ).val =
      c • (L ((pushChains K p (a u true)).dualMap φ)).val

def joinAction {A B U : Type} (a : U → Bool → A → A) (b : U → Bool → B → B) (u : U)
    (i : Bool) (x : A ⊕ₗ B) : A ⊕ₗ B := toLex (Sum.map (a u i) (b u i) (ofLex x))

def cpAction {I W : Type} [Fintype I] [Group W] {M : CoxeterMatrix I}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) (u : W) (i : Bool) : CPFVtx I → CPFVtx I :=
  if i then reflectVertex χ true ∘ F16.act cs u⁻¹ else F16.act cs u ∘ reflectVertex χ false

/- Signed transport along a simplicial bijection on the actual vertex sets.
The ambient types need not be in bijection. -/
open P6V P6L43B in
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp from Library.Steps.P6l43b in
theorem transportChains {A B : Type} [LinearOrder A] [LinearOrder B]
    {K : Finset (Finset A)} {H : Finset (Finset B)}
    (hK : IsComplex K) (hH : IsComplex H) (f : A → B)
    (hbij : Set.BijOn f ↑(verts K) ↑(verts H))
    (hfaces : ∀ t ⊆ verts K, t ∈ K ↔ t.image f ∈ H) :
    ∃ e : ∀ n, Chains K n ≃ₗ[ℤ] Chains H n,
      (∀ m n z, bd H m n (e m z) = e n (bd K m n z)) ∧
      ∀ (g : A → A) (j : B → B), Set.MapsTo g ↑(verts K) ↑(verts K) →
        (∀ x, f (g x) = j (f x)) → ∀ n z, pushChains H n j (e n z) = e n (pushChains K n g z) := by
  classical
  have sub {n : ℤ} (s : faces K n) : s.val ⊆ verts K :=
    F18.JoinApi.face_subset_verts K hK _ (F1.Glue.mem_faces_iff.mp s.property).1
  have inj {n : ℤ} (s : faces K n) : Set.InjOn f ↑s.val :=
    hbij.2.1.mono (Finset.coe_subset.mpr (sub s))
  have fe (n : ℤ) : ∃ E : faces K n ≃ faces H n, ∀ s, (E s).val = s.val.image f := by
    let φ : faces K n → faces H n := fun s => ⟨s.val.image f, F1.Glue.mem_faces_iff.mpr
      ⟨(hfaces _ (sub s)).mp (F1.Glue.mem_faces_iff.mp s.property).1,
        by rw [Finset.card_image_of_injOn (inj s)]; exact (F1.Glue.mem_faces_iff.mp s.property).2⟩⟩
    have hφ : Function.Bijective φ := by
      constructor
      · intro s t he
        exact Subtype.ext ((Finset.image_eq_image_iff_of_injOn hbij.2.1 (sub s) (sub t)).mp
          (congrArg Subtype.val he))
      · intro t
        obtain ⟨ht, hc⟩ := F1.Glue.mem_faces_iff.mp t.property
        have ht' : t.val ⊆ (verts K).image f :=
          (F18.JoinApi.face_subset_verts H hH _ ht).trans (Finset.surjOn_iff_subset_image.mp hbij.2.2)
        obtain ⟨s, hs, he⟩ := Finset.subset_image_iff.mp ht'
        rw [← he] at ht hc
        rw [Finset.card_image_of_injOn (hbij.2.1.mono (Finset.coe_subset.mpr hs))] at hc
        exact ⟨⟨s, F1.Glue.mem_faces_iff.mpr ⟨(hfaces _ hs).mpr ht, hc⟩⟩, Subtype.ext he⟩
    exact ⟨Equiv.ofBijective φ hφ, fun _ => rfl⟩
  choose E hE using fe
  let e (n : ℤ) : Chains K n ≃ₗ[ℤ] Chains H n := {
    toFun := fun z t => invSign f ((E n).symm t).val * z ((E n).symm t)
    invFun := fun w s => invSign f s.val * w (E n s)
    map_add' := by
      intro z w
      funext t
      simp only [Pi.add_apply, mul_add]
    map_smul' := by
      intro r z
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    left_inv := by
      intro z
      funext s
      simp only [Equiv.symm_apply_apply, ← mul_assoc, invSign_sq, one_mul]
    right_inv := by
      intro w
      funext t
      simp only [Equiv.apply_symm_apply, ← mul_assoc, invSign_sq, one_mul] }
  have ev (n : ℤ) (z : Chains K n) (s : faces K n) :
      e n z (E n s) = invSign f s.val * z s := by
    change invSign f ((E n).symm (E n s)).val * z ((E n).symm (E n s)) = _
    rw [Equiv.symm_apply_apply]
  have incidence (m n : ℤ) (s : faces K m) (t : faces K n) :
      bdMatrix H m n (E n t) (E m s) * invSign f s.val =
        invSign f t.val * bdMatrix K m n t s := by
    simp only [bdMatrix, hE]
    rw [Finset.sum_image (inj s), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← image_erase_of_injOn (inj s) hv]
    simp only [Finset.image_eq_image_iff_of_injOn hbij.2.1 ((Finset.erase_subset _ _).trans (sub s)) (sub t)]
    split_ifs with h
    · rw [← h]
      exact (mul_comm _ _).trans ((invSign_erase (inj s) hv).trans (mul_comm _ _))
    · rw [zero_mul, mul_zero]
  refine ⟨e, ?_, ?_⟩
  · intro m n z
    funext t'
    obtain ⟨t, rfl⟩ := (E n).surjective t'
    rw [ev, F4.RelChain.bd_apply_sum, F4.RelChain.bd_apply_sum, ← (E m).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ev, ← mul_assoc, incidence, mul_assoc]
  · intro g j hg he n z
    funext t'
    obtain ⟨t, rfl⟩ := (E n).surjective t'
    rw [ev]
    change (∑ s : faces H n, (if s.val.image j = (E n t).val then invSign j s.val else 0) * e n z s) =
      invSign f t.val * ∑ s : faces K n, (if s.val.image g = t.val then invSign g s.val else 0) * z s
    rw [← (E n).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : s.val.image g ⊆ verts K := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hg (sub s hx)
    have im : (s.val.image f).image j = (s.val.image g).image f := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun x _ => (he x).symm)
    rw [ev, hE, hE, im]
    simp only [Finset.image_eq_image_iff_of_injOn hbij.2.1 hs (sub t)]
    split_ifs with h
    · have hg' : Set.InjOn g ↑s.val := by
        apply Finset.injOn_of_card_image_eq
        rw [h]
        exact_mod_cast (F1.Glue.mem_faces_iff.mp t.property).2.trans
          (F1.Glue.mem_faces_iff.mp s.property).2.symm
      have hj : Set.InjOn j ↑(s.val.image f) := by
        apply Finset.injOn_of_card_image_eq
        rw [im, Finset.card_image_of_injOn (hbij.2.1.mono (Finset.coe_subset.mpr hs)),
          Finset.card_image_of_injOn hg', Finset.card_image_of_injOn (inj s)]
      have eq : invSign f s.val * invSign j (s.val.image f) = invSign g s.val * invSign f t.val := by
        rw [← invSign_comp (inj s) hj, ← h, ← invSign_comp hg' (hbij.2.1.mono (Finset.coe_subset.mpr hs))]
        exact invSign_congr (fun x _ => (he x).symm)
      rw [← mul_assoc, mul_comm (invSign j _), eq]
      ring
    · rw [zero_mul, zero_mul, mul_zero]

/-- Transport of an integral comparison across an equivariant simplicial bijection. -/
theorem transportPair {A B U : Type} [LinearOrder A] [LinearOrder B]
    {K : Finset (Finset A)} {H : Finset (Finset B)} {p c : ℤ}
    {a : U → Bool → A → A} {b : U → Bool → B → B}
    (hK : IsComplex K) (hH : IsComplex H) (f : A → B)
    (hbij : Set.BijOn f ↑(verts K) ↑(verts H))
    (hfaces : ∀ t ⊆ verts K, t ∈ K ↔ t.image f ∈ H)
    (ha : ∀ u i, Set.MapsTo (a u i) ↑(verts K) ↑(verts K))
    (he : ∀ u i x, f (a u i x) = b u i (f x)) (h : TopPair K p a c) :
    TopPair H p b c := by
  obtain ⟨e, hb, hj⟩ := transportChains hK hH f hbij hfaces
  obtain ⟨L, hsur, hker, hact⟩ := h
  have hz : (Cycles K p).map (e p).toLinearMap = Cycles H p := by
    ext w
    simp only [Cycles, Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hb, hz, map_zero]
    · intro hw
      refine ⟨(e p).symm w, ?_, (e p).apply_symm_apply w⟩
      apply (e (p-1)).injective
      rw [← hb, LinearEquiv.apply_symm_apply, hw, map_zero]
  let Z := (e p).ofSubmodules (Cycles K p) (Cycles H p) hz
  let L' : Cochains H p →ₗ[ℤ] Cycles H p :=
    Z.toLinearMap ∘ₗ L ∘ₗ (e p).dualMap.toLinearMap
  have sv (φ : Cochains H p) : (L' φ).val = e p (L ((e p).dualMap φ)).val := rfl
  refine ⟨L', Z.surjective.comp (hsur.comp (e p).dualMap.surjective), ?_, ?_⟩
  · have hc (ψ : Cochains H (p-1)) :
        (e p).dualMap (cobd H (p-1) p ψ) = cobd K (p-1) p ((e (p-1)).dualMap ψ) := by
      apply LinearMap.ext
      intro z
      change ψ (bd H p (p-1) (e p z)) = ψ (e (p-1) (bd K p (p-1) z))
      rw [hb]
    ext φ
    rw [LinearMap.mem_ker]
    change Z (L ((e p).dualMap φ)) = 0 ↔ _
    rw [Z.map_eq_zero_iff, ← LinearMap.mem_ker, hker, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨ψ', rfl⟩ := (e (p-1)).dualMap.surjective ψ
      exact ⟨ψ', (e p).dualMap.injective ((hc ψ').trans hψ)⟩
    · rintro ⟨ψ, rfl⟩
      exact ⟨_, (hc ψ).symm⟩
  · intro u φ
    have hc : (pushChains K p (a u true)).dualMap ((e p).dualMap φ) =
        (e p).dualMap ((pushChains H p (b u true)).dualMap φ) := by
      apply LinearMap.ext
      intro z
      change φ (e p (pushChains K p (a u true) z)) = φ (pushChains H p (b u true) (e p z))
      rw [hj _ _ (ha u true) (he u true)]
    rw [sv, sv, hj _ _ (ha u false) (he u false), hact, hc, map_smul]

section SignedJoin

open TensorProduct F12.Kun

variable {A B U : Type} [LinearOrder A] [LinearOrder B]

private def pushEntry (f : A → A) (s t : Finset A) : ℤ :=
  if s.image f = t then
    (-1 : ℤ) ^ ((s ×ˢ s).filter (fun z => z.1 < z.2 ∧ f z.2 < f z.1)).card
  else 0

private theorem pushEntry_sum {K : Finset (Finset A)} {p : ℤ} (f : A → A)
    (x : Chains K p) (t : faces K p) :
    pushChains K p f x t = ∑ s : faces K p, pushEntry f s.val t.val * x s := rfl

private theorem image_joinAction (a : U → Bool → A → A) (b : U → Bool → B → B)
    (u : U) (i : Bool) (s : Finset A) (t : Finset B) :
    (F12.joinFace s t).image (joinAction a b u i) =
      F12.joinFace (s.image (a u i)) (t.image (b u i)) := by
  change (F2.joinFace s t).image (joinAction a b u i) =
    F2.joinFace (s.image (a u i)) (t.image (b u i))
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v : A ⊕ B, toLex v = w := ⟨ofLex w, rfl⟩
    rcases v with v | v
    · exact (F2.JoinChain.inl_mem_joinFace _ _ (a u i v)).mpr
        (Finset.mem_image_of_mem _ ((F2.JoinChain.inl_mem_joinFace _ _ _).mp hw))
    · exact (F2.JoinChain.inr_mem_joinFace _ _ (b u i v)).mpr
        (Finset.mem_image_of_mem _ ((F2.JoinChain.inr_mem_joinFace _ _ _).mp hw))
  · obtain ⟨v, rfl⟩ : ∃ v : A ⊕ B, toLex v = z := ⟨ofLex z, rfl⟩
    rcases v with v | v
    · rw [F2.JoinChain.inl_mem_joinFace, Finset.mem_image]
      rintro ⟨w, hw, rfl⟩
      exact ⟨toLex (Sum.inl w), (F2.JoinChain.inl_mem_joinFace _ _ _).mpr hw, rfl⟩
    · rw [F2.JoinChain.inr_mem_joinFace, Finset.mem_image]
      rintro ⟨w, hw, rfl⟩
      exact ⟨toLex (Sum.inr w), (F2.JoinChain.inr_mem_joinFace _ _ _).mpr hw, rfl⟩

private theorem pushEntry_join (a : U → Bool → A → A) (b : U → Bool → B → B)
    (u : U) (i : Bool) (s s' : Finset A) (t t' : Finset B) :
    pushEntry (joinAction a b u i) (F12.joinFace s t) (F12.joinFace s' t') =
      pushEntry (a u i) s s' * pushEntry (b u i) t t' := by
  have hcard :
      (((F12.joinFace s t) ×ˢ (F12.joinFace s t)).filter (fun z =>
        z.1 < z.2 ∧ joinAction a b u i z.2 < joinAction a b u i z.1)).card =
      ((s ×ˢ s).filter (fun z => z.1 < z.2 ∧ a u i z.2 < a u i z.1)).card +
      ((t ×ˢ t).filter (fun z => z.1 < z.2 ∧ b u i z.2 < b u i z.1)).card := by
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [Nat.cast_add, Finset.natCast_card_filter, Finset.sum_product, sum_jf]
    simp [joinAction]
  unfold pushEntry
  erw [image_joinAction a b u i s t, hcard, pow_add]
  simp only [jf_eq_iff]
  by_cases hs : s.image (a u i) = s' <;> by_cases ht : t.image (b u i) = t' <;> simp [hs, ht]

theorem push_join {K : Finset (Finset A)} {H : Finset (Finset B)} {p q : ℤ}
    (a : U → Bool → A → A) (b : U → Bool → B → B) (u : U) (i : Bool)
    (hp : F1.dim K = p) (hq : F1.dim H = q) (x : Chains K p) (y : Chains H q) :
    pushChains (F12.join K H) (p + q + 1) (joinAction a b u i) (chi hp hq (x ⊗ₜ[ℤ] y)) =
      chi hp hq (pushChains K p (a u i) x ⊗ₜ[ℤ] pushChains H q (b u i) y) := by
  funext z
  obtain ⟨⟨s', t'⟩, rfl⟩ := (topEquiv hp hq).surjective z
  rw [pushEntry_sum, ← (topEquiv hp hq).sum_comp, Fintype.sum_prod_type, chi_topEquiv,
    theta_tmul, pushEntry_sum, pushEntry_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  rw [chi_topEquiv, theta_tmul]
  change pushEntry (joinAction a b u i) (F12.joinFace s.val t.val)
      (F12.joinFace s'.val t'.val) * (x s * y t) = _
  rw [pushEntry_join, mul_mul_mul_comm]

end SignedJoin

section JoinCochains
open TensorProduct F12.Kun
attribute [local instance high] TensorProduct.instModule
set_option synthInstance.maxHeartbeats 120000

private def evC {X : Type} (i : X) : Module.Dual ℤ (X → ℤ) := LinearMap.proj i

private theorem eval_expand {X : Type} [Fintype X] [DecidableEq X]
    (φ : Module.Dual ℤ (X → ℤ)) :
    φ = ∑ i : X, φ (Pi.single i 1) • evC i := by
  apply LinearMap.ext
  intro x
  have hx : ∑ i : X, x i • (Pi.single i (1 : ℤ) : X → ℤ) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    φ x = φ (∑ i : X, x i • (Pi.single i (1 : ℤ) : X → ℤ)) := congrArg φ hx.symm
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      change x i • φ (Pi.single i 1) = φ (Pi.single i 1) • x i
      simp only [smul_eq_mul, mul_comm]

private theorem tensor_coords {X Y : Type} [Fintype X] [Fintype Y]
    {M : Type} [AddCommMonoid M] [Module ℤ M]
    (T : (Module.Dual ℤ (X → ℤ) ⊗[ℤ] Module.Dual ℤ (Y → ℤ)) →ₗ[ℤ] M)
    (N : Submodule ℤ M) (h : ∀ i j, T (evC i ⊗ₜ[ℤ] evC j) ∈ N)
    (w : Module.Dual ℤ (X → ℤ) ⊗[ℤ] Module.Dual ℤ (Y → ℤ)) : T w ∈ N := by
  classical
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact N.add_mem hx hy
  | tmul x y =>
    rw [eval_expand x, eval_expand y, sum_tmul, map_sum]
    apply N.sum_mem
    intro i _
    rw [tmul_sum, map_sum]
    apply N.sum_mem
    intro j _
    rw [smul_tmul_smul, map_smul]
    exact N.smul_mem _ (h i j)

variable {A B U : Type} [LinearOrder A] [LinearOrder B]
    {K : Finset (Finset A)} {H : Finset (Finset B)} {p q : ℤ}

/-- The cochain identification dual to the ordered join of top chains. -/
def dualJoin (hp : F1.dim K = p) (hq : F1.dim H = q) :
    (Cochains K p ⊗[ℤ] Cochains H q) ≃ₗ[ℤ] Cochains (F12.join K H) (p + q + 1) :=
  (TensorProduct.dualDistribEquiv ℤ (Chains K p) (Chains H q)).trans
    (chi hp hq).symm.dualMap

theorem dualJoin_eval (hp : F1.dim K = p) (hq : F1.dim H = q)
    (f : Cochains K p) (g : Cochains H q) (x : Chains K p) (y : Chains H q) :
    dualJoin hp hq (f ⊗ₜ[ℤ] g) (chi hp hq (x ⊗ₜ[ℤ] y)) = f x * g y := by
  change TensorProduct.dualDistribEquiv ℤ (Chains K p) (Chains H q) (f ⊗ₜ[ℤ] g)
    ((chi hp hq).symm (chi hp hq (x ⊗ₜ[ℤ] y))) = _
  rw [LinearEquiv.symm_apply_apply, dualDistribEquiv_tmul_tmul, mul_comm]

private theorem cojoin_ext (hp : F1.dim K = p) (hq : F1.dim H = q)
    {f g : Cochains (F12.join K H) (p + q + 1)}
    (he : ∀ x y, f (chi hp hq (x ⊗ₜ[ℤ] y)) = g (chi hp hq (x ⊗ₜ[ℤ] y))) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨w, rfl⟩ := (chi hp hq).surjective z
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact he x y
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem cojoin_A (hp : F1.dim K = p) (hq : F1.dim H = q)
    (i : faces K (p-1)) (j : faces H q)
    (u : faces (F12.join K H) (p+q+1-1)) (hu : u.val = F12.joinFace i.val j.val) :
    cobd (F12.join K H) (p+q+1-1) (p+q+1) (evC u) =
      dualJoin hp hq (cobd K (p-1) p (evC i) ⊗ₜ[ℤ] evC j) := by
  apply cojoin_ext hp hq
  intro x y
  rw [dualJoin_eval]
  change bd (F12.join K H) (p+q+1) (p+q+1-1) (chi hp hq (x ⊗ₜ[ℤ] y)) u = bd K p (p-1) x i * y j
  rw [bd_join_A hp hq _ u i j hu]
  simp only [chi_topEquiv, theta_tmul, bd, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc]

private theorem cojoin_B (hp : F1.dim K = p) (hq : F1.dim H = q)
    (i : faces K p) (j : faces H (q-1))
    (u : faces (F12.join K H) (p+q+1-1)) (hu : u.val = F12.joinFace i.val j.val) :
    cobd (F12.join K H) (p+q+1-1) (p+q+1) (evC u) =
      ((-1 : ℤ)^i.val.card) • dualJoin hp hq (evC i ⊗ₜ[ℤ] cobd H (q-1) q (evC j)) := by
  apply cojoin_ext hp hq
  intro x y
  rw [LinearMap.smul_apply, dualJoin_eval, smul_eq_mul]
  change bd (F12.join K H) (p+q+1) (p+q+1-1) (chi hp hq (x ⊗ₜ[ℤ] y)) u =
    ((-1 : ℤ)^i.val.card) * (x i * bd H q (q-1) y j)
  rw [bd_join_B hp hq _ u i j hu]
  simp only [chi_topEquiv, theta_tmul, bd, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, mul_assoc, mul_comm]

/-- Each ridge omits one vertex on exactly one side of the join. Its coboundary
lies in the corresponding tensor summand of the kernel. -/
private theorem ker_join (hp : F1.dim K = p) (hq : F1.dim H = q)
    (L : Cochains K p →ₗ[ℤ] Cycles K p) (R : Cochains H q →ₗ[ℤ] Cycles H q)
    (hl : Function.Surjective L) (hr : Function.Surjective R)
    (kl : LinearMap.ker L = LinearMap.range (cobd K (p-1) p))
    (kr : LinearMap.ker R = LinearMap.range (cobd H (q-1) q)) :
    LinearMap.ker ((tau hp hq).toLinearMap.comp
      ((TensorProduct.map L R).comp (dualJoin hp hq).symm.toLinearMap)) =
    LinearMap.range (cobd (F12.join K H) (p+q+1-1) (p+q+1)) := by
  let J := F12.join K H
  let N := LinearMap.range (cobd J (p+q+1-1) (p+q+1))
  let T := (tau hp hq).toLinearMap.comp
    ((TensorProduct.map L R).comp (dualJoin hp hq).symm.toLinearMap)
  have ht (w : Cochains K p ⊗[ℤ] Cochains H q) :
      T (dualJoin hp hq w) = tau hp hq (TensorProduct.map L R w) := by
    change tau hp hq (TensorProduct.map L R ((dualJoin hp hq).symm (dualJoin hp hq w))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hk := TensorProduct.map_ker (LinearMap.exact_iff.mpr kl) hl
    (LinearMap.exact_iff.mpr kr) hr
  apply le_antisymm
  · intro z hz
    obtain ⟨w, rfl⟩ := (dualJoin hp hq).surjective z
    change T (dualJoin hp hq w) = 0 at hz
    rw [ht, LinearEquiv.map_eq_zero_iff] at hz
    have hw : w ∈ LinearMap.ker (TensorProduct.map L R) := hz
    rw [hk] at hw
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    apply N.add_mem
    · refine tensor_coords ((dualJoin hp hq).toLinearMap.comp
        ((cobd H (q-1) q).lTensor (Cochains K p))) N ?_ x
      intro i j
      let u : faces J (p+q+1-1) := ⟨F12.joinFace i.val j.val, jf_mem_faces i.2 j.2 (by ring)⟩
      refine ⟨((-1 : ℤ)^i.val.card) • evC u, ?_⟩
      change cobd (F12.join K H) (p+q+1-1) (p+q+1) _ =
        dualJoin hp hq (evC i ⊗ₜ[ℤ] cobd H (q-1) q (evC j))
      rw [map_smul, cojoin_B hp hq i j u rfl, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · refine tensor_coords ((dualJoin hp hq).toLinearMap.comp
        ((cobd K (p-1) p).rTensor (Cochains H q))) N ?_ y
      intro i j
      let u : faces J (p+q+1-1) := ⟨F12.joinFace i.val j.val, jf_mem_faces i.2 j.2 (by ring)⟩
      refine ⟨evC u, ?_⟩
      exact cojoin_A hp hq i j u rfl
  · rintro _ ⟨ψ, rfl⟩
    change T (cobd (F12.join K H) (p+q+1-1) (p+q+1) ψ) = 0
    rw [eval_expand ψ, map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro u _
    rw [map_smul, map_smul]
    suffices T (cobd (F12.join K H) (p+q+1-1) (p+q+1) (evC u)) = 0 by rw [this, smul_zero]
    rcases faces_sub_cases hp hq u with ⟨i,j,hu⟩ | ⟨i,j,hu⟩
    · have h : L (cobd K (p-1) p (evC i)) = 0 :=
        LinearMap.mem_ker.mp (kl.symm ▸ LinearMap.mem_range_self _ _)
      rw [cojoin_A hp hq i j u hu, ht, TensorProduct.map_tmul, h, zero_tmul]
      exact (tau hp hq).map_zero
    · have h : R (cobd H (q-1) q (evC j)) = 0 :=
        LinearMap.mem_ker.mp (kr.symm ▸ LinearMap.mem_range_self _ _)
      rw [cojoin_B hp hq i j u hu, map_smul, ht, TensorProduct.map_tmul, h, tmul_zero,
        (tau hp hq).map_zero, smul_zero]

/-- The twist of a join is the product of its two twists. -/
theorem joinPair {c d : ℤ} {a : U → Bool → A → A} {b : U → Bool → B → B}
    (hp : F1.dim K = p) (hq : F1.dim H = q)
    (h : TopPair K p a c) (g : TopPair H q b d) :
    TopPair (F12.join K H) (p+q+1) (joinAction a b) (c*d) := by
  obtain ⟨L,hl,kl,el⟩ := h
  obtain ⟨R,hr,kr,er⟩ := g
  let T := (tau hp hq).toLinearMap.comp
    ((TensorProduct.map L R).comp (dualJoin hp hq).symm.toLinearMap)
  refine ⟨T, (tau hp hq).surjective.comp
    ((TensorProduct.map_surjective hl hr).comp (dualJoin hp hq).symm.surjective),
    ker_join hp hq L R hl hr kl kr, ?_⟩
  intro u φ
  have ht (x : Cochains K p) (y : Cochains H q) :
      (T (dualJoin hp hq (x ⊗ₜ[ℤ] y))).val = chi hp hq ((L x).val ⊗ₜ[ℤ] (R y).val) := by
    change (tau hp hq (TensorProduct.map L R
      ((dualJoin hp hq).symm (dualJoin hp hq (x ⊗ₜ[ℤ] y))))).val = _
    rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]
    rfl
  obtain ⟨w, rfl⟩ := (dualJoin hp hq).surjective φ
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, smul_add, hx, hy]
  | tmul x y =>
    have hdual :
        (pushChains (F12.join K H) (p+q+1) (joinAction a b u true)).dualMap
            (dualJoin hp hq (x ⊗ₜ[ℤ] y)) =
          dualJoin hp hq (((pushChains K p (a u true)).dualMap x) ⊗ₜ[ℤ]
            ((pushChains H q (b u true)).dualMap y)) := by
      apply cojoin_ext hp hq
      intro v w
      rw [LinearMap.dualMap_apply, push_join a b u true hp hq, dualJoin_eval, dualJoin_eval]
      rfl
    rw [hdual, ht, ht, push_join a b u false hp hq, el, er, smul_tmul_smul, map_smul]

end JoinCochains

section FamilyJoin
open F1 F16

/-- A family acting separately on the factors of an indexed join. -/
def multiAction {r : ℕ} {T : Fin r → Type} {U : Type} (a : ∀ j, U → Bool → T j → T j)
    (u : U) (i : Bool) (v : Σₗ j, T j) : Σₗ j, T j :=
  toLex ⟨(ofLex v).1, a (ofLex v).1 u i (ofLex v).2⟩

theorem multiMapsTo {r : ℕ} {T : Fin r → Type} [∀ j, LinearOrder (T j)] {U : Type}
    (X : ∀ j, Finset (Finset (T j))) (a : ∀ j, U → Bool → T j → T j)
    (hK : ∀ j, IsComplex (X j))
    (ha : ∀ j u i, Set.MapsTo (a j u i) ↑(verts (X j)) ↑(verts (X j))) (u : U) (i : Bool) :
    Set.MapsTo (multiAction a u i) ↑(verts (F18.joinF X)) ↑(verts (F18.joinF X)) := by
  rintro ⟨j, x⟩ hx
  exact (F18.mem_verts_joinF X hK j (a j u i x)).mpr
    (ha j u i ((F18.mem_verts_joinF X hK j x).mp hx))

private def oneFactorEquiv (T : Fin 1 → Type) : T 0 ≃ (Σₗ j, T j) :=
  Equiv.ofBijective (fun x => toLex (⟨0, x⟩ : Σ j, T j)) (by
    constructor
    · intro x y h
      exact F18.JoinApi.toLex_mk_inj_same.mp h
    · rintro ⟨j, x⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      exact ⟨x, rfl⟩)

/-- Split off index zero in the lexicographic ordering of a join. -/
private def firstFactorEquiv {r : ℕ} (T : Fin (r + 1) → Type) :
    (T 0 ⊕ₗ (Σₗ j : Fin r, T j.succ)) ≃ (Σₗ j, T j) where
  toFun := fun t => match ofLex t with
    | .inl x => toLex ⟨0, x⟩
    | .inr y => toLex ⟨(ofLex y).1.succ, (ofLex y).2⟩
  invFun := fun t => Fin.cases (motive := fun j => T j → T 0 ⊕ₗ (Σₗ k : Fin r, T k.succ))
    (fun x => toLex (.inl x)) (fun k y => toLex (.inr (toLex ⟨k, y⟩)))
    (ofLex t).1 (ofLex t).2
  left_inv := by
    rintro (x | ⟨j, y⟩) <;> rfl
  right_inv := by
    rintro ⟨j, y⟩
    induction j using Fin.cases <;> rfl

private theorem equivMemImage {A B : Type} [LinearOrder B] (e : A ≃ B)
    (s : Finset A) (v : A) : e v ∈ s.image e ↔ v ∈ s := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
    exact e.injective he ▸ hw
  · exact Finset.mem_image_of_mem e

private theorem oneFactorFaces {T : Fin 1 → Type} [∀ j, LinearOrder (T j)]
    (X : ∀ j, Finset (Finset (T j))) (s : Finset (T 0)) :
    s ∈ X 0 ↔ s.image (oneFactorEquiv T) ∈ F18.joinF X := by
  rw [F18.mem_joinF_iff, Fin.forall_fin_one]
  constructor
  · exact fun hs => ⟨s, hs, equivMemImage (oneFactorEquiv T) s⟩
  · rintro ⟨t, ht, h⟩
    have he : s = t := Finset.ext fun x => (equivMemImage (oneFactorEquiv T) s x).symm.trans (h x)
    rwa [he]

private theorem firstFactorFaces {r : ℕ} {T : Fin (r + 1) → Type} [∀ j, LinearOrder (T j)]
    (X : ∀ j, Finset (Finset (T j))) (s : Finset (T 0 ⊕ₗ (Σₗ j : Fin r, T j.succ))) :
    s ∈ F2.join (X 0) (F18.joinF fun j : Fin r => X j.succ) ↔
    s.image (firstFactorEquiv T) ∈ F18.joinF X := by
  have h0 (x : T 0) : toLex (⟨0, x⟩ : Σ j, T j) ∈ s.image (firstFactorEquiv T) ↔
      x ∈ F2.joinL s :=
    (equivMemImage (firstFactorEquiv T) s (toLex (.inl x))).trans (F2.JoinChain.mem_joinL s x).symm
  have ht (j : Fin r) (x : T j.succ) :
      toLex (⟨j.succ, x⟩ : Σ j, T j) ∈ s.image (firstFactorEquiv T) ↔
        toLex (⟨j, x⟩ : Σ k : Fin r, T k.succ) ∈ F2.joinR s :=
    (equivMemImage (firstFactorEquiv T) s (toLex (.inr (toLex ⟨j, x⟩)))).trans
      (F2.JoinChain.mem_joinR s (toLex ⟨j, x⟩)).symm
  rw [F2.JoinChain.mem_join, F18.mem_joinF_iff, F18.mem_joinF_iff]
  constructor
  · rintro ⟨h, h'⟩ j
    induction j using Fin.cases with
    | zero => exact ⟨_, h, h0⟩
    | succ j =>
      obtain ⟨t, hm, he⟩ := h' j
      exact ⟨t, hm, fun x => (ht j x).trans (he x)⟩
  · intro h
    obtain ⟨t, hm, he⟩ := h 0
    have eq : F2.joinL s = t := Finset.ext fun x => (h0 x).symm.trans (he x)
    refine ⟨eq.symm ▸ hm, fun j => ?_⟩
    obtain ⟨u, hu, he'⟩ := h j.succ
    exact ⟨u, hu, fun x => (ht j x).symm.trans (he' x)⟩

private theorem pairWithDimTransport {A B U : Type} [LinearOrder A] [LinearOrder B]
    {K : Finset (Finset A)} {H : Finset (Finset B)} {p c : ℤ}
    {a : U → Bool → A → A} {b : U → Bool → B → B}
    (hK : IsComplex K) (hH : IsComplex H) (e : A ≃ B)
    (hfaces : ∀ t, t ∈ K ↔ t.image e ∈ H)
    (hb : ∀ u i, Set.MapsTo (b u i) ↑(verts H) ↑(verts H))
    (he : ∀ u i x, e (a u i x) = b u i (e x))
    (hp : F1.dim K = p) (h : TopPair K p a c) : F1.dim H = p ∧ TopPair H p b c := by
  have v (x : A) : x ∈ verts K ↔ e x ∈ verts H := by
    rw [F18.JoinApi.mem_verts_iff, F18.JoinApi.mem_verts_iff, hfaces, Finset.image_singleton]
  have bij : Set.BijOn e ↑(verts K) ↑(verts H) := by
    refine ⟨fun x hx => (v x).mp hx, e.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (v x).mpr hy, rfl⟩
  have iso := F18.JoinApi.simpIso_of_bijOn K H (F18.JoinApi.face_subset_verts K hK)
    (F18.JoinApi.face_subset_verts H hH) e (fun x hx => (v x).mp hx)
    (fun _ _ _ _ ht => e.injective ht) (fun _ hy => bij.2.2 hy) (fun t _ => hfaces t)
  refine ⟨(F11.simpIso_homIso K H iso).1.symm.trans hp,
    transportPair hK hH e bij (fun t _ => hfaces t) ?_ he h⟩
  intro u i x hx
  apply (v _).mpr
  rw [he]
  exact hb u i ((v x).mp hx)

set_option maxHeartbeats 900000 in
private theorem multiDualWithDim {U : Type} :
    ∀ (r : ℕ) {T : Fin (r + 1) → Type} [∀ j, LinearOrder (T j)]
      (X : ∀ j, Finset (Finset (T j))) (n : Fin (r + 1) → ℕ)
      (a : ∀ j, U → Bool → T j → T j),
    (∀ j, IsComplex (X j)) → (∀ j, F1.dim (X j) = (n j : ℤ) - 1) →
    (∀ j u i, Set.MapsTo (a j u i) ↑(verts (X j)) ↑(verts (X j))) →
    (∀ j, TopPair (X j) ((n j : ℤ) - 1) (a j) ((-1 : ℤ) ^ n j)) →
    F1.dim (F18.joinF X) = (↑(∑ j, n j) : ℤ) - 1 ∧
    TopPair (F18.joinF X) ((↑(∑ j, n j) : ℤ) - 1) (multiAction a) ((-1 : ℤ) ^ (∑ j, n j)) := by
  intro r
  induction r with
  | zero =>
    intro T inst X n a hK hp ha h
    have hsum : (∑ j, n j) = n 0 := by simp
    rw [hsum]
    exact pairWithDimTransport (hK 0) (F18.joinF_isComplex X hK)
      (oneFactorEquiv T) (oneFactorFaces X) (multiMapsTo X a hK ha)
      (fun _ _ _ => rfl) (hp 0) (h 0)
  | succ r ih =>
    intro T inst X n a hK hp ha h
    let Y := fun j : Fin (r + 1) => X j.succ
    let m := fun j : Fin (r + 1) => n j.succ
    let b := fun j : Fin (r + 1) => a j.succ
    have hY := F18.joinF_isComplex Y (fun j => hK j.succ)
    obtain ⟨hd, hg⟩ := @ih (fun j : Fin (r + 1) => T j.succ) _ Y m b
      (fun j => hK j.succ) (fun j => hp j.succ) (fun j => ha j.succ) (fun j => h j.succ)
    have hj := joinPair (hp 0) hd (h 0) hg
    change TopPair (F2.join (X 0) (F18.joinF Y)) _ _ _ at hj
    have hdj := F2.JoinLinks.dim_join (X 0) (F18.joinF Y) (hK 0).1 hY.1
    rw [hp 0, hd] at hdj
    have he (u : U) (i : Bool) (x : T 0 ⊕ₗ (Σₗ j : Fin (r + 1), T j.succ)) :
        firstFactorEquiv T (joinAction (a 0) (multiAction b) u i x) =
          multiAction a u i (firstFactorEquiv T x) := by
      rcases x with y | ⟨j, y⟩ <;> rfl
    have htotal := pairWithDimTransport (F2.JoinChain.isComplex_join _ _ (hK 0) hY)
      (F18.joinF_isComplex X hK) (firstFactorEquiv T) (firstFactorFaces X)
      (multiMapsTo X a hK ha) he hdj hj
    rw [Fin.sum_univ_succ n, pow_add, Nat.cast_add]
    have heq : (n 0 : ℤ) + ↑(∑ j, m j) - 1 =
        ((n 0 : ℤ) - 1) + ((↑(∑ j, m j) : ℤ) - 1) + 1 := by omega
    change F1.dim (F18.joinF X) = (n 0 : ℤ) + ↑(∑ j, m j) - 1 ∧
      TopPair (F18.joinF X) ((n 0 : ℤ) + ↑(∑ j, m j) - 1)
        (multiAction a) ((-1 : ℤ) ^ n 0 * (-1 : ℤ) ^ (∑ j, m j))
    rw [heq]
    exact htotal

theorem multiDual {r : ℕ} {T : Fin r → Type} [∀ j, LinearOrder (T j)] {U : Type}
    (hr : 0 < r) (X : ∀ j, Finset (Finset (T j))) (n : Fin r → ℕ)
    (a : ∀ j, U → Bool → T j → T j)
    (hK : ∀ j, IsComplex (X j)) (hp : ∀ j, F1.dim (X j) = (n j : ℤ) - 1)
    (ha : ∀ j u i, Set.MapsTo (a j u i) ↑(verts (X j)) ↑(verts (X j)))
    (h : ∀ j, TopPair (X j) ((n j : ℤ) - 1) (a j) ((-1 : ℤ) ^ n j)) :
    TopPair (F18.joinF X) ((↑(∑ j, n j) : ℤ) - 1) (multiAction a) ((-1 : ℤ) ^ (∑ j, n j)) := by
  cases r with
  | zero => omega
  | succ r => exact (multiDualWithDim r X n a hK hp ha h).2

end FamilyJoin

theorem actMaps {I W : Type} [Fintype I] [Group W] [Finite W]
    {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (h : IsIrreducible M) (u : W) (i : Bool) :
    letI := CPFVtx.linearOrder I
    Set.MapsTo (cpAction χ u i) ↑(F16.verts (cpf cs χ)) ↑(F16.verts (cpf cs χ)) := by
  let := CPFVtx.linearOrder I
  intro v hv
  cases i
  · change F16.act cs u (reflectVertex χ false v) ∈ F16.verts (cpf cs χ)
    rw [(reflectVertex_actions χ h v hv).1]
    exact F18.OptApi.act_mem_verts cs χ u _ ((F44.JvS.jvS_amb cs h χ).1.1.1 hv)
  · change reflectVertex χ true (F16.act cs u⁻¹ v) ∈ F16.verts (cpf cs χ)
    have hv' := F18.OptApi.act_mem_verts cs χ u⁻¹ v hv
    rw [(reflectVertex_actions χ h _ hv').2]
    exact (F44.JvSR.jvSR_amb cs h χ (F44.OptApi.levelsL1_at cs h χ)).1.1.1 hv'

theorem cpDim {I W : Type} [Fintype I] [Group W] [Finite W]
    {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (h : IsIrreducible M) :
    letI := CPFVtx.linearOrder I
    F1.dim (cpf cs χ) = (Fintype.card I : ℤ) - 1 := by
  let := CPFVtx.linearOrder I
  classical
  obtain ⟨_, hd⟩ := CPFS.unitProof_CPFS.1 I W M cs h χ
  change F1.dim (cpf cs χ) + 1 = (Fintype.card I : ℤ) at hd
  exact eq_sub_iff_add_eq.mpr hd

/-- Passing between the quotient formulation of the paper and the map on top cochains. -/
theorem cpCriterion {I W : Type} [Fintype I] [Group W] [Finite W] {M : CoxeterMatrix I}
    {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    letI := CPFVtx.linearOrder I
    IntegralDuality χ ↔ TopPair (cpf cs χ) ((Fintype.card I : ℤ) - 1)
      (cpAction χ) ((-1 : ℤ) ^ Fintype.card I) := by
  classical
  let := CPFVtx.linearOrder I
  let K := cpf cs χ
  let d : ℤ := (Fintype.card I : ℤ) - 1
  have hCard {s : Finset (CPFVtx I)} (hs : s ∈ K) : s.card ≤ Fintype.card I := by
    obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).mp hs
    let vtx (a : V I) : CPFVtx I := ⟨a, actV cs u (xv χ a)⟩
    have hImage : s = f.image vtx := by
      ext v
      exact (hu v).trans Finset.mem_image.symm
    rw [hImage]
    exact Finset.card_image_le.trans (F60.Gamma.gamma_pure cs χ f hf).1
  have hTop : F1.bd K (d + 1) d = 0 := by
    have : IsEmpty (F1.faces K (d + 1)) := ⟨fun s => by
      obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp s.property
      have hle := hCard hs
      dsimp [d] at hc
      omega⟩
    apply LinearMap.ext
    intro z
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
  have hCocycle (φ : F1.Cochains K d) : φ ∈ Cocycles K d := by
    change (F1.bd K (d + 1) d).dualMap φ = 0
    rw [hTop]
    apply LinearMap.ext
    intro z
    exact map_zero φ
  let toCocycle : F1.Cochains K d →ₗ[ℤ] Cocycles K d :=
    (LinearMap.id : F1.Cochains K d →ₗ[ℤ] F1.Cochains K d).codRestrict _ hCocycle
  have hCocycleSurj : Function.Surjective toCocycle :=
    fun φ => ⟨φ.val, Subtype.ext rfl⟩
  let coboundaries := LinearMap.range (F1.cobd K (d - 1) d)
  let cohomologyQuotient := coboundaries.comap (Cocycles K d).subtype
  let homologyQuotient := (LinearMap.range (F1.bd K (d + 1) d)).comap (Cycles K d).subtype
  have hHbot : homologyQuotient = ⊥ := by
    change (LinearMap.range (F1.bd K (d + 1) d)).comap (Cycles K d).subtype = ⊥
    rw [hTop, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
  let fromHomology := Submodule.quotEquivOfEqBot homologyQuotient hHbot
  let actionS (u : W) := pushChains K d (F16.act cs u ∘ reflectVertex χ false)
  let actionSR (u : W) := (pushChains K d (reflectVertex χ true ∘ F16.act cs u⁻¹)).dualMap
  have descend (L : F1.Cochains K d →ₗ[ℤ] Cycles K d) (hL : Function.Surjective L)
      (hker : LinearMap.ker L = coboundaries)
      (hEquiv : ∀ (u : W) (φ : F1.Cochains K d),
        actionS u (L φ).val = ((-1 : ℤ) ^ Fintype.card I) • (L (actionSR u φ)).val) :
      IntegralDuality χ := by as_aux_lemma =>
    let L' := L.comp (Cocycles K d).subtype
    have hL' : Function.Surjective L' := by
      intro z
      obtain ⟨φ, rfl⟩ := hL z
      exact ⟨toCocycle φ, rfl⟩
    have he : cohomologyQuotient = LinearMap.ker L' := by
      ext x
      change x.val ∈ coboundaries ↔ x.val ∈ LinearMap.ker L
      rw [hker]
    let Φ : F1.cohomology K d ≃ₗ[ℤ] F1.homology K d :=
      ((Submodule.quotEquivOfEq _ _ he).trans (L'.quotKerEquivOfSurjective hL')).trans
        fromHomology.symm
    have hClass (φ : Cocycles K d) : Φ (cohomologyClass φ) = homologyClass (L φ.val) := by
      simp [Φ, cohomologyClass, homologyClass, LinearEquiv.trans_apply, fromHomology,
        LinearMap.quotKerEquivOfSurjective_apply_mk, L']
    refine ⟨Φ, fun u φ z hz => ?_⟩
    have z_eq : z = L φ.val := by
      rw [hClass] at hz
      exact fromHomology.symm.injective hz.symm
    let φ' := actionSR u φ.val
    let c : ℤ := (-1 : ℤ) ^ Fintype.card I
    refine ⟨toCocycle φ', c • L φ', rfl, ?_, ?_⟩
    · change c • (L φ').val = actionS u z.val
      rw [z_eq]
      exact (hEquiv u φ.val).symm
    · rw [hClass]
      exact Submodule.Quotient.mk_smul homologyQuotient c _
  have hCriterion :
      IntegralDuality χ ↔
        ∃ L : F1.Cochains K d →ₗ[ℤ] Cycles K d,
          Function.Surjective L ∧ LinearMap.ker L = coboundaries ∧
          ∀ (u : W) (φ : F1.Cochains K d),
            actionS u (L φ).val = ((-1 : ℤ) ^ Fintype.card I) • (L (actionSR u φ)).val := by as_aux_lemma =>
    constructor
    · intro h
      obtain ⟨Φ, hΦ⟩ := h
      let q := cohomologyQuotient.mkQ.comp toCocycle
      let L := fromHomology.toLinearMap.comp (Φ.toLinearMap.comp q)
      have hClass (φ : F1.Cochains K d) :
          Φ (cohomologyClass (toCocycle φ)) = homologyClass (L φ) := by
        change Φ (q φ) = fromHomology.symm (fromHomology (Φ (q φ)))
        rw [LinearEquiv.symm_apply_apply]
      refine ⟨L, fromHomology.surjective.comp
        (Φ.surjective.comp (cohomologyQuotient.mkQ_surjective.comp hCocycleSurj)), ?_, ?_⟩
      · ext φ
        change fromHomology (Φ (q φ)) = 0 ↔ φ ∈ coboundaries
        rw [fromHomology.map_eq_zero_iff, Φ.map_eq_zero_iff]
        change (Submodule.Quotient.mk (p := cohomologyQuotient) (toCocycle φ) = 0) ↔
          toCocycle φ ∈ cohomologyQuotient
        exact Submodule.Quotient.mk_eq_zero (p := cohomologyQuotient)
      · intro u φ
        obtain ⟨ψ, z, hψ, hz, he⟩ := hΦ u (toCocycle φ) (L φ) (hClass φ)
        have hψ' : ψ = toCocycle (actionSR u φ) := Subtype.ext hψ
        let c : ℤ := (-1 : ℤ) ^ Fintype.card I
        have hz' : z = c • L (actionSR u φ) := by
          apply fromHomology.symm.injective
          change homologyClass z = Submodule.Quotient.mk (c • L (actionSR u φ))
          rw [Submodule.Quotient.mk_smul homologyQuotient]
          change homologyClass z = c • homologyClass (L (actionSR u φ))
          rw [← hClass, ← hψ']
          exact he
        exact hz.symm.trans (congrArg Subtype.val hz')
    · rintro ⟨L, hL, hker, hEquiv⟩
      exact descend L hL hker hEquiv
  exact hCriterion

section ProductCoxeter
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite F16.CPFVtx.linearOrder
/-- Assemble the comparison from the factors of an orthogonal product. -/
theorem cpfJoinDuality {I W : Type} [Fintype I] [Group W] [Finite W]
    {M : CoxeterMatrix I} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {pres : F18.ParaPres I W} (hP : F49.ProdApiAuxBlock.PD cs χ pres)
    (hr : 0 < pres.r)
    (hRankSum : ∑ j : Fin pres.r, Fintype.card (pres.Q j).B = Fintype.card I)
    (hFactors : ∀ j, IntegralDuality (pres.Q j).chi)
    (g : W → ∀ j, (pres.Q j).G)
    (hactions : ∀ u i j (v : CPFVtx (pres.Q j).B),
      F49.ProdApi.iotaMap pres (toLex ⟨j, cpAction (pres.Q j).chi (g u j) i v⟩) =
      cpAction χ u i (F49.ProdApi.iotaMap pres (toLex ⟨j, v⟩))) :
    IntegralDuality χ := by
  classical
  let X := fun j => cpf (pres.Q j).cs (pres.Q j).chi
  let n := fun j => Fintype.card (pres.Q j).B
  let a := fun j (u : W) => cpAction (pres.Q j).chi (g u j)
  have hK : ∀ j, IsComplex (X j) := fun j => F16.cpf_isComplex _ _
  have ha : ∀ j u i, Set.MapsTo (a j u i) ↑(verts (X j)) ↑(verts (X j)) :=
    fun j u i => actMaps (pres.Q j).chi (pres.Q j).irr (g u j) i
  have h : ∀ j, TopPair (X j) ((n j : ℤ) - 1) (a j) ((-1 : ℤ) ^ n j) := by
    intro j
    obtain ⟨L, hs, hk, he⟩ := (cpCriterion (pres.Q j).chi).mp (hFactors j)
    exact ⟨L, hs, hk, fun u => he (g u j)⟩
  have hm := multiDual hr X n a hK (fun j => cpDim _ (pres.Q j).irr) ha h
  have hn : ∑ j, n j = Fintype.card I := hRankSum
  rw [hn] at hm
  apply (cpCriterion χ).mpr
  refine transportPair (F18.joinF_isComplex X hK) (F16.cpf_isComplex _ _)
    (F49.ProdApi.iotaMap pres) (F49.ProdApi.bijOn hP) (F49.ProdApi.faces hP)
    (multiMapsTo X a hK ha) ?_ hm
  intro u i x
  exact hactions u i (ofLex x).1 (ofLex x).2

end ProductCoxeter

set_option maxHeartbeats 2400000 in
theorem integral_of_components {I W : Type} [Fintype I] [Group W] [Finite W]
    {M : CoxeterMatrix I} {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (hAtomic : ¬ (Fintype.card I ≤ 1 ∨ IsIrreducible M))
    (hIntegralBase : ∀ (I W : Type) [Fintype I] [Group W] [Finite W]
        (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (χ : Bicolouring cs),
        Fintype.card I ≤ 1 ∨ IsIrreducible M → IntegralDuality χ) :
    IntegralDuality χ := by
  classical
  let := CPFVtx.linearOrder I
  let G := coxeterGraph M
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let components := (Fintype.equivFin G.ConnectedComponent).symm
  let A (j : Fin (Fintype.card G.ConnectedComponent)) : Set I := (components j).supp
  have hA (j : Fin (Fintype.card G.ConnectedComponent)) : OrthogonalCut M (A j) := by
    intro i hi k hk
    by_contra hm
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have hadj : G.Adj i k := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hik, Or.inl hm⟩
    exact hk (((components j).mem_supp_congr_adj hadj).1 hi)
  let Q (j : Fin (Fintype.card G.ConnectedComponent)) : F18.CoxFactor := by
    let cs' := F13.Para.paraSystem cs (A j)
    letI : Fintype (A j) := Fintype.ofFinite _
    have hc (i k : A j) (h : χ.colour i.val = χ.colour k.val) :
        Commute (cs'.simple i) (cs'.simple k) := by
      show cs'.simple i * cs'.simple k = cs'.simple k * cs'.simple i
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple,
        F13.Para.paraSystem_simple]
      exact (χ.comm i.val k.val h).eq
    have hgraph : coxeterGraph (F13.restrictMatrix M (A j)) = (components j).toSimpleGraph := by
      ext i k
      change (i ≠ k ∧ (M i.val k.val ≠ 2 ∨ M k.val i.val ≠ 2)) ↔
        (i.val ≠ k.val ∧ (M i.val k.val ≠ 2 ∨ M k.val i.val ≠ 2))
      simp only [ne_eq, Subtype.ext_iff]
    have hconn := (components j).connected_toSimpleGraph
    exact {
      B := A j
      M := F13.restrictMatrix M (A j)
      G := F13.parabolic cs (A j)
      cs := cs'
      chi := ⟨fun i => χ.colour i.val, hc⟩
      irr := ⟨hconn.nonempty, hgraph.symm ▸ hconn⟩ }
  let pres : F18.ParaPres I W := {
    r := Fintype.card G.ConnectedComponent
    Q := Q
    y := 1
    e := fun _ => Subtype.val
    iota := fun j => (F13.parabolic cs (A j)).subtype }
  let (k : Fin pres.r) : Fintype (pres.Q k).B := (pres.Q k).instFintype
  let (k : Fin pres.r) : Group (pres.Q k).G := (pres.Q k).instGroup
  let (k : Fin pres.r) : Finite (pres.Q k).G := (pres.Q k).instFinite
  have hP : F49.ProdApiAuxBlock.PD cs χ pres := by
    constructor
    · exact fun k i => F13.Para.paraSystem_simple cs (A k) i
    · intros
      rfl
    · intros
      rfl
    · rintro ⟨j, i⟩ ⟨k, l⟩ he
      change i.val = l.val at he
      have hjk : j = k := components.injective (i.property.symm.trans (he ▸ l.property))
      subst k
      congr 1
      exact Subtype.ext he
    · intro j k i l hjk
      apply hA j i.val i.property l.val
      intro hl
      exact hjk (components.injective (hl.symm.trans l.property))
    · intro i
      let k := components.symm (G.connectedComponentMk i)
      exact ⟨k, ⟨i, (components.apply_symm_apply _).symm⟩, rfl⟩
  let block (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) : CPFVtx I :=
    ⟨Finsupp.mapDomain (pres.e j) v.root, Finsupp.mapDomain (pres.e j) v.pt⟩
  have hRankSum : ∑ j : Fin pres.r, Fintype.card (pres.Q j).B = Fintype.card I := by
    let e := Equiv.ofBijective (fun x : Σ j, (pres.Q j).B => pres.e x.1 x.2)
      ⟨hP.inj, fun i => by obtain ⟨j, k, h⟩ := hP.cov i; exact ⟨⟨j, k⟩, h⟩⟩
    rw [← Fintype.card_sigma, Fintype.card_congr e]
  have hFactors (j : Fin pres.r) : IntegralDuality (pres.Q j).chi :=
    hIntegralBase (pres.Q j).B (pres.Q j).G (pres.Q j).M (pres.Q j).cs (pres.Q j).chi
      (Or.inr (pres.Q j).irr)
  have hReflection (j : Fin pres.r) (b : Bool) (v : CPFVtx (pres.Q j).B) :
      reflectVertex χ b (block j v) = block j (reflectVertex (pres.Q j).chi b v) := by
    have hFix : (∃ i, χ.colour i = b ∧ (block j v).root = -simpleRoot i) ↔
        ∃ i, (pres.Q j).chi.colour i = b ∧ v.root = -simpleRoot i := by
      constructor
      · rintro ⟨i, hi, he⟩
        obtain ⟨k, rfl, hv⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff
          (hP.e_inj j) v.root i).mp he
        exact ⟨k, (hP.col j k).trans hi, hv⟩
      · rintro ⟨i, hi, he⟩
        exact ⟨pres.e j i, (hP.col j i).symm.trans hi, by
          change Finsupp.mapDomain (pres.e j) v.root = -simpleRoot (pres.e j i)
          rw [he, F49.ProdApiAuxBlock.mapDomain_neg_simpleRoot]⟩
    unfold reflectVertex
    by_cases hb : ∃ i, (pres.Q j).chi.colour i = b ∧ v.root = -simpleRoot i
    · rw [ite_eq_left (hFix.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb (hFix.mp h)), ite_eq_right hb]
      exact F49.ProdApi.cpfVtx_ext (F49.ProdApiAuxBlock.prod_block hP j (!b) v.root)
        (F49.ProdApiAuxBlock.mapDomain_neg' (pres.e j) v.pt).symm
  have hComponentActions (u : W) : ∃ g : ∀ j, (pres.Q j).G, ∀ j (v : CPFVtx (pres.Q j).B),
      act cs u (reflectVertex χ false (block j v)) =
          block j (act (pres.Q j).cs (g j) (reflectVertex (pres.Q j).chi false v)) ∧
      reflectVertex χ true (act cs u⁻¹ (block j v)) =
          block j (reflectVertex (pres.Q j).chi true (act (pres.Q j).cs (g j)⁻¹ v)) := by
    obtain ⟨g, hAct⟩ := F49.ProdApiAuxBlock.tuple_exists hP u
    have hf j (v : CPFVtx (pres.Q j).B) :
        act cs u (block j v) = block j (act (pres.Q j).cs (g j) v) :=
      F49.ProdApi.cpfVtx_ext rfl (hAct j v.pt)
    have hr j (v : CPFVtx (pres.Q j).B) :
        act cs u⁻¹ (block j v) = block j (act (pres.Q j).cs (g j)⁻¹ v) := by
      have h := congrArg (act cs u⁻¹) (hf j (act (pres.Q j).cs (g j)⁻¹ v))
      have he : act (pres.Q j).cs (g j) (act (pres.Q j).cs (g j)⁻¹ v) = v := by
        simpa only [inv_inv] using F18.OptApi.act_inv_act (pres.Q j).cs (g j)⁻¹ v
      rw [F18.OptApi.act_inv_act, he] at h
      exact h.symm
    exact ⟨g, fun j v => ⟨by rw [hReflection, hf], by rw [hr, hReflection]⟩⟩
  have hpos : 0 < pres.r := by
    by_contra hn
    have hr : pres.r ≤ 0 := Nat.le_of_not_gt hn
    have hi : IsEmpty (Fin pres.r) := ⟨fun j => (Nat.not_lt_zero _) (lt_of_lt_of_le j.isLt hr)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hRankSum
    exact hAtomic (Or.inl (by omega))
  choose g hg using hComponentActions
  refine cpfJoinDuality hP hpos hRankSum hFactors g ?_
  intro u i j v
  cases i
  · exact (hg u j v).1.symm
  · exact (hg u j v).2.symm

end Products

set_option maxHeartbeats 13500000 in
open F1 P6V P6L43B in
open private shellable_boundary_exact dual_link_kernel phi_cycle phi_congr from Library.Steps.P6thaw in
open private coefficient coefficient_cycle coefficient_unit from Library.Steps.P6ori in
open private invSign invSign_sq invSign_congr image_erase_of_injOn invSign_erase invSign_comp vtx_inj cfacet_card cluster_iff cpf_iff cfacet_mem_top top_cfacet cfacet_inj act_cfacet act_vertex_injective osign_act lk_sheet exists_erase ridge_labels ridge_clusters ridge_opposite ridge_reflection cfacet_subset ridge_sheets fx_injOn fx_top fx_invol_face deg_sq deg_mul fx_orientation joined_reflect_iff from Library.Steps.P6l43b in
open P6DOM P6LF HXP6DOMAux in
open private extend_face cluster_labels column_data terminal_iff exists_g g_unique zero_pairing_for_compat wall_at_label root_exchange wall_root_ne sum_pairing cluster_expansion single_wall_pair coeff_wall_pair terminal_weight compat_of_near support_at_clusters exchange_labels wall_symm supports_diff across_for_face K_wall incoming_at_nonK from Library.Steps.P6dom in
open private linkCoeff_at_facet linkCoeff_unit cluster_iff_full_face lastFacet_wall_pairing_neg later_of_coord_le lpt_eq_fan_point partner_fixes_common_label wall_off_label_unique SheetCharts SheetCharts.coord SheetCharts.partner SheetCharts.paired SheetCharts.expand exists_sheetCharts signedCoord coveredCharts covered_parity_across base_chart_expand exists_orbit_with_negative_coordinates sum_budget_lower_bound rank_lt_of_flip_chain from Library.Steps.P6lfh34a in
open private col_lt_order from Library.Steps.P6bnd in
open private exists_unit_simple_pairings exists_generic_pair exists_flip_rank from Library.Steps.P6lxr in
open private span_of_unit_last topFace_eq_cfacet from Library.Steps.P6s5cr in
open private phi_onto from Library.Steps.P6thaw in
theorem question6_5 : Question6_5 := by
  intro I W _ _ _ M cs χ
  constructor
  · as_aux_lemma =>
      intro C hC
      refine ⟨fun a _ => vectorLength χ C a, ?_⟩
      intro a ha b hb hab
      classical
      by_cases hirr : IsIrreducible M
      · exact ⟨windowBounds_irreducible cs χ hirr hC ha hb hab, width χ a b,
          windowCompatibility_irreducible cs χ hirr hC ha hb hab⟩
      · by_cases hcut : ∃ A, OrthogonalCut M A ∧ a ∈ supportedOn A ∧ b ∈ supportedOn Aᶜ
        · obtain ⟨A, hA, hAs, hBs⟩ := hcut
          obtain ⟨hl, hm, hu⟩ := cut_gram_zero χ hA C hAs hBs
          rw [hl, hm, hu]
          exact ⟨⟨le_rfl, le_rfl⟩, by simpa only [hl, hu] using width χ a b, fun _ => rfl⟩
        · let G := coxeterGraph M
          let : Fintype G.ConnectedComponent := Fintype.ofFinite _
          let components := (Fintype.equivFin G.ConnectedComponent).symm
          let A (j : Fin (Fintype.card G.ConnectedComponent)) : Set I := (components j).supp
          have hA (j : Fin (Fintype.card G.ConnectedComponent)) : OrthogonalCut M (A j) := by
            intro i hi k hk
            by_contra hm
            have hik : i ≠ k := fun h => hk (h ▸ hi)
            have hadj : G.Adj i k := (SimpleGraph.fromRel_adj _ _ _).2 ⟨hik, Or.inl hm⟩
            exact hk (((components j).mem_supp_congr_adj hadj).1 hi)
          let Q (j : Fin (Fintype.card G.ConnectedComponent)) : F18.CoxFactor := by
            let cs' := F13.Para.paraSystem cs (A j)
            letI : Fintype (A j) := Fintype.ofFinite _
            have hc (i k : A j) (h : χ.colour i.val = χ.colour k.val) :
                Commute (cs'.simple i) (cs'.simple k) := by
              show cs'.simple i * cs'.simple k = cs'.simple k * cs'.simple i
              apply Subtype.ext
              rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple,
                F13.Para.paraSystem_simple]
              exact (χ.comm i.val k.val h).eq
            have hgraph : coxeterGraph (F13.restrictMatrix M (A j)) = (components j).toSimpleGraph := by
              ext i k
              change (i ≠ k ∧ (M i.val k.val ≠ 2 ∨ M k.val i.val ≠ 2)) ↔
                (i.val ≠ k.val ∧ (M i.val k.val ≠ 2 ∨ M k.val i.val ≠ 2))
              simp only [ne_eq, Subtype.ext_iff]
            have hconn := (components j).connected_toSimpleGraph
            exact {
              B := A j
              M := F13.restrictMatrix M (A j)
              G := F13.parabolic cs (A j)
              cs := cs'
              chi := ⟨fun i => χ.colour i.val, hc⟩
              irr := ⟨hconn.nonempty, hgraph.symm ▸ hconn⟩ }
          let pres : F18.ParaPres I W := {
            r := Fintype.card G.ConnectedComponent
            Q := Q
            y := 1
            e := fun _ => Subtype.val
            iota := fun j => (F13.parabolic cs (A j)).subtype }
          let (k : Fin pres.r) : Fintype (pres.Q k).B := (pres.Q k).instFintype
          let (k : Fin pres.r) : Group (pres.Q k).G := (pres.Q k).instGroup
          let (k : Fin pres.r) : Finite (pres.Q k).G := (pres.Q k).instFinite
          have hP : F49.ProdApiAuxBlock.PD cs χ pres := by
            constructor
            · exact fun k i => F13.Para.paraSystem_simple cs (A k) i
            · intros
              rfl
            · intros
              rfl
            · rintro ⟨j, i⟩ ⟨k, l⟩ he
              change i.val = l.val at he
              have hjk : j = k := components.injective (i.property.symm.trans (he ▸ l.property))
              subst k
              congr 1
              exact Subtype.ext he
            · intro j k i l hjk
              apply hA j i.val i.property l.val
              intro hl
              exact hjk (components.injective (hl.symm.trans l.property))
            · intro i
              let k := components.symm (G.connectedComponentMk i)
              exact ⟨k, ⟨i, (components.apply_symm_apply _).symm⟩, rfl⟩
          have hSupport (k : Fin pres.r) (x : V (pres.Q k).B) :
              Finsupp.mapDomain (pres.e k) x ∈ supportedOn (A k) := by
            intro i hi
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨l, hl⟩
            apply hi
            change l.val = i at hl
            rw [← hl]
            exact l.property
          have hOtherSupport {j k : Fin pres.r} (hjk : j ≠ k) (x : V (pres.Q k).B) :
              Finsupp.mapDomain (pres.e k) x ∈ supportedOn (A j)ᶜ := by
            intro i hi
            apply hSupport k x i
            intro hik
            have hij : i ∈ A j := by simpa using hi
            exact hjk (components.injective (hij.symm.trans hik))
          obtain ⟨j, a', ha', rfl⟩ := F49.ProdApiAuxBlock.aPos_cover hP ha
          obtain ⟨k, b', hb', rfl⟩ := F49.ProdApiAuxBlock.aPos_cover hP hb
          have hjk : j = k := by
            by_contra hne
            apply hcut
            exact ⟨A j, hA j, hSupport j a', hOtherSupport hne b'⟩
          subst k
          let E : V (pres.Q j).B → V I := Finsupp.mapDomain (pres.e j)
          let cs' := (pres.Q j).cs
          let χ' := (pres.Q j).chi
          have hirr' := (pres.Q j).irr
          have hinj : Function.Injective E := Finsupp.mapDomain_injective (hP.e_inj j)
          have hGram (x y : V (pres.Q j).B) : gram M (E x) (E y) = gram (pres.Q j).M x y := by
            induction x using Finsupp.induction_linear with
            | zero => simp [E]
            | add x y hx hy => simp only [E, Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hx, hy]
            | single i c =>
              induction y using Finsupp.induction_linear with
              | zero => simp [E]
              | add x y hx hy => simp only [E, Finsupp.mapDomain_add, map_add, hx, hy]
              | single k d =>
                simp only [E, Finsupp.mapDomain_single, F16.Glue.geometricForm_single_single, hP.mat]
          have hProd (d : Bool) (x : V (pres.Q j).B) :
              actV cs (χ.prod d) (E x) = E (actV cs' (χ'.prod d) x) :=
            F49.ProdApiAuxBlock.prod_block hP j d x
          have hGamma (x : V (pres.Q j).B) :
              actV cs (gammaWall χ) (E x) = E (actV cs' (gammaWall χ') x) := by
            rw [gammaWall, gammaWall, F16.Glue.geometricRepresentation_mul_apply, hProd, hProd,
              F16.Glue.geometricRepresentation_mul_apply]
          have hPoint (x : V (pres.Q j).B) : point χ (E x) = E (point χ' x) := by
            unfold point
            rw [show xv χ (E x) = E (xv χ' x) from F49.ProdApiAuxBlock.xv_block hP j x, hProd]
          have hWallInverse (x : V (pres.Q j).B) : wallInverse χ (E x) = E (wallInverse χ' x) := by
            unfold wallInverse
            rw [show xv χ (E x) = E (xv χ' x) from F49.ProdApiAuxBlock.xv_block hP j x,
              show actV cs (χ.prod true * χ.prod false) (E (xv χ' x)) =
                E (actV cs' (χ'.prod true * χ'.prod false) (xv χ' x)) from
                  F49.ProdApiAuxBlock.cprod_block hP j _]
            exact (F49.ProdApiAuxBlock.mapDomain_neg' (pres.e j) _).symm
          have hOrder : χ'.order ≤ χ.order := by
            have hp (m : ℕ) (x : V (pres.Q j).B) :
                actV cs ((χ.prod true * χ.prod false) ^ m) (E x) =
                  E (actV cs' ((χ'.prod true * χ'.prod false) ^ m) x) := by
              induction m generalizing x with
              | zero => simp only [pow_zero, F16.Glue.geometricRepresentation_one_apply]
              | succ m ih =>
                rw [pow_succ', pow_succ', F16.Glue.geometricRepresentation_mul_apply, ih,
                  show ∀ x, actV cs (χ.prod true * χ.prod false) (E x) =
                    E (actV cs' (χ'.prod true * χ'.prod false) x) from
                      F49.ProdApiAuxBlock.cprod_block hP j]
                simp only [F16.Glue.geometricRepresentation_mul_apply]
            apply orderOf_le_of_pow_eq_one (x := χ'.prod true * χ'.prod false)
              (orderOf_pos (χ.prod true * χ.prod false))
            apply F16.Glue.geometricRepresentation_injective cs'
            apply LinearMap.ext
            intro x
            apply hinj
            rw [F16.Glue.geometricRepresentation_one_apply, ← hp]
            change actV cs ((χ.prod true * χ.prod false) ^
              orderOf (χ.prod true * χ.prod false)) (E x) = E x
            rw [pow_orderOf_eq_one, F16.Glue.geometricRepresentation_one_apply]
          have hAlt (m : ℕ) (d : Bool) (x : V (pres.Q j).B) :
              actV cs (altProd (χ.prod d) (χ.prod (!d)) m) (E x) =
                E (actV cs' (altProd (χ'.prod d) (χ'.prod (!d)) m) x) := by
            induction m generalizing d x with
            | zero => simp only [altProd, F16.Glue.geometricRepresentation_one_apply]
            | succ m ih =>
              have ht := ih (!d) x
              simp only [Bool.not_not] at ht
              rw [altProd, altProd, F16.Glue.geometricRepresentation_mul_apply,
                F16.Glue.geometricRepresentation_mul_apply, ht, hProd]
          have hAltTrue (m : ℕ) (x : V (pres.Q j).B) :
              actV cs (altProd (χ.prod true) (χ.prod false) m) (E x) =
                E (actV cs' (altProd (χ'.prod true) (χ'.prod false) m) x) := hAlt m true x
          have hESimple (i : (pres.Q j).B) : E (simpleRoot i) = simpleRoot (pres.e j i) :=
            F49.ProdApiAuxBlock.mapDomain_simpleRoot _ _
          have hNeg (x : V (pres.Q j).B) (d : Bool) :
              (∃ i, χ.colour i = d ∧ E x = -simpleRoot i) ↔
                ∃ i, χ'.colour i = d ∧ x = -simpleRoot i := by
            constructor
            · rintro ⟨i, hc, hx⟩
              obtain ⟨l, rfl, hl⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff
                (hP.e_inj j) x i).1 hx
              exact ⟨l, (hP.col j l).trans hc, hl⟩
            · rintro ⟨i, hc, rfl⟩
              exact ⟨pres.e j i, (hP.col j i).symm.trans hc,
                F49.ProdApiAuxBlock.mapDomain_neg_simpleRoot _ _⟩
          have hSlice (x : V (pres.Q j).B) (m : ℕ) :
              (∃ i, χ.colour i = (m % 2 == 1) ∧
                E x = actV cs (altProd (χ.prod true) (χ.prod false) (m - 1)) (simpleRoot i)) ↔
              (∃ i, χ'.colour i = (m % 2 == 1) ∧
                x = actV cs' (altProd (χ'.prod true) (χ'.prod false) (m - 1)) (simpleRoot i)) := by
            constructor
            · rintro ⟨i, hc, hx⟩
              let w := altProd (χ.prod true) (χ.prod false) (m - 1)
              have hs := act_supported (cs := cs) (hA j) w⁻¹ (E x) (hSupport j x)
              rw [hx, Representation.inv_self_apply] at hs
              have hi : i ∈ A j := by
                by_contra hn
                have hz := hs i hn
                simp [simpleRoot] at hz
              refine ⟨⟨i, hi⟩, hc, hinj ?_⟩
              rw [hx, ← hAltTrue, hESimple]
            · rintro ⟨i, hc, rfl⟩
              refine ⟨pres.e j i, (hP.col j i).symm.trans hc, ?_⟩
              rw [← hAltTrue, hESimple]
          let liftPos (p : ℕ) : ℕ := if p = χ'.order + 1 then χ.order + 1 else p
          have hPosBound {x : V (pres.Q j).B} (hx : x ∈ aPos cs') :
              position χ' x ≤ χ'.order + 1 := by
            obtain ⟨p, hp, hl⟩ := F39.KindEquivSR.lp_exists cs' hirr' χ' hx
            rw [position_eq_level χ' hirr' (by omega) hl]
            omega
          have hPos {x : V (pres.Q j).B} (hx : x ∈ aPos cs') :
              position χ (E x) = liftPos (position χ' x) := by
            obtain ⟨p, hp', hl⟩ := F39.KindEquivSR.lp_exists cs' hirr' χ' hx
            have hp : p ≤ χ'.order + 1 := by omega
            have h0 := F16.RkVertex.mem_lev_zero χ' x
            have ht := F39.KindEquivSR.lp_levtop cs' hirr' χ' x
            rw [position_eq_level χ' hirr' hp hl]
            unfold position
            by_cases hz : p = 0
            · subst p
              rw [ite_eq_left ((hNeg x false).2 (h0.mp hl))]
              simp [liftPos]
            · have hz' : ¬ ∃ i, χ'.colour i = false ∧ x = -simpleRoot i := fun hn =>
                hz (F39.KindEquivSR.lp_unique cs' hirr' χ' hp' (by omega) hl (h0.mpr hn))
              rw [ite_eq_right (fun hn => hz' ((hNeg x false).1 hn))]
              by_cases he : p = χ'.order + 1
              · subst p
                rw [ite_eq_left ((hNeg x true).2 (ht.mp hl))]
                simp [liftPos]
              · have he' : ¬ ∃ i, χ'.colour i = true ∧ x = -simpleRoot i := fun hn =>
                  he (F39.KindEquivSR.lp_unique cs' hirr' χ' hp' (by omega) hl (ht.mpr hn))
                rw [ite_eq_right (fun hn => he' ((hNeg x true).1 hn))]
                simp only [liftPos, he, ite_false]
                let S := {s : ℕ | 1 ≤ s ∧ s ≤ χ.order ∧ ∃ i, χ.colour i = (s % 2 == 1) ∧
                  E x = actV cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i)}
                have hmem : p ∈ S :=
                  ⟨by omega, by omega, (hSlice x p).2 ((slice_iff χ' hirr' x (by omega) (by omega)).2 hl)⟩
                change sInf S = p
                apply le_antisymm (csInf_le (OrderBot.bddBelow S) hmem)
                apply le_csInf ⟨p, hmem⟩
                rintro m ⟨hm, -, hs⟩
                by_contra hn
                have hml := (slice_iff χ' hirr' x hm (by omega)).1 ((hSlice x m).1 hs)
                exact hn (le_of_eq (F39.KindEquivSR.lp_unique cs' hirr' χ' hp' (by omega) hl hml))
          let project (x : V I) : Option (V (pres.Q j).B) :=
            if x ∈ Set.range E then some (Function.invFun E x) else none
          have hProject (x : V I) (y : V (pres.Q j).B) : project x = some y ↔ E y = x := by
            by_cases hx : x ∈ Set.range E
            · obtain ⟨z, rfl⟩ := hx
              have hp : project (E z) = some z := by
                unfold project
                rw [ite_eq_left ⟨z, rfl⟩, Function.leftInverse_invFun hinj z]
              rw [hp, Option.some.injEq, hinj.eq_iff, eq_comm]
            · have hp : project x = none := ite_eq_right hx
              constructor
              · rw [hp]
                simp
              · intro he
                exact (hx ⟨y, he⟩).elim
          have hProjectPairwise {R : V I → V I → Prop}
              {S : V (pres.Q j).B → V (pres.Q j).B → Prop} {L : List (V I)}
              (hL : L.Pairwise R) (hRS : ∀ x y, R (E x) (E y) → S x y) :
              (L.filterMap project).Pairwise S := by
            induction L with
            | nil => simp
            | cons x L ih =>
              obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hL
              rw [List.filterMap_cons]
              cases hp : project x with
              | none => exact ih hL
              | some y =>
                refine List.pairwise_cons.mpr ⟨?_, ih hL⟩
                intro z hz
                obtain ⟨t, ht, hp'⟩ := List.mem_filterMap.mp hz
                exact hRS y z (by rw [(hProject x y).1 hp, (hProject t z).1 hp']; exact hx t ht)
          let D := C.filterMap project
          have hDmem (y : V (pres.Q j).B) : y ∈ D ↔ E y ∈ C := by
            constructor
            · intro hy
              obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.mp hy
              rwa [(hProject x y).1 hxy]
            · intro hy
              exact List.mem_filterMap.mpr ⟨E y, hy, (hProject _ _).2 rfl⟩
          have hDescend {y : V (pres.Q j).B} (hy : E y ∈ aPos cs) : y ∈ aPos cs' := by
            obtain ⟨k, z, hz, he⟩ := F49.ProdApiAuxBlock.aPos_cover hP hy
            have hk : k = j := F49.ProdApiAuxBlock.block_eq hP hz he
            subst k
            exact (hinj he) ▸ hz
          have hDroot {y : V (pres.Q j).B} (hy : y ∈ D) : y ∈ aPos cs' :=
            hDescend (mem_cluster_labels χ hC ((hDmem y).1 hy))
          have hDsorted : D.Pairwise (fun x y => position χ' x ≤ position χ' y) := by
            have step (L : List (V I)) (hL : L.Pairwise (fun x y => position χ x ≤ position χ y))
                (hR : ∀ x ∈ L, x ∈ aPos cs) :
                (L.filterMap project).Pairwise (fun x y => position χ' x ≤ position χ' y) := by
              induction L with
              | nil => simp
              | cons x L ih =>
                obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hL
                have htail := ih hL (fun z hz => hR z (List.mem_cons_of_mem x hz))
                rw [List.filterMap_cons]
                cases hp : project x with
                | none => exact htail
                | some u =>
                  refine List.pairwise_cons.mpr ⟨?_, htail⟩
                  intro v hv
                  obtain ⟨z, hz, hp'⟩ := List.mem_filterMap.mp hv
                  obtain rfl := ((hProject x u).1 hp).symm
                  obtain rfl := ((hProject z v).1 hp').symm
                  have hu := hDescend (hR (E u) (List.mem_cons_self ..))
                  have hv' := hDescend (hR (E v) (List.mem_cons_of_mem _ hz))
                  have h0 := hPosBound hu
                  have h1 := hPosBound hv'
                  have hh := hx (E v) hz
                  rw [hPos hu, hPos hv'] at hh
                  unfold liftPos at hh
                  split at hh <;> split at hh <;> omega
            exact step C hC.2.1 (fun _ hx => mem_cluster_labels χ hC hx)
          have hD : WordCluster χ' D := by
            refine ⟨hProjectPairwise hC.1 (fun _ _ h he => h (congrArg E he)), hDsorted, ?_⟩
            let : LinearOrder (V (pres.Q j).B) := IsWellOrder.linearOrder WellOrderingRel
            suffices hf : clusterSet D ∈ F1.facets (gammaC χ') by
              simpa only [clusterSet, toFinset_classical] using hf
            apply F1.Glue.mem_facets_iff.mpr
            have hc := cluster_as_set χ hC
            have hcface := (F16.CpfApi.mem_gammaC_iff χ _).1 hc.1
            have hmem {x : V (pres.Q j).B} : x ∈ clusterSet D ↔ E x ∈ clusterSet C := by
              simpa only [clusterSet, List.mem_toFinset] using hDmem x
            refine ⟨(F16.CpfApi.mem_gammaC_iff χ' _).2 ⟨?_, ?_⟩, ?_⟩
            · intro x hx
              exact hDescend (hcface.1 (hmem.1 hx))
            · intro x hx y hy hne
              exact (F49.ProdApiAuxBlock.compat_block hP j x y).1
                (hcface.2 _ (hmem.1 hx) _ (hmem.1 hy) (fun he => hne (hinj he)))
            · intro T hT hsub
              have hTface := (F16.CpfApi.mem_gammaC_iff χ' _).1 hT
              let U := clusterSet C ∪ T.image E
              have hmixed {x : V (pres.Q j).B} (hx : x ∈ T) {v : V I}
                  (hv : v ∈ clusterSet C) (hn : E x ≠ v) :
                  Compat χ (E x) v ∧ Compat χ v (E x) := by
                obtain ⟨k, y, hy, rfl⟩ := F49.ProdApiAuxBlock.aPos_cover hP (hcface.1 hv)
                by_cases hk : k = j
                · subst k
                  have hyT := hsub (hmem.2 hv)
                  have hne : x ≠ y := fun h => hn (congrArg E h)
                  exact ⟨(F49.ProdApiAuxBlock.compat_block hP j x y).2 (hTface.2 x hx y hyT hne),
                    (F49.ProdApiAuxBlock.compat_block hP j y x).2 (hTface.2 y hyT x hx hne.symm)⟩
                · exact ⟨F49.ProdApiAuxBlock.compat_cross hP (Ne.symm hk) (hTface.1 hx) y,
                    F49.ProdApiAuxBlock.compat_cross hP hk hy x⟩
              have hu : U ∈ gammaC χ := by
                apply (F16.CpfApi.mem_gammaC_iff χ _).2
                constructor
                · intro v hv
                  rcases Finset.mem_union.1 hv with hv | hv
                  · exact hcface.1 hv
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
                    exact F49.ProdApiAuxBlock.aPos_mem_block hP j (hTface.1 hx)
                · intro v hv w hw hne
                  rcases Finset.mem_union.1 hv with hv | hv <;>
                    rcases Finset.mem_union.1 hw with hw | hw
                  · exact hcface.2 v hv w hw hne
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
                    exact (hmixed hx hv hne.symm).2
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
                    exact (hmixed hx hw hne).1
                  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
                    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
                    exact (F49.ProdApiAuxBlock.compat_block hP j x y).2
                      (hTface.2 x hx y hy (fun he => hne (congrArg E he)))
              have heq := hc.2 U hu Finset.subset_union_left
              apply Finset.Subset.antisymm hsub
              intro x hx
              apply hmem.2
              rw [heq]
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem E hx)
          have hReflect {x : V I} (hx : x ∈ aPos cs) (v : V (pres.Q j).B) :
              actV cs (rootRefl cs x) (E v) =
                match project x with
                | some y => E (actV cs' (rootRefl cs' y) v)
                | none => E v := by
            obtain ⟨k, y, hy, rfl⟩ := F49.ProdApiAuxBlock.aPos_cover hP hx
            rw [F48.RootApi.rootRefl_apply cs (F48.RootApi.mem_roots_of_mem_aPos cs hx)]
            by_cases hk : k = j
            · subst k
              rw [(hProject (E y) y).2 rfl]
              change E v - (2 * gram M (E y) (E v)) • E y = E (actV cs' (rootRefl cs' y) v)
              rw [F48.RootApi.rootRefl_apply cs' (F48.RootApi.mem_roots_of_mem_aPos cs' hy), hGram]
              simp only [E, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul]
            · have hnone : project (Finsupp.mapDomain (pres.e k) y) = none := by
                cases hp : project (Finsupp.mapDomain (pres.e k) y) with
                | none => rfl
                | some z => exact (hk (F49.ProdApiAuxBlock.block_eq hP hy ((hProject _ _).1 hp).symm)).elim
              rw [hnone]
              rw [cut_pairing_zero (cut_symmetric (hA j)) (hOtherSupport (Ne.symm hk) y)
                  (by simpa using hSupport j v),
                mul_zero, zero_smul, sub_zero]
          have hProduct (L : List (V I)) (hL : ∀ x ∈ L, x ∈ aPos cs) (v : V (pres.Q j).B) :
              actV cs ((L.map (rootRefl cs)).prod) (E v) =
                E (actV cs' (((L.filterMap project).map (rootRefl cs')).prod) v) := by
            induction L with
            | nil => simp only [List.map_nil, List.prod_nil, List.filterMap_nil,
                F16.Glue.geometricRepresentation_one_apply]
            | cons x L ih =>
              rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
                ih (fun y hy => hL y (List.mem_cons_of_mem x hy)),
                hReflect (hL x (List.mem_cons_self ..)), List.filterMap_cons]
              cases project x with
              | none => rfl
              | some y =>
                rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply]
          have hFilter (L : List (V I)) (f : V I → Bool) :
              (L.filter f).filterMap project = (L.filterMap project).filter (fun x => f (E x)) := by
            induction L with
            | nil => simp
            | cons x L ih =>
              cases hp : project x with
              | none => cases hf : f x <;> simp [hp, hf, ih]
              | some y =>
                have he := (hProject x y).1 hp
                cases hf : f x <;> simp [hp, he, hf, ih]
          have hCutAction (x : V (pres.Q j).B) (hx : x ∈ aPos cs') :
              actV cs' ((D.filter (fun y => decide (position χ (E y) ≤
                position χ (E x) + 1))).map (rootRefl cs')).prod (wallInverse χ' x) =
              actV cs' ((D.filter (fun y => decide (position χ' y ≤
                position χ' x + 1))).map (rootRefl cs')).prod (wallInverse χ' x) := by
            have hbx := hPosBound hx
            by_cases hex : position χ' x = χ'.order ∧ χ'.order < χ.order
            · have hfilter : (D.filter (fun y => decide (position χ (E y) ≤
                  position χ (E x) + 1))) = D.filter (fun y => decide (position χ' y ≤ χ'.order)) := by
                apply List.filter_congr
                intro y hy
                have hy' := hDroot hy
                have hby := hPosBound hy'
                rw [hPos hx, hPos hy']
                have hne : χ'.order ≠ χ'.order + 1 := by omega
                simp only [liftPos, hex.1, hne, ite_false]
                apply decide_eq_decide.mpr
                split <;> omega
              rw [hfilter, hex.1, filter_boundary (position χ') _ D hDsorted, List.map_append,
                List.prod_append, F16.Glue.geometricRepresentation_mul_apply]
              have hf := terminal_factors_fix χ' hirr' ((level_iff_position χ' hirr' hx (by omega)).1 hex.1)
                (D.filter (fun y => decide (position χ' y = χ'.order + 1))) (by
                  intro y hy
                  have hp := of_decide_eq_true (List.mem_filter.1 hy).2
                  exact (level_iff_position χ' hirr' (hDroot (List.mem_filter.1 hy).1) le_rfl).1 hp)
              rw [hf]
            · have heq : (D.filter (fun y => decide (position χ (E y) ≤ position χ (E x) + 1))) =
                  D.filter (fun y => decide (position χ' y ≤ position χ' x + 1)) := by
                apply List.filter_congr
                intro y hy
                have hy' := hDroot hy
                have hby := hPosBound hy'
                rw [hPos hx, hPos hy']
                unfold liftPos
                apply decide_eq_decide.mpr
                split <;> split <;> omega
              rw [heq]
          have hG (x : V (pres.Q j).B) (hx : x ∈ aPos cs') :
              gVector χ C (E x) = E (gVector χ' D x) := by
            unfold gVector
            rw [prefix_filter χ hC, prefix_filter χ' hD, hWallInverse,
              hProduct _ (fun y hy => mem_cluster_labels χ hC (List.mem_filter.1 hy).1),
              hFilter, hCutAction x hx, hProd]
            exact (F49.ProdApiAuxBlock.mapDomain_neg' (pres.e j) _).symm
          have hWindow : InWindow χ' a' b' ∨
              (position χ' a' = χ'.order ∧ position χ' b' = χ'.order + 1) := by
            have haBound := hPosBound ha'
            have hbBound := hPosBound hb'
            change InWindow χ (E a') (E b') at hab
            unfold InWindow at hab ⊢
            rw [hPos ha', hPos hb'] at hab
            unfold liftPos at hab
            split at hab <;> split at hab <;> omega
          have hLocal :
              (gram (pres.Q j).M (point χ' a') (point χ' b') ≤
                gram (pres.Q j).M (gVector χ' D a') (gVector χ' D b') ∧
                gram (pres.Q j).M (gVector χ' D a') (gVector χ' D b') ≤
                  gram (pres.Q j).M (actV cs' (gammaWall χ') (point χ' a')) (point χ' b')) ∧
              (Compat χ' a' b' → gram (pres.Q j).M (gVector χ' D a') (gVector χ' D b') =
                gram (pres.Q j).M (point χ' a') (point χ' b')) := by
            rcases hWindow with hw | ⟨hp, hq⟩
            · exact ⟨windowBounds_irreducible cs' χ' hirr' hD ha' hb' hw,
                windowCompatibility_irreducible cs' χ' hirr' hD ha' hb' hw⟩
            · have hs (x : V (pres.Q j).B) (hx : χ'.order ≤ position χ' x) :
                  (D.filter (fun y => decide (position χ' y ≤ position χ' x + 1))) = D := by
                apply List.filter_eq_self.mpr
                intro y hy
                exact decide_eq_true (by have := hPosBound (hDroot hy); omega)
              have heq := gram_of_equal_prefix χ' D a' b' (by
                rw [prefix_filter χ' hD, prefix_filter χ' hD, hs a' (by omega), hs b' (by omega)])
              have haLev := (level_iff_position χ' hirr' ha' (by omega)).1 hp
              have hbLev := (level_iff_position χ' hirr' hb' (by omega)).1 hq
              have hne : b' ≠ a' := by
                intro he
                rw [he, hp] at hq
                omega
              have hz := HXT90.form_xv_eq_zero_of_lev_adj cs' hirr' χ'
                (HXT62.cluster_pairwise cs' hirr' χ') le_rfl (by omega) le_rfl hbLev haLev hne
              have hz' : wall χ' a' b' = 0 := by
                rw [wall_eq_pair, F16.Glue.geometricForm_comm]
                exact hz
              obtain ⟨hwidth, hwall⟩ := width χ' a' b'
              refine ⟨⟨heq.ge, ?_⟩, fun _ => heq⟩
              linarith only [heq, hwidth, hwall, hz']
          refine ⟨?_, width χ (E a') (E b'), ?_⟩
          · change (gram M (point χ (E a')) (point χ (E b')) ≤
              gram M (gVector χ C (E a')) (gVector χ C (E b'))) ∧ _
            rw [hPoint, hPoint, hG a' ha', hG b' hb', hGamma, hGram, hGram, hGram]
            exact hLocal.1
          · intro hcompat
            change gram M (gVector χ C (E a')) (gVector χ C (E b')) =
              gram M (point χ (E a')) (point χ (E b'))
            rw [hPoint, hPoint, hG a' ha', hG b' hb', hGram, hGram]
            exact hLocal.2 ((F49.ProdApiAuxBlock.compat_block hP j a' b').1 hcompat)
  · have hIntegralBase (I W : Type) [Fintype I] [Group W] [Finite W]
        (M : CoxeterMatrix I) (cs : CoxeterSystem M W) (χ : Bicolouring cs)
        (hAtomic : Fintype.card I ≤ 1 ∨ IsIrreducible M) : IntegralDuality χ := by
      classical
      by_cases hI : Fintype.card I = 0
      · as_aux_lemma =>
          have hi := Fintype.card_eq_zero_iff.mp hI
          let := CPFVtx.linearOrder I
          have hK : cpf cs χ = {∅} := by
            ext s
            rw [Finset.mem_singleton]
            refine ⟨fun hs => Finset.eq_empty_iff_forall_notMem.mpr ?_,
              fun hs => hs ▸ (F16.CpfApi.cpf_isComplex cs χ).1⟩
            intro v hv
            obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).1 hs
            obtain ⟨a, ha, -⟩ := (hu v).1 hv
            have hr := (F16.CpfApi.mem_gammaC_iff χ f).1 hf |>.1 ha
            obtain ⟨w, i, -⟩ := F48.RootApi.mem_roots_of_mem_aPos cs hr
            exact hi.false i
          have hd : (Fintype.card I : ℤ) - 1 = -1 := by rw [hI]; norm_num
          unfold IntegralDuality
          dsimp only
          rw [hd, hK]
          simp only [hI, pow_zero, one_smul]
          let K : Finset (Finset (CPFVtx I)) := {∅}
          let : Unique (F1.faces K (-1)) := F1.Sphere.uniqueFacesEmpty
          have hval {d : ℤ} (s : F1.faces K d) : s.val = ∅ :=
            Finset.mem_singleton.1 ((F1.Sphere.mem_faces K d s.val).1 s.property).1
          have : IsEmpty (F1.faces K (-1 + 1)) := ⟨fun s => by
            have hc := ((F1.Sphere.mem_faces K (-1 + 1) s.val).1 s.property).2
            rw [hval s] at hc
            norm_num at hc⟩
          have : IsEmpty (F1.faces K (-1 - 1)) := F1.Sphere.isEmpty_faces_of_lt K _ (by norm_num)
          have := F1.Glue.dual_subsingleton (F1.Chains K (-1 + 1))
          have := F1.Glue.dual_subsingleton (F1.Chains K (-1 - 1))
          have hker : Cocycles K (-1) = ⊤ := by
            ext φ
            simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
            exact Subsingleton.elim _ _
          have hbot : (LinearMap.range (F1.cobd K (-1 - 1) (-1))).comap
              (Cocycles K (-1)).subtype = ⊥ := by
            apply le_antisymm _ bot_le
            intro φ hφ
            obtain ⟨ψ, hψ⟩ := Submodule.mem_comap.1 hφ
            rw [Subsingleton.elim ψ 0, map_zero] at hψ
            exact (Submodule.mem_bot ℤ).2 (Subtype.ext hψ.symm)
          let eC : F1.cohomology K (-1) ≃ₗ[ℤ] ℤ :=
            (Submodule.quotEquivOfEqBot _ hbot).trans ((LinearEquiv.ofTop _ hker).trans
              ((LinearEquiv.funUnique (F1.faces K (-1)) ℤ ℤ).dualMap.symm.trans
                (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)))
          obtain ⟨eH⟩ := F1.Sphere.homology_empty_neg1 (V := CPFVtx I)
          have hpush (f : CPFVtx I → CPFVtx I) (z : F1.Chains K (-1)) :
              pushChains K (-1) f z = z := by
            let A : Matrix (F1.faces K (-1)) (F1.faces K (-1)) ℤ := fun t s =>
              if s.val.image f = t.val then
                (-1 : ℤ) ^ ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card
              else 0
            funext t
            change (Matrix.mulVecLin A z) t = z t
            rw [Matrix.mulVecLin_apply]
            change (∑ s, A t s * z s) = z t
            rw [Finset.sum_eq_single t]
            · simp [A, hval]
            · intro s _ hs
              exact (hs (Subsingleton.elim s t)).elim
            · intro ht
              exact (ht (Finset.mem_univ t)).elim
          refine ⟨eC.trans eH.symm, fun u φ z h => ⟨φ, z, ?_, (hpush _ z.val).symm, h.symm⟩⟩
          symm
          apply LinearMap.ext
          intro v
          change φ.val (pushChains K (-1) _ v) = φ.val v
          rw [hpush]
      · by_cases hOne : Fintype.card I = 1
        · as_aux_lemma =>
            have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
            let i := Classical.choice hi
            have rk := F16.RkModel.rkBase cs χ hOne i
            have model := F16.RkModel.rkCpf cs χ hOne i
            let := CPFVtx.linearOrder I
            let K := cpf cs χ
            let α := simpleRoot i
            let v : V I := (1 / 2 : ℝ) • α
            let vertex : Fin 4 → CPFVtx I :=
              ![⟨-α, v⟩, ⟨-α, -v⟩, ⟨α, v⟩, ⟨α, -v⟩]
            have hK {s : Finset (CPFVtx I)} :
                s ∈ K ↔ s = ∅ ∨ ∃ j, s = {vertex j} := by
              rw [model.mem_cpf s]
              constructor
              · rintro (h | h | h | h | h)
                · exact Or.inl h
                · exact Or.inr ⟨2, h⟩
                · exact Or.inr ⟨3, h⟩
                · exact Or.inr ⟨0, h⟩
                · exact Or.inr ⟨1, h⟩
              · rintro (rfl | ⟨j, rfl⟩)
                · exact Or.inl rfl
                · fin_cases j
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
            have hVertex : Function.Injective vertex := by
              have ha : α ≠ -α := rk.root_ne
              have hv : v ≠ -v := rk.half_ne
              intro j k h
              fin_cases j <;> fin_cases k <;>
                simp_all [vertex, Ne.symm ha, Ne.symm hv]
            let face (j : Fin 4) : F1.faces K (0 : ℤ) := ⟨{vertex j},
              F1.Glue.mem_faces_iff.mpr ⟨hK.mpr (Or.inr ⟨j, rfl⟩), by simp⟩⟩
            have hFace : Function.Bijective face := by
              constructor
              · intro j k h
                apply hVertex
                exact Finset.singleton_inj.mp (congrArg Subtype.val h)
              · intro s
                obtain ⟨hm, hn⟩ := F1.Glue.mem_faces_iff.mp s.property
                rcases hK.mp hm with h | ⟨j, h⟩
                · simp [h] at hn
                · exact ⟨j, Subtype.ext h.symm⟩
            let e := Equiv.ofBijective face hFace
            let emptyFace : F1.faces K (0 - 1) :=
              ⟨∅, F1.Glue.mem_faces_iff.mpr ⟨hK.mpr (Or.inl rfl), by norm_num⟩⟩
            have hEmpty (s : F1.faces K (0 - 1)) : s.val = ∅ :=
              Finset.card_eq_zero.mp (by
                have h := (F1.Glue.mem_faces_iff.mp s.property).2
                omega)
            have hTop : F1.bd K (0 + 1) 0 = 0 := by
              have : IsEmpty (F1.faces K (0 + 1)) := ⟨fun s => by
                obtain ⟨hm, hn⟩ := F1.Glue.mem_faces_iff.mp s.property
                rcases hK.mp hm with h | ⟨j, h⟩ <;> norm_num [h] at hn⟩
              apply LinearMap.ext
              intro z
              rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
            have hCocycle (φ : F1.Cochains K 0) : φ ∈ Cocycles K 0 := by
              change (F1.bd K (0 + 1) 0).dualMap φ = 0
              rw [hTop]
              apply LinearMap.ext
              intro z
              exact map_zero φ
            have hBoundary (z : F1.Chains K 0) (t : F1.faces K (0 - 1)) :
                F1.bd K 0 (0 - 1) z t = ∑ j : Fin 4, z (e j) := by
              change (Matrix.mulVecLin (F1.bdMatrix K 0 (0 - 1)) z) t = _
              rw [Matrix.mulVecLin_apply]
              change (∑ s, F1.bdMatrix K 0 (0 - 1) t s * z s) = _
              symm
              apply Fintype.sum_equiv e
              intro j
              have hj : (e j).val = {vertex j} := rfl
              simp [F1.bdMatrix, hj, hEmpty t, F1.sign, Finset.filter_singleton]
            let basis (j : Fin 4) : F1.Chains K 0 := Pi.single (e j) (1 : ℤ)
            have hBasis (j k : Fin 4) :
                basis j (e k) = if j = k then 1 else 0 := by
              simp [basis, Pi.single_apply, e.injective.eq_iff, eq_comm]
            let coeff (φ : F1.Cochains K 0) (j : Fin 4) : ℤ := φ (basis j)
            have hCoeff {φ ψ : F1.Cochains K 0} (h : ∀ j, coeff φ j = coeff ψ j) : φ = ψ := by
              apply LinearMap.ext
              intro z
              have hz : (∑ j : Fin 4, z (e j) • basis j) = z := by
                funext t
                obtain ⟨k, rfl⟩ := e.surjective t
                simp [Finset.sum_apply, hBasis, mul_ite]
              conv_lhs => rw [← hz]
              conv_rhs => rw [← hz]
              simp only [map_sum, map_smul]
              exact Finset.sum_congr rfl (fun j _ => congrArg (z (e j) • ·) (h j))
            let cochain (x : Fin 4 → ℤ) : F1.Cochains K 0 :=
              ∑ j : Fin 4, x j • LinearMap.proj (e j)
            have hCochain (x : Fin 4 → ℤ) (j : Fin 4) : coeff (cochain x) j = x j := by
              simp [coeff, cochain, LinearMap.sum_apply, hBasis, mul_ite]
            have hCobd (ψ : F1.Cochains K (0 - 1)) (j : Fin 4) :
                coeff (F1.cobd K (0 - 1) 0 ψ) j = ψ (fun _ => 1) := by
              change ψ (F1.bd K 0 (0 - 1) (basis j)) = ψ (fun _ => 1)
              congr 1
              funext t
              rw [hBoundary]
              simp [hBasis]
            let coboundaries := (LinearMap.range (F1.cobd K (0 - 1) 0)).comap
              (Cocycles K 0).subtype
            have hCoboundaries (φ : Cocycles K 0) :
                φ ∈ coboundaries ↔ ∃ a, ∀ j, coeff φ.val j = a := by
              constructor
              · rintro ⟨ψ, hψ⟩
                change F1.cobd K (0 - 1) 0 ψ = φ.val at hψ
                refine ⟨ψ (fun _ => 1), fun j => ?_⟩
                rw [← hψ, hCobd]
              · rintro ⟨a, ha⟩
                refine ⟨a • LinearMap.proj emptyFace, hCoeff ?_⟩
                intro j
                change coeff (F1.cobd K (0 - 1) 0 (a • LinearMap.proj emptyFace)) j = coeff φ.val j
                rw [hCobd, ha]
                simp
            let step : Fin 4 → Fin 4 :=
              if χ.colour i then ![2, 3, 1, 0] else ![3, 2, 0, 1]
            let difference (φ : F1.Cochains K 0) (j : Fin 4) :=
              coeff φ j - coeff φ (step j)
            let L₀ : F1.Cochains K 0 →ₗ[ℤ] F1.Chains K 0 := {
              toFun := fun φ t => difference φ (e.symm t)
              map_add' := by
                intro φ ψ
                funext t
                simp [difference, coeff, add_sub_add_comm]
              map_smul' := by
                intro a φ
                funext t
                simp [difference, coeff, mul_sub] }
            have hL₀ (φ : F1.Cochains K 0) (j : Fin 4) :
                L₀ φ (e j) = difference φ j := by
              change difference φ (e.symm (e j)) = _
              rw [e.symm_apply_apply]
            have hCycle (φ : F1.Cochains K 0) : L₀ φ ∈ Cycles K 0 := by
              apply LinearMap.mem_ker.mpr
              funext s
              rw [hBoundary, Fin.sum_univ_four]
              simp only [hL₀, difference, Pi.zero_apply]
              cases hc : χ.colour i <;> simp [step, hc] <;> ring
            let L : Cocycles K 0 →ₗ[ℤ] Cycles K 0 :=
              (L₀.codRestrict (Cycles K 0) hCycle).comp (Cocycles K 0).subtype
            have hL (φ : Cocycles K 0) (j : Fin 4) : (L φ).val (e j) = difference φ.val j :=
              hL₀ φ.val j
            have hKer : coboundaries = LinearMap.ker L := by
              ext φ
              rw [hCoboundaries, LinearMap.mem_ker]
              constructor
              · rintro ⟨a, ha⟩
                apply Subtype.ext
                funext t
                obtain ⟨j, rfl⟩ := e.surjective t
                change (L φ).val (e j) = 0
                simp [hL, difference, ha]
              · intro hh
                have hzero (j : Fin 4) : difference φ.val j = 0 := by
                  rw [← hL, hh]
                  rfl
                refine ⟨coeff φ.val 0, fun j => ?_⟩
                have h0 := hzero 0
                have h1 := hzero 1
                have h2 := hzero 2
                cases hc : χ.colour i <;> fin_cases j <;>
                  simp [difference, step, hc] at h0 h1 h2 ⊢ <;> omega
            have hSurj : Function.Surjective L := by
              intro z
              let y : Fin 4 → ℤ := fun j => z.val (e j)
              have hy : y 0 + y 1 + y 2 + y 3 = 0 := by
                have hz := congrFun (LinearMap.mem_ker.mp z.property) emptyFace
                rw [hBoundary, Fin.sum_univ_four] at hz
                exact hz
              let x : Fin 4 → ℤ := if χ.colour i then ![y 0 + y 1 + y 2, y 1, y 1 + y 2, 0]
                else ![y 0, y 0 + y 1 + y 2, y 0 + y 2, 0]
              refine ⟨⟨cochain x, hCocycle (cochain x)⟩, ?_⟩
              apply Subtype.ext
              funext t
              obtain ⟨j, rfl⟩ := e.surjective t
              change (L (⟨cochain x, hCocycle (cochain x)⟩ : Cocycles K 0)).val (e j) = y j
              simp only [hL, difference, hCochain]
              cases hc : χ.colour i <;> fin_cases j <;> simp [step, x, hc] <;> omega
            have hHbot : (LinearMap.range (F1.bd K (0 + 1) 0)).comap
                (Cycles K 0).subtype = ⊥ := by
              rw [hTop, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype]
            let Φ : F1.cohomology K 0 ≃ₗ[ℤ] F1.homology K 0 :=
              ((Submodule.quotEquivOfEq _ _ hKer).trans (L.quotKerEquivOfSurjective hSurj)).trans
                (Submodule.quotEquivOfEqBot _ hHbot).symm
            have hClass (φ : Cocycles K 0) : Φ (cohomologyClass φ) = homologyClass (L φ) := by
              simp [Φ, cohomologyClass, homologyClass, LinearEquiv.trans_apply,
                LinearMap.quotKerEquivOfSurjective_apply_mk]
            let flipPoint : Fin 4 → Fin 4 := ![1, 0, 3, 2]
            let swapLabels : Fin 4 → Fin 4 := ![3, 2, 1, 0]
            let fixNegative : Fin 4 → Fin 4 := ![0, 1, 3, 2]
            let permReflect (b : Bool) : Fin 4 → Fin 4 :=
              if χ.colour i = b then fixNegative else swapLabels
            let groupElement (b : Bool) : W := if b then cs.simple i else 1
            let permGroup (b : Bool) : Fin 4 → Fin 4 := if b then flipPoint else id
            have hProd (b : Bool) : χ.prod b = if b = χ.colour i then cs.simple i else 1 := by
              by_cases h : b = χ.colour i
              · rw [ite_eq_left h, h, rk.prod_colour]
              · rw [ite_eq_right h, show b = !χ.colour i by
                  cases b <;> cases hc : χ.colour i <;> simp_all, rk.prod_other]
            have hNeg (b : Bool) (a : V I) :
                (∃ j, χ.colour j = b ∧ a = -simpleRoot j) ↔ χ.colour i = b ∧ a = -α := by
              constructor
              · rintro ⟨j, hj, hj'⟩
                simpa [α, rk.uniq j] using And.intro hj hj'
              · intro h
                exact ⟨i, h⟩
            have hReflect (b : Bool) (j : Fin 4) :
                reflectVertex χ b (vertex j) = vertex (permReflect b j) := by
              have hα : α ≠ -α := rk.root_ne
              unfold reflectVertex
              simp only [hNeg]
              cases hc : χ.colour i <;> cases b <;> fin_cases j <;>
                simp [vertex, permReflect, fixNegative, swapLabels, hProd, hc,
                  hα, rk.rep_simple]
            have hAct (b : Bool) (j : Fin 4) :
                F16.act cs (groupElement b) (vertex j) = vertex (permGroup b j) := by
              cases b <;> fin_cases j <;>
                simp [F16.act, groupElement, vertex, permGroup, flipPoint, rk.rep_simple]
            have hInv (b : Bool) : (groupElement b)⁻¹ = groupElement b := by
              cases b <;> simp [groupElement, cs.inv_simple]
            let pLeft (b : Bool) := permGroup b ∘ permReflect false
            let pRight (b : Bool) := permReflect true ∘ permGroup b
            have hLeft (b : Bool) : Function.Involutive (pLeft b) := by
              intro j
              cases hc : χ.colour i <;> cases b <;> fin_cases j <;>
                simp [pLeft, permGroup, permReflect, hc, flipPoint, fixNegative, swapLabels]
            have hRight (b : Bool) : Function.Involutive (pRight b) := by
              intro j
              cases hc : χ.colour i <;> cases b <;> fin_cases j <;>
                simp [pRight, permGroup, permReflect, hc, flipPoint, fixNegative, swapLabels]
            have hTwist (b : Bool) (j : Fin 4) :
                pRight b (pLeft b j) = step j ∧ pRight b (step (pLeft b j)) = j := by
              cases hc : χ.colour i <;> cases b <;> fin_cases j <;>
                simp [pLeft, pRight, permGroup, permReflect, hc, flipPoint, fixNegative, swapLabels, step]
            have hPush (f : CPFVtx I → CPFVtx I) (p : Fin 4 → Fin 4)
                (hp : Function.Injective p) (hf : ∀ j, f (vertex j) = vertex (p j))
                (z : F1.Chains K 0) (j : Fin 4) :
                pushChains K 0 f z (e (p j)) = z (e j) := by
              let A : Matrix (F1.faces K 0) (F1.faces K 0) ℤ := fun t s =>
                if s.val.image f = t.val then
                  (-1 : ℤ) ^ ((s.val ×ˢ s.val).filter (fun r => r.1 < r.2 ∧ f r.2 < f r.1)).card
                else 0
              change (Matrix.mulVecLin A z) (e (p j)) = z (e j)
              rw [Matrix.mulVecLin_apply]
              change (∑ s, A (e (p j)) s * z s) = z (e j)
              rw [← e.sum_comp (fun s => A (e (p j)) s * z s)]
              have hA (k : Fin 4) : A (e (p j)) (e k) = if k = j then 1 else 0 := by
                have hk : (e k).val = {vertex k} := rfl
                have hj : (e (p j)).val = {vertex (p j)} := rfl
                simp [A, hk, hj, hf, hVertex.eq_iff, hp.eq_iff, Finset.filter_singleton]
              simp [hA, ite_mul]
            have hd : (Fintype.card I : ℤ) - 1 = 0 := by rw [hOne]; norm_num
            unfold IntegralDuality
            dsimp only
            rw [hd]
            simp only [hOne, pow_one]
            refine ⟨Φ, fun u φ z hz => ?_⟩
            have hz' : z = L φ := by
              rw [hClass] at hz
              apply (Submodule.quotEquivOfEqBot _ hHbot).symm.injective
              exact hz.symm
            obtain ⟨b, rfl⟩ : ∃ b : Bool, u = groupElement b := by
              rcases rk.elems u with rfl | rfl
              · exact ⟨false, rfl⟩
              · exact ⟨true, rfl⟩
            let fL := F16.act cs (groupElement b) ∘ reflectVertex χ false
            let fR := reflectVertex χ true ∘ F16.act cs (groupElement b)⁻¹
            have hPL (j) : fL (vertex j) = vertex (pLeft b j) := by
              simp [fL, pLeft, hReflect, hAct]
            have hPR (j) : fR (vertex j) = vertex (pRight b j) := by
              simp [fR, pRight, hInv, hReflect, hAct]
            have hPRbasis (j) : pushChains K 0 fR (basis j) = basis (pRight b j) := by
              funext t
              obtain ⟨k, rfl⟩ := e.surjective t
              obtain ⟨m, rfl⟩ := (hRight b).surjective k
              rw [hPush fR _ (hRight b).injective hPR, hBasis, hBasis]
              simp only [(hRight b).injective.eq_iff]
            let ψ := (pushChains K 0 fR).dualMap φ.val
            have hψ (j) : coeff ψ j = coeff φ.val (pRight b j) := by
              change φ.val (pushChains K 0 fR (basis j)) = _
              rw [hPRbasis]
            have hCompare : pushChains K 0 fL z.val = -(L (⟨ψ, hCocycle ψ⟩ : Cocycles K 0)).val := by
              funext t
              obtain ⟨k, rfl⟩ := e.surjective t
              obtain ⟨j, rfl⟩ := (hLeft b).surjective k
              rw [hPush fL _ (hLeft b).injective hPL, hz']
              change (L φ).val (e j) = -((L (⟨ψ, hCocycle ψ⟩ : Cocycles K 0)).val (e (pLeft b j)))
              simp only [hL, difference, hψ, (hTwist b j).1, (hTwist b j).2]
              ring
            refine ⟨⟨ψ, hCocycle ψ⟩, -L ⟨ψ, hCocycle ψ⟩, rfl, ?_, ?_⟩
            · exact hCompare.symm
            · rw [hClass]
              simp [homologyClass, Submodule.Quotient.mk_neg]
        · let := CPFVtx.linearOrder I
          let K := cpf cs χ
          let d : ℤ := (Fintype.card I : ℤ) - 1
          have hSub (s : F1.faces K d) : s.val ⊆ F16.verts K :=
            F16.cpf_face_subset_verts cs χ _ (F1.Glue.mem_faces_iff.mp s.property).1
          have hPushCongr (f g : CPFVtx I → CPFVtx I)
              (hf : ∀ v ∈ F16.verts K, f v = g v) : pushChains K d f = P6DUALH.push K g d := by
            unfold pushChains P6DUALH.push P6THAW.vsign
            congr 1
            ext t s
            have himage : s.val.image f = s.val.image g := Finset.image_congr (fun v hv => hf v (hSub s hv))
            have hinv : ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)) =
                ((s.val ×ˢ s.val).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)) := by
              apply Finset.filter_congr
              intro p hp
              rw [hf _ (hSub s (Finset.mem_product.mp hp).1),
                hf _ (hSub s (Finset.mem_product.mp hp).2)]
            simp only [Matrix.of_apply, himage, hinv]
          have hInverseSign (f r : CPFVtx I → CPFVtx I) (s : Finset (CPFVtx I))
              (hr : ∀ v ∈ s, r (f v) = v) : P6THAW.vsign r (s.image f) = P6THAW.vsign f s := by
            let inv (g : CPFVtx I → CPFVtx I) (t : Finset (CPFVtx I)) :=
              (t ×ˢ t).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)
            have hri (v : CPFVtx I) (hv : v ∈ s.image f) : r v ∈ s ∧ f (r v) = v := by
              obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
              simp [hr _ hv', hv']
            have hc : (inv f s).card = (inv r (s.image f)).card := by
              refine Finset.card_nbij' (fun p => (f p.2, f p.1)) (fun p => (r p.2, r p.1))
                ?_ ?_ ?_ ?_
              · intro p hp
                change p ∈ inv f s at hp
                change (f p.2, f p.1) ∈ inv r (s.image f)
                obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
                simp only [inv, Finset.mem_filter, Finset.mem_product]
                exact ⟨⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩, h4, by
                  simpa only [hr _ h1, hr _ h2] using h3⟩
              · intro p hp
                change p ∈ inv r (s.image f) at hp
                change (r p.2, r p.1) ∈ inv f s
                obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
                simp only [inv, Finset.mem_filter, Finset.mem_product]
                exact ⟨⟨(hri _ h2).1, (hri _ h1).1⟩, h4, by
                  simpa only [(hri _ h1).2, (hri _ h2).2] using h3⟩
              · intro p hp
                change p ∈ inv f s at hp
                obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                exact Prod.ext (hr _ h1) (hr _ h2)
              · intro p hp
                change p ∈ inv r (s.image f) at hp
                obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                exact Prod.ext (hri _ h1).2 (hri _ h2).2
            change (-1 : ℤ) ^ (inv r (s.image f)).card = (-1 : ℤ) ^ (inv f s).card
            rw [hc]
          have hSRInverse (hirr : IsIrreducible M) (u : W) (c : F1.Chains K d) :
              P6DUALH.push K (F16.act cs u ∘ Fx χ Refl.SR) d
                (P6DUALH.push K (Fx χ Refl.SR ∘ F16.act cs u⁻¹) d c) = c := by as_aux_lemma =>
            let f := F16.act cs u ∘ Fx χ Refl.SR
            let r := Fx χ Refl.SR ∘ F16.act cs u⁻¹
            have ha : HXP6DUALHAux.FaceAut K f r := HXP6DUALHAux.uR_aut hirr u Refl.SR
            funext t
            let s := HXP6DUALHAux.img ha.symm t
            have ht : HXP6DUALHAux.img ha s = t := HXP6DUALHAux.img_img ha t
            have hleft (v : CPFVtx I) (hv : v ∈ s.val) : r (f v) = v := by
              change Fx χ Refl.SR (F16.act cs u⁻¹ (F16.act cs u (Fx χ Refl.SR v))) = v
              rw [F18.OptApi.act_inv_act]
              exact (F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)).2.2 _ (hSub s hv)
            have hsign' : P6THAW.vsign r t.val = P6THAW.vsign f s.val := by
              have h := hInverseSign f r s.val hleft
              change P6THAW.vsign r (HXP6DUALHAux.img ha s).val = P6THAW.vsign f s.val at h
              exact (congrArg (fun x : F1.faces K d => P6THAW.vsign r x.val) ht.symm).trans h
            calc
              _ = (P6DUALH.push K f d (P6DUALH.push K r d c)) (HXP6DUALHAux.img ha s) :=
                congrArg _ ht.symm
              _ = P6THAW.vsign f s.val * (P6DUALH.push K r d c) s := HXP6DUALHAux.push_apply_img ha _ s
              _ = P6THAW.vsign f s.val * (P6THAW.vsign r t.val * c t) :=
                congrArg (fun x : ℤ => P6THAW.vsign f s.val * x) (HXP6DUALHAux.push_apply_img ha.symm c t)
              _ = c t := by rw [hsign', ← mul_assoc, HXP6DUALHAux.vsign_sq, one_mul]
          have hActions (hirr : IsIrreducible M) (u : W) :
              pushChains K d (F16.act cs u ∘ reflectVertex χ false) =
                  P6DUALH.push K (F16.act cs u ∘ Fx χ Refl.S) d ∧
              pushChains K d (reflectVertex χ true ∘ F16.act cs u⁻¹) =
                  P6DUALH.push K (Fx χ Refl.SR ∘ F16.act cs u⁻¹) d := by as_aux_lemma =>
            let r := Fx χ Refl.SR ∘ F16.act cs u⁻¹
            have hS : pushChains K d (F16.act cs u ∘ reflectVertex χ false) =
                P6DUALH.push K (F16.act cs u ∘ Fx χ Refl.S) d := by
              apply hPushCongr
              intro v hv
              exact congrArg (F16.act cs u) (reflectVertex_actions χ hirr v hv).1
            have hSR : pushChains K d (reflectVertex χ true ∘ F16.act cs u⁻¹) = P6DUALH.push K r d := by
              apply hPushCongr
              intro v hv
              exact (reflectVertex_actions χ hirr _ (F18.OptApi.act_mem_verts cs χ u⁻¹ _ hv)).2
            exact ⟨hS, hSR⟩
          exact by
            let coboundaries := LinearMap.range (F1.cobd K (d - 1) d)
            let actionS (u : W) := pushChains K d (F16.act cs u ∘ reflectVertex χ false)
            let actionSR (u : W) := (pushChains K d (reflectVertex χ true ∘ F16.act cs u⁻¹)).dualMap
            have hCriterion :
                IntegralDuality χ ↔
                  ∃ L : F1.Cochains K d →ₗ[ℤ] Cycles K d,
                    Function.Surjective L ∧ LinearMap.ker L = coboundaries ∧
                    ∀ (u : W) (φ : F1.Cochains K d),
                      actionS u (L φ).val = ((-1 : ℤ) ^ Fintype.card I) • (L (actionSR u φ)).val :=
              cpCriterion χ
            let lastFacetGeneration (L : F1.Cochains K d →ₗ[ℤ] Cycles K d) : Prop :=
              ∃ order : F1.faces K d ≃ Fin (Fintype.card (F1.faces K d)),
                ∀ (z : Cycles K d) (s : F1.faces K d), z.val s ≠ 0 →
                  (∀ t, (order s).val < (order t).val → z.val t = 0) →
                  ∃ φ : F1.Cochains K d, (L φ).val s = z.val s ∧
                    ∀ t, (order s).val < (order t).val → (L φ).val t = 0
            have hGeneration (L : F1.Cochains K d →ₗ[ℤ] Cycles K d) :
                lastFacetGeneration L ↔ Function.Surjective L := by as_aux_lemma =>
              constructor
              · rintro ⟨order, hlast⟩
                have hEliminate (k : ℕ) (z : Cycles K d)
                    (hz : ∀ t, k ≤ (order t).val → z.val t = 0) :
                    ∃ φ : F1.Cochains K d, L φ = z := by
                  induction k generalizing z with
                  | zero =>
                    refine ⟨0, ?_⟩
                    rw [map_zero]
                    apply Subtype.ext
                    funext t
                    exact (hz t (Nat.zero_le _)).symm
                  | succ k ih =>
                    by_cases hp : ∃ s : F1.faces K d, (order s).val = k ∧ z.val s ≠ 0
                    · obtain ⟨s, hs, hnz⟩ := hp
                      obtain ⟨φ, hφ, hafter⟩ := hlast z s hnz (fun t ht => hz t (by omega))
                      have hrest (t : F1.faces K d) (ht : k ≤ (order t).val) :
                          (z - L φ).val t = 0 := by
                        change z.val t - (L φ).val t = 0
                        by_cases hts : t = s
                        · subst t
                          rw [hφ, sub_self]
                        · have hn : (order t).val ≠ (order s).val :=
                            fun he => hts (order.injective (Fin.ext he))
                          have hlt : (order s).val < (order t).val := by omega
                          rw [hz t (by omega), hafter t hlt, sub_self]
                      obtain ⟨ψ, hψ⟩ := ih (z - L φ) hrest
                      refine ⟨ψ + φ, ?_⟩
                      rw [map_add, hψ, sub_add_cancel]
                    · apply ih z
                      intro t ht
                      by_cases he : (order t).val = k
                      · by_contra hne
                        exact hp ⟨t, he, hne⟩
                      · exact hz t (by omega)
                intro z
                exact hEliminate (Fintype.card (F1.faces K d)) z
                  (fun t ht => False.elim ((Nat.not_lt_of_ge ht) (order t).isLt))
              · intro h
                refine ⟨Fintype.equivFin (F1.faces K d), fun z s _ hafter => ?_⟩
                obtain ⟨φ, rfl⟩ := h z
                exact ⟨φ, rfl, hafter⟩
            have hKernel (hirr : IsIrreducible M) (L : F1.Cochains K d →ₗ[ℤ] Cycles K d)
                (hsurj : Function.Surjective L) (hkill : coboundaries ≤ LinearMap.ker L) :
                LinearMap.ker L = coboundaries := by as_aux_lemma =>
              obtain ⟨hshell, hdim⟩ := CPFS.unitProof_CPFS.1 I W M cs hirr χ
              have hbelow : d - 1 < F1.dim K := by
                change F1.dim K + 1 = (Fintype.card I : ℤ) at hdim
                dsimp [d]
                omega
              let bd := F1.bd K d (d - 1)
              have hex : LinearMap.range bd = LinearMap.ker (F1.bd K (d - 1) (d - 1 - 1)) :=
                (F4.TopUct.range_bd_congr K d (d - 1 + 1) (d - 1) (by omega)).trans
                  (shellable_boundary_exact K hshell (d - 1) hbelow)
              apply le_antisymm _ hkill
              intro φ hφ
              exact (dual_link_kernel bd (F1.bd K (d - 1) (d - 1 - 1)) hex L hsurj
                (fun ψ => LinearMap.mem_ker.mp (hkill (LinearMap.mem_range_self bd.dualMap ψ))) φ).mp
                  (LinearMap.mem_ker.mp hφ)
            have hLinkIdentities (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I)
                (o : Finset (I →₀ ℝ) → ℤ) (ho : IsTopCycle χ o) :
                (∀ ψ s, P6THAW.Phi χ o (P6THAW.cob ψ) s = 0) ∧
                ∀ (u : W) φ φ',
                  (∀ s ∈ F1.faces K d, φ' (s.image (act cs u ∘ Fx χ Refl.SR)) =
                    P6THAW.vsign (act cs u ∘ Fx χ Refl.SR) s * φ s) →
                  ∀ s ∈ F1.faces K d, P6THAW.Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
                    (-1 : ℤ) ^ Fintype.card I *
                      (P6THAW.vsign (act cs u ∘ Fx χ Refl.S) s * P6THAW.Phi χ o φ s) := by as_aux_lemma =>
              let := P6V.rootOrder I

              -- use the geometric partner and wall-stabilizer proofs.
              have lk_at (hirr : IsIrreducible M) (o : Finset (I →₀ ℝ) → ℤ)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (w z : W) :
                  LKc χ o D z (cfacet χ C w) =
                    if joinedAt χ C w D z then o C * osign χ C w else 0 := by as_aux_lemma =>
                classical
                unfold LKc
                rw [Finset.sum_eq_single_of_mem C hC]
                · obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
                  rw [lk_sheet hirr o hC hD hρ]
                  have h : joinedAt χ C w D z ↔ z * ρ⁻¹ = w := by
                    rw [HXP6JUAux.joinedAt_iff_partner]
                    constructor
                    · intro hw
                      have he := HXP6JUAux.partner_unique hirr hC hD hw hρ
                      rw [← he, mul_inv_rev]
                      group
                    · intro hw
                      rw [← hw, mul_inv_rev]
                      simpa [mul_assoc] using hρ
                  rw [h]
                  by_cases he : z * ρ⁻¹ = w
                  · simp [he]
                  · have hn : cfacet χ C (z * ρ⁻¹) ≠ cfacet χ C w := fun hh => he (cfacet_inj hirr hC hh).2
                    simp [he, hn]
                · intro E hE hne
                  apply Finset.sum_eq_zero
                  intro ρ _
                  have hn : cfacet χ E (z * ρ⁻¹) ≠ cfacet χ C w := fun h => hne (cfacet_inj hirr hE h).1
                  simp [hn]
              have lk_act (hirr : IsIrreducible M) (o : Finset (I →₀ ℝ) → ℤ)
                  (u : W) {D : Finset (I →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) {s : Finset (CPFVtx I)}
                  (hs : s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                  LKc χ o D (u * z) (s.image (act cs u)) = vsign (act cs u) s * LKc χ o D z s := by as_aux_lemma =>
                obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
                rw [act_cfacet, lk_at hirr o hC hD, lk_at hirr o hC hD]
                have hj : joinedAt χ C (u * w) D (u * z) ↔ joinedAt χ C w D z := by
                  simp only [HXP6JUAux.joinedAt_iff_partner, mul_inv_rev]
                  group
                rw [hj]
                split_ifs
                · rw [osign_act]; ring
                · simp
              have phi_act (hirr : IsIrreducible M) (o : Finset (I →₀ ℝ) → ℤ)
                  (u : W) (φ φ' : Finset (CPFVtx I) → ℤ)
                  (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1),
                    φ' (s.image (act cs u)) = vsign (act cs u) s * φ s)
                  (s : Finset (CPFVtx I)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                  Phi χ o φ' (s.image (act cs u)) = vsign (act cs u) s * Phi χ o φ s := by as_aux_lemma =>
                classical
                unfold Phi
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro D hD
                rw [← (Equiv.mulLeft u).sum_comp, Finset.mul_sum] <;> try simp only [Finset.coe_univ, Set.subset_univ]
                apply Finset.sum_congr rfl
                intro z _
                change (o D * osign χ D (u * z) * φ' (cfacet χ D (u * z))) *
                    LKc χ o D (u * z) (s.image (act cs u)) = _
                rw [lk_act hirr o u hD z hs, ← act_cfacet u D z, hφ _ (cfacet_mem_top hD z), osign_act]
                have hsq : vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z) = 1 := invSign_sq _ _
                calc
                  _ = (vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z)) *
                      (vsign (act cs u) s * ((o D * osign χ D z * φ (cfacet χ D z)) * LKc χ o D z s)) := by ring
                  _ = _ := by rw [hsq, one_mul]
              have lk_ridge_pair (hirr : IsIrreducible M) (o : Finset (I →₀ ℝ) → ℤ)
                  {D D' : Finset (I →₀ ℝ)} (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ)
                  {r : I →₀ ℝ} (hw : IsWall χ D D' r) {t : W} (ht : IsRootReflection cs r t)
                  (z : W) (s : Finset (CPFVtx I)) :
                  LKc χ o D z s + LKc χ o D (z * t) s = LKc χ o D' z s + LKc χ o D' (z * t) s := by as_aux_lemma =>
                have hti : t⁻¹ = t := (show cs.IsReflection t from by obtain ⟨w, i, _, h⟩ := ht; exact ⟨w, i, h⟩).inv
                have htt : t * t = 1 := by
                  calc
                    t * t = t * t⁻¹ := congrArg (t * ·) hti.symm
                    _ = 1 := mul_inv_cancel t
                unfold LKc
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro C hC
                obtain ⟨ρ, hρ⟩ := HXP6S3Aux.partner_exists hirr hC hD
                obtain ⟨ρ', hρ'⟩ := HXP6S3Aux.partner_exists hirr hC hD'
                have hc : ρ⁻¹ * ρ' = 1 ∨ IsRootReflection cs r (ρ⁻¹ * ρ') := by
                  apply HXP6S3Aux.wall_stabilizer hD hw
                  intro a ha
                  obtain ⟨haD, haD'⟩ : a ∈ D ∧ a ∈ D' := by simpa only [Finset.mem_inter] using ha
                  have agree : actV cs ρ (lpt χ a) = actV cs ρ' (lpt χ a) := by
                    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
                    intro b hb
                    have h := (hρ b hb a haD).trans (hρ' b hb a haD').symm
                    exact (F16.Glue.geometricForm_comm _ _).trans (h.trans (F16.Glue.geometricForm_comm _ _))
                  rw [F16.Glue.geometricRepresentation_mul_apply, ← agree,
                    F16.Glue.geometricRepresentation_inv_apply_apply]
                have hh : ρ' = ρ ∨ ρ' = ρ * t := by
                  rcases hc with h | h
                  · exact Or.inl (inv_mul_eq_one.mp h).symm
                  · have hu := ((F16.Glue.rootReflection_bijective cs).1 r hw.2.2.1).unique h ht
                    exact Or.inr (by rw [← hu, mul_inv_cancel_left])
                rw [lk_sheet hirr o hC hD hρ, lk_sheet hirr o hC hD hρ,
                  lk_sheet hirr o hC hD' hρ', lk_sheet hirr o hC hD' hρ']
                rcases hh with h | h
                · simp only [h]
                · rw [h, mul_inv_rev, hti, ← mul_assoc z t ρ⁻¹, ← mul_assoc (z * t) t ρ⁻¹, mul_assoc z t t, htt, mul_one, add_comm]
              have cob_at_ridge (hirr : IsIrreducible M)
                  {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
                  {E : Finset (I →₀ ℝ)} (hE : E ∈ gammaC χ) (hcard : E.card + 1 = Fintype.card I)
                  (z : W) (s : Finset (CPFVtx I)) :
                  Phi χ o (cob (fun r => if r = cfacet χ E z then 1 else 0)) s = 0 := by as_aux_lemma =>
                let : Fintype W := Fintype.ofFinite W
                obtain ⟨D, hD, D', hD', hne, hDD⟩ := ridge_clusters hE hcard
                have hED : E ⊆ D := hDD ▸ Finset.inter_subset_left
                have hED' : E ⊆ D' := hDD ▸ Finset.inter_subset_right
                obtain ⟨a, ha, he⟩ := exists_erase hED (hcard.trans (cluster_iff.mp hD).2.symm)
                obtain ⟨a', ha', he'⟩ := exists_erase hED' (hcard.trans (cluster_iff.mp hD').2.symm)
                obtain ⟨t, ht, hfix⟩ := ridge_reflection hD ha he
                obtain ⟨r, ⟨hr, hrt⟩, _⟩ := (F16.Glue.rootReflection_bijective cs).2 t ht
                have hmember (b : I →₀ ℝ) : b ∈ E ↔ b ∈ D ∧ b ∈ D' := by
                  rw [← hDD, Finset.mem_inter]
                have hInter (d : DecidableEq (I →₀ ℝ)) : (letI := d; D ∩ D') = E := by
                  ext b
                  exact (@Finset.mem_inter _ d b D D').trans (hmember b).symm
                have hw : IsWall χ D D' r := by
                  refine ⟨hne, by rw [hInter, hcard, (cluster_iff.mp hD).2], hr, ?_⟩
                  rw [hInter]
                  intro b hb
                  have hh := (hfix t).mpr (Or.inr rfl) b hb
                  rw [F73.RootApi.rootRefl_eq_of_isRootReflection cs hrt] at hh
                  rw [F16.Glue.geometricForm_comm]
                  exact (F73.RootApi.rootRefl_fix_iff cs (F73.RootApi.mem_positiveRoots_iff cs _ |>.mp hr).1 _).mp hh
                have hzt : z ≠ z * t := fun h => (F60.StabFacAux.isReflection_ne_one cs ht)
                  (mul_left_cancel (show z * t = z * 1 by simpa using h.symm))
                have hzEq (w : W) (hz : w = z ∨ w = z * t) : Set.EqOn (vtx χ z) (vtx χ w) E :=
                  (ridge_sheets hfix z w).mpr hz
                let δ (r : Finset (CPFVtx I)) : ℤ := if r = cfacet χ E z then 1 else 0
                let term (C : Finset (I →₀ ℝ)) (w : W) :=
                  o C * osign χ C w * cob δ (cfacet χ C w) * LKc χ o C w s
                have term_eq (C : Finset (I →₀ ℝ)) (b : I →₀ ℝ) (hb : b ∈ C) (heC : C.erase b = E)
                    (w : W) (hw : w = z ∨ w = z * t) :
                    term C w = (o C * F1.sign C b) * invSign (vtx χ z) E * LKc χ o C w s := by
                  have hface : cfacet χ E w = cfacet χ E z := by
                    unfold cfacet
                    exact Finset.image_congr (hzEq w hw).symm
                  have herase : (cfacet χ C w).erase (vtx χ w b) = cfacet χ E z := by
                    calc
                      _ = (C.erase b).image (vtx χ w) := (image_erase_of_injOn (vtx_inj w).injOn hb).symm
                      _ = cfacet χ E w := congrArg (fun t => t.image (vtx χ w)) heC
                      _ = _ := hface
                  have hδ : cob δ (cfacet χ C w) = F1.sign (cfacet χ C w) (vtx χ w b) := by
                    simp only [cob, δ, mul_ite, mul_one, mul_zero]
                    have hm : vtx χ w b ∈ cfacet χ C w := Finset.mem_image_of_mem _ hb
                    have heq (d : DecidableEq (CPFVtx I)) : @Finset.erase _ d (cfacet χ C w) (vtx χ w b) = cfacet χ E z := by
                      convert herase using 2
                    rw [Finset.sum_eq_single_of_mem (vtx χ w b) hm]
                    · rw [ite_eq_left (heq _)]
                    · intro v _ hn
                      apply ite_eq_right
                      intro h
                      have hx : vtx χ w b ∈ (cfacet χ C w).erase v := Finset.mem_erase.mpr ⟨Ne.symm hn, hm⟩
                      have h' : (cfacet χ C w).erase v = cfacet χ E z := by convert h using 2
                      rw [h', ← herase] at hx
                      exact Finset.notMem_erase _ _ hx
                  have hsign := invSign_erase (vtx_inj (χ := χ) w).injOn hb
                  change osign χ C w * F1.sign (cfacet χ C w) (vtx χ w b) = _ at hsign
                  have heC' : @Finset.erase _ (P6V.rootOrder I).toDecidableEq C b = E := by
                    rw [show (P6V.rootOrder I).toDecidableEq = (inferInstance : DecidableEq (I →₀ ℝ)) from
                      Subsingleton.elim _ _]
                    exact heC
                  rw [heC', invSign_congr (hzEq w hw).symm] at hsign
                  unfold term
                  rw [hδ, mul_assoc (o C), hsign, ← mul_assoc]
                have hoff (p : Finset (I →₀ ℝ) × W) (hp : p ∈ clusters χ ×ˢ (Finset.univ : Finset W))
                    (hn : p ∉ ({D, D'} : Finset (Finset (I →₀ ℝ))) ×ˢ ({z, z * t} : Finset W)) :
                    term p.1 p.2 = 0 := by
                  have hsub : ¬ cfacet χ E z ⊆ cfacet χ p.1 p.2 := by
                    intro hh
                    obtain ⟨h, heq⟩ := cfacet_subset.mp hh
                    apply hn
                    refine Finset.mem_product.mpr ⟨?_, ?_⟩
                    · rw [← ridge_labels hE hcard hD hD' hne hED hED']
                      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h⟩
                    · simpa using (ridge_sheets hfix z p.2).mp heq
                  have hz : cob δ (cfacet χ p.1 p.2) = 0 := by
                    unfold cob
                    apply Finset.sum_eq_zero
                    intro v _
                    have hn' : (cfacet χ p.1 p.2).erase v ≠ cfacet χ E z := fun h =>
                      hsub (h ▸ Finset.erase_subset _ _)
                    simp [δ, hn']
                  simp [term, hz]
                change (∑ C ∈ clusters χ, ∑ w : W, term C w) = 0
                rw [← Finset.sum_product' _ _ term]
                have hsub : ({D, D'} : Finset (Finset (I →₀ ℝ))) ×ˢ ({z, z * t} : Finset W) ⊆
                    clusters χ ×ˢ (Finset.univ : Finset W) := by
                  intro p hp
                  apply Finset.mem_product.mpr
                  have hh := (Finset.mem_product.mp hp).1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
                  exact ⟨hh.elim (fun h => h.symm ▸ hD) (fun h => h.symm ▸ hD'), Finset.mem_univ _⟩
                rw [← Finset.sum_subset hsub hoff, Finset.sum_product', Finset.sum_pair hne]
                simp only [Finset.sum_pair hzt, term_eq D a ha he z (Or.inl rfl), term_eq D a ha he (z * t) (Or.inr rfl),
                  term_eq D' a' ha' he' z (Or.inl rfl), term_eq D' a' ha' he' (z * t) (Or.inr rfl)]
                rw [← mul_add, ← mul_add, lk_ridge_pair hirr o hD hD' hw hrt]
                rw [← add_mul, ← add_mul, ridge_opposite ho hE hcard hD hD' hne ha ha' he he', zero_mul, zero_mul]
              have phi_cob (hirr : IsIrreducible M)
                  {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (ψ : Finset (CPFVtx I) → ℤ) (s : Finset (CPFVtx I)) :
                  Phi χ o (cob ψ) s = 0 := by as_aux_lemma =>
                let T := faces (cpf cs χ) ((Fintype.card I : ℤ) - 2)
                let : Fintype W := Fintype.ofFinite W
                have hexpand (D : Finset (I →₀ ℝ)) (hD : D ∈ clusters χ) (z : W) :
                    cob ψ (cfacet χ D z) = ∑ r ∈ T, ψ r * cob (fun v => if v = r then 1 else 0) (cfacet χ D z) := by
                  have hh (v : CPFVtx I) (hv : v ∈ cfacet χ D z) : (cfacet χ D z).erase v ∈ T := by
                    apply F1.Glue.mem_faces_iff.mpr
                    have hs := (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hD z)).1
                    refine ⟨(F16.cpf_isComplex cs χ).2 _ hs _ (Finset.erase_subset _ _), ?_⟩
                    have hc := Finset.card_erase_add_one hv
                    rw [cfacet_card, (cluster_iff.mp hD).2] at hc
                    omega
                  unfold cob
                  simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro v hv
                  rw [Finset.sum_eq_single_of_mem ((cfacet χ D z).erase v) (hh v hv)]
                  · simp
                    ring
                  · intro r _ hr
                    simp [Ne.symm hr]
                unfold Phi
                calc
                  _ = ∑ D ∈ clusters χ, ∑ z : W, ∑ r ∈ T, ψ r *
                      ((o D * osign χ D z * cob (fun v => if v = r then 1 else 0) (cfacet χ D z)) * LKc χ o D z s) := by
                    refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
                    rw [hexpand D hD z, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = ∑ r ∈ T, ψ r * Phi χ o (cob (fun v => if v = r then 1 else 0)) s := by
                    simp only [Phi, Finset.mul_sum]
                    rw [Finset.sum_comm (s := T)]
                    refine Finset.sum_congr rfl fun D _ => ?_
                    rw [Finset.sum_comm]
                  _ = 0 := by
                    apply Finset.sum_eq_zero
                    intro r hr
                    obtain ⟨hr, hcard⟩ := F1.Glue.mem_faces_iff.mp hr
                    obtain ⟨E, hE, z, rfl⟩ := cpf_iff.mp hr
                    rw [cfacet_card] at hcard
                    rw [cob_at_ridge hirr ho hE (by omega), mul_zero]
              have lk_reflect (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I)
                  {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {D D' : Finset (I →₀ ℝ)}
                  (hD : D ∈ clusters χ) (z : W) (hD' : D' ∈ clusters χ) (z' : W)
                  (hSR : (cfacet χ D z).image (Fx χ Refl.SR) = cfacet χ D' z')
                  (s : Finset (CPFVtx I)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                  vsign (Fx χ Refl.S) s * LKc χ o D z s = degF χ Refl.S * LKc χ o D' z' (s.image (Fx χ Refl.S)) := by as_aux_lemma =>
                obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
                obtain ⟨C', hC', w', hS⟩ := top_cfacet (fx_top hirr Refl.S hs)
                have hj := joined_reflect_iff hirr hC hC' hD hD' hS.symm hSR
                rw [← hS, lk_at hirr o hC hD, lk_at hirr o hC' hD', hj]
                split_ifs
                · rw [mul_comm (vsign (Fx χ Refl.S) (cfacet χ C w))]
                  exact fx_orientation hirr hn ho Refl.S hC hC' w w' hS.symm
                · simp
              have phi_reflect (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I)
                  {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (φ φ' : Finset (CPFVtx I) → ℤ)
                  (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1),
                    φ' (s.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) s * φ s)
                  (s : Finset (CPFVtx I)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                  Phi χ o φ' (s.image (Fx χ Refl.S)) = (-1) ^ Fintype.card I * (vsign (Fx χ Refl.S) s * Phi χ o φ s) := by as_aux_lemma =>
                let : Fintype W := Fintype.ofFinite W
                let P := clusters χ ×ˢ (Finset.univ : Finset W)
                let top (p : Finset (I →₀ ℝ) × W) := cfacet χ p.1 p.2
                let term (ψ : Finset (CPFVtx I) → ℤ) (u : Finset (CPFVtx I)) (p : Finset (I →₀ ℝ) × W) :=
                  (o p.1 * osign χ p.1 p.2 * ψ (top p)) * LKc χ o p.1 p.2 u
                have reached (p : Finset (I →₀ ℝ) × W) (hp : p ∈ P) :
                    ∃ q ∈ P, (top p).image (Fx χ Refl.SR) = top q := by
                  obtain ⟨C, hC, w, hw⟩ := top_cfacet (fx_top hirr Refl.SR
                    (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2))
                  exact ⟨(C, w), Finset.mem_product.mpr ⟨hC, Finset.mem_univ _⟩, hw.symm⟩
                let f (p) (hp : p ∈ P) := (reached p hp).choose
                have fm (p) (hp : p ∈ P) : f p hp ∈ P := (reached p hp).choose_spec.1
                have fe (p) (hp : p ∈ P) : (top p).image (Fx χ Refl.SR) = top (f p hp) := (reached p hp).choose_spec.2
                have ff (p) (hp : p ∈ P) : f (f p hp) (fm p hp) = p := by
                  have h := fe (f p hp) (fm p hp)
                  rw [← fe p hp, fx_invol_face hirr Refl.SR
                    (F1.Glue.mem_faces_iff.mp (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2)).1] at h
                  exact Prod.ext (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).1
                    (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).2 |>.symm
                have hsum : Phi χ o φ s = ∑ p ∈ P, term φ s p := (Finset.sum_product' _ _ _).symm
                have hsum' : Phi χ o φ' (s.image (Fx χ Refl.S)) = ∑ p ∈ P, term φ' (s.image (Fx χ Refl.S)) p :=
                  (Finset.sum_product' _ _ _).symm
                rw [hsum, hsum', Finset.mul_sum, Finset.mul_sum]
                symm
                refine Finset.sum_bij f fm ?_ ?_ ?_
                · intro p hp q hq h
                  have e := congrArg (fun x : P => f x.1 x.2)
                    (show (⟨f p hp, fm p hp⟩ : P) = ⟨f q hq, fm q hq⟩ from Subtype.ext h)
                  exact (ff p hp).symm.trans (e.trans (ff q hq))
                · intro p hp
                  exact ⟨f p hp, fm p hp, ff p hp⟩
                · intro p hp
                  let q := f p hp
                  have hp' := (Finset.mem_product.mp hp).1
                  have hq' := (Finset.mem_product.mp (fm p hp)).1
                  let a := o p.1 * osign χ p.1 p.2
                  let b := o q.1 * osign χ q.1 q.2
                  let c := vsign (Fx χ Refl.SR) (top p)
                  let d := degF χ Refl.SR
                  have hsig : a * c = d * b := fx_orientation hirr hn ho Refl.SR hp' hq' p.2 q.2 (fe p hp)
                  have hc : c * c = 1 := invSign_sq _ _
                  have hd : d * d = 1 := deg_sq Refl.SR
                  have hh : b * c = d * a := by
                    calc
                      _ = d * (d * b) * c := by rw [← mul_assoc, hd, one_mul]
                      _ = d * a * (c * c) := by rw [← hsig]; ring
                      _ = _ := by rw [hc, mul_one]
                  let l := LKc χ o p.1 p.2 s
                  let l' := LKc χ o q.1 q.2 (s.image (Fx χ Refl.S))
                  let v := vsign (Fx χ Refl.S) s
                  let k := degF χ Refl.S
                  have hL : v * l = k * l' := lk_reflect hirr hn ho hp' p.2 hq' q.2 (fe p hp) s hs
                  have hk : k * k = 1 := deg_sq Refl.S
                  have hl : l' = k * (v * l) := by rw [hL, ← mul_assoc, hk, one_mul]
                  have hkd : k * d = (-1 : ℤ) ^ Fintype.card I := deg_mul hirr hn
                  symm
                  change (b * φ' (top q)) * l' = (-1) ^ Fintype.card I * (v * ((a * φ (top p)) * l))
                  rw [← fe p hp, hφ _ (cfacet_mem_top hp' p.2), hl, ← hkd]
                  change b * (c * φ (top p)) * (k * (v * l)) = _
                  rw [← mul_assoc b c, hh]
                  ring
              have phi_act_reflect (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card I)
                  {o : Finset (I →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (u : W) (φ φ' : Finset (CPFVtx I) → ℤ)
                  (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1),
                    φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = vsign (act cs u ∘ Fx χ Refl.SR) s * φ s)
                  (s : Finset (CPFVtx I)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                  Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
                    (-1) ^ Fintype.card I * (vsign (act cs u ∘ Fx χ Refl.S) s * Phi χ o φ s) := by as_aux_lemma =>
                let ψ (t : Finset (CPFVtx I)) := vsign (act cs u) t * φ' (t.image (act cs u))
                have hsign (F : F16.Refl) {t : Finset (CPFVtx I)} (ht : t ∈ cpf cs χ) :
                    vsign (act cs u ∘ Fx χ F) t = vsign (Fx χ F) t * vsign (act cs u) (t.image (Fx χ F)) :=
                  invSign_comp (fx_injOn hirr F ht) (act_vertex_injective u).injOn
                have hψ (t : Finset (CPFVtx I)) (ht : t ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                    ψ (t.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) t * φ t := by
                  have hk : vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR)) = 1 :=
                    invSign_sq _ _
                  unfold ψ
                  rw [Finset.image_image, hφ t ht, hsign Refl.SR (F1.Glue.mem_faces_iff.mp ht).1]
                  calc
                    _ = (vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR))) *
                      (vsign (Fx χ Refl.SR) t * φ t) := by ring
                    _ = _ := by rw [hk, one_mul]
                have hact (t : Finset (CPFVtx I)) (_ : t ∈ faces (cpf cs χ) ((Fintype.card I : ℤ) - 1)) :
                    φ' (t.image (act cs u)) = vsign (act cs u) t * ψ t := by
                  unfold ψ
                  rw [← mul_assoc, show vsign (act cs u) t * vsign (act cs u) t = 1 from invSign_sq _ _, one_mul]
                rw [← Finset.image_image, phi_act hirr o u ψ φ' hact _ (fx_top hirr Refl.S hs),
                  phi_reflect hirr hn ho φ ψ hψ s hs, hsign Refl.S (F1.Glue.mem_faces_iff.mp hs).1]
                ring
              exact ⟨phi_cob hirr ho, phi_act_reflect hirr hn ho⟩
            apply hCriterion.mpr
            suffices h :
                ∃ L : F1.Cochains K d →ₗ[ℤ] Cycles K d,
                  lastFacetGeneration L ∧ coboundaries ≤ LinearMap.ker L ∧
                  (¬ IsIrreducible M → LinearMap.ker L ≤ coboundaries) ∧
                  ∀ (u : W) (φ : F1.Cochains K d),
                    actionS u (L φ).val = ((-1 : ℤ) ^ Fintype.card I) • (L (actionSR u φ)).val by
              obtain ⟨L, hL, hkill, hred, hEquiv⟩ := h
              have hsurj := (hGeneration L).mp hL
              refine ⟨L, hsurj, ?_, hEquiv⟩
              by_cases hirr : IsIrreducible M
              · exact hKernel hirr L hsurj hkill
              · exact le_antisymm (hred hirr) hkill
            by_cases hirr : IsIrreducible M
            · let := P6V.rootOrder I
              have hn : 2 ≤ Fintype.card I := by omega
              let k := Fintype.card I - 1
              have hk : k + 1 = Fintype.card I := by dsimp [k]; omega
              let e := Fintype.equivFinOfCardEq hk.symm
              let o := coefficient χ e
              have ho : IsTopCycle χ o := coefficient_cycle χ e hk hirr hn
              have hUnit : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1 := by
                intro C hC
                change C ∈ F1.facets (gammaC χ) at hC
                obtain ⟨hC, hmax⟩ := F1.Glue.mem_facets_iff.mp hC
                obtain ⟨D, hD, hCD, hd⟩ := (F60.gamma_pure cs χ C hC).2
                exact coefficient_unit χ e hC ((congrArg Finset.card (hmax D hD hCD)).trans (hd.trans hk.symm))
              let raw := HXP6DUALHAux.linkMap χ o K d
              have hCycle (φ : F1.Cochains K d) : raw φ ∈ Cycles K d := by as_aux_lemma =>
                apply LinearMap.mem_ker.mpr
                have h := phi_cycle o (fun D hD z =>
                  HXP6S4CAux.cycle_of_partner_exists hirr hD
                    (fun _ hC => HXP6S3Aux.partner_exists hirr hC hD) ho z) (P6DUALH.coch K d φ)
                have hd : (Fintype.card I : ℤ) - 2 = d - 1 := by dsimp [d]; omega
                rw [hd] at h
                exact h
              let L := raw.codRestrict (Cycles K d) hCycle
              obtain ⟨hCob, hReflect⟩ := hLinkIdentities hirr hn o ho
              have hKill : coboundaries ≤ LinearMap.ker L := by as_aux_lemma =>
                rintro _ ⟨ψ, rfl⟩
                apply LinearMap.mem_ker.mpr
                apply Subtype.ext
                funext s
                change P6THAW.Phi χ o (P6DUALH.coch K d (F1.cobd K (d - 1) d ψ)) s.val = 0
                rw [phi_congr (fun t ht => HXP6DUALHAux.coch_cobd (F16.cpf_isComplex cs χ).2
                  (by omega) ψ ⟨t, ht⟩)]
                exact hCob (P6DUALH.coch K (d - 1) ψ) s.val
              have hEquiv (u : W) (φ : F1.Cochains K d) :
                  actionS u (L φ).val = ((-1 : ℤ) ^ Fintype.card I) • (L (actionSR u φ)).val := by as_aux_lemma =>
                let f := act cs u ∘ Fx χ Refl.SR
                let r := Fx χ Refl.SR ∘ act cs u⁻¹
                let aR : HXP6DUALHAux.FaceAut K f r := HXP6DUALHAux.uR_aut hirr u Refl.SR
                let aS := HXP6DUALHAux.uR_aut (χ := χ) hirr u Refl.S
                let ψ := actionSR u φ
                have hψ : ψ.comp (P6DUALH.push K f d) = φ := by
                  apply LinearMap.ext
                  intro c
                  change φ (pushChains K d (reflectVertex χ true ∘ act cs u⁻¹) (P6DUALH.push K f d c)) = φ c
                  rw [(hActions hirr u).2]
                  apply congrArg φ
                  apply (HXP6DUALHAux.push_bij aR).injective
                  exact hSRInverse hirr u (P6DUALH.push K f d c)
                have hrel : ∀ s ∈ F1.faces K d,
                    P6DUALH.coch K d ψ (s.image f) =
                      P6THAW.vsign f s * P6DUALH.coch K d φ s := by
                  intro s hs
                  let t : F1.faces K d := ⟨s, hs⟩
                  have h := LinearMap.congr_fun hψ (Pi.single t 1)
                  rw [LinearMap.comp_apply, HXP6DUALHAux.push_single aR, map_smul, smul_eq_mul] at h
                  have hleft := HXP6DUALHAux.coch_of_mem ψ (HXP6DUALHAux.img aR t)
                  have hright := HXP6DUALHAux.coch_of_mem φ t
                  change P6DUALH.coch K d ψ (s.image f) = _ at hleft
                  change P6DUALH.coch K d φ s = _ at hright
                  rw [hleft, hright, ← h, ← mul_assoc, HXP6DUALHAux.vsign_sq, one_mul]
                funext t
                obtain ⟨s, rfl⟩ : ∃ s, t = HXP6DUALHAux.img aS s :=
                  ⟨HXP6DUALHAux.img aS.symm t, (HXP6DUALHAux.img_img aS t).symm⟩
                change pushChains K d (act cs u ∘ reflectVertex χ false) (raw φ)
                    (HXP6DUALHAux.img aS s) = (-1 : ℤ) ^ Fintype.card I * raw ψ (HXP6DUALHAux.img aS s)
                rw [(hActions hirr u).1, HXP6DUALHAux.push_apply_img aS]
                change P6THAW.vsign (act cs u ∘ Fx χ Refl.S) s.val * P6THAW.Phi χ o (P6DUALH.coch K d φ) s.val =
                  (-1 : ℤ) ^ Fintype.card I *
                    P6THAW.Phi χ o (P6DUALH.coch K d ψ) (s.val.image (act cs u ∘ Fx χ Refl.S))
                rw [hReflect u _ _ hrel s.val s.property, ← mul_assoc, ← mul_pow]
                norm_num

              have supportFormula (hirr : IsIrreducible M) (a : I →₀ ℝ) (ha : a ∈ aPos cs)
                  (b : I →₀ ℝ) (hb : b ∈ aPos cs) :
                  beta χ a b = gram M (lpt χ a) (lpt χ b) +
                    (if SUP1.Terminal χ a then 0 else max 0 (-(gram M (actV cs (χ.prod false) a) (lpt χ b)))) := by as_aux_lemma =>
                let hlevels := F72.Rot.levelsL1_of cs hirr χ
                have column_data (d : I →₀ ℝ) (hd : d ∈ F16.aPos cs) :
                    P6V.col χ d ≤ χ.order + 1 ∧ d ∈ F16.lev χ (P6V.col χ d) := by
                  obtain ⟨k, ⟨hk, hdk⟩, _⟩ := hlevels.2.1 d hd
                  exact ⟨(Nat.sInf_le (s := {j : ℕ | d ∈ F16.lev χ j}) hdk).trans hk,
                    Nat.sInf_mem (s := {j : ℕ | d ∈ F16.lev χ j}) ⟨k, hdk⟩⟩
                obtain ⟨hA, hlevA⟩ := column_data a ha
                obtain ⟨hB, hlevB⟩ := column_data b hb
                have hterm : SUP1.Terminal χ a ↔ χ.order ≤ P6V.col χ a := by
                  obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
                  constructor
                  · rintro (hw | hk)
                    · have hm : a ∈ F16.lev χ χ.order := by rwa [hwhite]
                      exact (F72.Lev.lev_unique cs hirr χ hm hlevA (Nat.le_succ _) hA).le
                    · have hm : a ∈ F16.lev χ (χ.order + 1) := by rwa [hblack]
                      have he := F72.Lev.lev_unique cs hirr χ hm hlevA le_rfl hA
                      omega
                  · intro h
                    rcases (show P6V.col χ a = χ.order ∨ P6V.col χ a = χ.order + 1 by omega) with he | he
                    · exact Or.inl (by rwa [he, hwhite] at hlevA)
                    · exact Or.inr (by rwa [he, hblack] at hlevA)
                by_cases ht : SUP1.Terminal χ a
                · have h := hterm.mp ht
                  have hnear : ¬ P6V.col χ a + 2 ≤ P6V.col χ b := by omega
                  simp only [P6V.beta, ite_eq_right hnear, ite_eq_left ht, add_zero]
                have hlt : P6V.col χ a < χ.order := Nat.lt_of_not_ge (fun h => ht (hterm.mpr h))
                have hpair : F16.CoxeterMatrix.geometricForm M
                    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) (P6V.lpt χ b) =
                    F16.CoxeterMatrix.geometricForm M (F16.xv χ b) a :=
                  (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) a (F16.xv χ b)).trans
                    (F16.Glue.geometricForm_comm a (F16.xv χ b))
                have hsign := HXSUP1Aux.pairing_sign hirr hlevA hlevB hlt hB
                by_cases hfar : P6V.col χ a + 2 ≤ P6V.col χ b
                · have hs := hsign.2 (by omega)
                  have hr : P6V.lpt χ (F16.Rphi χ a) = P6V.lpt χ a -
                      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
                    have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false))
                      (F44.Bridge.xv_sub cs χ a)
                    rw [map_sub] at hdiff
                    simp only [P6V.lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ hlevels (by omega) hlevA, F44.Orth.xv_cox]
                    rw [← hdiff]
                    abel
                  rw [P6V.beta, ite_eq_left hfar, ite_eq_right ht, hr, map_sub, LinearMap.sub_apply,
                    hpair, max_eq_right (neg_nonneg.mpr hs), sub_eq_add_neg]
                · have hs := hsign.1 (by omega)
                  simp only [P6V.beta, ite_eq_right hfar, ite_eq_right ht, hpair, max_eq_left (neg_nonpos.mpr hs), add_zero]
              have coordinateBounds (hirr : IsIrreducible M) (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ)
                  (a : I →₀ ℝ) (ha : a ∈ aPos cs)
                  (hwhite : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i)
                  (hblack : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i)
                  (g : I →₀ ℝ) (hg : ∀ b ∈ C, gram M (lpt χ b) g = beta χ a b) (j : I) :
                  0 ≤ (lpt χ a - g) j ∧ (lpt χ a - g) j ≤ (lpt χ a - lpt χ (Rphi χ a)) j := by as_aux_lemma =>
                obtain ⟨hp, hal⟩ := HXT41.levIdx_spec cs hirr χ ha
                exact HXP6BNDAux.coordinate_bounds hirr hC hal (col_lt_order hirr hp hal hwhite hblack) hg j
              have gramBounds (hirr : IsIrreducible M) (C : Finset (I →₀ ℝ)) (hC : C ∈ clusters χ)
                  (a : I →₀ ℝ) (ha : a ∈ aPos cs) (b : I →₀ ℝ) (hb : b ∈ aPos cs)
                  (hgap : col χ a + 2 ≤ col χ b) (hh : col χ b ≤ col χ a + χ.order)
                  (g g' : I →₀ ℝ) (hg : ∀ c ∈ C, gram M (lpt χ c) g = beta χ a c)
                  (hg' : ∀ c ∈ C, gram M (lpt χ c) g' = beta χ b c) :
                  gram M (lpt χ a) (lpt χ b) ≤ gram M g g' ∧
                    gram M g g' ≤ gram M (lpt χ (Rphi χ a)) (lpt χ b) :=
                HXP6GRAMAux.gram_bounds cs χ hirr hC ha hb hgap hh hg hg'

              have sub_pairing (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
                  (hg : IsG χ C a g) {b : (I →₀ ℝ)} (hb : b ∈ C) :
                  (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a - g) ((P6V.lpt χ) b) =
                    if SUP1.Terminal χ a then 0 else min 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) := by as_aux_lemma =>
                classical
                have h := supportFormula hirr a ha b (cluster_labels hC hb)
                rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g, hg b hb, h]
                by_cases ht : SUP1.Terminal χ a
                · simp [ht]
                · simp only [ite_eq_right ht]
                  by_cases hp : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)
                  · rw [max_eq_left (neg_nonpos.mpr hp), min_eq_left hp]
                    ring
                  · have hn := le_of_not_ge hp
                    rw [max_eq_right (neg_nonneg.mpr hn), min_eq_right hn]
                    ring
              have g_le_label (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
                  (hg : IsG χ C a g) (i : I) : g i ≤ (P6V.lpt χ) a i := by as_aux_lemma =>
                by_cases ht : SUP1.Terminal χ a
                · have he : (P6V.lpt χ) a - g = 0 := by
                    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
                    intro b hb
                    rw [sub_pairing hirr hC ha hg hb, ite_eq_left ht, map_zero, LinearMap.zero_apply]
                  rw [sub_eq_zero.mp he]
                · have h := coordinateBounds hirr C hC a ha
                    (fun hw => ht (Or.inl hw)) (fun hb => ht (Or.inr hb)) g hg i
                  exact sub_nonneg.mp h.1
              have g_eq_label_of_mem (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ C) (hg : IsG χ C a g) :
                  g = (P6V.lpt χ) a := by as_aux_lemma =>
                have hapos := cluster_labels hC ha
                symm
                apply sub_eq_zero.mp
                apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
                intro b hb
                rw [sub_pairing hirr hC hapos hg hb, map_zero, LinearMap.zero_apply]
                by_cases ht : SUP1.Terminal χ a
                · simp [ht]
                rw [ite_eq_right ht, min_eq_left_iff]
                obtain ⟨hq, hbl⟩ := column_data hirr (cluster_labels hC hb)
                obtain ⟨_, hal⟩ := column_data hirr hapos
                by_cases hnear : col χ b ≤ col χ a + 1
                · rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
                  exact (HXSUP1Aux.pairing_sign hirr hal hbl (Nat.lt_of_not_ge ((terminal_iff hirr hapos).not.mp ht)) hq).1 hnear
                · exact (zero_pairing_for_compat hirr hapos (cluster_labels hC hb) (by omega)
                    (((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2
                      a ha b hb (by intro he; subst b; omega))).ge
              have partner_eq_one_of_fixed_K (hirr : IsIrreducible M)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {w : W}
                  (hw : Partner χ C D w)
                  (hfix : ∀ k ∈ Kset χ D, ∀ g : (I →₀ ℝ), IsG χ C k g → (P6V.lpt χ) k - g = 0) :
                  w = 1 := by as_aux_lemma =>
                -- A dominant vector has strictly negative cluster coordinates outside K.
                obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
                let θ : (I →₀ ℝ) := ∑ i, ω i
                have hθ (v : (I →₀ ℝ)) : (F16.CoxeterMatrix.geometricForm M) v θ = ∑ i, v i := by
                  simp only [θ, map_sum, F44.Orth.form_weight hω]
                obtain ⟨c, hc⟩ := cluster_expansion hirr hD θ
                have hneg {b : (I →₀ ℝ)} (hb : b ∈ D) (hbK : b ∉ Kset χ D) : c b < 0 := by
                  obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hD hb
                  have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
                  have hnr : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
                    apply lt_of_le_of_ne _ (single_wall_pair hirr hD hr hoff)
                    exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
                  obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
                  have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) r θ := by
                    rw [hθ]
                    exact Finset.sum_pos' (fun j _ => hr.2.2.1.2 j) ⟨i, Finset.mem_univ _, hi⟩
                  rw [coeff_wall_pair hr hoff c θ hc] at hpos
                  exact neg_of_mul_pos_left hpos hnr.le
                have hfixed {b : (I →₀ ℝ)} (hb : b ∈ D) (hbK : b ∈ Kset χ D) : F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) = (P6V.lpt χ) b :=
                  (sub_eq_zero.mp (hfix b hbK _ (fun a ha => hw a ha b hb))).symm
                have hd (i : I) : (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i =
                    ∑ b ∈ D, c b * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) i - (P6V.lpt χ) b i) := by
                  have he := congrArg (F16.CoxeterSystem.geometricRepresentation cs w) hc
                  simp only [map_sum, map_smul] at he
                  rw [Finsupp.sub_apply, he, hc, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
                    ← Finset.sum_sub_distrib]
                  simp only [Finsupp.smul_apply, smul_eq_mul, mul_sub]
                have hterm {b : (I →₀ ℝ)} (hb : b ∈ D) (i : I) : 0 ≤ c b * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) b) i - (P6V.lpt χ) b i) := by
                  by_cases hbK : b ∈ Kset χ D
                  · rw [hfixed hb hbK, sub_self, mul_zero]
                  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hb hbK).le
                      (sub_nonpos.mpr (g_le_label hirr hC (cluster_labels hD hb) (fun a ha => hw a ha b hb) i))
                have hd0 : F16.CoxeterSystem.geometricRepresentation cs w θ - θ = 0 := by
                  by_contra hn
                  have hnonneg (i : I) : 0 ≤ (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i := by
                    rw [hd]
                    exact Finset.sum_nonneg fun b hb => hterm hb i
                  have hn' : ∃ i, 0 < (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) i := by
                    by_contra! h
                    exact hn (Finsupp.ext fun i => le_antisymm (h i) (hnonneg i))
                  have hp : 0 < (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs w θ - θ) θ := by
                    rw [hθ]
                    obtain ⟨i, hi⟩ := hn'
                    exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hi⟩
                  have hsq := Glue.geometricForm_pos cs _ hn
                  have hnorm := Glue.geometricForm_geometricRepresentation cs w θ θ
                  rw [map_sub, LinearMap.sub_apply] at hp
                  simp only [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm θ (F16.CoxeterSystem.geometricRepresentation cs w θ)] at hsq
                  linarith
                apply HXP6JUAux.eq_of_action_on_cluster hirr hD
                intro b hb
                rw [Glue.geometricRepresentation_one_apply]
                by_cases hbK : b ∈ Kset χ D
                · exact hfixed hb hbK
                · ext i
                  have hs := hd i
                  rw [hd0, Finsupp.zero_apply] at hs
                  have ht := Finset.single_le_sum (f := fun v => c v * (F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) v) i - (P6V.lpt χ) v i))
                    (fun v hv => hterm hv i) hb
                  rw [← hs] at ht
                  exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ht (hterm hb i))).resolve_left (hneg hb hbK).ne)
              have compat_of_equal_beta (hirr : IsIrreducible M)
               {a b : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
                  (hle : col χ a ≤ col χ b) (he : beta χ a b = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b)) : Compat χ a b := by as_aux_lemma =>
                by_cases hclose : col χ b ≤ col χ a + 1
                · exact compat_of_near hirr ha hb hne hle hclose
                obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
                obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
                have hlt : col χ a < χ.order := by omega
                have ht : ¬ SUP1.Terminal χ a := fun h => (not_le_of_gt hlt) ((terminal_iff hirr ha).mp h)
                have hc := supportFormula hirr a ha b hb
                rw [he, ite_eq_right ht] at hc
                have hh : (F16.CoxeterMatrix.geometricForm M) (xv χ b) a = (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b) := by
                  rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
                have hn := (HXSUP1Aux.pairing_sign hirr hal hbl hlt hq).2 (by omega)
                apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
                  (F49.compat_c1 cs χ) hle hq hal hbl).mpr
                rw [← hh, max_eq_right (neg_nonneg.mpr hn)] at hc
                linarith
              have gram_lower_of_order (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g h : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
                  (hne : a ≠ b) (hle : col χ a ≤ col χ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
                  (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) ≤ (F16.CoxeterMatrix.geometricForm M) g h := by as_aux_lemma =>
                by_cases ht : SUP1.Terminal χ b
                · have he : (P6V.lpt χ) b - h = 0 := by
                    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
                    intro d hd
                    rw [sub_pairing hirr hC hb hh hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
                  obtain ⟨i, hi⟩ := terminal_weight ht
                  rw [← sub_eq_zero.mp he, hi, hi]
                  have hle' := g_le_label hirr hC ha hg i
                  linarith
                by_cases hnear : col χ b ≤ col χ a + 1
                · have hac := compat_of_near hirr ha hb hne hle hnear
                  have hface : ({a, b} : Finset (I →₀ ℝ)) ∈ gammaC χ := by
                    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
                    constructor
                    · intro x hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl
                      · exact ha
                      · exact hb
                    · intro x hx y hy hxy
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                      rcases hx with hx | hx <;> rcases hy with hy | hy
                      · exact (hxy (hx.trans hy.symm)).elim
                      · simpa [hx, hy] using hac
                      · simpa [hx, hy] using ((F49.compat_c1 cs χ).1 a ha b hb).mp hac
                      · exact (hxy (hx.trans hy.symm)).elim
                  obtain ⟨D, hD, hsub⟩ := extend_face hface
                  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
                  rw [g_unique hirr hC hg (fun d hd => hw d hd a (hsub (by simp))),
                    g_unique hirr hC hh (fun d hd => hw d hd b (hsub (by simp))),
                    Glue.geometricForm_geometricRepresentation]
                · have hlt : col χ b < χ.order := Nat.lt_of_not_ge
                    (fun hb' => ht ((terminal_iff hirr hb).mpr hb'))
                  exact (gramBounds hirr C hC a ha b hb (by omega) (by omega) g h hg hh).1
              have gram_lower (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g h : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
                  (hne : a ≠ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
                  (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) ≤ (F16.CoxeterMatrix.geometricForm M) g h := by as_aux_lemma =>
                rcases le_total (col χ a) (col χ b) with hle | hle
                · exact gram_lower_of_order hirr hC ha hb hne hle hg hh
                · rw [Glue.geometricForm_comm ((P6V.lpt χ) a), Glue.geometricForm_comm g]
                  exact gram_lower_of_order hirr hC hb ha hne.symm hle hh hg
              have stays_on_wrong_side (hirr : IsIrreducible M)
                  {C D E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
                  {r : (I →₀ ℝ)} (hw : IsWall χ C D r) (hu : Partner χ C E 1) {b : (I →₀ ℝ)} (hb : b ∈ E)
                  (hneg : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0) : Partner χ D E 1 := by as_aux_lemma =>
                obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
                rcases HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv with he | hr
                · exact he ▸ hv
                · have hr' : IsRootReflection cs r v := by simpa using hr
                  obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
                  have hle := g_le_label hirr hD (cluster_labels hE hb) (fun a ha => hv a ha b hb) i
                  rw [root_exchange hr', Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hle
                  nlinarith [mul_neg_of_neg_of_pos hneg hi]
              have identity_partner_self (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) : Partner χ C C 1 := by as_aux_lemma =>
                obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hC
                intro b hb a ha
                have he := g_eq_label_of_mem hirr hC ha (fun d hd => hw d hd a ha)
                rw [Glue.geometricRepresentation_one_apply, ← he]
                exact hw b hb a ha
              have crossing_changes_outgoing (hirr : IsIrreducible M)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a r : (I →₀ ℝ)} (hr : IsWall χ C D r) (ha : C \ D = {a})
                  (hbN : ∀ b ∈ D \ C, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0) :
                  IsG χ D a ((P6V.lpt χ) a - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a)) • r) := by as_aux_lemma =>
                obtain ⟨b, hb, hnc⟩ := exchange_labels hC hD hr ha
                have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
                have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
                have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
                have hstay := stays_on_wrong_side hirr hD hC hD (wall_symm hC hD hr)
                  (identity_partner_self hirr hD) hb'.1 (hbN b (hb.symm ▸ Finset.mem_singleton_self b))
                obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hD hC
                rcases HXP6S3Aux.partners_across_wall hirr hC hC hr (identity_partner_self hirr hC) hw with h | h
                · exfalso
                  apply hnc
                  rcases le_total (col χ a) (col χ b) with hc | hc
                  · apply compat_of_equal_beta hirr (cluster_labels hC ha'.1) (cluster_labels hD hb'.1) hne hc
                    have hh := hw b hb'.1 a ha'.1
                    rw [h, Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
                    exact hh.symm
                  · apply ((F49.compat_c1 cs χ).1 b (cluster_labels hD hb'.1) a (cluster_labels hC ha'.1)).mp
                    apply compat_of_equal_beta hirr (cluster_labels hD hb'.1) (cluster_labels hC ha'.1) hne.symm hc
                    have hh := hstay a ha'.1 b hb'.1
                    rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
                    exact hh.symm
                · have h' : IsRootReflection cs r w := by simpa using h
                  intro d hd
                  rw [← root_exchange h']
                  exact hw d hd a ha'.1
              have negative_wall_on_fixed (hirr : IsIrreducible M)
                  {p : Finset (I →₀ ℝ) → (I →₀ ℝ)} {s : (I →₀ ℝ) → ℝ}
                  (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
                    (b ∈ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) = s b) ∧ (b ∉ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) < s b))
                  {C D E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
                  {a r : (I →₀ ℝ)} (hr : IsWall χ C D r) (ha : C \ D = {a}) (hn : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) < 0)
                  (hfix : Partner χ C E 1) :
                  ∀ b ∈ E, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) ≤ 0 := by as_aux_lemma =>
                obtain ⟨b, hb, _⟩ := exchange_labels hC hD hr ha
                obtain ⟨hbD, hbC⟩ := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
                obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr ha
                have htN : t < 0 := neg_of_mul_pos_left hta hn.le
                have htb : t * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
                  have hp : (F16.CoxeterMatrix.geometricForm M) (p C - p D) ((P6V.lpt χ) b) < 0 := by
                    rw [map_sub, LinearMap.sub_apply, (hs D hD b (cluster_labels hD hbD)).1 hbD]
                    exact sub_neg.mpr ((hs C hC b (cluster_labels hD hbD)).2 hbC)
                  simpa only [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] using hp
                have hbP : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) := pos_of_mul_neg_right htb htN.le
                have hg := crossing_changes_outgoing hirr hD hC (wall_symm hC hD hr) hb
                  (fun d hd => (Finset.mem_singleton.mp (ha ▸ hd)).symm ▸ hn)
                intro d hd
                have hdG : IsG χ C d ((P6V.lpt χ) d) := fun x hx => by
                  simpa only [Glue.geometricRepresentation_one_apply] using hfix x hx d hd
                have hdb : d ≠ b := by
                  rintro rfl
                  have he := g_unique hirr hC hdG hg
                  obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
                  have hei := congrArg (fun v : (I →₀ ℝ) => v i) he
                  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hei
                  nlinarith [mul_pos hbP hi]
                have hgL := gram_lower hirr hC (cluster_labels hE hd) (cluster_labels hD hbD) hdb hdG hg
                rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm ((P6V.lpt χ) d) r] at hgL
                exact nonpos_of_mul_nonpos_right
                  (show (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ≤ 0 by linarith only [hgL]) (by positivity)
              have upward_to_fixed (hirr : IsIrreducible M)
                  {p : Finset (I →₀ ℝ) → (I →₀ ℝ)} {s : (I →₀ ℝ) → ℝ}
                  (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
                    (b ∈ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) = s b) ∧ (b ∉ C → (F16.CoxeterMatrix.geometricForm M) (p C) ((P6V.lpt χ) b) < s b))
                  {C E : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
                  (hne : C ≠ E) (hfix : Partner χ C E 1) :
                  ∃ D ∈ clusters χ, P6LF.flipLT χ C D ∧ Partner χ D E 1 ∧
                    ∑ i, p D i < ∑ i, p C i := by as_aux_lemma =>
                have hnot : ¬ E ⊆ C := fun h => hne (Finset.eq_of_subset_of_card_le h
                  (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hE])).symm
                obtain ⟨b, hbE, hbC⟩ := Finset.not_subset.mp hnot
                obtain ⟨c, hc⟩ := cluster_expansion hirr hC ((P6V.lpt χ) b)
                have hnegs : ∃ a ∈ C, c a < 0 := by
                  by_contra! hn
                  have hl : (F16.CoxeterMatrix.geometricForm M) (p E - p C) ((P6V.lpt χ) b) ≤ 0 := by
                    rw [hc, sum_pairing]
                    apply Finset.sum_nonpos
                    intro d hd
                    apply mul_nonpos_of_nonneg_of_nonpos (hn d hd)
                    rw [map_sub, LinearMap.sub_apply, (hs C hC d (cluster_labels hC hd)).1 hd]
                    by_cases hdE : d ∈ E
                    · rw [(hs E hE d (cluster_labels hC hd)).1 hdE, sub_self]
                    · exact (sub_neg.mpr ((hs E hE d (cluster_labels hC hd)).2 hdE)).le
                  rw [map_sub, LinearMap.sub_apply, (hs E hE b (cluster_labels hE hbE)).1 hbE] at hl
                  exact (not_lt_of_ge (sub_nonpos.mp hl) ((hs C hC b (cluster_labels hE hbE)).2 hbC))
                obtain ⟨a, ha, hca⟩ := hnegs
                obtain ⟨D, hD, r, hr, hoff⟩ := wall_at_label hC ha
                have hpair := coeff_wall_pair hr hoff c ((P6V.lpt χ) b) hc
                have haP : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
                  rcases lt_or_gt_of_ne (single_wall_pair hirr hC hr hoff) with hn | hp
                  · have h := negative_wall_on_fixed hirr hs hC hD hE hr hoff hn hfix b hbE
                    rw [hpair] at h
                    exact (not_lt_of_ge h (mul_pos_of_neg_of_neg hca hn)).elim
                  · exact hp
                have hbN : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := hpair ▸ mul_neg_of_neg_of_pos hca haP
                obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr hoff
                have htP := pos_of_mul_pos_left hta haP.le
                refine ⟨D, hD, ⟨r, hr, fun d hd => (Finset.mem_singleton.mp (hoff ▸ hd)).symm ▸ haP⟩,
                  stays_on_wrong_side hirr hC hD hE hr hfix hbE hbN, ?_⟩
                have hs' : ∑ i, (p C - p D) i = ∑ i, t * r i := by
                  rw [ht]
                  simp only [Finsupp.smul_apply, smul_eq_mul]
                simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hs'
                have hpos : 0 < ∑ i, t * r i := by
                  obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
                  exact Finset.sum_pos' (fun i _ => mul_nonneg htP.le (hr.2.2.1.2 i))
                    ⟨i, Finset.mem_univ _, mul_pos htP hi⟩
                linarith
              have order (hirr : IsIrreducible M) :
                  ∀ E ∈ clusters χ, ∀ C ∈ clusters χ,
                    (∀ k ∈ Kset χ E, ∀ g : (I →₀ ℝ), IsG χ C k g → lpt χ k - g = 0) →
                      C = E ∨ Relation.TransGen
                        (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y) C E := by as_aux_lemma =>
                classical
                intro E hE C hC hK
                obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hE
                have he := partner_eq_one_of_fixed_K hirr hC hE hw hK
                rw [he] at hw
                let R := fun X Y : Finset (I →₀ ℝ) => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y
                obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
                let U := (clusters χ).filter (fun D => Relation.ReflTransGen R C D ∧ Partner χ D E 1)
                have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hC, Relation.ReflTransGen.refl, hw⟩
                obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image U (fun X => ∑ i, p X i) ⟨C, hCU⟩
                obtain ⟨hXC, hpath, hfix⟩ := Finset.mem_filter.mp hX
                have hXE : X = E := by
                  by_contra hne
                  obtain ⟨D, hD, hflip, hDfix, hlt⟩ := upward_to_fixed hirr hs hXC hE hne hfix
                  have hDU : D ∈ U := Finset.mem_filter.mpr ⟨hD, hpath.tail ⟨hXC, hD, hflip⟩, hDfix⟩
                  exact (not_lt_of_ge (hmin D hDU)) hlt
                subst X
                rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with heq | htrans
                · exact Or.inl heq.symm
                · exact Or.inr htrans
              have support_pairing (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a b g : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
                  (hg : IsG χ C a g) : (F16.CoxeterMatrix.geometricForm M) g ((P6V.lpt χ) b) ≤ beta χ a b := by as_aux_lemma =>
                by_cases ht : SUP1.Terminal χ a
                · have he : (P6V.lpt χ) a - g = 0 := by
                    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
                    intro d hd
                    rw [sub_pairing hirr hC ha hg hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
                  rw [← sub_eq_zero.mp he, supportFormula hirr a ha b hb, ite_eq_left ht, add_zero]
                let Q : F18.CoxFactor :=
                  @F18.CoxFactor.mk I inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
                let r := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a
                have hr : r ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _
                  (F44.Vert.mem_roots_of_mem_aPos cs ha)
                have hcl : HXRF.IsCluster Q C := (HXP6S3Aux.mem_clusters_iff.mp hC)
                have hcharts : HXRF.U09pAux.ClusterInterpolation Q := by
                  intro E hE f
                  have hEc : E ∈ clusters χ := HXP6S3Aux.mem_clusters_iff.mpr hE
                  have hbase := HXP6JUAux.lpt_linearIndependent_of_face hirr hE.1
                  let bas : Module.Basis E ℝ (I →₀ ℝ) :=
                    Module.Basis.mk hbase (HXP6JUAux.span_lpt_of_cluster hirr hEc).ge
                  refine ⟨bas.constr ℝ (fun d => f d), fun d hd => ?_⟩
                  change bas.constr ℝ (fun d : E => f d) ((P6V.lpt χ) d) = f d
                  rw [← show bas ⟨d, hd⟩ = (P6V.lpt χ) d from Module.Basis.mk_apply _ _ _, Module.Basis.constr_basis]
                obtain ⟨l, hl, hle⟩ := HXRF.U09pAux.supporting_forms Q (HXRF.unitProof_ConvAll Q)
                  (R := {r}) (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hr) hcharts
                  (HXRF.U09pAux.directedGalleries Q) C hcl
                have hform (d : (I →₀ ℝ)) : HXRF.U09pAux.rayCost Q {r} d = |(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)| := by
                  simp only [HXRF.U09pAux.rayCost, Finset.sum_singleton]
                  exact congrArg abs (Glue.geometricForm_comm _ _)
                have habs (v : ℝ) : 2 * max 0 (-v) + v = |v| := by
                  rcases le_total 0 v with hp | hn
                  · rw [max_eq_left (neg_nonpos.mpr hp), abs_of_nonneg hp]
                    ring
                  · rw [max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
                    ring
                let m := (2 : ℝ) • ((F16.CoxeterMatrix.geometricForm M) g - (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a)) + (F16.CoxeterMatrix.geometricForm M) r
                have hm : m = l := by
                  apply LinearMap.ext_on_range (HXP6JUAux.span_lpt_of_cluster hirr hC)
                  intro d
                  have he := hg d.val d.property
                  rw [supportFormula hirr a ha d.val (cluster_labels hC d.property),
                    ite_eq_right ht] at he
                  have hh := hl d.val d.property
                  change l ((P6V.lpt χ) d.val) = _ at hh
                  rw [hform] at hh
                  simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
                  rw [Glue.geometricForm_comm g, he, hh]
                  change 2 * ((F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) d.val) + max 0 (-(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val)) - (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) d.val)) +
                    (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val) = |(F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val)|
                  linarith [habs ((F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d.val))]
                have he := hle b hb
                change l ((P6V.lpt χ) b) ≤ _ at he
                rw [hform, ← hm] at he
                simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
                rw [supportFormula hirr a ha b hb, ite_eq_right ht]
                linarith [habs ((F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b))]
              have dominance_coefficients (hirr : IsIrreducible M)
                  {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {a g0 : (I →₀ ℝ)} (ha : a ∈ aPos cs)
                  (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0)
                  (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b) :
                  ∀ k ∈ Kset χ C0, 0 ≤ x k := by as_aux_lemma =>
                obtain ⟨E, hE, hs⟩ := extend_face hac
                have haE : a ∈ E := hs (Finset.mem_insert_self a _)
                obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
                intro k hk
                have hkE : k ∈ E := hs (Finset.mem_insert_of_mem hk)
                obtain ⟨D, hD, r, hr, hoff, hpos⟩ := K_wall χ hk
                have hneg : ∀ b ∈ D \ C0, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
                  intro b hb
                  obtain ⟨t, ht, hta⟩ := supports_diff hirr hp hC0 hD hr hoff
                  have htP := pos_of_mul_pos_left hta hpos.le
                  obtain ⟨hbD, hbC0⟩ := Finset.mem_sdiff.mp hb
                  have hlt : (F16.CoxeterMatrix.geometricForm M) (p C0 - p D) ((P6V.lpt χ) b) < 0 := by
                    rw [map_sub, LinearMap.sub_apply, (hp D hD b (cluster_labels hD hbD)).1 hbD]
                    exact sub_neg.mpr ((hp C0 hC0 b (cluster_labels hD hbD)).2 hbC0)
                  rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
                  exact neg_of_mul_neg_right hlt htP.le
                have hmove := crossing_changes_outgoing hirr hC0 hD hr hoff hneg
                obtain ⟨u, v, hu, hv, he⟩ := across_for_face hirr hC0 hD hE hr
                have hkC0 := (Finset.mem_filter.mp hk).1
                have huK := g_eq_label_of_mem hirr hC0 hkC0 (fun b hb => hu b hb k hkE)
                have hne : (P6V.lpt χ) k - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k)) • r ≠ (P6V.lpt χ) k := by
                  intro h
                  rw [sub_eq_self] at h
                  exact (smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hpos)) (Glue.root_ne_zero cs hr.2.2.1.1)) h
                have href := he.resolve_left (fun h =>
                  hne ((g_unique hirr hD hmove (fun b hb => hv b hb k hkE)).trans
                    ((congrArg (fun w => F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) k)) h).trans huK)))
                have haU := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haE)
                have hb := support_pairing hirr hD ha (cluster_labels hC0 hkC0) (fun b hb => hv b hb a haE)
                rw [← hg0 k hkC0, href, ← haU] at hb
                simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                  Glue.geometricForm_comm ((P6V.lpt χ) k) g0] at hb
                have hgr : 0 ≤ (F16.CoxeterMatrix.geometricForm M) r g0 := by
                  exact nonneg_of_mul_nonneg_right
                    (nonneg_of_mul_nonneg_left
                      (show (2 : ℝ) * (F16.CoxeterMatrix.geometricForm M) r g0 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) ≥ 0 by linarith only [hb]) hpos)
                    (by norm_num)
                rw [coeff_wall_pair hr hoff x g0 hx] at hgr
                exact nonneg_of_mul_nonneg_left hgr hpos
              have mono_g_flip (hirr : IsIrreducible M)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
                  (hflip : P6LF.flipLT χ C D) {a g g' : (I →₀ ℝ)} (ha : a ∈ aPos cs)
                  (hg : IsG χ C a g) (hg' : IsG χ D a g') (i : I) : g' i ≤ g i := by as_aux_lemma =>
                obtain ⟨r, hr, hpos⟩ := hflip
                have hcard := Finset.card_sdiff_add_card_inter C D
                have hcard' := hr.2.1
                obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
                have hmem : b ∈ C \ D := hb.symm ▸ Finset.mem_singleton_self b
                have hbC := (Finset.mem_sdiff.mp hmem).1
                obtain ⟨E, hE, hEa⟩ := extend_face (F44.Vert.singleton_mem_gammaC cs χ ha)
                have haE := hEa (Finset.mem_singleton_self a)
                obtain ⟨u, w, hu, hw, h⟩ := across_for_face hirr hC hD hE hr
                have h1 := g_unique hirr hC hg (fun d hd => hu d hd a haE)
                have h2 := g_unique hirr hD hg' (fun d hd => hw d hd a haE)
                rcases h with hw | hw
                · rw [h1, h2, hw]
                · have hmove : g' = g - (2 * (F16.CoxeterMatrix.geometricForm M) r g) • r := by
                    rw [h1, h2, hw]
                  have hle := support_pairing hirr hD ha (cluster_labels hC hbC) hg'
                  rw [hmove, ← hg b hbC] at hle
                  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                    Glue.geometricForm_comm ((P6V.lpt χ) b) g] at hle
                  have hnonneg := nonneg_of_mul_nonneg_left
                    (show 0 ≤ (2 * (F16.CoxeterMatrix.geometricForm M) r g) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) by linarith only [hle]) (hpos b hmem)
                  rw [hmove, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
                  exact sub_le_self _ (mul_nonneg hnonneg (hr.2.2.1.2 i))
              have mono_g_order (hirr : IsIrreducible M)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ)
                  (h : Relation.ReflTransGen
                    (fun X Y => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y) C D)
                  {a : (I →₀ ℝ)} (ha : a ∈ aPos cs) {g : (I →₀ ℝ)} (hg : IsG χ C a g) :
                  ∀ {g' : (I →₀ ℝ)}, IsG χ D a g' → ∀ i : I, g' i ≤ g i := by as_aux_lemma =>
                induction h with
                | refl =>
                    intro g' hg' i
                    rw [g_unique hirr hC hg' hg]
                | tail _ hs ih =>
                    intro g' hg' i
                    obtain ⟨u, hu⟩ := exists_g hirr hs.1 ha
                    exact (mono_g_flip hirr hs.1 hs.2.1 hs.2.2 ha hu hg' i).trans (ih hu i)
              have dominance_across_flip (hirr : IsIrreducible M)
                  {C0 C : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hC : C ∈ clusters χ)
                  (hflip : P6LF.flipLT χ C0 C) {a g0 g : (I →₀ ℝ)}
                  (hac : insert a (Kset χ C0) ∈ gammaC χ) (hg0 : IsG χ C0 a g0) (hg : IsG χ C a g)
                  (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b) (h : (I →₀ ℝ) → (I →₀ ℝ))
                  (hh : ∀ b ∈ Kset χ C0, IsG χ C b (h b)) (i : I) :
                  g0 i - g i = ∑ b ∈ Kset χ C0, x b * ((P6V.lpt χ) b i - h b i) := by as_aux_lemma =>
                obtain ⟨r, hr, hpos⟩ := hflip
                have hcard := Finset.card_sdiff_add_card_inter C0 C
                have hcard' := hr.2.1
                obtain ⟨k, hoff⟩ := Finset.card_eq_one.mp (show (C0 \ C).card = 1 by omega)
                have hkoff : k ∈ C0 \ C := hoff.symm ▸ Finset.mem_singleton_self k
                obtain ⟨hk0, hkC⟩ := Finset.mem_sdiff.mp hkoff
                have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk0, C, hC, r, hr, hkC, hpos k hkoff⟩
                obtain ⟨D, hD, hsub⟩ := extend_face hac
                have haD := hsub (Finset.mem_insert_self a _)
                obtain ⟨u, v, hu, hv, hw⟩ := across_for_face hirr hC0 hC hD hr
                have h0 := g_unique hirr hC0 hg0 (fun d hd => hu d hd a haD)
                have h1 := g_unique hirr hC hg (fun d hd => hv d hd a haD)
                have hterm : ∑ b ∈ Kset χ C0, x b * ((P6V.lpt χ) b i - h b i) = x k * ((P6V.lpt χ) k i - h k i) := by
                  apply Finset.sum_eq_single_of_mem k hkK
                  intro b hb hbk
                  have hb0 := (Finset.mem_filter.mp hb).1
                  have hbC : b ∈ C := by
                    by_contra hn
                    exact hbk (Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hb0, hn⟩))
                  rw [g_eq_label_of_mem hirr hC hbC (hh b hb), sub_self, mul_zero]
                rw [hterm]
                have hkD := hsub (Finset.mem_insert_of_mem hkK)
                have hkU := g_eq_label_of_mem hirr hC0 hk0 (fun d hd => hu d hd k hkD)
                have hkV := g_unique hirr hC (hh k hkK) (fun d hd => hv d hd k hkD)
                rcases hw with he | he
                · rw [h0, h1, he, hkV, he, hkU, sub_self, sub_self, mul_zero]
                · have hga : g = g0 - (2 * (F16.CoxeterMatrix.geometricForm M) r g0) • r := by rw [h1, he, ← h0]
                  have hgk : h k = (P6V.lpt χ) k - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k)) • r := by rw [hkV, he, hkU]
                  have hcoef := coeff_wall_pair hr hoff x g0 hx
                  rw [hga, hgk, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
                    smul_eq_mul, smul_eq_mul, hcoef]
                  ring
              have incoming_strict (hirr : IsIrreducible M)
                  {X D : Finset (I →₀ ℝ)} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
                  {v : W} (hv : Partner χ X D v) {y : (I →₀ ℝ)} {i : I}
                  (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
                    ∀ w : W, Partner χ E D w → F16.CoxeterSystem.geometricRepresentation cs v y i < F16.CoxeterSystem.geometricRepresentation cs w y i)
                  {E : Finset (I →₀ ℝ)} (hE : E ∈ clusters χ) {r : (I →₀ ℝ)} (hr : IsWall χ E X r)
                  (hpos : ∀ b ∈ E \ X, 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b)) :
                  0 < r i ∧ (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) < 0 ∧ ∀ b ∈ D, (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) ≤ 0 := by as_aux_lemma =>
                obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hE hD
                have hlt := hstrict E hE ⟨r, hr, hpos⟩ w hw
                have hne : w ≠ v := by rintro rfl; exact lt_irrefl _ hlt
                have hrw := (HXP6S3Aux.partners_across_wall hirr hX hD
                  (wall_symm hE hX hr) hv hw).resolve_left hne
                have href (z : (I →₀ ℝ)) : F16.CoxeterSystem.geometricRepresentation cs w z = F16.CoxeterSystem.geometricRepresentation cs v z - (2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v z)) • r := by
                  have h := root_exchange hrw (F16.CoxeterSystem.geometricRepresentation cs v z)
                  rwa [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply] at h
                rw [href, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hlt
                have hi : 0 < r i := lt_of_le_of_ne (hr.2.2.1.2 i) (by intro e; rw [← e, mul_zero, sub_zero] at hlt; exact lt_irrefl _ hlt)
                have hneg : 2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) < 0 := neg_of_mul_neg_left (by linarith only [hlt] :
                  2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v y) * r i < 0) hi.le
                refine ⟨hi, by linarith only [hneg], ?_⟩
                intro b hb
                have hc := Finset.card_sdiff_add_card_inter E X
                have hn := hr.2.1
                obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ X).card = 1 by omega)
                have hm : d ∈ E \ X := hd.symm ▸ Finset.mem_singleton_self d
                have hdE := (Finset.mem_sdiff.mp hm).1
                have ht := support_pairing hirr hX (cluster_labels hD hb)
                  (cluster_labels hE hdE) (fun z hz => hv z hz b hb)
                rw [← hw d hdE b hb, href, map_sub, map_smul, smul_eq_mul,
                  Glue.geometricForm_comm ((P6V.lpt χ) d) r, Glue.geometricForm_comm ((P6V.lpt χ) d)] at ht
                have hnp : 2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) ≤ 0 :=
                  nonpos_of_mul_nonpos_left (by linarith only [ht] :
                    2 * (F16.CoxeterMatrix.geometricForm M) r (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) b)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ≤ 0) (hpos d hm)
                linarith only [hnp]
              have drop_witness (hirr : IsIrreducible M)
                  {C X : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hX : X ∈ clusters χ)
                  {a g g' : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hg : IsG χ C a g) (hg' : IsG χ X a g')
                  {i : I} (hlt : g' i < g i) :
                  ∃ b ∈ X, b ∉ Kset χ X ∧ (F16.CoxeterMatrix.geometricForm M) g ((P6V.lpt χ) b) < beta χ a b ∧
                    ∃ E ∈ clusters χ, ∃ r : (I →₀ ℝ), IsWall χ E X r ∧ X \ E = {b} ∧
                      (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 ∧ (∀ c ∈ E \ X, 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) c)) ∧ 0 < r i := by as_aux_lemma =>
                obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
                obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
                have hd : 0 < ∑ b ∈ X, c b * (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) := by
                  rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
                  exact sub_pos.mpr hlt
                obtain ⟨b, hb, hp⟩ : ∃ b ∈ X, 0 < c b * (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) := by
                  by_contra! hn
                  exact not_lt_of_ge (Finset.sum_nonpos hn) hd
                have hle : (F16.CoxeterMatrix.geometricForm M) (g - g') ((P6V.lpt χ) b) ≤ 0 := by
                  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb]
                  exact sub_nonpos.mpr (support_pairing hirr hC ha (cluster_labels hX hb) hg)
                have hneg := neg_of_mul_pos_left hp hle
                have hbk : b ∉ Kset χ X := by
                  intro h
                  obtain ⟨E, _, r, hr, hoff, hpos⟩ := K_wall χ h
                  have hpair := coeff_wall_pair hr hoff c (ω i) hc
                  rw [F44.Orth.form_weight hω] at hpair
                  have hi := hr.2.2.1.2 i
                  rw [hpair] at hi
                  exact (not_lt_of_ge hi) (mul_neg_of_neg_of_pos hneg hpos)
                have hn := neg_of_mul_pos_right hp hneg.le
                rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g', hg' b hb] at hn
                obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
                have hpair := coeff_wall_pair (wall_symm hE hX hr) hoff c (ω i) hc
                rw [F44.Orth.form_weight hω] at hpair
                refine ⟨b, hb, hbk, sub_neg.mp hn, E, hE, r, hr, hoff, hrb, he, ?_⟩
                rw [hpair]
                exact mul_pos_of_neg_of_neg hneg hrb
              have strict_coefficients (hirr : IsIrreducible M)
                  {X D : Finset (I →₀ ℝ)} (hX : X ∈ clusters χ) (hD : D ∈ clusters χ)
                  {v : W} (hv : Partner χ X D v) {y : (I →₀ ℝ)} {i : I}
                  (hstrict : ∀ E ∈ clusters χ, P6LF.flipLT χ E X →
                    ∀ w : W, Partner χ E D w → F16.CoxeterSystem.geometricRepresentation cs v y i < F16.CoxeterSystem.geometricRepresentation cs w y i)
                  (c : (I →₀ ℝ) → ℝ) (hc : F16.CoxeterSystem.geometricRepresentation cs v y = ∑ b ∈ X, c b • (P6V.lpt χ) b) :
                  ∀ b ∈ X, b ∉ Kset χ X → 0 < c b := by as_aux_lemma =>
                intro b hb hbk
                obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hX hb hbk
                have hn := (incoming_strict hirr hX hD hv hstrict hE hr he).2.1
                rw [coeff_wall_pair (wall_symm hE hX hr) hoff c _ hc] at hn
                exact pos_of_mul_neg_left hn hrb.le
              have residual_formula (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {a g0 : (I →₀ ℝ)}
                  (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
                  {u : W} (hu : Partner χ C0 D u) (x : (I →₀ ℝ) → ℝ) :
                  F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) =
                    g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k := by as_aux_lemma =>
                have ha := g_unique hirr hC0 hg0 (fun b hb => hu b hb a haD)
                rw [map_sub, ← ha, map_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro k hk
                rw [map_smul, g_eq_label_of_mem hirr hC0 (Finset.mem_filter.mp hk).1
                  (fun b hb => hu b hb k (hkD hk))]
              have residual_for_fixed (hirr : IsIrreducible M)
                  {C0 D X : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hX : X ∈ clusters χ)
                  {a : (I →₀ ℝ)} (ha : a ∈ aPos cs) (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D)
                  {u v : W} (hu : Partner χ C0 D u) (hv : Partner χ X D v)
                  (hf : ∀ k ∈ Kset χ C0, F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) = (P6V.lpt χ) k)
                  (x : (I →₀ ℝ) → ℝ) (i : I) :
                  F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i ≤
                    F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i := by as_aux_lemma =>
                have hfix : ∀ k ∈ Kset χ C0, ∀ g : (I →₀ ℝ), IsG χ X k g → (P6V.lpt χ) k - g = 0 := by
                  intro k hk g hg
                  rw [g_unique hirr hX hg (fun b hb => hv b hb k (hkD hk)), hf k hk, sub_self]
                have hpath : Relation.ReflTransGen (fun A Z =>
                    A ∈ clusters χ ∧ Z ∈ clusters χ ∧ P6LF.flipLT χ A Z) X C0 := by
                  classical
                  rcases order hirr C0 hC0 X hX hfix with h | h
                  · exact h ▸ Relation.ReflTransGen.refl
                  · exact h.to_reflTransGen
                have h1 : IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs u ((P6V.lpt χ) a)) := fun b hb => hu b hb a haD
                have h2 : IsG χ X a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) := fun b hb => hv b hb a haD
                have hs : F16.CoxeterSystem.geometricRepresentation cs v (∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) = ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k := by
                  rw [map_sum]
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [map_smul, hf k hk]
                rw [residual_formula hirr hC0 haD hkD h1 hu x, map_sub, hs,
                  Finsupp.sub_apply, Finsupp.sub_apply]
                exact sub_le_sub (mono_g_order hirr hX hpath ha h2 h1 i) le_rfl
              have base_moves (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0)
                  (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
                  (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) : g0 ≠ (P6V.lpt χ) a := by as_aux_lemma =>
                intro hfix
                rw [hfix] at hg0 hx
                have ha := cluster_labels hD haD
                obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
                have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) (p D - p C0) ((P6V.lpt χ) a) := by
                  rw [map_sub, LinearMap.sub_apply, (hp D hD a ha).1 haD]
                  exact sub_pos.mpr ((hp C0 hC0 a ha).2 hnot)
                rw [hx, sum_pairing] at hpos
                apply not_le_of_gt hpos
                apply Finset.sum_nonpos
                intro b hb
                have hbP := cluster_labels hC0 hb
                have hneg : (F16.CoxeterMatrix.geometricForm M) (p D - p C0) ((P6V.lpt χ) b) ≤ 0 := by
                  rw [map_sub, LinearMap.sub_apply, (hp C0 hC0 b hbP).1 hb]
                  apply sub_nonpos.mpr
                  by_cases hbD : b ∈ D
                  · exact ((hp D hD b hbP).1 hbD).le
                  · exact ((hp D hD b hbP).2 hbD).le
                apply mul_nonpos_of_nonneg_of_nonpos _ hneg
                by_cases hbK : b ∈ Kset χ C0
                · exact hcoeff b hbK
                obtain ⟨E, hE, r, hr, hoff, hrb, he⟩ := incoming_at_nonK hirr hC0 hb hbK
                have hc := Finset.card_sdiff_add_card_inter E C0
                have hn := hr.2.1
                obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (E \ C0).card = 1 by omega)
                have hm : d ∈ E \ C0 := hd.symm ▸ Finset.mem_singleton_self d
                have hdE := (Finset.mem_sdiff.mp hm).1
                have hdpos := he d hm
                have hgD := crossing_changes_outgoing hirr hE hC0 hr hd
                  (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
                have hne : a ≠ d := by
                  rintro rfl
                  have heq := (g_unique hirr hC0 hgD hg0)
                  rw [sub_eq_self] at heq
                  exact smul_ne_zero (ne_of_gt (mul_pos (by norm_num) hdpos))
                    (Glue.root_ne_zero cs hr.2.2.1.1) heq
                have hgram := gram_lower hirr hC0 ha (cluster_labels hE hdE) hne hg0 hgD
                rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm ((P6V.lpt χ) a) r] at hgram
                have hnonpos : (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 := nonpos_of_mul_nonpos_right
                  (show (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 by linarith only [hgram]) (by positivity)
                rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hnonpos
                exact le_of_not_gt fun h => not_lt_of_ge hnonpos (mul_pos_of_neg_of_neg h hrb)
              have base_drop (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0)
                  (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
                  (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) :
                  ∃ j : I, g0 j < (P6V.lpt χ) a j := by as_aux_lemma =>
                by_contra! hn
                apply base_moves hirr hC0 hD haD hnot hg0 x hx hcoeff
                exact Finsupp.ext fun j => le_antisymm
                  (g_le_label hirr hC0 (cluster_labels hD haD) hg0 j) (hn j)
              have earlier_label (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
                  (hg0 : IsG χ C0 a g0) (hnt : ¬ SUP1.Terminal χ a) {i : I}
                  (hpart : (P6V.lpt χ) (Rphi χ a) i < g0 i) :
                  ∃ k ∈ Kset χ C0, col χ k < col χ a ∧ 0 < (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) ∧
                    ∃ E ∈ clusters χ, ∃ r : (I →₀ ℝ), IsWall χ C0 E r ∧ C0 \ E = {k} ∧ 0 < r i := by as_aux_lemma =>
                have ha := cluster_labels hD haD
                obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
                have hlt : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
                have heq : (P6V.lpt χ) (Rphi χ a) = (P6V.lpt χ) a - F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
                  have hdiff := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) (F44.Bridge.xv_sub cs χ a)
                  rw [map_sub] at hdiff
                  simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ (F72.Rot.levelsL1_of cs hirr χ)
                    (by omega) hal, F44.Orth.xv_cox]
                  rw [← hdiff]
                  abel
                have hform (b : (I →₀ ℝ)) (hb : b ∈ C0) :
                    (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) b) =
                      max 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) := by
                  have hsub := sub_pairing hirr hC0 ha hg0 hb
                  rw [ite_eq_right hnt, map_sub, LinearMap.sub_apply] at hsub
                  rw [heq, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
                  rcases le_total 0 ((F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a) ((P6V.lpt χ) b)) with hp | hp
                  · rw [min_eq_left hp] at hsub
                    rw [max_eq_right hp]
                    linarith only [hsub]
                  · rw [min_eq_right hp] at hsub
                    rw [max_eq_left hp]
                    linarith only [hsub]
                obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
                obtain ⟨c, hc⟩ := cluster_expansion hirr hC0 (ω i)
                have hpos : 0 < ∑ b ∈ C0, c b * (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) b) := by
                  rw [← sum_pairing, ← hc, F44.Orth.form_weight hω, Finsupp.sub_apply]
                  exact sub_pos.mpr hpart
                obtain ⟨k, hk, hp⟩ : ∃ k ∈ C0, 0 < c k * (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) := by
                  by_contra! hn
                  exact not_lt_of_ge (Finset.sum_nonpos hn) hpos
                have hck := pos_of_mul_pos_left hp (show 0 ≤ (F16.CoxeterMatrix.geometricForm M) (g0 - (P6V.lpt χ) (Rphi χ a)) ((P6V.lpt χ) k) by
                  rw [hform k hk]; exact le_max_left _ _)
                have hkp := pos_of_mul_pos_right hp hck.le
                obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hC0 hk
                have hpair := coeff_wall_pair hr hoff c (ω i) hc
                rw [F44.Orth.form_weight hω] at hpair
                have hrk : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) := by
                  apply lt_of_le_of_ne _ (single_wall_pair hirr hC0 hr hoff).symm
                  exact nonneg_of_mul_nonneg_right (hpair ▸ hr.2.2.1.2 i) hck
                have hkK : k ∈ Kset χ C0 := Finset.mem_filter.mpr ⟨hk, E, hE, r, hr,
                  (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self k)).2, hrk⟩
                refine ⟨k, hkK, ?_, hkp, E, hE, r, hr, hoff, by rw [hpair]; exact mul_pos hck hrk⟩
                by_contra! hn
                have haK := ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2
                  a haD k (hkD hkK) (fun he => hnot (he.symm ▸ hk))
                rw [hform k hk, zero_pairing_for_compat hirr ha (cluster_labels hC0 hk) hn haK, max_self] at hkp
                exact lt_irrefl _ hkp
              have later_label (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a g0 : (I →₀ ℝ)} (haD : a ∈ D) (hg0 : IsG χ C0 a g0)
                  {j : I} (hj : g0 j < (P6V.lpt χ) a j) :
                  ∃ b ∈ C0, b ∉ Kset χ C0 ∧ col χ a + 2 ≤ col χ b ∧ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) < beta χ a b := by as_aux_lemma =>
                have hself : IsG χ D a ((P6V.lpt χ) a) := fun d hd => by
                  simpa only [Glue.geometricRepresentation_one_apply] using
                    identity_partner_self hirr hD d hd a haD
                obtain ⟨b, hb, hbk, hlt, _⟩ := drop_witness hirr hD hC0 (cluster_labels hD haD) hself hg0 hj
                refine ⟨b, hb, hbk, ?_, hlt⟩
                by_contra hn
                rw [beta, ite_eq_right hn] at hlt
                exact lt_irrefl _ hlt
              have single_terminal (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a b g0 : (I →₀ ℝ)} (haD : a ∈ D) (hnot : a ∉ C0) (hkD : Kset χ C0 ⊆ D)
                  (hb : b ∈ C0) (hbk : b ∉ Kset χ C0) (ht : SUP1.Terminal χ b)
                  (hone : ∀ z ∈ C0, z ∉ Kset χ C0 → z = b)
                  (hg0 : IsG χ C0 a g0) (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ z ∈ C0, x z • (P6V.lpt χ) z)
                  {s : (I →₀ ℝ)} (hs : s ∈ positiveRoots cs) :
                  (F16.CoxeterMatrix.geometricForm M) s (g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) ≤ 0 := by as_aux_lemma =>
                classical
                have hsub : C0 ⊆ insert b (Kset χ C0) := by
                  intro z hz
                  by_cases hk : z ∈ Kset χ C0
                  · exact Finset.mem_insert_of_mem hk
                  · exact Finset.mem_insert.mpr (Or.inl (hone z hz hk))
                have heq : C0 = insert b (Kset χ C0) :=
                  Finset.Subset.antisymm hsub (Finset.insert_subset hb (Finset.filter_subset _ _))
                have hbD : b ∉ D := by
                  intro h
                  have hle : C0 ⊆ D := Finset.Subset.trans hsub (Finset.insert_subset h hkD)
                  have he : C0 = D := Finset.eq_of_subset_of_card_le hle
                    (by rw [HXP6S3Aux.card_of_mem_clusters hD, HXP6S3Aux.card_of_mem_clusters hC0])
                  exact hnot (he.symm ▸ haD)
                have hoff : C0 \ D = {b} := by
                  ext z
                  rw [Finset.mem_sdiff, Finset.mem_singleton]
                  exact ⟨fun h => hone z h.1 (fun hk => h.2 (hkD hk)), fun h => h.symm ▸ And.intro hb hbD⟩
                have hc := Finset.card_sdiff_add_card_inter C0 D
                rw [hoff, Finset.card_singleton, add_comm] at hc
                obtain ⟨E, hE, r, hr, hbE, hrb, _⟩ := incoming_at_nonK hirr hC0 hb hbk
                have hw : IsWall χ C0 D r := by
                  refine ⟨fun h => hbD (h ▸ hb), hc, hr.2.2.1, ?_⟩
                  intro z hz
                  obtain ⟨hz0, hzD⟩ := Finset.mem_inter.mp hz
                  have hzE : z ∈ E := by
                    by_contra hn
                    have he : z = b := Finset.mem_singleton.mp (hbE ▸ Finset.mem_sdiff.mpr ⟨hz0, hn⟩)
                    exact hbD (he ▸ hzD)
                  exact hr.2.2.2 z (Finset.mem_inter.mpr ⟨hzE, hz0⟩)
                have hcard := Finset.card_sdiff_add_card_inter D C0
                rw [Finset.inter_comm, HXP6S3Aux.card_of_mem_clusters hD] at hcard
                rw [HXP6S3Aux.card_of_mem_clusters hC0] at hc
                obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (D \ C0).card = 1 by omega)
                have had : a = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨haD, hnot⟩)
                subst d
                have hga := crossing_changes_outgoing hirr hD hC0 (wall_symm hC0 hD hw) hd
                  (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
                have hm := g_unique hirr hC0 hg0 hga
                have hpair := coeff_wall_pair hw hoff x g0 hx
                have hpos : 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
                  apply lt_of_le_of_ne _ (single_wall_pair hirr hD (wall_symm hC0 hD hw) hd).symm
                  obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
                  have h := g_le_label hirr hC0 (cluster_labels hD haD) hga i
                  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h
                  have hh := nonneg_of_mul_nonneg_left
                    (show 0 ≤ 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) * r i by linarith only [h]) hi
                  linarith only [hh]
                have hrev : (F16.CoxeterMatrix.geometricForm M) r g0 = - (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) := by
                  obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
                  have hnorm : (F16.CoxeterMatrix.geometricForm M) g0 g0 = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) a) := by
                    rw [g_unique hirr hC0 hg0 (fun z hz => hu z hz a haD), Glue.geometricForm_geometricRepresentation]
                  have he : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a - g0) ((P6V.lpt χ) a + g0) = 0 := by
                    simp only [map_sub, LinearMap.sub_apply, map_add, hnorm, Glue.geometricForm_comm g0 ((P6V.lpt χ) a)]
                    ring
                  have hdiff : (P6V.lpt χ) a - g0 = (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a)) • r := by rw [hm, sub_sub_cancel]
                  rw [hdiff, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add] at he
                  have hz := (mul_eq_zero.mp he).resolve_left (ne_of_gt (mul_pos (by norm_num) hpos))
                  linarith only [hz]
                have hxb : 0 ≤ x b := by
                  rw [hrev] at hpair
                  exact (pos_of_mul_neg_left (show x b * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 by linarith only [hpair, hpos]) hrb.le).le
                rw [heq, Finset.sum_insert hbk] at hx
                rw [hx, add_sub_cancel_right, map_smul, smul_eq_mul]
                obtain ⟨i, hi⟩ := terminal_weight ht
                rw [hi]
                exact mul_nonpos_of_nonneg_of_nonpos hxb (neg_nonpos.mpr (div_nonneg (hs.2 i) (by norm_num)))
              have lower_bound_by_rotation (hirr : IsIrreducible M)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {a g : (I →₀ ℝ)} (ha : a ∈ aPos cs)
                  (hg : IsG χ C a g) (hnt : ¬ SUP1.Terminal χ a) (i : I) :
                  (P6V.lpt χ) (Rphi χ a) i ≤ g i := by as_aux_lemma =>
                have h := (coordinateBounds hirr C hC a ha
                  (fun hw => hnt (Or.inl hw)) (fun hb => hnt (Or.inr hb)) g hg i).2
                simp only [Finsupp.sub_apply] at h
                linarith only [h]
              have residual_comparison (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {a g0 : (I →₀ ℝ)} (ha : a ∈ aPos cs) (hnot : a ∉ C0)
                  (haD : a ∈ D) (hkD : Kset χ C0 ⊆ D) (hg0 : IsG χ C0 a g0)
                  (x : (I →₀ ℝ) → ℝ) (hx : g0 = ∑ b ∈ C0, x b • (P6V.lpt χ) b)
                  (hcoeff : ∀ k ∈ Kset χ C0, 0 ≤ x k) (i : I)
                  {C : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) {w : W} (hw : Partner χ C D w) :
                  (g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i ≤
                    F16.CoxeterSystem.geometricRepresentation cs w ((P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k) i := by as_aux_lemma =>
                classical
                let y := (P6V.lpt χ) a - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k
                let p := g0 - ∑ k ∈ Kset χ C0, x k • (P6V.lpt χ) k
                obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC0 hD
                have hu0 : F16.CoxeterSystem.geometricRepresentation cs u y = p := residual_formula hirr hC0 haD hkD hg0 hu x
                obtain ⟨X, hX, v, hv, hmin, hstrict⟩ := earliest_minimum hirr hD y i
                apply le_trans _ (hmin C hC w hw)
                change p i ≤ F16.CoxeterSystem.geometricRepresentation cs v y i
                have hgX : IsG χ X a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) := fun b hb => hv b hb a haD
                have hsum : ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i ≤ ∑ k ∈ Kset χ C0, x k * (P6V.lpt χ) k i := by
                  apply Finset.sum_le_sum
                  intro k hk
                  exact mul_le_mul_of_nonneg_left (g_le_label hirr hX
                    (cluster_labels hD (hkD hk)) (fun b hb => hv b hb k (hkD hk)) i) (hcoeff k hk)
                by_cases hdrop : F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) i < g0 i
                · have hnt : ¬ SUP1.Terminal χ a := by
                    intro hterm
                    have hzero : (P6V.lpt χ) a - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) = 0 := by
                      apply HXP6S3Aux.eq_of_cluster_pairings hirr hX
                      intro b hb
                      rw [sub_pairing hirr hX ha hgX hb, ite_eq_left hterm, map_zero, LinearMap.zero_apply]
                    have hle := g_le_label hirr hC0 ha hg0 i
                    rw [sub_eq_zero.mp hzero] at hle
                    exact not_lt_of_ge hle hdrop
                  have hA : col χ a < χ.order := Nat.lt_of_not_ge ((terminal_iff hirr ha).not.mp hnt)
                  let T := χ.prod false * χ.prod true
                  let R := fun z : (I →₀ ℝ) => (P6V.lpt χ) z - F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z)
                  let Q := fun z g : (I →₀ ℝ) => g - F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z)
                  let early := fun z : (I →₀ ℝ) => col χ z ≤ col χ a
                  have rot (z : (I →₀ ℝ)) (hz : z ∈ aPos cs) (ht : col χ z < χ.order) :
                      (P6V.lpt χ) (Rphi χ z) = F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z) ∧ R z = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) z := by
                    obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
                    have e : (P6V.lpt χ) (Rphi χ z) = F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) z) := by
                      simp only [lpt, T, F48.Levels.Rphi_eq_of_mem_lev cs χ
                        (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox cs χ,
                        ← Glue.geometricRepresentation_mul_apply, mul_assoc]
                    refine ⟨e, ?_⟩
                    have h := congrArg (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)) (F44.Bridge.xv_sub cs χ z)
                    rw [map_sub] at h
                    dsimp only [R]
                    rw [← e]
                    simp only [lpt, F48.Levels.Rphi_eq_of_mem_lev cs χ
                      (F72.Rot.levelsL1_of cs hirr χ) (by omega) hl, F44.Orth.xv_cox]
                    exact h
                  have rsign (z b : (I →₀ ℝ)) (hz : z ∈ aPos cs) (hb : b ∈ aPos cs) (ht : col χ z < χ.order) :
                      (col χ b ≤ col χ z → 0 ≤ (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b)) ∧
                      (col χ z < col χ b → (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b) ≤ 0) := by
                    obtain ⟨_, hl⟩ := column_data (χ := χ) hirr hz
                    obtain ⟨hp, hbl⟩ := column_data (χ := χ) hirr hb
                    rw [(rot z hz ht).2, lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm z]
                    obtain ⟨hn, hp'⟩ := HXSUP1Aux.pairing_sign hirr hl hbl ht hp
                    exact ⟨fun h => hn (by omega), fun h => hp' (by omega)⟩
                  have qtest {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {z g : (I →₀ ℝ)}
                      (hz : z ∈ aPos cs) (ht : col χ z < χ.order) (hg : IsG χ Y z g)
                      (b : (I →₀ ℝ)) (hb : b ∈ Y) :
                      (F16.CoxeterMatrix.geometricForm M) (Q z g) ((P6V.lpt χ) b) = if col χ b ≤ col χ z then (F16.CoxeterMatrix.geometricForm M) (R z) ((P6V.lpt χ) b) else 0 := by
                    have hs := sub_pairing hirr hY hz hg hb
                    have hn : ¬ SUP1.Terminal χ z := fun h => ht.not_ge ((terminal_iff hirr hz).mp h)
                    rw [ite_eq_right hn, ← (rot z hz ht).2] at hs
                    have he : Q z g = R z - ((P6V.lpt χ) z - g) := by unfold Q R; abel
                    rw [he, map_sub, LinearMap.sub_apply, hs]
                    obtain ⟨hp, hm⟩ := rsign z b hz (cluster_labels hY hb) ht
                    split_ifs with h
                    · rw [min_eq_left (hp h), sub_zero]
                    · rw [min_eq_right (hm (by omega)), sub_self]
                  have orth {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {b z : (I →₀ ℝ)}
                      (hb : b ∈ Y) (hz : z ∈ Y) (he : early b) (hl : ¬ early z) :
                      (F16.CoxeterMatrix.geometricForm M) (R b) ((P6V.lpt χ) z) = 0 := by
                    unfold early at he hl
                    rw [(rot b (cluster_labels hY hb) (by omega)).2]
                    apply zero_pairing_for_compat hirr (cluster_labels hY hb) (cluster_labels hY hz) (by omega)
                    exact ((F16.CpfApi.mem_gammaC_iff χ Y).mp (HXP6S3Aux.mem_clusters_iff.mp hY).1).2
                      b hb z hz (by intro h; subst z; omega)
                  have decomp {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) (g : (I →₀ ℝ)) (hg : IsG χ Y a g)
                      (c : (I →₀ ℝ) → ℝ) (hc : g = ∑ z ∈ Y, c z • (P6V.lpt χ) z) :
                      Q a g = ∑ z ∈ Y.filter early, c z • R z ∧
                      ∀ d : (I →₀ ℝ), (∀ z ∈ Y, ¬ early z → (F16.CoxeterMatrix.geometricForm M) (R d) ((P6V.lpt χ) z) = 0) →
                        (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) g = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) ((P6V.lpt χ) a) := by
                    let A := ∑ z ∈ Y.filter early, c z • (P6V.lpt χ) z
                    let U := ∑ z ∈ Y.filter (fun z => ¬ early z), c z • (P6V.lpt χ) z
                    have hgu : g = A + U := hc.trans (Finset.sum_filter_add_sum_filter_not Y early _).symm
                    have hua (d : (I →₀ ℝ)) (hd : ∀ z ∈ Y, ¬ early z → (F16.CoxeterMatrix.geometricForm M) (R d) ((P6V.lpt χ) z) = 0) :
                        (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) d)) U = (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) U := by
                      apply sub_eq_zero.mp
                      rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
                      change (F16.CoxeterMatrix.geometricForm M) (-(R d)) U = 0
                      rw [map_neg, LinearMap.neg_apply]
                      unfold U
                      rw [sum_pairing]
                      simp only [neg_eq_zero]
                      exact Finset.sum_eq_zero fun z hz => by
                        rw [hd z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2, mul_zero]
                    have hAU : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T A) U = (F16.CoxeterMatrix.geometricForm M) A U := by
                      simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                      apply Finset.sum_congr rfl
                      intro d hd
                      rw [hua d (fun z hz hl => orth hY (Finset.mem_filter.mp hd).1 hz
                        (Finset.mem_filter.mp hd).2 hl)]
                    have h1 : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) A = (F16.CoxeterMatrix.geometricForm M) g A := by
                      unfold A
                      rw [sum_pairing, sum_pairing]
                      apply Finset.sum_congr rfl
                      intro d hd
                      obtain ⟨hd, he⟩ := Finset.mem_filter.mp hd
                      unfold early at he
                      rw [Glue.geometricForm_comm g, hg d hd, beta, ite_eq_right (by omega)]
                    have h2 : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a)) U = (F16.CoxeterMatrix.geometricForm M) g U := by
                      apply sub_eq_zero.mp
                      rw [← LinearMap.sub_apply, ← map_sub, ← neg_sub]
                      change (F16.CoxeterMatrix.geometricForm M) (-(Q a g)) U = 0
                      rw [map_neg, LinearMap.neg_apply, neg_eq_zero]
                      unfold U
                      rw [sum_pairing]
                      apply Finset.sum_eq_zero
                      intro z hz
                      obtain ⟨hz, hl⟩ := Finset.mem_filter.mp hz
                      rw [qtest hY ha hA hg z hz, ite_eq_right hl, mul_zero]
                    have hnorm : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) a) = (F16.CoxeterMatrix.geometricForm M) g g := by
                      obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hY hD
                      rw [g_unique hirr hY hg (fun b hb => hw' b hb a haD), Glue.geometricForm_geometricRepresentation]
                    have he : F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a) = F16.CoxeterSystem.geometricRepresentation cs T A + U := by
                      have hdot : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a)) (F16.CoxeterSystem.geometricRepresentation cs T A + U) = (F16.CoxeterMatrix.geometricForm M) g g := by
                        rw [map_add, Glue.geometricForm_geometricRepresentation, h1, h2, ← map_add, ← hgu]
                      have hsq : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs T A + U) (F16.CoxeterSystem.geometricRepresentation cs T A + U) = (F16.CoxeterMatrix.geometricForm M) g g := by
                        rw [hgu]
                        simp only [map_add, LinearMap.add_apply, Glue.geometricForm_geometricRepresentation,
                          Glue.geometricForm_comm U (F16.CoxeterSystem.geometricRepresentation cs T A), Glue.geometricForm_comm U A, hAU]
                      by_contra hne
                      have hp := Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne)
                      simp only [map_sub, LinearMap.sub_apply, hdot, hsq,
                        Glue.geometricForm_geometricRepresentation, hnorm,
                        Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs T A + U) (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) a))] at hp
                      linarith only [hp]
                    constructor
                    · unfold Q
                      rw [he, hgu, add_sub_add_right_eq_sub]
                      simp only [A, R, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
                    · intro d hd
                      rw [← Glue.geometricForm_geometricRepresentation cs T ((P6V.lpt χ) d) ((P6V.lpt χ) a), he, map_add,
                        Glue.geometricForm_geometricRepresentation, hua d hd, ← map_add, ← hgu]
                  have incoming {Y : Finset (I →₀ ℝ)} (hY : Y ∈ clusters χ) {g : (I →₀ ℝ)} (hg : IsG χ Y a g)
                      {b : (I →₀ ℝ)} (hb : b ∈ Y) (hk : b ∉ Kset χ Y) (he : early b) :
                      ∃ E ∈ clusters χ, P6LF.flipLT χ E Y ∧ IsG χ E a g ∧
                        ∃ r : (I →₀ ℝ), IsWall χ E Y r ∧ Y \ E = {b} ∧ (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 ∧
                        ∃ d ∈ E, col χ d < col χ b ∧ 0 < (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) ∧
                          IsG χ Y d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) := by
                    obtain ⟨E, hE, r, hr, hoff, hrb, hp⟩ := incoming_at_nonK hirr hY hb hk
                    obtain ⟨d, hd, _⟩ := exchange_labels hY hE (wall_symm hE hY hr) hoff
                    have hm : d ∈ E \ Y := hd.symm ▸ Finset.mem_singleton_self d
                    have hdE := (Finset.mem_sdiff.mp hm).1
                    have hpos := hp d hm
                    have hgd := crossing_changes_outgoing hirr hE hY hr hd
                      (fun z hz => (Finset.mem_singleton.mp (hoff ▸ hz)).symm ▸ hrb)
                    have hlt : col χ d < col χ b := by
                      by_contra hn
                      have h := hgd b hb
                      rw [beta, ite_eq_right (by omega), map_sub, map_smul, smul_eq_mul,
                        Glue.geometricForm_comm ((P6V.lpt χ) b) r, Glue.geometricForm_comm ((P6V.lpt χ) b)] at h
                      linarith only [h, mul_neg_of_pos_of_neg (show 0 < 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) by positivity) hrb]
                    refine ⟨E, hE, ⟨r, hr, hp⟩, ?_, r, hr, hoff, hrb, d, hdE, hlt, hpos, hgd⟩
                    intro z hz
                    by_cases hzY : z ∈ Y
                    · exact hg z hzY
                    have heq : z = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨hz, hzY⟩)
                    subst z
                    have hed : early d := le_trans hlt.le he
                    obtain ⟨c, hc⟩ := cluster_expansion hirr hY g
                    rw [beta, ite_eq_right (by unfold early at hed; omega), Glue.geometricForm_comm ((P6V.lpt χ) a)]
                    apply (decomp hY g hg c hc).2
                    intro z hz hl
                    apply orth hE hdE _ hed hl
                    by_contra hn
                    exact hl ((Finset.mem_singleton.mp (hoff ▸ Finset.mem_sdiff.mpr ⟨hz, hn⟩) : z = b).symm ▸ he)
                  have hXE : ∀ b ∈ X, early b → b ∈ Kset χ X := by
                    intro b hb he
                    by_contra hn
                    obtain ⟨E, hE, hf, hg, _⟩ := incoming hX hgX hb hn he
                    obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hE hD
                    have hs := hstrict E hE hf w' hw'
                    have heq := g_unique hirr hE hg (fun z hz => hw' z hz a haD)
                    have hm : ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i ≤
                        ∑ k ∈ Kset χ C0, x k * F16.CoxeterSystem.geometricRepresentation cs w' ((P6V.lpt χ) k) i := by
                      apply Finset.sum_le_sum
                      intro k hk
                      exact mul_le_mul_of_nonneg_left (mono_g_flip hirr hE hX hf (cluster_labels hD (hkD hk))
                        (fun z hz => hw' z hz k (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i) (hcoeff k hk)
                    simp only [y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
                      Finsupp.smul_apply, smul_eq_mul, heq] at hs
                    exact not_lt_of_ge (sub_le_sub_left hm _) hs
                  have hde := (decomp hC0 g0 hg0 x hx).1
                  have xearly (b : (I →₀ ℝ)) (hb : b ∈ C0) (he : early b) : 0 ≤ x b := by
                    by_cases hk : b ∈ Kset χ C0
                    · exact hcoeff b hk
                    obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
                    have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
                    have hne : d ≠ a := by intro h; subst d; omega
                    have h := gram_lower hirr hC0 (cluster_labels hE hd) ha hne hgd hg0
                    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
                      hg d hd, beta, ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) a)] at h
                    have hle := nonpos_of_mul_nonpos_right
                      (show 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) * (F16.CoxeterMatrix.geometricForm M) r g0 ≤ 0 by linarith only [h]) (by positivity)
                    rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hle
                    exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
                  obtain ⟨l, hl⟩ := cluster_expansion hirr hC0 ((P6V.lpt χ) a)
                  have ksign (k : (I →₀ ℝ)) (hk : k ∈ Kset χ C0) (he : early k) : 0 ≤ l k := by
                    obtain ⟨F, hF, r, hr, hoff, hp⟩ := K_wall χ hk
                    have hkC := (Finset.mem_filter.mp hk).1
                    obtain ⟨f, s, hs⟩ := support_at_clusters hirr χ
                    have hneg : ∀ b ∈ F \ C0, (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) b) < 0 := by
                      intro b hb
                      obtain ⟨t, ht, ht'⟩ := supports_diff hirr hs hC0 hF hr hoff
                      have htP := pos_of_mul_pos_left ht' hp.le
                      obtain ⟨hbf, hbn⟩ := Finset.mem_sdiff.mp hb
                      have hlt : (F16.CoxeterMatrix.geometricForm M) (f C0 - f F) ((P6V.lpt χ) b) < 0 := by
                        rw [map_sub, LinearMap.sub_apply, (hs F hF b (cluster_labels hF hbf)).1 hbf]
                        exact sub_neg.mpr ((hs C0 hC0 b (cluster_labels hF hbf)).2 hbn)
                      rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
                      exact neg_of_mul_neg_right hlt htP.le
                    have hmove := crossing_changes_outgoing hirr hC0 hF hr hoff hneg
                    have h := support_pairing hirr hF (cluster_labels hC0 hkC) ha hmove
                    have hf := identity_partner_self hirr hD a haD k (hkD hk)
                    rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hf
                    rw [← hf, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
                    have hle := nonneg_of_mul_nonneg_right
                      (show 0 ≤ 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) k) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) by linarith only [h]) (by positivity)
                    rw [coeff_wall_pair hr hoff l _ hl] at hle
                    exact nonneg_of_mul_nonneg_left hle hp
                  have qpos (z g : (I →₀ ℝ)) (hz : z ∈ aPos cs) (he : early z) (hg : IsG χ C0 z g)
                      (hle : ∀ b ∈ C0, col χ b ≤ col χ z → 0 ≤ l b) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (Q z g) ((P6V.lpt χ) a) := by
                    rw [hl, sum_pairing]
                    apply Finset.sum_nonneg
                    intro b hb
                    have ht : col χ z < χ.order := lt_of_le_of_lt he hA
                    rw [qtest hC0 hz ht hg b hb]
                    split_ifs with h
                    · exact mul_nonneg (hle b hb h) ((rsign z b hz (cluster_labels hC0 hb) ht).1 h)
                    · rw [mul_zero]
                  have lpos : ∀ b ∈ C0, early b → 0 ≤ l b := by
                    suffices H : ∀ n : ℕ, ∀ b ∈ C0, col χ b < n → early b → 0 ≤ l b from
                      fun b hb he => H _ b hb (Nat.lt_succ_self _) he
                    intro n
                    induction n with
                    | zero => intro b hb h; omega
                    | succ n ih =>
                      intro b hb hbn he
                      by_cases hk : b ∈ Kset χ C0
                      · exact ksign b hk he
                      obtain ⟨E, hE, _, _, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
                      have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
                      have hdp := cluster_labels hE hd
                      have hq := qpos d _ hdp hda.le hgd (fun z hz hzd =>
                        ih z hz (by omega) (le_trans hzd hda.le))
                      have hm := (rsign d a hdp ha (by omega)).2 hda
                      have e : Q d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) = R d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r := by
                        unfold Q R
                        abel
                      rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hq
                      have hle := nonpos_of_mul_nonpos_right
                        (show 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) a) ≤ 0 by linarith only [hq, hm]) (by positivity)
                      rw [coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl] at hle
                      exact le_of_not_gt fun hn => not_lt_of_ge hle (mul_pos_of_neg_of_neg hn hrb)
                  have hqle : (F16.CoxeterMatrix.geometricForm M) (Q a g0) ((P6V.lpt χ) a) ≤ 0 := by
                    rw [hde, Glue.geometricForm_comm, map_sum]
                    apply Finset.sum_nonpos
                    intro b hb
                    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
                    rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
                    apply mul_nonpos_of_nonneg_of_nonpos (xearly b hb he)
                    have hbp := cluster_labels hC0 hb
                    have ht : col χ b < χ.order := lt_of_le_of_lt he hA
                    rcases lt_or_eq_of_le (show col χ b ≤ col χ a from he) with h | h
                    · exact (rsign b a hbp ha ht).2 h
                    have hne : b ≠ a := fun h => hnot (h ▸ hb)
                    rw [(rot b hbp ht).2, zero_pairing_for_compat hirr hbp ha h.le
                      (compat_of_near hirr hbp ha hne h.le (by omega))]
                  have xzero (b : (I →₀ ℝ)) (hb : b ∈ C0) (he : early b) (hk : b ∉ Kset χ C0) : x b = 0 := by
                    by_contra hn
                    have hxb := lt_of_le_of_ne (xearly b hb he) (Ne.symm hn)
                    have hbP := cluster_labels hC0 hb
                    have ht : col χ b < χ.order := lt_of_le_of_lt he hA
                    have hdiag : 0 < (F16.CoxeterMatrix.geometricForm M) (R b) ((P6V.lpt χ) b) := by
                      have hne : R b ≠ 0 := by
                        rw [(rot b hbP ht).2]
                        exact Glue.root_ne_zero cs (Glue.geometricRepresentation_mem_roots cs _
                          (F44.Vert.mem_roots_of_mem_aPos cs hbP))
                      have hp := Glue.geometricForm_pos cs _ hne
                      simp only [R, map_sub, LinearMap.sub_apply, Glue.geometricForm_geometricRepresentation,
                        Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) b)) ((P6V.lpt χ) b)] at hp ⊢
                      linarith only [hp]
                    have hq : 0 < (F16.CoxeterMatrix.geometricForm M) (Q a g0) ((P6V.lpt χ) b) := by
                      rw [hde, Glue.geometricForm_comm, map_sum]
                      apply Finset.sum_pos'
                      · intro z hz
                        obtain ⟨hz, hez⟩ := Finset.mem_filter.mp hz
                        rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
                        apply mul_nonneg (xearly z hz hez)
                        have hzp := cluster_labels hC0 hz
                        have hzt : col χ z < χ.order := lt_of_le_of_lt hez hA
                        rcases le_or_gt (col χ b) (col χ z) with h | h
                        · exact (rsign z b hzp hbP hzt).1 h
                        have hc := ((F16.CpfApi.mem_gammaC_iff χ C0).mp
                          (HXP6S3Aux.mem_clusters_iff.mp hC0).1).2 z hz b hb (by intro e; subst z; omega)
                        rw [(rot z hzp hzt).2, zero_pairing_for_compat hirr hzp hbP h.le hc]
                      · refine ⟨b, Finset.mem_filter.mpr ⟨hb, he⟩, ?_⟩
                        rw [map_smul, smul_eq_mul, Glue.geometricForm_comm]
                        exact mul_pos hxb hdiag
                    have hlb : l b = 0 := by
                      apply le_antisymm _ (lpos b hb he)
                      by_contra! h
                      apply not_lt_of_ge hqle
                      rw [hl, sum_pairing]
                      apply Finset.sum_pos' _ ⟨b, hb, mul_pos h hq⟩
                      intro z hz
                      rw [qtest hC0 ha hA hg0 z hz]
                      split_ifs with hz'
                      · exact mul_nonneg (lpos z hz hz') ((rsign a z ha (cluster_labels hC0 hz) hA).1 hz')
                      · rw [mul_zero]
                    obtain ⟨E, hE, _, hg, r, hr, hoff, hrb, d, hd, hdb, hpos, hgd⟩ := incoming hC0 hg0 hb hk he
                    have hra := coeff_wall_pair (wall_symm hE hC0 hr) hoff l _ hl
                    rw [hlb, zero_mul] at hra
                    have hda : col χ d < col χ a := lt_of_lt_of_le hdb he
                    have hdp := cluster_labels hE hd
                    have hq' := qpos d _ hdp hda.le hgd (fun z hz hzd => lpos z hz (le_trans hzd hda.le))
                    have e : Q d ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) = R d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r := by
                      unfold Q R
                      abel
                    rw [e, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hra,
                      mul_zero, sub_zero] at hq'
                    have hub : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d - (2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d)) • r) g0 ≤ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) d) ((P6V.lpt χ) a) := by
                      by_cases hsep : col χ d + 2 ≤ col χ a
                      · have h := (gramBounds hirr C0 hC0 d hdp a ha
                          hsep (by omega) _ _ hgd hg0).2
                        rw [(rot d hdp (by omega)).1] at h
                        unfold R at hq'
                        rw [map_sub, LinearMap.sub_apply] at hq'
                        exact h.trans (sub_nonneg.mp hq')
                      have hc := compat_of_near hirr hdp ha (by intro h; subst d; omega) hda.le (by omega)
                      have hface : ({d, a} : Finset (I →₀ ℝ)) ∈ gammaC χ := by
                        apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
                        constructor
                        · intro z hz
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with rfl | rfl
                          · exact hdp
                          · exact ha
                        · intro z hz t ht hzt
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ht
                          rcases hz with hz | hz <;> rcases ht with ht | ht
                          · exact (hzt (hz.trans ht.symm)).elim
                          · simpa [hz, ht] using hc
                          · simpa [hz, ht] using ((F49.compat_c1 cs χ).1 d hdp a ha).mp hc
                          · exact (hzt (hz.trans ht.symm)).elim
                      obtain ⟨F, hF, hs⟩ := extend_face hface
                      obtain ⟨w', hw'⟩ := HXP6S3Aux.partner_exists hirr hC0 hF
                      rw [g_unique hirr hC0 hgd (fun z hz => hw' z hz d (hs (by simp))),
                        g_unique hirr hC0 hg0 (fun z hz => hw' z hz a (hs (by simp))),
                        Glue.geometricForm_geometricRepresentation]
                    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hg d hd,
                      beta, ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) a),
                      coeff_wall_pair (wall_symm hE hC0 hr) hoff x _ hx] at hub
                    linarith only [hub, mul_neg_of_pos_of_neg (show 0 < 2 * (F16.CoxeterMatrix.geometricForm M) r ((P6V.lpt χ) d) by positivity)
                      (mul_neg_of_pos_of_neg hxb hrb)]
                  let S := (Kset χ C0).filter early
                  have hSC : S ⊆ C0 := fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
                  have hSK : S ⊆ Kset χ C0 := Finset.filter_subset _ _
                  have hqr : Q a g0 = ∑ k ∈ S, x k • R k := by
                    rw [hde]
                    symm
                    apply Finset.sum_subset
                    · exact fun k hk => Finset.mem_filter.mpr ⟨hSC hk, (Finset.mem_filter.mp hk).2⟩
                    · intro z hz hn
                      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
                      rw [xzero z hz he (fun hk => hn (Finset.mem_filter.mpr ⟨hk, he⟩)), zero_smul]
                  have test (b : (I →₀ ℝ)) (hb : b ∈ X) (he : early b) :
                      ∃ H : (I →₀ ℝ), (∀ z ∈ C0, (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) z) H = beta χ z b) ∧ (F16.CoxeterMatrix.geometricForm M) g0 H ≤ (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) a) ((P6V.lpt χ) b) := by
                    have hbp := cluster_labels hX hb
                    unfold early at he
                    by_cases hsmall : col χ b < 2
                    · refine ⟨(P6V.lpt χ) b, fun z _ => ?_, ?_⟩
                      · rw [beta, ite_eq_right (by omega)]
                      · have h := support_pairing hirr hC0 ha hbp hg0
                        rwa [beta, ite_eq_right (by omega)] at h
                    let n := col χ b - 2
                    have hn : n + 2 = col χ b := by unfold n; omega
                    have hlev := F72.Rot.levelsL1_of cs hirr χ
                    have hbl := (column_data (χ := χ) hirr hbp).2
                    have him := hlev.2.2 n (by omega)
                    rw [hn, Nat.mod_eq_of_lt (by omega : col χ b < χ.order + 2)] at him
                    rw [← him] at hbl
                    obtain ⟨t, htl, htb⟩ := hbl
                    have htp := hlev.1 n (by omega) htl
                    have htc := HXP6S3Aux.col_eq_at_level hirr (show n ≤ χ.order + 1 by omega) htl
                    have hrot : F16.CoxeterSystem.geometricRepresentation cs T ((P6V.lpt χ) t) = (P6V.lpt χ) b := by rw [← (rot t htp (by omega)).1, htb]
                    obtain ⟨H, hH⟩ := exists_g hirr hC0 htp
                    refine ⟨H, ?_, ?_⟩
                    · intro z hz
                      rw [hH z hz, beta, beta]
                      by_cases h : col χ t + 2 ≤ col χ z
                      · rw [ite_eq_left h, ite_eq_right (by omega), htb, Glue.geometricForm_comm]
                      rw [ite_eq_right h]
                      by_cases h' : col χ z + 2 ≤ col χ b
                      · rw [ite_eq_left h', (rot z (cluster_labels hC0 hz) (by omega)).1,
                          ← hrot, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm]
                      rw [ite_eq_right h']
                      have hzp := cluster_labels hC0 hz
                      have hc := compat_of_near hirr htp hzp (by intro e; subst z; omega)
                        (by omega : col χ t ≤ col χ z) (by omega)
                      have ho : (F16.CoxeterMatrix.geometricForm M) (R t) ((P6V.lpt χ) z) = 0 := by
                        rw [(rot t htp (by omega)).2]
                        exact zero_pairing_for_compat hirr htp hzp (by omega) hc
                      unfold R at ho
                      rw [map_sub, LinearMap.sub_apply, hrot] at ho
                      rw [Glue.geometricForm_comm ((P6V.lpt χ) z)]
                      exact sub_eq_zero.mp ho
                    · have h := (gramBounds hirr C0 hC0 t htp a ha
                        (by omega) (by omega) H g0 hH hg0).2
                      rw [htb, Glue.geometricForm_comm H, Glue.geometricForm_comm ((P6V.lpt χ) b)] at h
                      exact h
                  let Z := F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) - g0 + ∑ k ∈ S, x k • ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k))
                  have zearly (b : (I →₀ ℝ)) (hb : b ∈ X) (he : early b) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) Z ((P6V.lpt χ) b) := by
                    obtain ⟨H, hH, hupp⟩ := test b hb he
                    have hh : (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b - H) g0 =
                        ∑ k ∈ S, x k * (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b) ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
                      rw [hx, sum_pairing]
                      calc
                        _ = ∑ k ∈ S, x k * (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b - H) ((P6V.lpt χ) k) := by
                          symm
                          apply Finset.sum_subset hSC
                          intro k hk hn
                          by_cases he' : early k
                          · rw [xzero k hk he' (fun h => hn (Finset.mem_filter.mpr ⟨h, he'⟩)), zero_mul]
                          · unfold early at he' he
                            rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H, hH k hk, beta,
                              ite_eq_right (by omega), Glue.geometricForm_comm ((P6V.lpt χ) b), sub_self, mul_zero]
                        _ = _ := by
                          apply Finset.sum_congr rfl
                          intro k hk
                          rw [map_sub, LinearMap.sub_apply, map_sub, Glue.geometricForm_comm H, hH k (hSC hk),
                            hv b hb k (hkD (hSK hk))]
                    unfold Z
                    rw [Glue.geometricForm_comm, map_add, map_sub, hgX b hb, beta,
                      ite_eq_right (by unfold early at he; omega), map_sum]
                    simp only [map_smul, smul_eq_mul]
                    rw [← hh, map_sub, LinearMap.sub_apply, Glue.geometricForm_comm H]
                    linarith only [hupp]
                  have zlate (b : (I →₀ ℝ)) (hb : b ∈ X) (he : ¬ early b) : (F16.CoxeterMatrix.geometricForm M) Z ((P6V.lpt χ) b) = 0 := by
                    have e : Z = Q a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) - ∑ k ∈ S, x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
                      have eq : F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a) - g0 = Q a (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) a)) - Q a g0 := by
                        unfold Q
                        abel
                      unfold Z
                      rw [eq, hqr]
                      have hsum' : (∑ k ∈ S, x k • ((P6V.lpt χ) k - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k))) =
                          (∑ k ∈ S, x k • R k) - ∑ k ∈ S, x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := by
                        rw [← Finset.sum_sub_distrib]
                        apply Finset.sum_congr rfl
                        intro k hk
                        rw [← smul_sub]
                        unfold R Q
                        rw [sub_sub_sub_cancel_right]
                      rw [hsum']
                      abel
                    rw [e, map_sub, LinearMap.sub_apply, qtest hX ha hA hgX b hb,
                      ite_eq_right he, Glue.geometricForm_comm, map_sum]
                    suffices h : (∑ k ∈ S, (F16.CoxeterMatrix.geometricForm M) ((P6V.lpt χ) b) (x k • Q k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)))) = 0 by rw [h, sub_zero]
                    apply Finset.sum_eq_zero
                    intro k hk
                    have he' : early k := (Finset.mem_filter.mp hk).2
                    have hkP := cluster_labels hC0 (hSC hk)
                    have hkG : IsG χ X k (F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k)) := fun z hz => hv z hz k (hkD (hSK hk))
                    unfold early at he he'
                    rw [map_smul, smul_eq_mul, Glue.geometricForm_comm, qtest hX hkP (by omega) hkG b hb,
                      ite_eq_right (by omega), mul_zero]
                  have zi : 0 ≤ Z i := by
                    obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
                    obtain ⟨c, hc⟩ := cluster_expansion hirr hX (ω i)
                    rw [← F44.Orth.form_weight hω, hc, sum_pairing]
                    apply Finset.sum_nonneg
                    intro b hb
                    by_cases he : early b
                    · obtain ⟨E, _, r, hr, hoff, hp⟩ := K_wall χ (hXE b hb he)
                      have ht := coeff_wall_pair hr hoff c (ω i) hc
                      rw [F44.Orth.form_weight hω] at ht
                      have hci : 0 ≤ c b := nonneg_of_mul_nonneg_left (ht ▸ hr.2.2.1.2 i) hp
                      exact mul_nonneg hci (zearly b hb he)
                    · rw [zlate b hb he, mul_zero]
                  have hle : ∑ k ∈ S, x k * ((P6V.lpt χ) k i - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i) ≤
                      ∑ k ∈ Kset χ C0, x k * ((P6V.lpt χ) k i - F16.CoxeterSystem.geometricRepresentation cs v ((P6V.lpt χ) k) i) := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hSK
                    intro k hk _
                    exact mul_nonneg (hcoeff k hk) (sub_nonneg.mpr (g_le_label hirr hX
                      (cluster_labels hD (hkD hk)) (fun z hz => hv z hz k (hkD hk)) i))
                  simp only [Z, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finsetSum_apply,
                    Finsupp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at zi hle
                  simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
                    Finsupp.smul_apply, smul_eq_mul]
                  linarith only [zi, hle]
                · simp only [p, y, map_sub, map_sum, map_smul, Finsupp.sub_apply,
                    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
                  exact sub_le_sub (le_of_not_gt hdrop) hsum
              have dominanceStatement (hirr : IsIrreducible M) :
                  ∀ C0 ∈ clusters χ, ∀ a ∈ aPos cs, a ∉ C0 → insert a (Kset χ C0) ∈ gammaC χ →
                    ∃ ν : (I →₀ ℝ) → ℝ,
                      (∀ k ∈ Kset χ C0, 0 ≤ ν k) ∧
                      (∀ g0 : (I →₀ ℝ), IsG χ C0 a g0 → ∀ x : (I →₀ ℝ) → ℝ, g0 = ∑ b ∈ C0, x b • lpt χ b →
                        ∀ k ∈ Kset χ C0, ν k ≤ x k) ∧
                      (∀ C ∈ clusters χ, ∀ g g0 : (I →₀ ℝ), IsG χ C a g → IsG χ C0 a g0 →
                        ∀ h : (I →₀ ℝ) → (I →₀ ℝ), (∀ k ∈ Kset χ C0, IsG χ C k (h k)) →
                        ∀ i, (lpt χ a - g) i ≤ (lpt χ a - g0) i + ∑ k ∈ Kset χ C0, ν k * (lpt χ k - h k) i) := by as_aux_lemma =>
                intro C0 hC0 a ha hnot hac
                obtain ⟨gBase, hgBase⟩ := exists_g hirr hC0 ha
                obtain ⟨x, hx⟩ := cluster_expansion hirr hC0 gBase
                have hcoeff := dominance_coefficients hirr hC0 ha
                  hac hgBase x hx
                refine ⟨x, hcoeff, ?_, ?_⟩
                · intro g0 hg0 y hy k hk
                  obtain ⟨D, _, r, hr, hoff, hpos⟩ := K_wall χ hk
                  have he := g_unique hirr hC0 hg0 hgBase
                  have h1 := coeff_wall_pair hr hoff x gBase hx
                  have h2 := coeff_wall_pair hr hoff y g0 hy
                  rw [he, h1] at h2
                  exact le_of_eq (mul_right_cancel₀ hpos.ne' h2)
                · intro C hC g g0 hg hg0 h hh i
                  have he := g_unique hirr hC0 hg0 hgBase
                  rw [he]
                  simp only [Finsupp.sub_apply]
                  by_cases hbelow : Relation.ReflTransGen (fun X Y =>
                    X ∈ P6V.clusters χ ∧ Y ∈ P6V.clusters χ ∧ P6LF.flipLT χ X Y) C C0
                  · have hcomp := mono_g_order hirr hC hbelow ha hg hgBase i
                    have hsum : 0 ≤ ∑ k ∈ P6DOM.Kset χ C0, x k * ((P6V.lpt χ k) i - (h k) i) := by
                      apply Finset.sum_nonneg
                      intro k hk
                      have hkA := cluster_labels hC0 (Finset.mem_filter.mp hk).1
                      exact mul_nonneg (hcoeff k hk)
                        (sub_nonneg.mpr (g_le_label hirr hC hkA (hh k hk) i))
                    linarith
                  · by_cases hflip : P6LF.flipLT χ C0 C
                    · have hw := dominance_across_flip hirr hC0 hC hflip
                        hac
                        hgBase hg x hx h hh i
                      linarith
                    · obtain ⟨D, hD, hsub⟩ := extend_face hac
                      have haD := hsub (Finset.mem_insert_self a _)
                      have hkD : P6DOM.Kset χ C0 ⊆ D := fun k hk => hsub (Finset.mem_insert_of_mem hk)
                      obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hC hD
                      have hcomp := residual_comparison hirr hC0 hD ha hnot haD hkD
                        hgBase x hx hcoeff i hC hv
                      have heq : F16.CoxeterSystem.geometricRepresentation cs v (P6V.lpt χ a - ∑ k ∈ P6DOM.Kset χ C0, x k • P6V.lpt χ k) =
                          g - ∑ k ∈ P6DOM.Kset χ C0, x k • h k := by
                        have he1 := g_unique hirr hC hg (fun b hb => hv b hb a haD)
                        rw [map_sub, he1, map_sum]
                        congr 1
                        apply Finset.sum_congr rfl
                        intro k hk
                        rw [map_smul, g_unique hirr hC (hh k hk) (fun b hb => hv b hb k (hkD hk))]
                      rw [heq] at hcomp
                      simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hcomp
                      simp only [mul_sub, Finset.sum_sub_distrib]
                      linarith only [hcomp]
              have partner_coord_le_label [DecidableEq I] (hirr : IsIrreducible M)
                  {C D : Finset (I →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
                  {ρ : W} (hρ : Partner χ C D ρ) {a : I →₀ ℝ} (ha : a ∈ D) (i : I) :
                  (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i ≤ lpt χ a i := by as_aux_lemma =>
                have hlevels := F72.Rot.levelsL1_of cs hirr χ
                have hterminal (hcol : χ.order ≤ col χ a) : F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) = lpt χ a := by
                  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
                  intro b hb
                  have hbpos := ((CpfApi.mem_gammaC_iff χ C).mp (cluster_iff_full_face.mp hC).1).1 hb
                  obtain ⟨j, ⟨hj, hbj⟩, _⟩ := hlevels.2.1 b hbpos
                  have he := HXP6S3Aux.col_eq_at_level hirr hj hbj
                  rw [hρ b hb a ha, beta, ite_eq_right (show ¬ col χ a + 2 ≤ col χ b by omega),
                    F16.Glue.geometricForm_comm]
                obtain ⟨hwhite, hblack⟩ := F44.top_levels cs χ hlevels
                by_cases hw : ∃ j, χ.colour j = false ∧ a = simpleRoot j
                · have hl : a ∈ lev χ χ.order := by rw [hwhite]; exact hw
                  simp only [hterminal (HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _) hl).ge, le_refl]
                by_cases hb : ∃ j, χ.colour j = true ∧ a = -simpleRoot j
                · have hl : a ∈ lev χ (χ.order + 1) := by rw [hblack]; exact hb
                  have he := HXP6S3Aux.col_eq_at_level hirr le_rfl hl
                  simp only [hterminal (by omega), le_refl]
                have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 ha
                exact sub_nonneg.mp (by simpa only [Finsupp.sub_apply] using
                  (coordinateBounds hirr C hC a hapos hw hb _ (fun b hb' => hρ b hb' a ha) i).1)
              have covered_at_negative_base (hirr : IsIrreducible M)
               {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ)
                  (A : SheetCharts χ C0) {v : (I →₀ ℝ)} (hv : ∀ a ∈ C0, SheetCharts.coord A C0 v a < 0) :
                  coveredCharts A v = {C0} := by as_aux_lemma =>
                classical
                let K := P6DOM.Kset χ C0
                have hK0 : K ⊆ C0 := Finset.filter_subset _ _
                ext D
                rw [Finset.mem_singleton]
                change (D ∈ (clusters χ).filter _) ↔ D = C0
                rw [Finset.mem_filter]
                constructor
                · rintro ⟨hD, hKD, hSign⟩
                  let w := SheetCharts.partner A D
                  let p := SheetCharts.coord A D v
                  let j := D ∩ C0
                  let U := D \ C0
                  let y := ∑ a ∈ j, p a • lpt χ a
                  let z := ∑ a ∈ U, p a • lpt χ a
                  have hpa (a : (I →₀ ℝ)) (ha : a ∈ U) : 0 < p a := by
                    obtain ⟨haD, ha0⟩ := Finset.mem_sdiff.mp ha
                    have haK : a ∉ K := fun hk => ha0 (hK0 hk)
                    simpa only [signedCoord, ite_eq_right ha0, p] using hSign a (Finset.mem_sdiff.mpr ⟨haD, haK⟩)
                  have hyz : v = F16.CoxeterSystem.geometricRepresentation cs w z + y := by
                    let f (a : (I →₀ ℝ)) := p a • F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)
                    have hsplit : D \ j = U := Finset.sdiff_inter_self_left D C0
                    have hs : (∑ a ∈ U, f a) + ∑ a ∈ j, f a = ∑ a ∈ D, f a := by
                      rw [← hsplit, Finset.sum_sdiff (Finset.inter_subset_left (s₁ := D) (s₂ := C0))]
                    have hY : (∑ a ∈ j, f a) = y := by
                      apply Finset.sum_congr rfl
                      intro a ha
                      obtain ⟨haD, haC⟩ := Finset.mem_inter.mp ha
                      dsimp only [f, w]
                      rw [partner_fixes_common_label (SheetCharts.paired A D hD) haC haD]
                    have hZ : (∑ a ∈ U, f a) = F16.CoxeterSystem.geometricRepresentation cs w z := by simp only [z, f, map_sum, map_smul]
                    rw [hY, hZ] at hs
                    exact (SheetCharts.expand A D hD v).trans hs.symm
                  let q (b : (I →₀ ℝ)) := SheetCharts.coord A C0 v b - if b ∈ D then p b else 0
                  have hY : y = ∑ b ∈ C0, (if b ∈ D then p b else 0) • lpt χ b := by
                    have he : j = C0.filter (fun b => b ∈ D) := by
                      ext b
                      simp only [j, Finset.mem_inter, Finset.mem_filter, and_comm]
                    dsimp only [y]
                    rw [he, Finset.sum_filter]
                    exact Finset.sum_congr rfl fun b _ => by
                      by_cases hb : b ∈ D <;> simp [hb]
                  have hzExpand : F16.CoxeterSystem.geometricRepresentation cs w z = ∑ b ∈ C0, q b • lpt χ b := by
                    calc
                      _ = v - y := eq_sub_of_add_eq hyz.symm
                      _ = _ := by
                        conv_lhs => rw [base_chart_expand hC0 A v, hY]
                        simp only [q, sub_smul, Finset.sum_sub_distrib]
                  have hdiff (b : (I →₀ ℝ)) (hb : b ∈ C0) : 0 ≤ (F16.CoxeterMatrix.geometricForm M) (lpt χ b) (F16.CoxeterSystem.geometricRepresentation cs w z - z) := by
                    simp only [z, map_sub, map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
                    apply Finset.sum_nonneg
                    intro a ha
                    have haD := (Finset.mem_sdiff.mp ha).1
                    have hapos := ((CpfApi.mem_gammaC_iff χ D).mp (cluster_iff_full_face.mp hD).1).1 haD
                    have ht := sub_pairing hirr hC0 hapos (fun c hc => SheetCharts.paired A D hD c hc a haD) hb
                    have hn : (F16.CoxeterMatrix.geometricForm M) (lpt χ a - F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)) (lpt χ b) ≤ 0 := by
                      rw [ht]
                      split <;> simp
                    rw [map_sub, LinearMap.sub_apply, F16.Glue.geometricForm_comm (lpt χ a),
                      F16.Glue.geometricForm_comm (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a))] at hn
                    rw [← mul_sub]
                    exact mul_nonneg (hpa a ha).le (by linarith only [hn])
                  have hGram : (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs w z) (F16.CoxeterSystem.geometricRepresentation cs w z - z) ≤ 0 := by
                    calc
                      _ = (F16.CoxeterMatrix.geometricForm M) (∑ b ∈ C0, q b • lpt χ b) (F16.CoxeterSystem.geometricRepresentation cs w z - z) :=
                        congrArg (fun l => (F16.CoxeterMatrix.geometricForm M) l (F16.CoxeterSystem.geometricRepresentation cs w z - z)) hzExpand
                      _ ≤ 0 := by
                        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
                        apply Finset.sum_nonpos
                        intro b hb
                        by_cases hbD : b ∈ D
                        · have he := F16.Glue.geometricForm_geometricRepresentation cs w (lpt χ b) z
                          change (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs (SheetCharts.partner A D) (lpt χ b)) (F16.CoxeterSystem.geometricRepresentation cs w z) = _ at he
                          rw [partner_fixes_common_label (SheetCharts.paired A D hD) hb hbD] at he
                          rw [map_sub, he, sub_self, mul_zero]
                        · exact mul_nonpos_of_nonpos_of_nonneg
                            (by simpa only [q, ite_eq_right hbD, sub_zero] using (hv b hb).le) (hdiff b hb)
                  have hzEq : F16.CoxeterSystem.geometricRepresentation cs w z = z := by
                    by_contra hn
                    have hpos := F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hn)
                    have hnorm := F16.Glue.geometricForm_geometricRepresentation cs w z z
                    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
                      LinearMap.BilinForm.sub_right, F16.Glue.geometricForm_comm z (F16.CoxeterSystem.geometricRepresentation cs w z), hnorm] at hpos
                    rw [map_sub, hnorm] at hGram
                    linarith only [hGram, hpos]
                  have hsub : D ⊆ C0 := by
                    intro a haD
                    by_contra ha0
                    have haU : a ∈ U := Finset.mem_sdiff.mpr ⟨haD, ha0⟩
                    have hface := (cluster_iff_full_face.mp hD).1
                    have hapos := ((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD
                    have hac : insert a K ∈ gammaC χ :=
                      (CpfApi.gammaC_isComplex cs χ).2 D hface _ (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)
                    have hg : P6DOM.IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a)) := fun b hb => SheetCharts.paired A D hD b hb a haD
                    have hex := base_chart_expand hC0 A (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ a))
                    have hn := dominance_coefficients hirr hC0 hapos hac hg _ hex
                    obtain ⟨i, hdrop⟩ := base_drop hirr hC0 hD haD ha0 hg _ hex hn
                    have hpos : 0 < ∑ b ∈ U, p b * (lpt χ b i - (F16.CoxeterSystem.geometricRepresentation cs w (lpt χ b)) i) :=
                      Finset.sum_pos'
                        (fun b hb => mul_nonneg (hpa b hb).le
                          (sub_nonneg.mpr (partner_coord_le_label hirr hC0 hD (SheetCharts.paired A D hD)
                            (Finset.mem_sdiff.mp hb).1 i)))
                        ⟨a, haU, mul_pos (hpa a haU) (sub_pos.mpr hdrop)⟩
                    have he := congrArg (fun x : (I →₀ ℝ) => x i) hzEq
                    simp only [z, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
                      Finsupp.smul_apply, smul_eq_mul] at he
                    simp only [mul_sub, Finset.sum_sub_distrib, he, sub_self, lt_self_iff_false] at hpos
                  exact Finset.eq_of_subset_of_card_le hsub (by
                    rw [HXP6S3Aux.card_of_mem_clusters hC0, HXP6S3Aux.card_of_mem_clusters hD])
                · rintro rfl
                  exact ⟨hC0, hK0, fun a ha => by
                    have ha0 := (Finset.mem_sdiff.mp ha).1
                    simpa only [signedCoord, ite_eq_left ha0, neg_pos] using hv a ha0⟩
              have sheet_coordinates (hirr : IsIrreducible M)
                  {C0 : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) {θ : (I →₀ ℝ)}
                  (hθ : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) θ (simpleRoot i)) (u : W) :
                  let K := P6DOM.Kset χ C0
                  ∃ D ∈ clusters χ, K ⊆ D ∧ D \ K ⊆ P6DOM.linkVerts χ K ∧ ∃ ρ₀ : W,
                    Partner χ C0 D ρ₀ ∧ ∃ q : (I →₀ ℝ) → ℝ,
                      F16.CoxeterSystem.geometricRepresentation cs u θ = ∑ a ∈ D, q a • F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a) ∧
                      ∀ a ∈ D \ K, if a ∈ C0 then q a < 0 else 0 < q a := by as_aux_lemma =>
                classical
                let K := P6DOM.Kset χ C0
                obtain ⟨A⟩ := exists_sheetCharts hirr hC0
                obtain ⟨u₀, hu₀⟩ := exists_orbit_with_negative_coordinates hirr hC0 A hθ
                have hParity : ∀ w : W, (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs w θ)).card % 2 =
                    (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs (1 : W) θ)).card % 2 := by
                  intro w
                  apply cs.simple_induction_right (p := fun w =>
                    (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs w θ)).card % 2 = (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs (1 : W) θ)).card % 2)
                  · rfl
                  · intro w i h
                    exact (covered_parity_across hirr hC0 A hθ w i).symm.trans h
                have hOdd := (hParity u).trans (hParity u₀).symm
                rw [covered_at_negative_base hirr hC0 A hu₀, Finset.card_singleton] at hOdd
                obtain ⟨D, hD⟩ := Finset.card_pos.mp (show 0 < (coveredCharts A (F16.CoxeterSystem.geometricRepresentation cs u θ)).card by omega)
                change D ∈ (clusters χ).filter _ at hD
                obtain ⟨hD, hKD, hSign⟩ := Finset.mem_filter.mp hD
                refine ⟨D, hD, hKD, ?_, SheetCharts.partner A D, SheetCharts.paired A D hD, SheetCharts.coord A D (F16.CoxeterSystem.geometricRepresentation cs u θ),
                  SheetCharts.expand A D hD _, ?_⟩
                · intro a ha
                  obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
                  have hface := (cluster_iff_full_face.mp hD).1
                  exact Finset.mem_filter.mpr
                    ⟨((CpfApi.mem_gammaC_iff χ D).mp hface).1 haD, haK,
                      (CpfApi.gammaC_isComplex cs χ).2 D hface (insert a K)
                        (Finset.insert_subset_iff.mpr ⟨haD, hKD⟩)⟩
                · intro a ha
                  by_cases ha0 : a ∈ C0 <;>
                    simpa only [signedCoord, ha0, ite_true, ite_false, neg_pos] using hSign a ha
              have sheet_loss_bounds
                  (hirr : IsIrreducible M)
                  {C0 D : Finset (I →₀ ℝ)} (hC0 : C0 ∈ clusters χ) (hD : D ∈ clusters χ)
                  {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀)
                  (hKD : P6DOM.Kset χ C0 ⊆ D)
                  (hlink : D \ P6DOM.Kset χ C0 ⊆ P6DOM.linkVerts χ (P6DOM.Kset χ C0))
                  (coord : (I →₀ ℝ) →ₗ[ℝ] ((I →₀ ℝ) → ℝ))
                  (expand : ∀ v : (I →₀ ℝ), v = ∑ b ∈ C0, coord v b • lpt χ b)
                  (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
                  (q : (I →₀ ℝ) → ℝ)
                  (hSign : ∀ a ∈ D \ P6DOM.Kset χ C0, if a ∈ C0 then q a < 0 else 0 < q a) :
                  let K := P6DOM.Kset χ C0
                  ∃ labelPoint : (I →₀ ℝ) → (I →₀ ℝ) → ℝ,
                    (∀ a ∈ D \ K, ∀ k ∈ K, labelPoint a k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k) ∧
                    ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : I,
                      -(∑ k ∈ K, labelPoint a k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
                        q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i) := by as_aux_lemma =>
                classical
                let K := P6DOM.Kset χ C0
                have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
                have perLabel (a : (I →₀ ℝ)) (ha : a ∈ D \ K) :
                    ∃ labelPoint : (I →₀ ℝ) → ℝ, (∀ k ∈ K, labelPoint k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k) ∧
                      ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ i : I,
                        -(∑ k ∈ K, labelPoint k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
                          q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i) := by
                  obtain ⟨haD, haK⟩ := Finset.mem_sdiff.mp ha
                  by_cases ha0 : a ∈ C0
                  · have hfix := partner_fixes_common_label hρ₀ ha0 haD
                    have hq : q a < 0 := by simpa only [ite_eq_left ha0] using hSign a ha
                    refine ⟨fun _ => 0, ?_, ?_⟩
                    · intro k hk
                      have hne : k ≠ a := fun he => haK (he ▸ hk)
                      simp only [hfix, hBasis a ha0 k (hKC0 hk), ite_eq_right hne, mul_zero, le_refl]
                    · intro C hC ρ hρ i
                      have hdiff := sub_nonpos.mpr (partner_coord_le_label hirr hC hD hρ haD i)
                      simpa only [zero_mul, Finset.sum_const_zero, neg_zero, hfix] using
                        mul_nonneg_of_nonpos_of_nonpos hq.le hdiff
                  · have hq : 0 < q a := by simpa only [ite_eq_right ha0] using hSign a ha
                    have halink := hlink ha
                    unfold P6DOM.linkVerts at halink
                    obtain ⟨hapos, _, hface⟩ := Finset.mem_filter.mp halink
                    obtain ⟨ν, _, hνUpper, hνLoss⟩ := dominanceStatement hirr C0 hC0 a hapos ha0 hface
                    have hg0 : P6DOM.IsG χ C0 a (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) := fun b hb => hρ₀ b hb a haD
                    refine ⟨fun k => q a * ν k, ?_, ?_⟩
                    · intro k hk
                      exact mul_le_mul_of_nonneg_left (hνUpper _ hg0 _ (expand _) k hk) hq.le
                    · intro C hC ρ hρ i
                      have hn := hνLoss C hC _ _ (fun b hb => hρ b hb a haD) hg0
                        (fun k => F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) (fun k hk b hb => hρ b hb k (hKD hk)) i
                      simp only [Finsupp.sub_apply] at hn
                      have hd :
                          -(∑ k ∈ K, ν k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
                            (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i := by
                        linarith only [hn]
                      simpa only [mul_neg, Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hd hq.le
                let labelPoint (a k : (I →₀ ℝ)) := if ha : a ∈ D \ K then (perLabel a ha).choose k else 0
                refine ⟨labelPoint, ?_, ?_⟩
                · intro a ha k hk
                  have ha' : a ∈ D \ K := ha
                  simpa only [labelPoint, dite_eq_left ha'] using (perLabel a ha').choose_spec.1 k hk
                · intro C hC ρ hρ a ha i
                  have ha' : a ∈ D \ K := ha
                  simpa only [labelPoint, dite_eq_left ha'] using (perLabel a ha').choose_spec.2 C hC ρ hρ i
              have partner_dominance (hirr : IsIrreducible M)
                  {K C0 D : Finset (I →₀ ℝ)} (hKC0 : K ⊆ C0) (hKD : K ⊆ D) (hD : D ∈ clusters χ)
                  {ρ₀ : W} (hρ₀ : Partner χ C0 D ρ₀) {v : (I →₀ ℝ)}
                  (coord : (I →₀ ℝ) →ₗ[ℝ] ((I →₀ ℝ) → ℝ))
                  (hBasis : ∀ a ∈ C0, ∀ k ∈ C0, coord (lpt χ a) k = if k = a then 1 else 0)
                  (hNeg : ∀ k ∈ K, coord v k < 0)
                  {q : (I →₀ ℝ) → ℝ} {labelPoint : (I →₀ ℝ) → (I →₀ ℝ) → ℝ}
                  (hq : v = ∑ a ∈ D, q a • F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a))
                  (hUpper : ∀ a ∈ D \ K, ∀ k ∈ K, labelPoint a k ≤ q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k)
                  (hLoss : ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ → ∀ a ∈ D \ K, ∀ i : I,
                    -(∑ k ∈ K, labelPoint a k * (lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i)) ≤
                      q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i)) :
                  ∀ C ∈ clusters χ, ∀ ρ : W, Partner χ C D ρ →
                    (∀ i : I, v i ≤ (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i) ∧
                      (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v = v → ∀ k ∈ K, lpt χ k - F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k) = 0) := by as_aux_lemma =>
                classical
                let budget (k : (I →₀ ℝ)) := -q k - ∑ a ∈ D \ K, labelPoint a k
                have hBudget (k : (I →₀ ℝ)) (hk : k ∈ K) : 0 < budget k := by
                  let f (a : (I →₀ ℝ)) := q a * coord (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) k
                  have hk0 := hKC0 hk
                  have hs : coord v k = ∑ a ∈ D, f a := by
                    rw [hq, map_sum]
                    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f]
                  have hSumK : ∑ a ∈ K, f a = q k := by
                    rw [Finset.sum_eq_single_of_mem k hk]
                    · simp [f, partner_fixes_common_label hρ₀ hk0 (hKD hk), hBasis k hk0 k hk0]
                    · intro a ha hne
                      simp only [f, partner_fixes_common_label hρ₀ (hKC0 ha) (hKD ha),
                        hBasis a (hKC0 ha) k hk0, ite_eq_right hne.symm, mul_zero]
                  have hSplit : (∑ a ∈ D \ K, f a) + ∑ a ∈ K, f a = coord v k :=
                    (Finset.sum_sdiff hKD).trans hs.symm
                  have hSumUpper : ∑ a ∈ D \ K, labelPoint a k ≤ ∑ a ∈ D \ K, f a :=
                    Finset.sum_le_sum fun a ha => hUpper a ha k hk
                  dsimp only [budget]
                  linarith only [hSplit, hSumK, hSumUpper, hNeg k hk]
                intro C hC ρ hρ
                let p (k : (I →₀ ℝ)) (i : I) := lpt χ k i - (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ k)) i
                have hp (k : (I →₀ ℝ)) (hk : k ∈ K) (i : I) : 0 ≤ p k i :=
                  sub_nonneg.mpr (partner_coord_le_label hirr hC hD hρ (hKD hk) i)
                have hNonneg (i : I) (k : (I →₀ ℝ)) (hk : k ∈ K) : 0 ≤ budget k * p k i :=
                  mul_nonneg (hBudget k hk).le (hp k hk i)
                have hDom (i : I) : (∑ k ∈ K, budget k * p k i) ≤ (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i - v i := by
                  let f (a : (I →₀ ℝ)) := q a * ((F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i - (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i)
                  have hface (k : (I →₀ ℝ)) (hk : k ∈ K) : f k = -q k * p k i := by
                    dsimp only [f, p]
                    rw [partner_fixes_common_label hρ₀ (hKC0 hk) (hKD hk)]
                    ring
                  have hsum : (∑ k ∈ K, budget k * p k i) ≤ ∑ a ∈ D, f a :=
                    sum_budget_lower_bound hKD labelPoint hface (fun a ha => hLoss C hC ρ hρ a ha i)
                  have hBefore : v i = ∑ a ∈ D, q a * (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) i := by
                    simpa only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] using
                      congrArg (fun x : (I →₀ ℝ) => x i) hq
                  have hstep (a : (I →₀ ℝ)) : F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) (F16.CoxeterSystem.geometricRepresentation cs ρ₀ (lpt χ a)) = F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) := by
                    rw [← F16.Glue.geometricRepresentation_mul_apply]
                    simp [mul_assoc]
                  have hAfter : (F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹) v) i = ∑ a ∈ D, q a * (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a)) i := by
                    rw [hq, map_sum]
                    simp only [map_smul, hstep, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
                  rw [hBefore, hAfter]
                  simpa only [f, mul_sub, Finset.sum_sub_distrib] using hsum
                refine ⟨fun i => sub_nonneg.mp ((Finset.sum_nonneg (hNonneg i)).trans (hDom i)), ?_⟩
                intro he k hk
                ext i
                have hle := hDom i
                rw [he, sub_self] at hle
                have hsum := le_antisymm hle (Finset.sum_nonneg (hNonneg i))
                have hprod := (Finset.sum_eq_zero_iff_of_nonneg (hNonneg i)).mp hsum k hk
                have hz := (mul_eq_zero.mp hprod).resolve_left (hBudget k hk).ne'
                simpa only [Finsupp.sub_apply, Finsupp.zero_apply, p] using hz
              have leadingFacet (θ η : (I →₀ ℝ)) (hθ : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) θ (Finsupp.single i 1))
                  (hη : ∀ i : I, 0 < (F16.CoxeterMatrix.geometricForm M) η (Finsupp.single i 1))
                  (hgeneric : Function.Injective (fun z : W => (F16.CoxeterMatrix.geometricForm M) (F16.CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η))
                  (rk : Finset (I →₀ ℝ) → ℕ) (hRank : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, rk C = rk C' → C = C')
                  (hFlip : ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, P6LF.flipLT χ C C' → rk C < rk C')
                  (c : Finset (CPFVtx I) → ℤ)
                  (hc : F1.bd K d ((Fintype.card I : ℤ) - 2) (fun s => c s.val) = 0)
                  (C0 : Finset (I →₀ ℝ)) (hC0 : C0 ∈ clusters χ) (z0 : W)
                  (hlast : P6LF.IsLastFacet χ θ η rk c C0 z0) :
                  ∃ D ∈ clusters χ, ∃ z₂ : W,
                    (LKc χ o D z₂ (cfacet χ C0 z0) = 1 ∨ LKc χ o D z₂ (cfacet χ C0 z0) = -1) ∧
                    ∀ C ∈ clusters χ, ∀ z : W, ¬ (C = C0 ∧ z = z0) →
                      LKc χ o D z₂ (cfacet χ C z) ≠ 0 →
                      P6LF.later (cs := cs) θ η rk C0 z0 C z := by as_aux_lemma =>
                let _ : DecidableEq I := Classical.decEq I
                have hWalls : ∀ C ∈ P6V.clusters χ, ∀ r : I →₀ ℝ, P6V.IsWall χ C0 C r →
                    (∀ a ∈ C0, a ∉ C → 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ a)) →
                    F16.CoxeterMatrix.geometricForm M r (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) < 0 := by
                  intro C hC r hw hs
                  apply lastFacet_wall_pairing_neg hη c hc hC0 hC hlast hw
                  apply hFlip C0 hC0 C hC
                  let _ : DecidableEq I := Classical.decEq I
                  refine ⟨r, hw, fun a ha => ?_⟩
                  obtain ⟨ha₀, ha₁⟩ := Finset.mem_sdiff.mp ha
                  exact hs a ha₀ ha₁
                let geoRep := F16.CoxeterSystem.geometricRepresentation cs
                let θ₀ := geoRep z0⁻¹ θ
                let K := P6DOM.Kset χ C0
                obtain ⟨coord, expandC0, recoverC0⟩ := HXP1L34Aux.cluster_coordinates (χ := χ) C0
                  (HXP6S3Aux.card_of_mem_clusters hC0)
                  (HXP1L34Aux.face_independent χ (cluster_iff_full_face.mp hC0).1)
                have hNeg (k : I →₀ ℝ) (hk : k ∈ K) : coord θ₀ k < 0 := by
                  obtain ⟨hk0, C, hC, r, hw, hkn, hp⟩ := Finset.mem_filter.mp hk
                  have hwall := hWalls C hC r hw (fun b hb hbn => by
                    simpa only [wall_off_label_unique hw hb hbn hk0 hkn] using hp)
                  have horth (b : I →₀ ℝ) (hb : b ∈ C0) (hbk : b ≠ k) :
                      F16.CoxeterMatrix.geometricForm M r (P1OD3.yM χ false b) = 0 := by
                    have hbc : b ∈ C := by
                      by_contra hbn
                      exact hbk (wall_off_label_unique hw hb hbn hk0 hkn)
                    rw [← lpt_eq_fan_point, F16.Glue.geometricForm_comm]
                    let _ : DecidableEq I := Classical.decEq I
                    exact hw.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbc⟩)
                  have hpair := HXP1L34Aux.pair_expansion_at_wall hk0 (P1OD3.yM χ false) r horth (coord θ₀)
                  rw [← expandC0 θ₀, ← lpt_eq_fan_point] at hpair
                  change F16.CoxeterMatrix.geometricForm M r θ₀ < 0 at hwall
                  rw [hpair] at hwall
                  by_contra! hn
                  exact (not_lt_of_ge (mul_nonneg hn hp.le)) hwall
                have hKC0 : K ⊆ C0 := Finset.filter_subset _ _
                have expand (v : I →₀ ℝ) : v = ∑ b ∈ C0, coord v b • P6V.lpt χ b := by
                  simpa only [lpt_eq_fan_point] using expandC0 v
                have hBasis (a : I →₀ ℝ) (ha : a ∈ C0) (k : I →₀ ℝ) (hk : k ∈ C0) :
                    coord (P6V.lpt χ a) k = if k = a then 1 else 0 := by
                  apply recoverC0 (fun b => if b = a then 1 else 0) _ ?_ k hk
                  rw [Finset.sum_eq_single_of_mem a ha]
                  · simp [lpt_eq_fan_point]
                  · intro b _ hba
                    simp [hba]
                obtain ⟨D, hD, hKD, hlink, ρ₀, hρ₀, q, hq, hSign⟩ :=
                  sheet_coordinates hirr hC0 hθ z0⁻¹
                obtain ⟨labelPoint, hUpper, hLoss⟩ :=
                  sheet_loss_bounds hirr hC0 hD hρ₀ hKD hlink coord expand hBasis q hSign
                have hDom :=
                  partner_dominance hirr hKC0 hKD hD hρ₀ coord hBasis hNeg hq hUpper hLoss
                let z₂ := z0 * ρ₀
                have hp₀ : P6V.Partner χ C0 D (z0⁻¹ * z₂) := by simpa [z₂] using hρ₀
                refine ⟨D, hD, z₂, linkCoeff_unit hirr o hC0 (hUnit C0 hC0) hp₀, ?_⟩
                intro C hC z hne hnz
                let ρ := z⁻¹ * z₂
                have hp : P6V.Partner χ C D ρ := by
                  by_contra hp
                  exact hnz (by rw [linkCoeff_at_facet hirr o hC, ite_eq_right hp])
                obtain ⟨hCoords, hTie⟩ := hDom C hC ρ hp
                have hvec : geoRep (ρ * ρ₀⁻¹) θ₀ = geoRep z⁻¹ θ := by
                  change F16.CoxeterSystem.geometricRepresentation cs (ρ * ρ₀⁻¹)
                    (F16.CoxeterSystem.geometricRepresentation cs z0⁻¹ θ) = geoRep z⁻¹ θ
                  rw [← F16.Glue.geometricRepresentation_mul_apply]
                  simp [geoRep, ρ, z₂, mul_assoc]
                refine later_of_coord_le hη hgeneric hRank hC0 hC hne (fun i => ?_) ?_
                · change θ₀ i ≤ (geoRep z⁻¹ θ) i
                  rw [← hvec]
                  exact hCoords i
                · intro hz
                  have hEqual : geoRep (ρ * ρ₀⁻¹) θ₀ = θ₀ := by rw [hvec, hz]
                  have hZero (k : I →₀ ℝ) (hk : k ∈ K) (g : I →₀ ℝ) (hg : P6DOM.IsG χ C k g) :
                      P6V.lpt χ k - g = 0 := by
                    have he : g = geoRep ρ (P6V.lpt χ k) :=
                      HXP6JUAux.eq_of_cluster_pairings hirr hC
                        (fun b hb => (hg b hb).trans (hp b hb k (hKD hk)).symm)
                    rw [he]
                    exact hTie hEqual k hk
                  rcases order hirr C0 hC0 C hC hZero with he | hchain
                  · exact (congrArg rk he).le
                  · exact (rank_lt_of_flip_chain hFlip hchain).le
              have hSpan (c : Finset (CPFVtx I) → ℤ)
                  (hc : F1.bd K d ((Fintype.card I : ℤ) - 2) (fun s => c s.val) = 0) :
                  ∃ k : Finset (I →₀ ℝ) → W → ℤ, letI : Fintype W := Fintype.ofFinite W
                    ∀ s ∈ F1.faces K d, c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s := by as_aux_lemma =>
                obtain ⟨θ, hθone⟩ := exists_unit_simple_pairings cs
                have hθ (i : I) : 0 < gram M θ (Finsupp.single i 1) := by rw [hθone]; exact zero_lt_one
                obtain ⟨η, hη, hgeneric⟩ := exists_generic_pair cs hθone
                obtain ⟨rk, hrk, hflip⟩ := exists_flip_rank hirr χ hθ
                let : Fintype W := Fintype.ofFinite W
                let indices := clusters χ ×ˢ (Finset.univ : Finset W)
                have memPair (p : Finset (I →₀ ℝ) × W) : p ∈ indices ↔ p.1 ∈ clusters χ := by
                  simp [indices]
                let score : W → ℝ := fun z =>
                  CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
                have hscore : Function.Injective score := hgeneric
                let key : (Finset (I →₀ ℝ) × W) → ℝ ×ₗ ℕ := fun p => toLex (-score p.2, rk p.1)
                have hkey : Set.InjOn key (indices : Set (Finset (I →₀ ℝ) × W)) := by
                  intro p hp q hq he
                  have hs : -score p.2 = -score q.2 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).1) he
                  have hr : rk p.1 = rk q.1 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) he
                  exact Prod.ext (hrk p.1 ((memPair p).mp hp) q.1 ((memPair q).mp hq) hr)
                    (hscore (neg_inj.mp hs))
                have horder (p q : Finset (I →₀ ℝ) × W) :
                    key q < key p ↔ P6LF.later (cs := cs) θ η rk p.1 p.2 q.1 q.2 := by
                  change toLex (-score q.2, rk q.1) < toLex (-score p.2, rk p.1) ↔
                    score p.2 < score q.2 ∨ (p.2 = q.2 ∧ rk q.1 < rk p.1)
                  simp only [Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff, neg_inj]
                  constructor
                  · rintro (h | ⟨h, hr⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨(hscore h).symm, hr⟩
                  · rintro (h | ⟨h, hr⟩)
                    · exact Or.inl h
                    · exact Or.inr ⟨congrArg score h.symm, hr⟩
                let face := fun p : Finset (I →₀ ℝ) × W => cfacet χ p.1 p.2
                let chain := fun p : Finset (I →₀ ℝ) × W => LKc χ o p.1 p.2
                let boundary := F1.bd (cpf cs χ) ((Fintype.card I : ℤ) - 1) ((Fintype.card I : ℤ) - 2)
                let cycle : (Finset (CPFVtx I) → ℤ) → Prop := fun f => boundary (fun s => f s.1) = 0
                have hsub : ∀ f, cycle f → ∀ d ∈ indices, ∀ a : ℤ,
                    cycle (fun s => f s - a * chain d s) := by
                  intro f hf d hd a
                  have hdCycle : boundary (fun s => chain d s.1) = 0 :=
                    HXP6S4CAux.cycle_of_partner_exists hirr ((memPair d).mp hd)
                      (fun _ hC => HXP6S3Aux.partner_exists hirr hC ((memPair d).mp hd)) ho d.2
                  change boundary (fun s => f s.1) = 0 at hf
                  change boundary (fun s => f s.1 - a * chain d s.1) = 0
                  have hcoeff : (fun s : F1.faces (cpf cs χ) ((Fintype.card I : ℤ) - 1) =>
                      f s.1 - a * chain d s.1) = (fun s => f s.1) - a • (fun s => chain d s.1) := by
                    funext s
                    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                  rw [hcoeff, map_sub, map_smul, hf, hdCycle, smul_zero, sub_self]
                have hpivot : ∀ f, cycle f → ∀ p ∈ indices, f (face p) ≠ 0 →
                    (∀ q ∈ indices, q ≠ p → f (face q) ≠ 0 → key q < key p) →
                    ∃ d ∈ indices, (chain d (face p) = 1 ∨ chain d (face p) = -1) ∧
                      ∀ q ∈ indices, q ≠ p → chain d (face q) ≠ 0 → key q < key p := by
                  intro f hf p hp hfp hlast
                  have hpLast : P6LF.IsLastFacet χ θ η rk f p.1 p.2 := by
                    refine ⟨hfp, ?_⟩
                    intro C hC z hne hnz
                    apply (horder p (C, z)).mp
                    exact hlast (C, z) ((memPair (C, z)).mpr hC)
                      (fun he => hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩) hnz
                  obtain ⟨D, hD, z, hunit, hsmall⟩ := leadingFacet θ η hθ hη hgeneric rk hrk hflip f hf p.1 ((memPair p).mp hp) p.2 hpLast
                  refine ⟨(D, z), (memPair (D, z)).mpr hD, hunit, ?_⟩
                  intro q hq hne hnz
                  exact (horder p q).mpr (hsmall q.1 ((memPair q).mp hq) q.2
                    (fun h => hne (Prod.ext h.1 h.2)) hnz)
                obtain ⟨k, hk⟩ := span_of_unit_last indices key face chain cycle hkey hsub hpivot c hc
                refine ⟨fun D z => k (D, z), ?_⟩
                intro s hs
                obtain ⟨C, hC, z, rfl⟩ := topFace_eq_cfacet hs
                simpa only [indices, face, chain, Finset.sum_product] using hk (C, z) ((memPair (C, z)).mpr hC)
              refine ⟨L, (hGeneration L).mpr ?_, hKill, fun hn => (hn hirr).elim, hEquiv⟩
              intro c
              let cExt := F1.Bridge.extZ K d c.val
              have hc : (fun s : F1.faces K d => cExt s.val) = c.val :=
                funext fun s => F1.Bridge.extZ_of_mem c.val s.property
              have hd : (Fintype.card I : ℤ) - 2 = d - 1 := by dsimp [d]; omega
              obtain ⟨k, hk⟩ := hSpan cExt (by rw [hd, hc]; exact LinearMap.mem_ker.mp c.property)
              obtain ⟨φ, hφ⟩ := phi_onto hirr o hUnit k hk
              refine ⟨HXP6DUALHAux.ofFun K d φ, ?_⟩
              apply Subtype.ext
              funext s
              change P6THAW.Phi χ o (P6DUALH.coch K d (HXP6DUALHAux.ofFun K d φ)) s.val = c.val s
              rw [phi_congr (fun t ht => HXP6DUALHAux.coch_ofFun φ ⟨t, ht⟩), ← hφ s.val s.property]
              exact congrFun hc s
            · exact (hirr (hAtomic.resolve_left (by omega))).elim
    by_cases hAtomic : Fintype.card I ≤ 1 ∨ IsIrreducible M
    · exact hIntegralBase I W M cs χ hAtomic
    · exact integral_of_components χ hAtomic hIntegralBase

end

end PaperVII

/-! Bridge to the library: each local abbreviation is the library object. -/
theorem QGBridge.bridge_V : @PaperVII.V = @FoldedClusterFan.V := rfl
