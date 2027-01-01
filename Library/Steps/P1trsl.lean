/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1t73np
public import Library.Steps.P1t62p
public import Library.Steps.P1t51bt
public import Library.Steps.P1t51as
public import Library.Steps.P1l41

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1TRSL

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- Theorem 6.2 for the full parking complex. -/
def TSLF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      -- the length-LEX listings exist
      (∃ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs) ∧
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        -- the length-LEX listing is a shelling with these restriction faces
        LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (zs i)) (fun i => pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i)) ∧
        ∀ σ : Finset (FussVtx B), σ ∈ cpfL cs χ m → σ.Nonempty →
          -- a translate of it by some k prescribes sigma
          (∃ k : W,
            LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (k * zs i)) (fun i => pf χ (Tset cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
            ∀ i < N, σ ⊆ pf χ (Cs i) (k * zs i) → σ ⊆ pf χ (Tset cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
          -- hence the costar is pure and shellable of dimension n - 1
          IsComplex (LFR2A1.costar (cpfL cs χ m) σ) ∧
          (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
            LFR2A1.IvData (LFR2A1.costar (cpfL cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
          SHL.Shellable (LFR2A1.costar (cpfL cs χ m) σ) ∧
          dim (LFR2A1.costar (cpfL cs χ m) σ) = dim (cpfL cs χ m)

/-- Theorem 6.2 for the positive parking complex. -/
def TSLP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs (P1T51B.swapC χ) m ρ →
      -- the length-LEX listings exist
      (∃ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), P1T51B.IsPosList cs χ m ρ N Cs zs) ∧
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), P1T51B.IsPosList cs χ m ρ N Cs zs →
        -- the length-LEX listing is a shelling with these restriction faces
        LFR2A1.IvData (P1T51B.cpfPos cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (zs i)) (fun i => pf χ (P1T51BT.Tplus cs χ m ρ (Cs i) (zs i)) (zs i)) ∧
        ∀ σ : Finset (FussVtx B), σ ∈ P1T51B.cpfPos cs χ m → σ.Nonempty →
          -- a translate of it by some k prescribes sigma
          (∃ k : W,
            LFR2A1.IvData (P1T51B.cpfPos cs χ m) (Fintype.card B) N (fun i => pf χ (Cs i) (k * zs i)) (fun i => pf χ (P1T51BT.Tplus cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
            ∀ i < N, σ ⊆ pf χ (Cs i) (k * zs i) → σ ⊆ pf χ (P1T51BT.Tplus cs χ m ρ (Cs i) (zs i)) (k * zs i)) ∧
          -- hence the costar is pure and shellable of dimension n - 1
          IsComplex (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) ∧
          (∃ (N' : ℕ) (Fc' τ' : ℕ → Finset (FussVtx B)),
            LFR2A1.IvData (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) (Fintype.card B) N' Fc' τ') ∧
          SHL.Shellable (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) ∧
          dim (LFR2A1.costar (P1T51B.cpfPos cs χ m) σ) = dim (P1T51B.cpfPos cs χ m)

/-- both complexes. -/
def UNIT_P1TRSL : Prop := TSLF ∧ TSLP

end P1TRSL

namespace HXP1TRSLAux

open F1 F16 F18 FUSS P1OF P1T51B P1T51BT
open F49.ProdApiAuxBlock HXP1L43AAux
open scoped BigOperators

attribute [local instance] FussVtx.linearOrder
attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

local notation "Labels" B:max => (B →₀ ℝ) × ℕ
local notation "σg" => CoxeterSystem.geometricRepresentation

set_option maxHeartbeats 2000000
set_option quotPrecheck false

section Listings

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

omit [DecidableEq B] in
theorem positiveListing {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ}
    (hρ : IsLabOrd cs (swapC χ) m ρ) :
    ∃ N Cs zs, IsPosList cs χ m ρ N Cs zs := by
  classical
  let : Fintype W := Fintype.ofFinite W
  let pairs := ((gammaP χ m).filter fun C =>
    C.card = Fintype.card B ∧ ∀ a ∈ C, a.1 ∈ positiveRoots cs) ×ˢ (Finset.univ : Finset W)
  have mem_pairs (q : Finset (Labels B) × W) :
      q ∈ pairs ↔ IsCl χ m q.1 ∧ ∀ a ∈ q.1, a.1 ∈ positiveRoots cs := by
    simp only [pairs, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter, IsCl, and_assoc]
  let ranks (C : Finset (Labels B)) := ((C.image (H χ m)).image ρ).sort (· ≤ ·)
  let number (w : W) := ((Fintype.equivFin W) w).val
  let key (q : Finset (Labels B) × W) := cs.length (q.2 * χ.prod false) :: number q.2 :: ranks q.1
  have liftLabels {C : Finset (Labels B)} (hC : C ⊆ labelsM cs m) :
      C.image (H χ m) ⊆ labelsM cs m := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact HXP1T51BAux.Half.halfStep_mem_labels χ m hm a (hC ha)
  have inj : Set.InjOn key ↑pairs := by
    intro q hq q' hq' he
    obtain ⟨hw, hr⟩ := List.cons.inj (List.cons.inj he).2
    have hqL := HXP1T51BAux.P1MIN3.cl_sub_labels ((mem_pairs q).1 hq).1
    have hq'L := HXP1T51BAux.P1MIN3.cl_sub_labels ((mem_pairs q').1 hq').1
    refine Prod.ext ((Finset.image_eq_image_iff_of_injOn
      (HXP1T51BAux.halfStep_injOn χ hm) hqL hq'L).1 ?_) ((Fintype.equivFin W).injective (Fin.ext hw))
    apply (Finset.image_eq_image_iff_of_injOn hρ.1 (liftLabels hqL) (liftLabels hq'L)).1
    simpa only [ranks, Finset.sort_toFinset] using congrArg List.toFinset hr
  obtain ⟨N, q, hmem, hcov, huniq, hord⟩ := HXP1LISTXAux.enumerateByKey pairs (∅, 1) key inj
  refine ⟨N, fun i => (q i).1, fun i => (q i).2, fun i hi => (mem_pairs _).1 (hmem i hi), ?_, ?_, ?_⟩
  · intro C w hC hpos
    obtain ⟨i, hi, he⟩ := hcov (C, w) ((mem_pairs _).2 ⟨hC, hpos⟩)
    exact ⟨i, hi, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro i hi j hj hC hw
    exact huniq i hi j hj (Prod.ext hC hw)
  · intro i j hij hj
    have he := hord i j hij hj
    change List.Lex (· < ·) (cs.length ((q i).2 * χ.prod false) :: number (q i).2 :: ranks (q i).1)
      (cs.length ((q j).2 * χ.prod false) :: number (q j).2 :: ranks (q j).1) at he
    refine ⟨List.head_le_of_lt he, ?_⟩
    intro hw
    change (q i).2 = (q j).2 at hw
    rw [hw] at he
    have hx : List.Lex (· < ·) (ranks (q i).1) (ranks (q j).1) :=
      List.lex_cons_iff.mp (List.lex_cons_iff.mp he)
    unfold lexLt
    convert hx using 4

theorem prescribedCostar {V : Type} [LinearOrder V] {K : Finset (Finset V)} {n N : ℕ}
    {F R : ℕ → Finset V} {s : Finset V} (hK : IsComplex K) (hI : LFR2A1.IvData K n N F R)
    (hs : s ∈ K) (hn : s.Nonempty) (hP : ∀ i < N, s ⊆ F i → s ⊆ R i) :
    IsComplex (LFR2A1.costar K s) ∧
      (∃ N' F' R', LFR2A1.IvData (LFR2A1.costar K s) n N' F' R') ∧
      SHL.Shellable (LFR2A1.costar K s) ∧ dim (LFR2A1.costar K s) = dim K := by
  obtain ⟨_, _, ⟨N', _, _, _, _, hcost⟩, hcx, hsh, hd⟩ :=
    LFR2A1.A1_shelling_criterion K n N F R s hK hI hs hn hP
  exact ⟨hcx, ⟨N', _, _, hcost⟩, hsh, hd⟩

end Listings

private theorem listFirstDifference {xs ys : List ℕ} (he : List.Lex (· < ·) xs ys)
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (hc : xs.length = ys.length) :
    ∃ a ∈ xs, a ∉ ys ∧ ∀ b < a, b ∈ xs ↔ b ∈ ys := by
  induction he with
  | nil => simp at hc
  | @rel x xs y ys hxy =>
    obtain ⟨hx, _⟩ := List.pairwise_cons.mp hx
    obtain ⟨hy, _⟩ := List.pairwise_cons.mp hy
    have ny (b : ℕ) (h : b < y) : b ∉ y :: ys := by
      simp only [List.mem_cons]
      exact fun hb => hb.elim (fun e => (ne_of_lt h) e) (fun hb => (not_lt_of_ge (hy b hb).le) h)
    refine ⟨x, List.mem_cons_self, ny x hxy, fun b hb => ?_⟩
    have nx : b ∉ x :: xs := by
      simp only [List.mem_cons]
      exact fun he => he.elim (fun e => (ne_of_lt hb) e) (fun e => (not_lt_of_ge (hx b e).le) hb)
    exact ⟨fun h => (nx h).elim, fun h => (ny b (hb.trans hxy) h).elim⟩
  | @cons x xs ys he ih =>
    obtain ⟨hx₀, hx⟩ := List.pairwise_cons.mp hx
    obtain ⟨_, hy⟩ := List.pairwise_cons.mp hy
    obtain ⟨a, ha, hn, hl⟩ := ih hx hy (Nat.succ.inj hc)
    refine ⟨a, List.mem_cons_of_mem x ha, ?_, fun b hb => ?_⟩
    · simp [hn, (hx₀ a ha).ne']
    · simp only [List.mem_cons, hl b hb]

/-- On equally sized rank sets, LEX compares membership at the smallest rank where the sets differ. -/
private theorem finsetFirstDifference {s t : Finset ℕ} (hc : s.card = t.card) :
    List.Lex (· < ·) s.sort t.sort ↔ ∃ a ∈ s, a ∉ t ∧ ∀ b < a, b ∈ s ↔ b ∈ t := by
  have mp {s t : Finset ℕ} (hc : s.card = t.card) (h : List.Lex (· < ·) s.sort t.sort) :
      ∃ a ∈ s, a ∉ t ∧ ∀ b < a, b ∈ s ↔ b ∈ t := by
    simpa only [Finset.mem_sort] using
      listFirstDifference h s.sortedLT_sort.pairwise t.sortedLT_sort.pairwise (by simpa only [Finset.length_sort])
  refine ⟨mp hc, ?_⟩
  rintro ⟨a, ha, hn, hl⟩
  rcases lt_trichotomy s.sort t.sort with h | h | h
  · exact List.lex_lt.mp h
  · have he : s = t := by simpa only [Finset.sort_toFinset] using congrArg List.toFinset h
    exact (hn (he ▸ ha)).elim
  · obtain ⟨b, hb, hbn, hbl⟩ := mp hc.symm (List.lex_lt.mp h)
    rcases lt_trichotomy a b with h | rfl | h
    · exact (hn ((hbl a h).2 ha)).elim
    · exact (hn hb).elim
    · exact (hbn ((hl b h).2 hb)).elim

section Components

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {P : ParaPres B W}
  (h : PD cs χ P)

local notation:max "liftAt(" j ")" => liftLab (P.e j)
local notation:max "labelType(" j ")" => Labels (P.Q j).B
local notation:max "joined(" s ")" => Finset.univ.biUnion (fun j => (s j).image (liftAt(j)))
local notation:max "labelSet(" j "," m ")" => labelsM (P.Q j).cs m

include h

omit [DecidableEq B] in
theorem componentLabel {m : ℕ} {j : Fin P.r} {a : labelType(j)} (ha : a ∈ labelSet(j, m)) : liftAt(j) a ∈ labelsM cs m :=
  (lift_label_iff cs (P.Q j).cs (P.e j) (h.e_inj j) (h.mat j) m a ((label_iff _ _ _).1 ha).1).2 ha

omit [Fintype B] [Finite W] in
theorem joinedLabel {m : ℕ} {s : ∀ j, Finset (labelType(j))} {j : Fin P.r} {a : labelType(j)}
    (ha : a ∈ labelSet(j, m)) : liftAt(j) a ∈ joined(s) ↔ a ∈ s j := by
  classical
  constructor
  · intro hx
    obtain ⟨j', _, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hx'
    have eq : j = j' := block_eq h ((label_iff _ _ _).1 ha).1 (congrArg Prod.fst he.symm)
    subst j'
    exact (lift_injective (h.e_inj j) he) ▸ hu
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩

theorem componentJoin {m : ℕ} {s : ∀ j, Finset (labelType(j))} {t : ∀ j, Finset (labelType(j))}
    (hs : ∀ j, s j ⊆ labelSet(j, m)) : joined(s) ⊆ joined(t) ↔ ∀ j, s j ⊆ t j := by
  classical
  constructor
  · intro hst j a ha
    exact (joinedLabel h (hs j ha)).mp (hst ((joinedLabel h (hs j ha)).mpr ha))
  · intro hst a ha
    obtain ⟨j, hj, ha'⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ (hst j hx)⟩

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem componentGroupMul (g u : ∀ j, (P.Q j).G) : pelt P (g * u) = pelt P g * pelt P u := by
  apply F16.Glue.geometricRepresentation_injective cs
  apply Finsupp.lhom_ext
  intro i x
  obtain ⟨j, i, rfl⟩ := h.cov i
  change σg cs (pelt P (g * u)) (Finsupp.single (P.e j i) x) =
    σg cs (pelt P g * pelt P u) (Finsupp.single (P.e j i) x)
  rw [← Finsupp.mapDomain_single, pelt_act h, F16.Glue.geometricRepresentation_mul_apply,
    pelt_act h, pelt_act h, Pi.mul_apply, F16.Glue.geometricRepresentation_mul_apply]

theorem componentGroupInv (g : ∀ j, (P.Q j).G) : pelt P g⁻¹ = (pelt P g)⁻¹ := by
  have hone : pelt P (1 : ∀ j, (P.Q j).G) = 1 := by
    apply mul_left_cancel (a := pelt P (1 : ∀ j, (P.Q j).G))
    rw [← componentGroupMul h, one_mul, mul_one]
  apply eq_inv_of_mul_eq_one_left
  rw [← componentGroupMul h, inv_mul_cancel, hone]

omit [DecidableEq B] in
theorem componentPositive {j : Fin P.r} {a : labelType(j)} {m : ℕ} (ha : a ∈ labelSet(j, m)) :
    (liftAt(j) a).1 ∈ positiveRoots cs ↔ a.1 ∈ positiveRoots (P.Q j).cs :=
  pos_map_iff cs (P.Q j).cs (P.e j) (h.e_inj j) (h.mat j) ((label_iff _ _ _).1 ha).1

theorem componentLabels {m : ℕ} (hm : 1 ≤ m) (f : Finset (Labels B)) :
    f ∈ gammaP χ m ↔ ∃ s : ∀ j, Finset (labelType(j)), (∀ j, s j ∈ gammaP (P.Q j).chi m) ∧ joined(s) = f := by
  classical
  let P' : ParaPres B W := { P with Q := fun j => { P.Q j with chi := P1F1.swapC (P.Q j).chi } }
  have h' : PD cs (P1F1.swapC χ) P' :=
    ⟨h.gen, h.mat, fun j i => congrArg Bool.not (h.col j i), h.inj, h.cross, h.cov⟩
  have same (j) {a b : labelType(j)} (ha : a ∈ labelSet(j, m)) (hb : b ∈ labelSet(j, m)) :
      CompatP χ m (liftAt(j) a) (liftAt(j) b) ↔ CompatP (P.Q j).chi m a b :=
    (compat_swap χ m _ _).trans ((compat_same h' j m hm ha hb).trans (compat_swap _ m a b).symm)
  constructor
  · intro hf
    obtain ⟨hfl, hc⟩ := (HXP1T51BAux.face_iff χ).1 hf
    let s (j : Fin P.r) := (labelSet(j, m)).filter fun a => liftAt(j) a ∈ f
    refine ⟨s, ?_, ?_⟩
    · intro j
      refine (HXP1T51BAux.face_iff _).2 ⟨Finset.filter_subset _ _, ?_⟩
      intro a ha b hb hab
      obtain ⟨hal, haf⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbl, hbf⟩ := Finset.mem_filter.mp hb
      exact (same j hal hbl).1 (hc _ haf _ hbf ((lift_injective (h.e_inj j)).ne hab))
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, s, Finset.mem_filter]
      constructor
      · rintro ⟨j, b, ⟨_, hb⟩, rfl⟩
        exact hb
      · intro ha
        obtain ⟨j, b, hb, rfl⟩ := label_cover h m (hfl ha)
        exact ⟨j, b, ⟨hb, ha⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have parts (j) := (HXP1T51BAux.face_iff _).1 (hs j)
    have locate (a) (ha : a ∈ joined(s)) : ∃ j b, b ∈ s j ∧ liftAt(j) b = a := by
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] using ha
    refine (HXP1T51BAux.face_iff χ).2 ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨j, b, hb, rfl⟩ := locate _ ha
      exact componentLabel h ((parts j).1 hb)
    · intro a ha b hb hab
      obtain ⟨j, x, hx, rfl⟩ := locate _ ha
      obtain ⟨k, y, hy, rfl⟩ := locate _ hb
      by_cases eq : j = k
      · subst k
        exact (same j ((parts j).1 hx) ((parts j).1 hy)).2
          ((parts j).2 x hx y hy (fun e => hab (congrArg _ e)))
      · exact (compat_swap χ m _ _).2 (compat_different h' eq m hm ((parts j).1 hx) ((parts k).1 hy))

omit [Fintype B] [Finite W] in
theorem componentCard {m : ℕ} {s : ∀ j, Finset (labelType(j))} (hs : ∀ j, s j ⊆ labelSet(j, m)) :
    (joined(s)).card = ∑ j, (s j).card := by
  classical
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (lift_injective (h.e_inj j))
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw
    exact hjk (block_eq h ((label_iff _ _ _).1 (hs j ha)).1 (congrArg Prod.fst he.symm))

theorem componentClusters {m : ℕ} (hm : 1 ≤ m) (hrank : ∑ j, Fintype.card (P.Q j).B = Fintype.card B)
    (C : Finset (Labels B)) :
    IsCl χ m C ↔ ∃ s : ∀ j, Finset (labelType(j)), (∀ j, IsCl (P.Q j).chi m (s j)) ∧ joined(s) = C := by
  classical
  constructor
  · rintro ⟨hC, hc⟩
    obtain ⟨s, hs, rfl⟩ := (componentLabels h hm C).1 hC
    have hle (j : Fin P.r) : (s j).card ≤ Fintype.card (P.Q j).B := by
      obtain ⟨C', hC', hsub⟩ := P1MIN4.lem43b_proved _ _ _ (P.Q j).cs (P.Q j).irr _ _ hm (s j) (hs j)
      exact (Finset.card_le_card hsub).trans hC'.2.le
    have he := componentCard h (fun j => ((HXP1T51BAux.face_iff _).1 (hs j)).1)
    refine ⟨s, fun j => ⟨hs j, le_antisymm (hle j) ?_⟩, rfl⟩
    by_contra! hlt
    have hsum := Finset.sum_lt_sum (fun k (_ : k ∈ Finset.univ) => hle k) ⟨j, Finset.mem_univ j, hlt⟩
    omega
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(componentLabels h hm _).2 ⟨s, fun j => (hs j).1, rfl⟩,
      (componentCard h (fun j => HXP1T51BAux.P1MIN3.cl_sub_labels (hs j))).trans
        (by simpa only [fun j => (hs j).2] using hrank)⟩

omit [DecidableEq B] in
theorem componentLam (j : Fin P.r) (a : labelType(j)) :
    lamL χ (liftAt(j) a) = Finsupp.mapDomain (P.e j) (lamL (P.Q j).chi a) := by
  change TWU.lamV χ (Finsupp.mapDomain (P.e j) a.1) = Finsupp.mapDomain (P.e j) (TWU.lamV (P.Q j).chi a.1)
  rw [LD1Aux.lam_eq_cw_xv cs χ, LD1Aux.lam_eq_cw_xv (P.Q j).cs (P.Q j).chi, xv_block h, prod_block h]

omit [DecidableEq B] [Finite W] in
theorem componentAlt (j : Fin P.r) (n : ℕ) (b : Bool) (v : (P.Q j).B →₀ ℝ) :
    σg cs (altProd (χ.prod b) (χ.prod (!b)) n) (Finsupp.mapDomain (P.e j) v) =
      Finsupp.mapDomain (P.e j) (σg (P.Q j).cs (altProd ((P.Q j).chi.prod b) ((P.Q j).chi.prod (!b)) n) v) := by
  induction n generalizing b with
  | zero => simp only [altProd, F16.Glue.geometricRepresentation_one_apply]
  | succ n ih =>
    simp only [altProd, F16.Glue.geometricRepresentation_mul_apply]
    have he := ih (!b)
    rw [Bool.not_not] at he
    rw [he, prod_block h]

omit [DecidableEq B] in
theorem componentOrder (j : Fin P.r) : (P.Q j).chi.order ≤ χ.order := by
  have hp (n : ℕ) (v : (P.Q j).B →₀ ℝ) :
      σg cs ((χ.prod true * χ.prod false) ^ n) (Finsupp.mapDomain (P.e j) v) =
        Finsupp.mapDomain (P.e j) (σg (P.Q j).cs (((P.Q j).chi.prod true * (P.Q j).chi.prod false) ^ n) v) := by
    induction n with
    | zero => simp only [pow_zero, F16.Glue.geometricRepresentation_one_apply]
    | succ n ih => simp only [pow_succ', F16.Glue.geometricRepresentation_mul_apply, ih, prod_block h]
  have he : ((P.Q j).chi.prod true * (P.Q j).chi.prod false) ^ χ.order = 1 := by
    apply F16.Glue.geometricRepresentation_injective (P.Q j).cs
    apply LinearMap.ext
    intro v
    apply Finsupp.mapDomain_injective (h.e_inj j)
    rw [← hp, show (χ.prod true * χ.prod false) ^ χ.order = 1 from pow_orderOf_eq_one _]
    simp only [F16.Glue.geometricRepresentation_one_apply]
  exact Nat.le_of_dvd (orderOf_pos _) (orderOf_dvd_of_pow_eq_one he)

/-- A positive root first occurs in the slice of its own component, even when the global order is larger. -/
theorem componentSlice (j : Fin P.r) {x : (P.Q j).B →₀ ℝ} (hx : x ∈ positiveRoots (P.Q j).cs) :
    sliceOf χ (Finsupp.mapDomain (P.e j) x) = sliceOf (P.Q j).chi x ∧
      1 ≤ sliceOf (P.Q j).chi x ∧ sliceOf (P.Q j).chi x ≤ (P.Q j).chi.order := by
  classical
  obtain ⟨n, hn, hl⟩ := HXP1L41Aux.layer_exists (P.Q j).chi (P.Q j).irr true hx
  have hloc : InSlice (P.Q j).chi (n + 1) x := (HXP1L41Aux.inSlice_succ (P.Q j).chi _ _).2 ⟨hn, hl⟩
  have hmem : InSlice (P.Q j).chi (sliceOf (P.Q j).chi x) x :=
    Nat.sInf_mem (s := {s | InSlice (P.Q j).chi s x}) ⟨_, hloc⟩
  obtain ⟨i, hi, hix⟩ := hmem.2.2
  have hglob : InSlice χ (sliceOf (P.Q j).chi x) (Finsupp.mapDomain (P.e j) x) := by
    exact ⟨hmem.1, hmem.2.1.trans (componentOrder h j), P.e j i, (h.col j i).symm.trans hi,
      by
        have hh := componentAlt h j (sliceOf (P.Q j).chi x - 1) true (simpleRoot i)
        simp only [Bool.not_true] at hh
        rw [← mapDomain_simpleRoot, hh, hix]⟩
  refine ⟨le_antisymm (Nat.sInf_le hglob) ?_, hmem.1, hmem.2.1⟩
  set s := sliceOf χ (Finsupp.mapDomain (P.e j) x)
  have hS : InSlice χ s (Finsupp.mapDomain (P.e j) x) :=
    Nat.sInf_mem (s := {s | InSlice χ s (Finsupp.mapDomain (P.e j) x)}) ⟨_, hglob⟩
  by_contra! hs
  obtain ⟨b, hb, he⟩ := hS.2.2
  obtain ⟨k, i, rfl⟩ := h.cov b
  have hh := componentAlt h k (s - 1) true (simpleRoot i)
  simp only [Bool.not_true] at hh
  rw [← mapDomain_simpleRoot, hh] at he
  have hj : j = k := block_eq h ((F16.mem_aPos _ _).2 (Or.inl hx)) he.symm
  subst k
  have hloc' : InSlice (P.Q j).chi s x :=
    ⟨hS.1, hs.le.trans hmem.2.1, i, (h.col j i).trans hb, Finsupp.mapDomain_injective (h.e_inj j) he⟩
  exact (not_le_of_gt hs) (Nat.sInf_le hloc')

omit h in
private theorem layerBefore {d s t k l : ℕ} (hs : 1 ≤ s) (hs' : s ≤ d) (ht : 1 ≤ t) (ht' : t ≤ d) :
    s + (k - 1) * d < t + (l - 1) * d ↔ (k - 1 < l - 1 ∨ k - 1 = l - 1 ∧ s < t) := by
  have step {s t p q : ℕ} (hs : s ≤ d) (ht : 1 ≤ t) (hpq : p < q) : s + p * d < t + q * d := by
    have he : d + p * d = (p + 1) * d := by rw [Nat.add_mul]; omega
    have hm : (p + 1) * d ≤ q * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hpq)
    omega
  rcases lt_trichotomy (k - 1) (l - 1) with hlt | he | hgt
  · exact iff_of_true (step hs' ht hlt) (Or.inl hlt)
  · simp [he]
  · have hn := step ht' hs hgt
    omega

omit h in
private theorem layerBounds {d s k m : ℕ} (hs : 1 ≤ s) (hs' : s ≤ d) (hk : k ≤ m) (hk' : 1 ≤ k) :
    0 < s + (k - 1) * d ∧ s + (k - 1) * d < m * d + 1 := by
  have he : d + (k - 1) * d = k * d := calc
    _ = (k - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    _ = _ := by rw [Nat.sub_add_cancel hk']
  have hm := Nat.mul_le_mul_right d hk
  omega

theorem componentLabOrder {m : ℕ} {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ) (j : Fin P.r) :
    IsLabOrd (P.Q j).cs (P.Q j).chi m (fun a => ρ (liftAt(j) a)) := by
  classical
  refine ⟨fun a ha b hb he => lift_injective (h.e_inj j) (hρ.1 (componentLabel h ha) (componentLabel h hb) he), ?_⟩
  intro a ha b hb hab
  apply hρ.2 _ (componentLabel h ha) _ (componentLabel h hb)
  obtain ⟨ha', hka, _⟩ := (label_iff _ _ a).1 ha
  obtain ⟨hb', hkb, _⟩ := (label_iff _ _ b).1 hb
  have hneg (i : (P.Q j).B) (k : ℕ) :
      pos χ m (liftAt(j) (-simpleRoot i, k)) = if (P.Q j).chi.colour i = false then 0 else m * χ.order + 1 := by
    change pos χ m (Finsupp.mapDomain (P.e j) (-simpleRoot i), k) = _
    rw [mapDomain_neg_simpleRoot, HXP1L41Aux.pos_neg, ← h.col j i]
  have hpos {x : (P.Q j).B →₀ ℝ} (hx : x ∈ positiveRoots (P.Q j).cs) (k : ℕ) :
      pos χ m (liftAt(j) (x, k)) = sliceOf (P.Q j).chi x + (k - 1) * χ.order := by
    change pos χ m (Finsupp.mapDomain (P.e j) x, k) = _
    have hp : Finsupp.mapDomain (P.e j) x ∈ positiveRoots cs :=
      (pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) ((F16.mem_aPos _ _).2 (Or.inl hx))).2 hx
    rw [HXP1L41Aux.pos_pos χ m hp.2, (componentSlice h j hx).1]
  rcases (F16.mem_aPos _ _).1 ha' with haP | ⟨i, hi⟩ <;>
    rcases (F16.mem_aPos _ _).1 hb' with hbP | ⟨k, hk⟩
  · obtain ⟨_, sa, sa'⟩ := componentSlice h j haP
    obtain ⟨_, sb, sb'⟩ := componentSlice h j hbP
    rw [show a = (a.1, a.2) from rfl, show b = (b.1, b.2) from rfl,
      HXP1L41Aux.pos_pos _ _ haP.2, HXP1L41Aux.pos_pos _ _ hbP.2, layerBefore sa sa' sb sb'] at hab
    rw [show a = (a.1, a.2) from rfl, show b = (b.1, b.2) from rfl, hpos haP, hpos hbP,
      layerBefore sa (sa'.trans (componentOrder h j)) sb (sb'.trans (componentOrder h j))]
    exact hab
  · obtain ⟨_, sa, sa'⟩ := componentSlice h j haP
    have ha0 := layerBounds sa sa' hka.2 hka.1
    have ha1 := layerBounds sa (sa'.trans (componentOrder h j)) hka.2 hka.1
    rw [show a = (a.1, a.2) from rfl, show b = (-simpleRoot k, b.2) from Prod.ext hk rfl,
      HXP1L41Aux.pos_pos _ _ haP.2, HXP1L41Aux.pos_neg] at hab
    rw [show a = (a.1, a.2) from rfl, show b = (-simpleRoot k, b.2) from Prod.ext hk rfl, hpos haP, hneg]
    split_ifs at hab ⊢ <;> omega
  · obtain ⟨_, sb, sb'⟩ := componentSlice h j hbP
    have hb0 := layerBounds sb sb' hkb.2 hkb.1
    have hb1 := layerBounds sb (sb'.trans (componentOrder h j)) hkb.2 hkb.1
    rw [show a = (-simpleRoot i, a.2) from Prod.ext hi rfl, show b = (b.1, b.2) from rfl,
      HXP1L41Aux.pos_neg, HXP1L41Aux.pos_pos _ _ hbP.2] at hab
    rw [show a = (-simpleRoot i, a.2) from Prod.ext hi rfl, show b = (b.1, b.2) from rfl, hneg, hpos hbP]
    split_ifs at hab ⊢ <;> omega
  · rw [show a = (-simpleRoot i, a.2) from Prod.ext hi rfl,
      show b = (-simpleRoot k, b.2) from Prod.ext hk rfl, HXP1L41Aux.pos_neg, HXP1L41Aux.pos_neg] at hab
    rw [show a = (-simpleRoot i, a.2) from Prod.ext hi rfl, show b = (-simpleRoot k, b.2) from Prod.ext hk rfl,
      hneg, hneg]
    split_ifs at hab ⊢ <;> omega

/-- The inversion roots partition by component, so their counts add. -/
theorem componentLength (g : ∀ j, (P.Q j).G) :
    cs.length (pelt P g) = ∑ j, (P.Q j).cs.length (g j) := by
  classical
  let I (j : Fin P.r) := {r | r ∈ positiveRoots (P.Q j).cs ∧ ∀ i, σg (P.Q j).cs (g j)⁻¹ r i ≤ 0}
  let J (j : Fin P.r) := Finsupp.mapDomain (P.e j) '' I j
  have hi (j) : (I j).Finite ∧ (I j).ncard = (P.Q j).cs.length (g j) :=
    F26.Glue.inversionSet_finite_ncard (P.Q j).cs (g j)
  have small (j : Fin P.r) (v : (P.Q j).B →₀ ℝ) :
      (∀ i, Finsupp.mapDomain (P.e j) v i ≤ 0) ↔ ∀ i, v i ≤ 0 := by
    constructor
    · intro hv i
      simpa only [Finsupp.mapDomain_apply_of_injective (h.e_inj j)] using hv (P.e j i)
    · intro hv i
      by_cases he : i ∈ Set.range (P.e j)
      · obtain ⟨i, rfl⟩ := he
        simpa only [Finsupp.mapDomain_apply_of_injective (h.e_inj j)] using hv i
      · simp [Finsupp.mapDomain_of_notMem_range _ _ he]
  have invSet : {r | r ∈ positiveRoots cs ∧ ∀ i, σg cs (pelt P g)⁻¹ r i ≤ 0} = ⋃ j, J j := by
    ext r
    rw [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hr, hs⟩
      obtain ⟨j, r, hr', rfl⟩ := aPos_cover h ((F16.mem_aPos _ _).2 (Or.inl hr))
      refine ⟨j, r, ⟨(pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) hr').1 hr, ?_⟩, rfl⟩
      rw [← componentGroupInv h, pelt_act h] at hs
      exact (small j _).1 hs
    · rintro ⟨j, r, ⟨hr, hs⟩, rfl⟩
      refine ⟨(pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) ((F16.mem_aPos _ _).2 (Or.inl hr))).2 hr, ?_⟩
      rw [← componentGroupInv h, pelt_act h]
      exact (small j _).2 hs
  have hc : {r | r ∈ positiveRoots cs ∧ ∀ i, σg cs (pelt P g)⁻¹ r i ≤ 0}.ncard = cs.length (pelt P g) :=
    (F26.Glue.inversionSet_finite_ncard cs (pelt P g)).2
  rw [← hc, invSet,
    Set.ncard_iUnion_of_finite (fun j => (hi j).1.image _) ?_, finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun j _ =>
      (Set.ncard_image_of_injective _ (Finsupp.mapDomain_injective (h.e_inj j))).trans (hi j).2
  · intro j k hjk
    apply Set.disjoint_left.mpr
    rintro r ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact hjk (block_eq h ((F16.mem_aPos _ _).2 (Or.inl ha.1)) he.symm)

theorem componentLex {m : ℕ} {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {s t : ∀ j, Finset (labelType(j))} (hs : ∀ j, IsCl (P.Q j).chi m (s j))
    (ht : ∀ j, IsCl (P.Q j).chi m (t j))
    (hle : ∀ j, s j = t j ∨ lexLt (fun a => ρ (liftAt(j) a)) (s j) (t j))
    (hne : ∃ j, s j ≠ t j) : lexLt ρ (joined(s)) (joined(t)) := by
  classical
  let rk (j : Fin P.r) := fun (a : labelType(j)) => ρ (liftAt(j) a)
  have sub_s (j) := HXP1T51BAux.P1MIN3.cl_sub_labels (hs j)
  have sub_t (j) := HXP1T51BAux.P1MIN3.cl_sub_labels (ht j)
  have locate (u : ∀ j, Finset (labelType(j))) (n : ℕ) :
      n ∈ (joined(u)).image ρ ↔ ∃ j, n ∈ (u j).image (rk j) := by
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, rk]
    constructor
    · rintro ⟨a, ⟨j, b, hb, rfl⟩, rfl⟩
      exact ⟨j, b, hb, rfl⟩
    · rintro ⟨j, b, hb, rfl⟩
      exact ⟨_, ⟨j, b, hb, rfl⟩, rfl⟩
  have mem {u : ∀ j, Finset (labelType(j))} (hu : ∀ j, u j ⊆ labelSet(j, m))
      (j : Fin P.r) (a : labelType(j)) (ha : a ∈ labelSet(j, m)) :
      rk j a ∈ (joined(u)).image ρ ↔ rk j a ∈ (u j).image (rk j) := by
    refine ⟨?_, fun hh => (locate _ _).2 ⟨j, hh⟩⟩
    intro hh
    obtain ⟨k, hk⟩ := (locate _ _).1 hh
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hk
    have eq := hρ.1 (componentLabel h (hu k hb)) (componentLabel h ha) he
    have hj : j = k := block_eq h ((label_iff _ _ _).1 ha).1 (congrArg Prod.fst eq.symm)
    subst k
    exact Finset.mem_image.mpr ⟨b, hb, he⟩
  have card_image (u : ∀ j, Finset (labelType(j))) (hu : ∀ j, u j ⊆ labelSet(j, m)) :
      ((joined(u)).image ρ).card = ∑ j, (u j).card := by
    rw [Finset.card_image_of_injOn, componentCard h hu]
    apply hρ.1.mono
    intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (show a ∈ joined(u) from ha)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
    exact componentLabel h (hu j hx)
  have hcards : ((joined(s)).image ρ).card = ((joined(t)).image ρ).card := by
    rw [card_image s sub_s, card_image t sub_t]
    exact Finset.sum_congr rfl fun j _ => (hs j).2.trans (ht j).2.symm
  have hcard (j : Fin P.r) : ((s j).image (rk j)).card = ((t j).image (rk j)).card := by
    have hinj : Set.InjOn (rk j) ↑(labelSet(j, m)) := (componentLabOrder h hρ j).1
    rw [Finset.card_image_of_injOn (hinj.mono (sub_s j)), Finset.card_image_of_injOn (hinj.mono (sub_t j)),
      (hs j).2, (ht j).2]
  change List.Lex (· < ·) ((joined(s)).image ρ).sort ((joined(t)).image ρ).sort
  rcases lt_trichotomy ((joined(s)).image ρ).sort ((joined(t)).image ρ).sort with hlt | he | hgt
  · exact List.lex_lt.mp hlt
  · obtain ⟨j, hj⟩ := hne
    obtain ⟨x, hx, hn, _⟩ := (finsetFirstDifference (hcard j)).1 ((hle j).resolve_left hj)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hg := (mem sub_s j a (sub_s j ha)).2 (Finset.mem_image_of_mem (rk j) ha)
    have he' : (joined(s)).image ρ = (joined(t)).image ρ := by
      simpa only [Finset.sort_toFinset] using congrArg List.toFinset he
    have hg' : rk j a ∈ (joined(t)).image ρ := he' ▸ hg
    exact (hn ((mem sub_t j a (sub_s j ha)).1 hg')).elim
  · obtain ⟨x, hx, hn, hmin⟩ := (finsetFirstDifference hcards.symm).1 (List.lex_lt.mp hgt)
    obtain ⟨j, hj⟩ := (locate _ _).1 hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
    have hta := sub_t j ha
    have hn' : rk j a ∉ (s j).image (rk j) := fun hb => hn ((mem sub_s j a hta).2 hb)
    have hl := (hle j).resolve_left fun he => hn' (he.symm ▸ Finset.mem_image_of_mem _ ha)
    obtain ⟨y, hy, hyn, hymin⟩ := (finsetFirstDifference (hcard j)).1 hl
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hsb := sub_s j hb
    have hyg := (mem sub_s j b hsb).2 (Finset.mem_image_of_mem (rk j) hb)
    have hygn : rk j b ∉ (joined(t)).image ρ := fun ht => hyn ((mem sub_t j b hsb).1 ht)
    rcases lt_trichotomy (rk j a) (rk j b) with hlt | he | hgt
    · exact (hn' ((hymin _ hlt).2 (Finset.mem_image_of_mem _ ha))).elim
    · exact (hn (he.symm ▸ hyg)).elim
    · exact (hygn ((hmin _ hgt).2 hyg)).elim

theorem componentFirst {m : ℕ} (hm : 1 ≤ m) (hrank : rankP P = Fintype.card B)
    {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C f : ∀ j, Finset (labelType(j))} (hC : ∀ j, IsCl (P.Q j).chi m (C j))
    (hf : ∀ j, f j ⊆ C j) :
    IsFirst χ m ρ (joined(C)) (joined(f)) ↔
      ∀ j, IsFirst (P.Q j).chi m (fun a => ρ (liftAt(j) a)) (C j) (f j) := by
  classical
  have hCL (j) := HXP1T51BAux.P1MIN3.cl_sub_labels (hC j)
  have hfl (j) := (hf j).trans (hCL j)
  have hCl := (componentClusters h hm hrank _).2 ⟨C, hC, rfl⟩
  constructor
  · intro hfirst j
    refine ⟨hC j, hf j, fun D hD hfD hne => ?_⟩
    let D' := Function.update C j D
    have hDj : D' j = D := Function.update_self j D C
    have hD' (k) : IsCl (P.Q k).chi m (D' k) := by
      by_cases he : k = j
      · subst k
        exact hDj.symm ▸ hD
      · simpa only [D', Function.update_of_ne he] using hC k
    have hfD' (k) : f k ⊆ D' k := by
      by_cases he : k = j
      · subst k
        exact hDj.symm ▸ hfD
      · simpa only [D', Function.update_of_ne he] using hf k
    have hjD : joined(D') ≠ joined(C) := by
      intro he
      apply hne
      apply le_antisymm
      · simpa only [hDj] using (componentJoin h (fun k => HXP1T51BAux.P1MIN3.cl_sub_labels (hD' k))).1 he.le j
      · simpa only [hDj] using (componentJoin h hCL).1 he.ge j
    have hmin := hfirst.2.2 _ ((componentClusters h hm hrank _).2 ⟨D', hD', rfl⟩)
      ((componentJoin h hfl).2 hfD') hjD
    rcases HXP1T51BAux.P1MIN3.lexLt_total (componentLabOrder h hρ j) (hCL j)
      (HXP1T51BAux.P1MIN3.cl_sub_labels hD) hne.symm with hn | hn
    · exact hn
    · have hlt : lexLt ρ (joined(D')) (joined(C)) := by
        apply componentLex h hρ hD' hC _ ⟨j, hDj.symm ▸ hne⟩
        intro k
        by_cases he : k = j
        · subst k
          exact Or.inr (hDj.symm ▸ hn)
        · exact Or.inl (Function.update_of_ne he D C)
      exact (HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hmin hlt).elim
  · intro hfirst
    refine ⟨hCl, (componentJoin h hfl).2 hf, ?_⟩
    intro D hD hsub hne
    obtain ⟨q, hq, rfl⟩ := (componentClusters h hm hrank _).1 hD
    have hfD := (componentJoin h hfl).1 hsub
    apply componentLex h hρ hC hq
    · intro j
      by_cases he : C j = q j
      · exact Or.inl he
      · exact Or.inr ((hfirst j).2.2 _ (hq j) (hfD j) (fun e => he e.symm))
    · by_contra! he
      exact hne (congrArg (fun s : ∀ j, Finset (labelType(j)) => joined(s)) (funext he)).symm

omit h in
private theorem inDsetIff {m : ℕ} {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C : Finset (Labels B)} (hC : IsCl χ m C) {a : Labels B} (ha : a ∈ C) :
    a ∈ Dset χ m ρ C ↔ ¬ IsFirst χ m ρ C (C.erase a) := by
  classical
  constructor
  · intro hD hf
    obtain ⟨_, C', hC', he, hlt⟩ := P1FCP.mem_filter_any.mp hD
    have hne : C' ≠ C := fun e => HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ (e ▸ hlt) (e ▸ hlt)
    exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlt (hf.2.2 _ hC' (by convert he) hne)
  · intro hn
    by_contra hD
    apply hn
    refine ⟨hC, Finset.erase_subset _ _, fun C' hC' he hne => ?_⟩
    rcases HXP1T51BAux.P1MIN3.lexLt_total hρ (HXP1T51BAux.P1MIN3.cl_sub_labels hC)
        (HXP1T51BAux.P1MIN3.cl_sub_labels hC') hne.symm with hlt | hlt
    · exact hlt
    · exact (hD (P1FCP.mem_filter_any.mpr ⟨ha, C', hC', by convert he, hlt⟩)).elim

theorem componentDset {m : ℕ} (hm : 1 ≤ m) (hrank : rankP P = Fintype.card B)
    {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : ∀ j, Finset (labelType(j))}
    (hC : ∀ j, IsCl (P.Q j).chi m (C j)) (j : Fin P.r) {a : labelType(j)} (ha : a ∈ C j) :
    liftAt(j) a ∈ Dset χ m ρ (joined(C)) ↔
      a ∈ Dset (P.Q j).chi m (fun b => ρ (liftAt(j) b)) (C j) := by
  classical
  have hCL (j) := HXP1T51BAux.P1MIN3.cl_sub_labels (hC j)
  let f := Function.update C j ((C j).erase a)
  have hfj : f j = (C j).erase a := Function.update_self _ _ _
  have hfk (k : Fin P.r) (hk : k ≠ j) : f k = C k := Function.update_of_ne hk _ _
  have hf (k) : f k ⊆ C k := by
    by_cases he : k = j
    · subst k
      rw [hfj]
      exact Finset.erase_subset _ _
    · rw [hfk k he]
  have he : (joined(C)).erase (liftAt(j) a) = joined(f) := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hn, k, x, hx, rfl⟩
      refine ⟨k, x, ?_, rfl⟩
      by_cases he : k = j
      · subst k
        exact hfj.symm ▸ Finset.mem_erase.mpr ⟨fun e => hn (congrArg _ e), hx⟩
      · exact (hfk k he).symm ▸ hx
    · rintro ⟨k, x, hx, rfl⟩
      refine ⟨?_, k, x, hf k hx, rfl⟩
      intro he
      have e : j = k := block_eq h ((label_iff _ _ _).1 (hCL j ha)).1 (congrArg Prod.fst he.symm)
      subst k
      exact (Finset.mem_erase.mp (hfj ▸ hx)).1 (lift_injective (h.e_inj j) he)
  have hCl := (componentClusters h hm hrank _).2 ⟨C, hC, rfl⟩
  rw [inDsetIff hρ hCl ((joinedLabel h (hCL j ha)).2 ha), he, componentFirst h hm hrank hρ hC hf,
    inDsetIff (componentLabOrder h hρ j) (hC j) ha]
  apply not_congr
  constructor
  · intro hp
    exact hfj ▸ hp j
  · intro hp k
    by_cases he : k = j
    · subst k
      exact hfj.symm ▸ hp
    · rw [hfk k he]
      refine ⟨hC k, Finset.Subset.rfl, fun D hD hs hne => ?_⟩
      exact (hne (Finset.eq_of_subset_of_card_le hs ((hD.2.trans (hC k).2.symm).le)).symm).elim

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem formSame (j : Fin P.r) (u v : (P.Q j).B →₀ ℝ) :
    M.geometricForm (Finsupp.mapDomain (P.e j) u) (Finsupp.mapDomain (P.e j) v) =
      (P.Q j).M.geometricForm u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hu, hw]
  | single i c =>
    have he : Finsupp.single i c = c • simpleRoot i := by simp [simpleRoot]
    rw [he, Finsupp.mapDomain_smul, mapDomain_simpleRoot, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, F49.BaseApi.form_mapDomain _ (h.mat j)]

omit [Fintype B] [DecidableEq B] [Finite W] in
private theorem formCross {j k : Fin P.r} (hne : j ≠ k) (u : (P.Q j).B →₀ ℝ) (v : (P.Q k).B →₀ ℝ) :
    M.geometricForm (Finsupp.mapDomain (P.e j) u) (Finsupp.mapDomain (P.e k) v) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hu, hw, add_zero]
  | single i c =>
    have he : Finsupp.single i c = c • simpleRoot i := by simp [simpleRoot]
    rw [he, Finsupp.mapDomain_smul, mapDomain_simpleRoot, map_smul, LinearMap.smul_apply,
      form_cross h hne, smul_zero]

omit h in
private theorem lamPerp {m : ℕ} (hm : 1 ≤ m) (hirr : IsIrreducible M)
    {C : Finset (Labels B)} (hC : IsCl χ m C) {v : B →₀ ℝ}
    (hv : ∀ a ∈ C, M.geometricForm v (lamL χ a) = 0) : v = 0 := by
  classical
  let l (a : ↥C) := lamL χ a.val
  let w (a : ↥C) := wallR cs (lamL χ) C a.val
  have hwall (a : ↥C) := P1MIN2.l44_proved B W M cs hirr χ m hm C hC a.val a.property
  have hind : LinearIndependent ℝ l := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have he := congrArg (M.geometricForm (w a)) hc
    rw [map_sum, map_zero, Finset.sum_eq_single a] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right (hwall a).2.2
    · intro b hb hba
      rw [map_smul, show M.geometricForm (w a) (l b) = 0 from
        (hwall a).2.1 b.val b.property (fun h => hba (Subtype.ext h)), smul_zero]
    · simp
  have hspan := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, Module.finrank_finsupp_self, hC.2])
  have hvspan : v ∈ Submodule.span ℝ (Set.range l) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hvspan
  have hzero : M.geometricForm v v = 0 := by
    conv_lhs => arg 2; rw [← hc]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul, show M.geometricForm v (l a) = 0 from hv a.val a.property, smul_zero]
  exact by_contra fun hne => (F16.Glue.geometricForm_pos cs v hne).ne' hzero

omit h in
private theorem wallUnique {m : ℕ} (hm : 1 ≤ m) (hirr : IsIrreducible M)
    {C : Finset (Labels B)} (hC : IsCl χ m C) {a : Labels B} (ha : a ∈ C)
    {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs)
    (ho : ∀ b ∈ C, b ≠ a → M.geometricForm u (lamL χ b) = 0) :
    u = wallR cs (lamL χ) C a := by
  let v := wallR cs (lamL χ) C a
  obtain ⟨hv, hvo, hvn⟩ := P1MIN2.l44_proved B W M cs hirr χ m hm C hC a ha
  let c := M.geometricForm u (lamL χ a) / M.geometricForm v (lamL χ a)
  have he : u - c • v = 0 := by
    apply lamPerp hm hirr hC
    intro b hb
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hba : b = a
    · subst b
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hvn).symm
    · rw [ho b hb hba, hvo b hb hba, mul_zero, sub_zero]
  have hu' := sub_eq_zero.mp he
  have unit (r : B →₀ ℝ) (hr : r ∈ roots cs) : M.geometricForm r r = 1 := by
    obtain ⟨w, i, rfl⟩ := hr
    exact F16.Glue.geometricForm_root_self cs w i
  have hc : c * c = 1 := by
    have eq := unit u hu.1
    simpa only [hu', map_smul, LinearMap.smul_apply, smul_eq_mul, unit v hv.1, mul_one] using eq
  have hcn : 0 ≤ c := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact F16.Glue.root_ne_zero cs hv.1 (Finsupp.ext fun i => hn i)
    have hip : 0 < v i := lt_of_le_of_ne (hv.2 i) hi.symm
    have hup := hu.2 i
    rw [hu', Finsupp.smul_apply, smul_eq_mul] at hup
    exact nonneg_of_mul_nonneg_left hup hip
  have hc' : c = 1 := by
    have hp : 0 < c + 1 := by linarith
    have hz : (c - 1) * (c + 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')
  simpa only [hc', one_smul] using hu'

/-- The positive wall root lies in the component of the deleted label. -/
theorem componentWall {m : ℕ} (hm : 1 ≤ m) {C : ∀ j, Finset (labelType(j))}
    (hC : ∀ j, IsCl (P.Q j).chi m (C j)) (j : Fin P.r) {a : labelType(j)} (ha : a ∈ C j) :
    wallR cs (lamL χ) (joined(C)) (liftAt(j) a) =
      Finsupp.mapDomain (P.e j) (wallR (P.Q j).cs (lamL (P.Q j).chi) (C j) a) := by
  classical
  let g := wallR (P.Q j).cs (lamL (P.Q j).chi) (C j) a
  obtain ⟨hg, hgo, _⟩ := P1MIN2.l44_proved _ _ _ (P.Q j).cs (P.Q j).irr (P.Q j).chi m hm (C j) (hC j) a ha
  have hp : Finsupp.mapDomain (P.e j) g ∈ positiveRoots cs :=
    (pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) ((F16.mem_aPos _ _).2 (Or.inl hg))).2 hg
  have horth : ∀ b ∈ joined(C), b ≠ liftAt(j) a → M.geometricForm (Finsupp.mapDomain (P.e j) g) (lamL χ b) = 0 := by
    intro b hb hbne
    obtain ⟨k, _, hb⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rw [componentLam h]
    by_cases he : j = k
    · subst k
      exact (formSame h j _ _).trans (hgo x hx (fun e => hbne (congrArg _ e)))
    · exact formCross h he _ _
  obtain ⟨hp', ho'⟩ := P1F1.wallR_spec cs (lamL χ) (joined(C)) (liftAt(j) a) ⟨_, hp, horth⟩
  obtain ⟨k, r, hr, he⟩ := aPos_cover h ((F16.mem_aPos _ _).2 (Or.inl hp'))
  have hrp := (pos_map_iff cs (P.Q k).cs _ (h.e_inj k) (h.mat k) hr).1 (he.symm ▸ hp')
  have hk : j = k := by
    by_contra hne
    have hz : r = 0 := by
      apply lamPerp hm (P.Q k).irr (hC k)
      intro b hb
      have hbL := HXP1T51BAux.P1MIN3.cl_sub_labels (hC k) hb
      have haL := HXP1T51BAux.P1MIN3.cl_sub_labels (hC j) ha
      have hn : liftAt(k) b ≠ liftAt(j) a := fun e =>
        hne (block_eq h ((label_iff _ _ _).1 haL).1 (congrArg Prod.fst e.symm))
      have ho := ho' _ ((joinedLabel h hbL).2 hb) hn
      rw [← he, componentLam h, formSame h] at ho
      exact ho
    exact F16.Glue.root_ne_zero (P.Q k).cs hrp.1 hz
  subst k
  have hr' : r = g := by
    apply wallUnique hm (P.Q j).irr (hC j) ha hrp
    intro b hb hne
    have ho := ho' _ ((joinedLabel h (HXP1T51BAux.P1MIN3.cl_sub_labels (hC j) hb)).2 hb)
      ((lift_injective (h.e_inj j)).ne hne)
    rwa [← he, componentLam h, formSame h] at ho
  exact he.symm.trans (congrArg _ hr')

theorem componentTset {m : ℕ} (hm : 1 ≤ m) (hrank : rankP P = Fintype.card B)
    {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ) {C : ∀ j, Finset (labelType(j))}
    (hC : ∀ j, IsCl (P.Q j).chi m (C j)) (g : ∀ j, (P.Q j).G) :
    Tset cs χ m ρ (joined(C)) (pelt P g) =
      joined(fun j => Tset (P.Q j).cs (P.Q j).chi m (fun a => ρ (liftAt(j) a)) (C j) (g j)) := by
  classical
  let T (j : Fin P.r) := Tset (P.Q j).cs (P.Q j).chi m (fun a => ρ (liftAt(j) a)) (C j) (g j)
  have th (j) {a} (ha : a ∈ C j) : liftAt(j) a ∈ Tset cs χ m ρ (joined(C)) (pelt P g) ↔ a ∈ T j := by
    have haL := HXP1T51BAux.P1MIN3.cl_sub_labels (hC j) ha
    let r := wallR (P.Q j).cs (lamL (P.Q j).chi) (C j) a
    have hr := (P1MIN2.l44_proved _ _ _ (P.Q j).cs (P.Q j).irr _ m hm _ (hC j) _ ha).1
    have root : -σg (P.Q j).cs (g j) r ∈ roots (P.Q j).cs :=
      (F16.Glue.neg_mem_roots_iff _ _).2 (F16.Glue.geometricRepresentation_mem_roots _ _ hr.1)
    have negiff : IsNegRoot cs (Finsupp.mapDomain (P.e j) (σg (P.Q j).cs (g j) r)) ↔
        IsNegRoot (P.Q j).cs (σg (P.Q j).cs (g j) r) := by
      unfold IsNegRoot
      rw [← mapDomain_neg']
      constructor
      · intro hp
        exact ⟨root, fun i => by simpa only [Finsupp.mapDomain_apply_of_injective (h.e_inj j)] using hp.2 (P.e j i)⟩
      · intro hp
        exact (pos_map_iff cs (P.Q j).cs _ (h.e_inj j) (h.mat j) ((F16.mem_aPos _ _).2 (Or.inl hp))).2 hp
    dsimp only [T, r] at negiff ⊢
    rw [P1FCP.mem_Tset, P1FCP.mem_Tset, componentDset h hm hrank hρ hC j ha,
      componentWall h hm hC j ha, pelt_act h, negiff, joinedLabel h haL]
  ext a
  constructor
  · intro ha
    have haC := P1FCP.Tset_sub cs χ m ρ _ _ ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp haC
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact (joinedLabel h (HXP1T51BAux.P1MIN3.cl_sub_labels (hC j) hb)).2 ((th j hb).1 ha)
  · intro ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact (th j (P1FCP.Tset_sub _ _ _ _ _ _ hb)).2 hb

theorem componentPfSub {m : ℕ} {f C : ∀ j, Finset (labelType(j))}
    (hf : ∀ j, f j ⊆ labelSet(j, m)) (g u : ∀ j, (P.Q j).G) :
    pf χ (joined(f)) (pelt P g) ⊆ pf χ (joined(C)) (pelt P u) ↔
      ∀ j, pf (P.Q j).chi (f j) (g j) ⊆ pf (P.Q j).chi (C j) (u j) := by
  classical
  rw [HXP1T51BAux.P1MIN3.pf_sub_iff2, componentJoin h hf]
  simp_rw [HXP1T51BAux.P1MIN3.pf_sub_iff2]
  constructor
  · rintro ⟨hsub, hpt⟩ j
    refine ⟨hsub j, fun a ha => Finsupp.mapDomain_injective (h.e_inj j) ?_⟩
    have he := hpt _ ((joinedLabel h (hf j ha)).2 ha)
    rwa [componentLam h, pelt_act h, pelt_act h] at he
  · intro hh
    refine ⟨fun j => (hh j).1, fun a ha => ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    rw [componentLam h, pelt_act h, pelt_act h, (hh j).2 b hb]

/-- A minimum length sheet preserves the orthogonal positive roots in each factor, and is unique. -/
theorem componentSheet {m : ℕ} {f : ∀ j, Finset (labelType(j))} (hf : ∀ j, f j ⊆ labelSet(j, m))
    (hsurj : Function.Surjective (pelt P)) (g : ∀ j, (P.Q j).G) :
    let S := pf χ (joined(f)) (pelt P g)
    let good := ∀ j r, r ∈ PhiP (P.Q j).cs (P.Q j).chi (f j) → σg (P.Q j).cs (g j) r ∈ positiveRoots (P.Q j).cs
    (good → ∀ u : W, S ⊆ pf χ (joined(f)) u → u = pelt P g ∨ cs.length (pelt P g) < cs.length u) ∧
    ((∀ u : W, S ⊆ pf χ (joined(f)) u → cs.length (pelt P g) ≤ cs.length u) → good) := by
  classical
  dsimp only
  constructor
  · intro hgood u hu
    obtain ⟨u, rfl⟩ := hsurj u
    have hsub := (componentPfSub h hf g u).1 hu
    have hmin (j : Fin P.r) : u j = g j ∨ (P.Q j).cs.length (g j) < (P.Q j).cs.length (u j) := by
      have hag := (HXP1T51BAux.P1MIN3.pf_sub_iff2 _ _ _ _ _).1 (hsub j)
      apply HXFUSS.coset_min (P.Q j) (lamL (P.Q j).chi '' (↑(f j) : Set (labelType(j)))) (g j)
      · intro r hr hp
        exact hgood j r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩
      · rintro x ⟨a, ha, rfl⟩
        exact hag.2 a ha
    by_cases he : u = g
    · exact Or.inl (congrArg (pelt P) he)
    · obtain ⟨j, hj⟩ : ∃ j, u j ≠ g j := not_forall.mp (fun h => he (funext h))
      apply Or.inr
      rw [componentLength h, componentLength h]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, (hmin j).resolve_left hj⟩
      rcases hmin k with he | he
      · rw [he]
      · exact he.le
  · intro hmin j r hr
    by_contra hn
    let u := Function.update g j (g j * F16.rootRefl (P.Q j).cs r)
    have hj : u j = g j * F16.rootRefl (P.Q j).cs r := Function.update_self _ _ _
    have hk (k : Fin P.r) (hk : k ≠ j) : u k = g k := Function.update_of_ne hk _ _
    have hlt : (P.Q j).cs.length (u j) < (P.Q j).cs.length (g j) := by
      rw [hj]
      exact HXFUSS.shorter (P.Q j) (g j) hr.1 hn
    have hs : pf χ (joined(f)) (pelt P g) ⊆ pf χ (joined(f)) (pelt P u) := by
      apply (componentPfSub h hf g u).2
      intro k
      by_cases he : k = j
      · subst k
        rw [hj, HXP1T51BAux.P1MIN3.pf_sub_iff2]
        refine ⟨Finset.Subset.rfl, fun a ha => ?_⟩
        change HXRF.grp (P.Q j) (g j * F16.rootRefl (P.Q j).cs r) (lamL (P.Q j).chi a) = _
        rw [HXFUSS.grp_mul, HXFUSS.refl_fix (P.Q j) hr.1 (hr.2 a ha)]
        rfl
      · rw [hk k he]
    have hsum := hmin (pelt P u) hs
    rw [componentLength h, componentLength h] at hsum
    apply (not_le_of_gt (Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, hlt⟩)) hsum
    by_cases he : k = j
    · subst k
      exact hlt.le
    · rw [hk k he]

theorem componentPrescribes {m : ℕ} (hm : 1 ≤ m) (hrank : rankP P = Fintype.card B)
    (hsurj : Function.Surjective (pelt P)) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {f : Finset (Labels B)} (hf : f ∈ gammaP χ m) (w : W) :
    ∃ k : W, ∀ C, IsCl χ m C → ∀ z, pf χ f w ⊆ pf χ C (k * z) →
      pf χ f w ⊆ pf χ (Tset cs χ m ρ C z) (k * z) := by
  classical
  obtain ⟨f, hparts, rfl⟩ := (componentLabels h hm f).1 hf
  obtain ⟨w, rfl⟩ := hsurj w
  let s (j : Fin P.r) := pf (P.Q j).chi (f j) (w j)
  let v (j : Fin P.r) := P1FCP.vSig (fun _ => 1) (s j)
  choose d hd using (fun j => F24.Glue.exists_mem_closedChamber (P.Q j).cs (v j))
  let k : ∀ j, (P.Q j).G := fun j => (d j)⁻¹
  have hfl (j) := ((HXP1T51BAux.face_iff _).1 (hparts j)).1
  refine ⟨pelt P k, fun C hC z hs => ?_⟩
  obtain ⟨C, hC', rfl⟩ := (componentClusters h hm hrank C).1 hC
  obtain ⟨z, rfl⟩ := hsurj z
  rw [← componentGroupMul h] at hs
  rw [← componentGroupMul h, componentTset h hm hrank hρ hC']
  apply (componentPfSub h hfl w (k * z)).2
  intro j
  have hs' := (componentPfSub h hfl w (k * z)).1 hs j
  have hch : ∀ i, 0 ≤ (P.Q j).M.geometricForm (simpleRoot i) (σg (P.Q j).cs (k j)⁻¹ (v j)) := by
    have hd' : ∀ i, 0 ≤ (P.Q j).M.geometricForm (simpleRoot i) (σg (P.Q j).cs (d j) (v j)) :=
      (F24.Glue.mem_closedChamber_iff _ _).1 (hd j)
    simpa only [k, inv_inv] using hd'
  have hρj := componentLabOrder h hρ j
  have hp := P1FCP.core (P.Q j).cs (P.Q j).irr (P.Q j).chi m hm _ (fun _ => 1) P1MIN2.l44_proved
      (P1SIGN.unitProof_P1SIGN _ _ _ (P.Q j).cs (P.Q j).irr _ m hm _ hρj) (s j) (k j) hch _ (hC' j) _ hs'
  simpa only [Pi.mul_apply, inv_mul_cancel_left] using hp

omit [DecidableEq B] [Finite W] in
theorem componentHalf (j : Fin P.r) (m : ℕ) (a : labelType(j)) :
    H χ m (liftAt(j) a) = liftAt(j) (H (P.Q j).chi m a) := by
  classical
  have negTest (b : Bool) :
      (∃ i, χ.colour i = b ∧ Finsupp.mapDomain (P.e j) a.1 = -simpleRoot i) ↔
        ∃ i, (P.Q j).chi.colour i = b ∧ a.1 = -simpleRoot i := by
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨t, rfl, ht⟩ := (mapDomain_eq_neg_simpleRoot_iff (h.e_inj j) a.1 i).1 he
      exact ⟨t, (h.col j t).trans hi, ht⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨P.e j i, (h.col j i).symm.trans hi, (congrArg _ he).trans (mapDomain_neg_simpleRoot _ _)⟩
  have posTest : (∃ i, χ.colour i = true ∧ Finsupp.mapDomain (P.e j) a.1 = simpleRoot i) ↔
      ∃ i, (P.Q j).chi.colour i = true ∧ a.1 = simpleRoot i := by
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨t, rfl, ht⟩ := (mapDomain_eq_simpleRoot_iff (h.e_inj j) a.1 i).1 he
      exact ⟨t, (h.col j t).trans hi, ht⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨P.e j i, (h.col j i).symm.trans hi, (congrArg _ he).trans (mapDomain_simpleRoot _ _)⟩
  simp only [H, liftLab, negTest, posTest]
  split_ifs <;> simp only [mapDomain_neg', prod_block h, ite_true, ite_false, *]

theorem componentHalfJoin (m : ℕ) (C : ∀ j, Finset (labelType(j))) :
    (joined(C)).image (H χ m) = joined(fun j => (C j).image (H (P.Q j).chi m)) := by
  classical
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro j _
  simp only [Finset.image_image]
  exact Finset.image_congr (fun a _ => componentHalf h j m a)

end Components

section Global

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation:max "merge(" P "," C ")" => Finset.univ.biUnion (fun j => (C j).image (liftLab (ParaPres.e P j)))

theorem firstFull {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {f : Finset (Labels B)} (hf : f ∈ gammaP χ m) : ∃ C, IsFirst χ m ρ C f := by
  classical
  obtain ⟨P, h, _, hrank, _⟩ := HXRF.U22tAux.component_presentation cs χ
  obtain ⟨f, hparts, rfl⟩ := (componentLabels h hm f).1 hf
  choose C hC using fun j => HXP1T51BAux.first_cluster (P.Q j).chi (P.Q j).irr hm (componentLabOrder h hρ j) (hparts j)
  exact ⟨merge(P, C), (componentFirst h hm hrank hρ (fun j => (hC j).1) (fun j => (hC j).2.1)).2 hC⟩

theorem firstPositive {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ)
    {f : Finset (Labels B)} (hf : f ∈ gammaP χ m) (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) :
    ∃ C, IsCl χ m C ∧ (∀ a ∈ C, a.1 ∈ positiveRoots cs) ∧ f ⊆ C ∧
      IsFirst (swapC χ) m ρ (C.image (H χ m)) (f.image (H χ m)) := by
  classical
  obtain ⟨P, h, _, hrank, _⟩ := HXRF.U22tAux.component_presentation cs χ
  obtain ⟨f, hparts, rfl⟩ := (HXP1T62PAux.componentLabels h m hm f).1 ⟨hf, hp⟩
  let P' : ParaPres B W := {P with Q := fun j => {P.Q j with chi := swapC (P.Q j).chi}}
  have h' : PD cs (swapC χ) P' :=
    ⟨h.gen, h.mat, fun j i => congrArg Bool.not (h.col j i), h.inj, h.cross, h.cov⟩
  choose C hC hpos hsub hfirst using fun j =>
    HXP1T51BAux.firstPositiveLift (P.Q j).chi (P.Q j).irr hm (componentLabOrder h' hρ j) (hparts j).1 (hparts j).2
  have hfl (j) := ((HXP1T51BAux.face_iff _).1 (hparts j).1).1
  refine ⟨merge(P, C), (componentClusters h hm hrank _).2 ⟨C, hC, rfl⟩, ?_, (componentJoin h hfl).2 hsub, ?_⟩
  · intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact (componentPositive h (HXP1T51BAux.P1MIN3.cl_sub_labels (hC j) hb)).2 (hpos j b hb)
  · rw [componentHalfJoin h, componentHalfJoin h]
    exact (componentFirst h' hm hrank hρ (fun j => (hfirst j).1) (fun j => (hfirst j).2.1)).2 hfirst

theorem restrictionBySheet {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C f : Finset (Labels B)} (hC : IsCl χ m C) (hfC : f ⊆ C) (z : W) :
    let agrees (u : W) := pf χ f z ⊆ pf χ f u
    (Tset cs χ m ρ C z ⊆ f → IsFirst χ m ρ C f ∧
      ∀ u : W, agrees u → u = z ∨ cs.length z < cs.length u) ∧
    (IsFirst χ m ρ C f → (∀ u : W, agrees u → cs.length z ≤ cs.length u) → Tset cs χ m ρ C z ⊆ f) := by
  classical
  obtain ⟨P, h, hbij, hrank, _⟩ := HXRF.U22tAux.component_presentation cs χ
  have hf := P1FCP.gammaP_sub χ m hC.1 hfC
  obtain ⟨C, hC', rfl⟩ := (componentClusters h hm hrank C).1 hC
  obtain ⟨f, hparts, rfl⟩ := (componentLabels h hm f).1 hf
  obtain ⟨z, rfl⟩ := hbij.2 z
  have hfl (j) := ((HXP1T51BAux.face_iff _).1 (hparts j)).1
  have hfC' := (componentJoin h hfl).1 hfC
  have hTL (j) := (P1FCP.Tset_sub (P.Q j).cs (P.Q j).chi m (fun a => ρ (liftLab (P.e j) a)) (C j) (z j)).trans
    (HXP1T51BAux.P1MIN3.cl_sub_labels (hC' j))
  dsimp only
  rw [componentTset h hm hrank hρ hC', componentJoin h hTL, componentFirst h hm hrank hρ hC' hfC']
  have loc (j) := HXP1T51BAux.restriction_criterion (P.Q j).chi (P.Q j).irr hm (componentLabOrder h hρ j)
    (hC' j) (hfC' j) (z j)
  obtain ⟨hs, hsr⟩ := componentSheet h hfl hbij.2 z
  exact ⟨fun hT => ⟨fun j => ((loc j).2 (hT j)).1, hs (fun j => ((loc j).2 (hT j)).2)⟩,
    fun hfirst hmin j => (loc j).1 ⟨hfirst j, hsr hmin j⟩⟩

/-- Newness is determined by the minimum length containing sheet and the first containing cluster in that sheet. -/
theorem newAt {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {N i : ℕ} (hi : i < N) {C : ℕ → Finset (Labels B)} {z : ℕ → W}
    (hC : ∀ j < N, IsCl χ m (C j))
    (hord : ∀ j k, j < k → k < N → cs.length (z j) ≤ cs.length (z k) ∧
      (z j = z k → lexLt ρ (C j) (C k)))
    {f : Finset (Labels B)} (hf : f ⊆ C i)
    (hfirst : ∃ j < N, z j = z i ∧ IsFirst χ m ρ (C j) f)
    (hsheets : ∀ w : W, ∃ j < N, C j = C i ∧ z j = w) :
    (∀ j < i, ¬ pf χ f (z i) ⊆ pf χ (C j) (z j)) ↔ Tset cs χ m ρ (C i) (z i) ⊆ f := by
  obtain ⟨forward, backward⟩ := restrictionBySheet cs χ hm hρ (hC i hi) hf (z i)
  refine ⟨?_, ?_⟩
  · intro hnew
    apply backward
    · obtain ⟨j, hj, hz, hF⟩ := hfirst
      by_cases he : C i = C j
      · exact he.symm ▸ hF
      · have hlex := hF.2.2 _ (hC i hi) hf he
        have hji : j < i := by
          rcases lt_trichotomy j i with e | rfl | e
          · exact e
          · exact (he rfl).elim
          · exact (HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlex ((hord i j e hj).2 hz.symm)).elim
        exact (hnew j hji (by rw [hz]; exact (P1FCP.pf_sub_iff χ _ _ _).2 hF.2.1)).elim
    · intro w hw
      by_contra! hshort
      obtain ⟨j, hj, hjC, hjw⟩ := hsheets w
      have hji : j < i := by
        rcases lt_trichotomy j i with e | rfl | e
        · exact e
        · rw [← hjw] at hshort
          exact (lt_irrefl _ hshort).elim
        · exact (not_le_of_gt (hjw.symm ▸ hshort) ((hord i j e hj).1)).elim
      apply hnew j hji
      rw [hjC, hjw]
      exact hw.trans ((P1FCP.pf_sub_iff χ _ _ _).2 hf)
  · intro hT j hj hsub
    obtain ⟨hF, hmin⟩ := forward hT
    obtain ⟨hfC, hag⟩ := (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).1 hsub
    have hag' : pf χ f (z i) ⊆ pf χ f (z j) :=
      (HXP1T51BAux.P1MIN3.pf_sub_iff2 χ _ _ _ _).2 ⟨Finset.Subset.rfl, hag⟩
    rcases hmin (z j) hag' with e | e
    · have hlt := (hord j i hj hi).2 e
      by_cases he : C j = C i
      · exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ (he ▸ hlt) (he ▸ hlt)
      · exact HXP1T51BAux.P1MIN3.lexLt_asymm _ _ _ hlt (hF.2.2 _ (hC j (hj.trans hi)) hfC he)
    · exact (not_le_of_gt e) (hord j i hj hi).1

omit [DecidableEq B] in
theorem fullFace {m : ℕ} {f : Finset (Labels B)} (hf : f ∈ gammaP χ m) (w : W) :
    pf χ f w ∈ cpfL cs χ m := by
  classical
  unfold cpfL
  exact P1FCP.mem_image_any.mpr ⟨(f, w), Finset.mem_product.mpr ⟨hf, P1FCP.mem_univ_any _⟩, rfl⟩

theorem fullIntervals {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {N : ℕ} {C : ℕ → Finset (Labels B)} {z : ℕ → W} (hL : IsPaperList cs χ m ρ N C z) :
    LFR2A1.IvData (cpfL cs χ m) (Fintype.card B) N (fun i => pf χ (C i) (z i))
      (fun i => pf χ (Tset cs χ m ρ (C i) (z i)) (z i)) := by
  classical
  constructor
  · intro i hi
    have hC := hL.1 i hi
    refine ⟨(P1FCP.pf_card χ _ _).trans hC.2,
      (P1FCP.pf_sub_iff χ _ _ _).2 (P1FCP.Tset_sub cs χ m ρ _ _), fun S hS => ?_⟩
    obtain ⟨f, hfC, rfl⟩ := P1FCP.sub_pf χ (C i) (z i) S hS
    have hf := P1FCP.gammaP_sub χ m hC.1 hfC
    rw [and_iff_right (fullFace cs χ hf (z i)), P1FCP.pf_sub_iff]
    obtain ⟨D, hD⟩ := firstFull cs χ hm hρ hf
    apply newAt cs χ hm hρ hi hL.1 hL.2.2.2 hfC
    · obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 D (z i) hD.1
      exact ⟨j, hj, hzj, hCj.symm ▸ hD⟩
    · exact fun w => hL.2.1 (C i) w hC
  · intro S hS
    unfold cpfL at hS
    obtain ⟨⟨f, w⟩, hf, rfl⟩ := P1FCP.mem_image_any.mp hS
    obtain ⟨D, hD⟩ := firstFull cs χ hm hρ (Finset.mem_product.mp hf).1
    obtain ⟨i, hi, hCi, hzi⟩ := hL.2.1 D w hD.1
    refine ⟨i, hi, ?_⟩
    change pf χ f w ⊆ pf χ (C i) (z i)
    rw [hCi, hzi]
    exact (P1FCP.pf_sub_iff χ _ _ _).2 hD.2.1

theorem fullPrescription {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {s : Finset (FussVtx B)} (hs : s ∈ cpfL cs χ m) :
    ∃ k : W, ∀ C, IsCl χ m C → ∀ z, s ⊆ pf χ C (k * z) → s ⊆ pf χ (Tset cs χ m ρ C z) (k * z) := by
  classical
  obtain ⟨P, h, hbij, hrank, _⟩ := HXRF.U22tAux.component_presentation cs χ
  unfold cpfL at hs
  obtain ⟨⟨f, w⟩, hf, rfl⟩ := P1FCP.mem_image_any.mp hs
  exact componentPrescribes h hm hrank hbij.2 hρ (Finset.mem_product.mp hf).1 w

private theorem positiveRestrictionImage (m : ℕ) (ρ : Labels B → ℕ) (C : Finset (Labels B)) (w : W) :
    (Tplus cs χ m ρ C w).image (H χ m) = Tset cs (swapC χ) m ρ (C.image (H χ m)) (w * χ.prod false) := by
  classical
  let T := Tset cs (swapC χ) m ρ (C.image (H χ m)) (w * χ.prod false)
  have hm (a) : a ∈ Tplus cs χ m ρ C w ↔ a ∈ C ∧ H χ m a ∈ T := by
    unfold Tplus
    rw [P1FCP.mem_filter_any]
    constructor <;> (rintro ⟨ha, ht⟩; exact ⟨ha, by convert ht⟩)
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ((hm b).1 hb).2
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (P1FCP.Tset_sub cs _ _ _ _ _ ha)
    exact Finset.mem_image_of_mem _ ((hm b).2 ⟨hb, ha⟩)

omit [DecidableEq B] in
private theorem positiveRestrictionSub (m : ℕ) (ρ : Labels B → ℕ) (C : Finset (Labels B)) (w : W) :
    Tplus cs χ m ρ C w ⊆ C := fun _ h => (P1FCP.mem_filter_any.mp h).1

theorem positiveIntervals {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ)
    {N : ℕ} {C : ℕ → Finset (Labels B)} {w : ℕ → W} (hL : IsPosList cs χ m ρ N C w) :
    LFR2A1.IvData (cpfPos cs χ m) (Fintype.card B) N (fun i => pf χ (C i) (w i))
      (fun i => pf χ (Tplus cs χ m ρ (C i) (w i)) (w i)) := by
  classical
  let D i := (C i).image (H χ m)
  let z i := w i * χ.prod false
  have hCL (i : ℕ) (hi : i < N) := HXP1T51BAux.P1MIN3.cl_sub_labels (hL.1 i hi).1
  have hDcl i hi : IsCl (swapC χ) m (D i) :=
    (HXP1T51BAux.halfStep_cluster_iff χ hm (hCL i hi)).2 (hL.1 i hi).1
  have hord (j k : ℕ) (hj : j < k) (hk : k < N) : cs.length (z j) ≤ cs.length (z k) ∧
      (z j = z k → lexLt ρ (D j) (D k)) := by
    refine ⟨(hL.2.2.2 j k hj hk).1, fun h => ?_⟩
    convert (hL.2.2.2 j k hj hk).2 (mul_right_cancel h) using 2
  constructor
  · intro i hi
    let R := Tplus cs χ m ρ (C i) (w i)
    have hR : R ⊆ C i := positiveRestrictionSub cs χ m ρ _ _
    refine ⟨(P1FCP.pf_card χ _ _).trans (hL.1 i hi).1.2, (P1FCP.pf_sub_iff χ _ _ _).2 hR, fun S hS => ?_⟩
    obtain ⟨f, hfC, rfl⟩ := P1FCP.sub_pf χ (C i) (w i) S hS
    have hf := P1FCP.gammaP_sub χ m (hL.1 i hi).1.1 hfC
    have hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs := fun a ha => (hL.1 i hi).2 a (hfC ha)
    have hfL := hfC.trans (hCL i hi)
    have hmem := (HXP1T51BAux.mem_cpfPos_iff χ (m := m)).2 ⟨f, w i, hf, hp, rfl⟩
    have hsub (j : ℕ) (hj : j < i) :
        pf χ f (w i) ⊆ pf χ (C j) (w j) ↔
          pf (swapC χ) (f.image (H χ m)) (z i) ⊆ pf (swapC χ) (D j) (z j) :=
      HXP1T51BAux.transported_subset χ hm hfL (hCL j (hj.trans hi)) hp _ _
    have hnew : (∀ j < i, ¬ pf χ f (w i) ⊆ pf χ (C j) (w j)) ↔
        Tset cs (swapC χ) m ρ (D i) (z i) ⊆ f.image (H χ m) := by
      have e : (∀ j < i, ¬ pf χ f (w i) ⊆ pf χ (C j) (w j)) ↔
          ∀ j < i, ¬ pf (swapC χ) (f.image (H χ m)) (z i) ⊆ pf (swapC χ) (D j) (z j) :=
        ⟨fun h j hj hs => h j hj ((hsub j hj).2 hs), fun h j hj hs => h j hj ((hsub j hj).1 hs)⟩
      rw [e]
      apply newAt cs (swapC χ) hm hρ hi hDcl hord (Finset.image_subset_image hfC)
      · obtain ⟨A, hA, hpA, hfA, hF⟩ := firstPositive cs χ hm hρ hf hp
        obtain ⟨j, hj, he, hw⟩ := hL.2.1 A (w i) hA hpA
        exact ⟨j, hj, congrArg (· * χ.prod false) hw, by simpa only [D, he] using hF⟩
      · intro u
        obtain ⟨j, hj, he, hw⟩ := hL.2.1 (C i) (u * (χ.prod false)⁻¹) (hL.1 i hi).1 (hL.1 i hi).2
        exact ⟨j, hj, congrArg (fun X : Finset (Labels B) => X.image (H χ m)) he, by simp [z, hw, mul_assoc]⟩
    rw [and_iff_right hmem, P1FCP.pf_sub_iff, hnew]
    change Tset cs (swapC χ) m ρ ((C i).image (H χ m)) (w i * χ.prod false) ⊆ f.image (H χ m) ↔ R ⊆ f
    rw [← positiveRestrictionImage cs χ m ρ (C i) (w i)]
    exact HXP1T51BAux.halfStep_image_subset χ hm (hR.trans (hCL i hi)) hfL
  · intro S hS
    obtain ⟨f, v, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hS
    obtain ⟨A, hA, hpA, hfA, _⟩ := firstPositive cs χ hm hρ hf hp
    obtain ⟨i, hi, he, hw⟩ := hL.2.1 A v hA hpA
    refine ⟨i, hi, ?_⟩
    change pf χ f v ⊆ pf χ (C i) (w i)
    rw [he, hw]
    exact (P1FCP.pf_sub_iff χ _ _ _).2 hfA

theorem positivePrescription {m : ℕ} (hm : 1 ≤ m) {ρ : Labels B → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ)
    {s : Finset (FussVtx B)} (hs : s ∈ cpfPos cs χ m) :
    ∃ k : W, ∀ C, IsCl χ m C → ∀ w, s ⊆ pf χ C (k * w) → s ⊆ pf χ (Tplus cs χ m ρ C w) (k * w) := by
  classical
  obtain ⟨f, v, hf, hp, rfl⟩ := (HXP1T51BAux.mem_cpfPos_iff χ).1 hs
  have hfL := ((HXP1T51BAux.face_iff χ).1 hf).1
  have hf' := (HXP1T51BAux.halfStep_face_iff χ hm hfL).2 hf
  obtain ⟨k, hk⟩ := fullPrescription cs (swapC χ) hm hρ (fullFace cs (swapC χ) hf' (v * χ.prod false))
  refine ⟨k, fun C hC w hs => ?_⟩
  have hCL := HXP1T51BAux.P1MIN3.cl_sub_labels hC
  have hC' := (HXP1T51BAux.halfStep_cluster_iff χ hm hCL).2 hC
  have hs' := (HXP1T51BAux.transported_subset χ hm hfL hCL hp v (k * w)).1 hs
  have hP := hk _ hC' (w * χ.prod false) (by simpa only [mul_assoc] using hs')
  have hT := positiveRestrictionSub cs χ m ρ C w
  apply (HXP1T51BAux.transported_subset χ hm hfL (hT.trans hCL) hp v (k * w)).2
  rw [positiveRestrictionImage cs χ m ρ C w]
  simpa only [mul_assoc] using hP

end Global

end HXP1TRSLAux

section UnitProof

open F1 F16 FUSS P1OF P1T51B P1T51BT HXP1TRSLAux

theorem P1TRSL.unitProof_P1TRSL : P1TRSL.UNIT_P1TRSL := by
  classical
  constructor
  · intro B W _ _ M _ _ cs χ m hm ρ hρ
    let _ := FussVtx.linearOrder B
    refine ⟨HXP1LISTXAux.paperListExists cs χ m ρ hρ, fun N C z hL => ?_⟩
    have hiv := fullIntervals cs χ hm hρ hL
    refine ⟨hiv, fun s hs hn => ?_⟩
    obtain ⟨k, hk⟩ := fullPrescription cs χ hm hρ hs
    have hp i hi := hk (C i) (hL.1 i hi) (z i)
    have hIk := P1FCP.ivData_map (P1FCP.tk cs k) (P1FCP.tk_inj cs k) (cpfL cs χ m)
      (P1FCP.cpfL_tk cs χ m k) (P1FCP.cpfL_tk_surj cs χ m k) (Fintype.card B) N _ _ hiv
    simp only [← P1FCP.pf_mul] at hIk
    exact ⟨⟨k, hIk, hp⟩, prescribedCostar (P1FCP.cpfL_isComplex cs χ m) hIk hs hn hp⟩
  · intro B W _ _ M _ _ cs χ m hm ρ hρ
    let _ := FussVtx.linearOrder B
    refine ⟨positiveListing cs χ hm hρ, fun N C w hL => ?_⟩
    have hiv := positiveIntervals cs χ hm hρ hL
    refine ⟨hiv, fun s hs hn => ?_⟩
    obtain ⟨k, hk⟩ := positivePrescription cs χ hm hρ hs
    have hp i hi := hk (C i) (hL.1 i hi).1 (w i)
    have hIk := HXP1T62PAux.translatePositive cs χ C (fun i => Tplus cs χ m ρ (C i) (w i)) w k hiv
    exact ⟨⟨k, hIk, hp⟩, prescribedCostar (HXP1T62PAux.positiveComplex cs χ m) hIk hs hn hp⟩

end UnitProof
