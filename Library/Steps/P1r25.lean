/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P1frt

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P1R25

open F1 F16 FUSS P1OF

open Classical in
/-- `ξ_f = c_{K \ P(f)}`: the product of the simple reflections of the nodes `i` of colour `false` (the set `K`) such that the label of root `-α_i` is not in `f` (they commute). -/
noncomputable def xiFace {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : W :=
  (Finset.univ.filter (fun i => χ.colour i = false ∧ ¬ ∃ a ∈ f, a.1 = -simpleRoot i)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j (by
      rw [(Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1, (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1]))

open Classical in
/-- **Remark 2.5, the vertex map as an equivariant isomorphism of the two point models.** -/
def R25 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∃ ε : (B →₀ ℝ) × ℕ → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      (∀ f ∈ gammaP χ m, f.image (P1T51B.H χ m) ∈ gammaP (P1T51B.swapC χ) m) ∧
      (∀ (f : Finset ((B →₀ ℝ) × ℕ)) (z : W), f ∈ gammaP χ m →
        (pf χ f z).image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B)) =
          pf (P1T51B.swapC χ) (f.image (P1T51B.H χ m)) (z * xiFace cs χ f)) ∧
      Set.BijOn (fun S : Finset (FussVtx B) => S.image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B)))
        (↑(cpfL cs χ m)) (↑(cpfL cs (P1T51B.swapC χ) m)) ∧
      (∀ S ∈ cpfL cs χ m, ∀ T ∈ cpfL cs χ m, (S ⊆ T ↔
        S.image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B)) ⊆
        T.image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B)))) ∧
      (∀ S ∈ cpfL cs χ m, ∀ w : W,
        (S.image (P1BLK.actVtx cs w)).image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B)) =
          (S.image (fun v : FussVtx B =>
            (⟨(P1T51B.H χ m (v.root, v.colour)).1, (P1T51B.H χ m (v.root, v.colour)).2,
              ε (v.root, v.colour) • v.pt⟩ : FussVtx B))).image (P1BLK.actVtx cs w)) ∧
      (∀ f ∈ gammaP χ m, (∀ a ∈ f, a.1 ∈ positiveRoots cs) → xiFace cs χ f = χ.prod false)

/-- Remark 2.5, the equivariant isomorphism of the two point models. -/
def UNIT_P1R25 : Prop := R25

end P1R25

namespace HXP1R25Aux

open F16 FUSS P1OF P1T51B HXP1T51BAux
open private fixedProduct swapLam negLam from Library.Steps.P1t51brs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "Label" => (B →₀ ℝ) × ℕ
local notation "σ" => CoxeterSystem.geometricRepresentation cs
local notation "κ" => swapC χ
local notation "ξ" => P1R25.xiFace cs χ
local notation "lab" => P1HOM.labV

omit [DecidableEq B] in
open F49.ProdApiAuxBlock in
private theorem coeff_of_negative_in_face {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Label} (hf : f ∈ gammaP χ m) {i : B} {a : Label}
    (hi : (-simpleRoot i, 1) ∈ f) (ha : a ∈ f) (hne : a ≠ (-simpleRoot i, 1)) :
    a.1 i = 0 := by
  classical
  let ψ := P1F1.swapC χ
  have hc : CompatM ψ m (-simpleRoot i, 1) a := by
    have h := (face_iff χ).mp hf |>.2 _ hi a ha hne.symm
    unfold CompatP at h
    rwa [P1F1.rotP_eq_rotM_swap] at h
  obtain ⟨P, hP, _⟩ := HXRF.U22tAux.component_presentation cs ψ
  obtain ⟨j, t, rfl⟩ := hP.cov i
  obtain ⟨x, k⟩ := a
  have hl := ((face_iff χ).mp hf).1 ha
  have hx : x ∈ aPos cs := (Finset.mem_product.mp (Finset.mem_filter.mp hl).1).1
  obtain ⟨l, v, hv, rfl⟩ := aPos_cover hP hx
  change Finsupp.mapDomain (P.e l) v (P.e j t) = 0
  by_cases hjl : j = l
  · subst l
    let Q := P.Q j
    let : Fintype Q.B := Q.instFintype
    let : Group Q.G := Q.instGroup
    let : Finite Q.G := Q.instFinite
    let lift (b : (Q.B →₀ ℝ) × ℕ) : Label := (Finsupp.mapDomain (P.e j) b.1, b.2)
    let b : (Q.B →₀ ℝ) × ℕ := (v, k)
    let n : (Q.B →₀ ℝ) × ℕ := (-simpleRoot t, 1)
    have pos_iff {u : Q.B →₀ ℝ} (hu : u ∈ aPos Q.cs) :
        Finsupp.mapDomain (P.e j) u ∈ positiveRoots cs ↔ u ∈ positiveRoots Q.cs := by
      constructor
      · intro hp
        rcases (F16.mem_aPos Q.cs _).mp hu with hp' | ⟨s, rfl⟩
        · exact hp'
        · rw [mapDomain_neg_simpleRoot] at hp
          exact (F8.Inv.not_isNonneg_neg_simpleRoot _ hp.2).elim
      · intro hp
        rcases (F16.mem_aPos cs _).mp (aPos_mem_block hP j hu) with hp' | ⟨s, hs⟩
        · exact hp'
        · obtain ⟨r, _, hr⟩ := (mapDomain_eq_neg_simpleRoot_iff (hP.e_inj j) _ s).mp hs
          have hz := hp.2
          rw [hr] at hz
          exact (F8.Inv.not_isNonneg_neg_simpleRoot r hz).elim
    have hb : b ∈ labelsM Q.cs m := by
      change lift b ∈ labelsM cs m at hl
      simp only [labelsM, Finset.mem_filter, Finset.mem_product, lift, b] at hl ⊢
      exact ⟨⟨hv, hl.1.2⟩, hl.2.imp (pos_iff hv).mp id⟩
    have hn : n ∈ labelsM Q.cs m := by
      simp [n, labelsM, (F16.mem_aPos Q.cs _).mpr (Or.inr ⟨t, rfl⟩), hm]
    have orbit {u y : (Q.B →₀ ℝ) × ℕ} (hu : HXFUSS.Cod Q m u y) (d : ℕ) :
        (rotM ψ m)^[d] (lift u) = lift ((rotM Q.chi m)^[d] u) := by
      induction d generalizing u y with
      | zero => rfl
      | succ d ih =>
        have hp := pos_iff (HXFUSS.cod_aPos Q m hu)
        have hs : rotM ψ m (lift u) = lift (rotM Q.chi m u) := by
          by_cases h : u.1 ∈ positiveRoots Q.cs ∧ u.2 < m
          · simp [lift, rotM, hp, h]
          · simp [lift, rotM, hp, h, rphi_block hP]
            rfl
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hs]
        exact ih (HXFUSS.cod_rot Q m hm hu)
    have cn := (HXFUSS.mem_labels Q m hm).mp hn
    have cb := (HXFUSS.mem_labels Q m hm).mp hb
    have hLift : lift n = (-simpleRoot (P.e j t), 1) :=
      Prod.ext (mapDomain_neg_simpleRoot _ _) rfl
    have hd : b ≠ n := fun e => hne ((congrArg lift e).trans hLift)
    have hlocal : CompatM Q.chi m n b := by
      obtain ⟨d, s, hneg, hz⟩ := hc
      rw [← hLift, orbit cn d] at hneg
      change ((rotM ψ m)^[d] (lift b)).1 s = 0 at hz
      rw [orbit cb d] at hz
      obtain ⟨r, rfl, hr⟩ := (mapDomain_eq_neg_simpleRoot_iff (hP.e_inj j) _ s).mp
        (congrArg Prod.fst hneg)
      have hcolour := congrArg Prod.snd hneg
      exact ⟨d, r, Prod.ext hr hcolour,
        by simpa [lift, Finsupp.mapDomain_apply_of_injective (hP.e_inj j)] using hz⟩
    have hrel := (HXFUSS.compat_rel Q m hm cn cb hd.symm).mp hlocal
    have hcode : HXFUSS.code Q m b ≠ HXFUSS.code Q m n :=
      fun e => hd (HXFUSS.cod_inj Q m cb (e.symm ▸ cn))
    have hz : (HXFUSS.code Q m b).1 t = 0 := by
      rcases HXFUSS.cod_neg Q m cn with ⟨ht, he⟩ | ⟨ht, he⟩
      · rw [he] at hrel hcode
        exact (HXFUSS.rel_zero Q m ht (HXFUSS.cod_lab Q m cb) hcode).mp hrel
      · rw [he] at hrel hcode
        exact (HXFUSS.rel_last Q m ht (HXFUSS.cod_lab Q m cb) hcode).mp hrel
    rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j)]
    exact (HXFUSS.cod_root Q m cb t).mpr hz
  · exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨s, hs⟩ => hP.e_ne hjl t s hs.symm)

omit [DecidableEq B] [Finite W] in
private theorem xi_square (f : Finset Label) : ξ f * ξ f = 1 := by
  classical
  let s := Finset.univ.filter (fun i => χ.colour i = false ∧
    ¬ ∃ a ∈ f, a.1 = -simpleRoot i)
  have hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple) :=
    fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.1.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.1.symm)
  change s.noncommProd cs.simple hc * s.noncommProd cs.simple hc = 1
  rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple hc hc hc]
  exact (Finset.noncommProd_eq_pow_card _ _ _ 1
    (fun i _ => cs.simple_mul_simple_self i)).trans (one_pow _)

omit [DecidableEq B] in
private theorem xi_on_simple (f : Finset Label) (i : B)
    (hi : χ.colour i = true ∨ ∃ a ∈ f, a.1 = -simpleRoot i) {a : Label}
    (ha : a.1 = simpleRoot i ∨ a.1 = -simpleRoot i) :
    σ (ξ f) (lamL χ a) = lamL χ a := by
  classical
  unfold P1R25.xiFace lamL
  apply fixedProduct χ
  intro j hj
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨hc, hn⟩ := (Finset.mem_filter.mp hj).2
    rcases hi with hi | hi
    · simp [hi] at hc
    · exact hn hi
  rcases ha with h | h <;> simp [h, simpleRoot, Ne.symm hij]

omit [DecidableEq B] in
private theorem full_product_on_positive {m : ℕ} (hm : 1 ≤ m)
    {f : Finset Label} (hf : f ∈ gammaP χ m) {a : Label}
    (ha : a ∈ f) (hp : a.1 ∈ positiveRoots cs) :
    σ (χ.prod false) (lamL χ a) = σ (ξ f) (lamL χ a) := by
  classical
  let K := Finset.univ.filter (fun i => χ.colour i = false)
  let s := Finset.univ.filter (fun i => χ.colour i = false ∧
    ¬ ∃ b ∈ f, b.1 = -simpleRoot i)
  let t := Finset.univ.filter (fun i => χ.colour i = false ∧
    ∃ b ∈ f, b.1 = -simpleRoot i)
  have hcover : s ∪ t = K := by
    ext i
    simp only [K, s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hd : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp ht).2.2
  have hc : ((s ∪ t : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    rw [hcover]
    exact fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm)
  have hfull : χ.prod false = (s ∪ t).noncommProd cs.simple hc := by
    unfold Bicolouring.prod
    exact Finset.noncommProd_congr hcover.symm (fun _ _ => rfl) _
  have hfix : σ (t.noncommProd cs.simple
      (hc.mono (Finset.coe_subset.mpr Finset.subset_union_right))) (lamL χ a) = lamL χ a := by
    apply fixedProduct χ
    intro i hi
    obtain ⟨b, hb, he⟩ := (Finset.mem_filter.mp hi).2.2
    have hn : (-simpleRoot i, 1) ∈ f := by
      obtain ⟨x, k⟩ := b
      change x = -simpleRoot i at he
      subst x
      have hbL := ((face_iff χ).mp hf).1 hb
      rcases ((Half.label_iff (cs := cs) m _ k).mp hbL).2.2 with hpos | ⟨_, hk⟩
      · exact (F8.Inv.not_isNonneg_neg_simpleRoot i hpos.2).elim
      · subst k
        exact hb
    apply coeff_of_negative_in_face χ hm hf hn ha
    intro e
    have he : a.1 = -simpleRoot i := congrArg Prod.fst e
    have hz := hp.2
    rw [he] at hz
    exact F8.Inv.not_isNonneg_neg_simpleRoot i hz
  rw [hfull, Finset.noncommProd_union_of_disjoint hd, Glue.geometricRepresentation_mul_apply, hfix]
  rfl

open Classical in
private noncomputable def pointSign (a : Label) : ℝ :=
  if (∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i) ∨
      ((∃ j, χ.colour j = true ∧ a.1 = simpleRoot j) ∧ a.2 ≠ 1) then -1 else 1

omit [Finite W] in
private theorem sign_cases (a : Label) : pointSign χ a = 1 ∨ pointSign χ a = -1 := by
  unfold pointSign
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem face_label_transport {m : ℕ} (hm : 1 ≤ m) {f : Finset Label}
    (hf : f ∈ gammaP χ m) {a : Label} (ha : a ∈ f) :
    lamL κ (H χ m a) = pointSign χ a • σ (ξ f) (lamL χ a) := by
  classical
  obtain ⟨x, k⟩ := a
  have hl := ((face_iff χ).mp hf).1 ha
  rcases ((Half.label_iff (cs := cs) m x k).mp hl).2.2 with hp | ⟨⟨i, rfl⟩, rfl⟩
  · have hn := Half.nonneg_no_neg χ hp.2 false
    by_cases hs : ∃ j, χ.colour j = true ∧ x = simpleRoot j
    · obtain ⟨j, hj, rfl⟩ := hs
      rw [Half.H_simple χ m j hj, xi_on_simple χ f j (Or.inl hj) (Or.inl rfl)]
      by_cases hk : k = 1 <;>
        simp [pointSign, hn, hj, hk, Half.simple_test, lamL, swapLam, negLam]
    · rw [Half.H_ord χ m hp hs k, ← full_product_on_positive χ hm hf ha hp]
      have h := LD1Aux.lam_colour cs χ false x
      simp only [Bool.not_false] at h
      simp [pointSign, hn, hs, lamL, swapLam, h]
  · have hsign : pointSign χ (-simpleRoot i, 1) = (if χ.colour i = false then -1 else 1) := by
      simp only [pointSign, Half.neg_test, ne_eq, eq_self, not_true_eq_false,
        and_false, or_false]
    rw [Half.H_neg χ m i 1, hsign, xi_on_simple χ f i (Or.inr ⟨_, ha, rfl⟩) (Or.inr rfl)]
    cases χ.colour i <;> simp [lamL, swapLam, negLam]

omit [DecidableEq B] [Finite W] in
private theorem xi_eq_on_positive (f : Finset Label) (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) :
    ξ f = χ.prod false := by
  classical
  unfold P1R25.xiFace Bicolouring.prod
  apply Finset.noncommProd_congr _ (fun _ _ => rfl)
  ext i
  have hn : ¬ ∃ a ∈ f, a.1 = -simpleRoot i := by
    rintro ⟨a, ha, e⟩
    exact F8.Inv.not_isNonneg_neg_simpleRoot i (e ▸ (hp a ha).2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn, not_false_eq_true, and_true]

private noncomputable def mapVertex (m : ℕ) (v : FussVtx B) : FussVtx B :=
  ⟨(H χ m (lab v)).1, (H χ m (lab v)).2, pointSign χ (lab v) • v.pt⟩

local notation "g" => mapVertex χ

open Classical in
private theorem image_pf {m : ℕ} (hm : 1 ≤ m) {f : Finset Label}
    (hf : f ∈ gammaP χ m) (z : W) :
    (pf χ f z).image (g m) = pf κ (f.image (H χ m)) (z * ξ f) := by
  classical
  have hvertex (a : Label) (ha : a ∈ f) :
      g m (P1FCP.vtxL cs χ z a) = P1FCP.vtxL cs κ (z * ξ f) (H χ m a) := by
    change FussVtx.mk (H χ m a).1 (H χ m a).2 (pointSign χ a • σ z (lamL χ a)) =
      FussVtx.mk (H χ m a).1 (H χ m a).2 (σ (z * ξ f) (lamL κ (H χ m a)))
    congr 1
    rw [face_label_transport χ hm hf ha, map_smul, ← Glue.geometricRepresentation_mul_apply,
      mul_assoc, xi_square, mul_one]
  ext v
  simp only [P1FCP.pf_eq, P1FCP.mem_image_any]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨H χ m a, ⟨a, ha, rfl⟩, (hvertex a ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, hvertex a ha⟩

omit [DecidableEq B] in
private theorem pf_mem_iff {m : ℕ} {S : Finset (FussVtx B)} :
    S ∈ cpfL cs χ m ↔ ∃ f z, f ∈ gammaP χ m ∧ pf χ f z = S := by
  classical
  simp only [cpfL, P1FCP.mem_image_any, Finset.mem_product, P1FCP.mem_univ_any, and_true]
  constructor
  · rintro ⟨⟨f, z⟩, hf, rfl⟩
    exact ⟨f, z, hf, rfl⟩
  · rintro ⟨f, z, hf, rfl⟩
    exact ⟨(f, z), hf, rfl⟩

omit [DecidableEq B] in
private theorem label_in_full {m : ℕ} {S : Finset (FussVtx B)} (hS : S ∈ cpfL cs χ m)
    {v : FussVtx B} (hv : v ∈ S) : lab v ∈ labelsM cs m := by
  obtain ⟨f, z, hf, rfl⟩ := (pf_mem_iff χ).mp hS
  obtain ⟨a, ha, rfl⟩ := P1FCP.mem_image_any.mp hv
  exact ((face_iff χ).mp hf).1 ha

private theorem vertex_inj {m : ℕ} (hm : 1 ≤ m) {v u : FussVtx B}
    (hv : lab v ∈ labelsM cs m) (hu : lab u ∈ labelsM cs m) (e : g m v = g m u) :
    v = u := by
  have hl := halfStep_injOn χ hm hv hu (congrArg lab e)
  have hp := congrArg FussVtx.pt e
  change pointSign χ (lab v) • v.pt = pointSign χ (lab u) • u.pt at hp
  rw [← hl] at hp
  have hpt : v.pt = u.pt := by
    rcases sign_cases χ (lab v) with h | h
    · simpa only [h, one_smul] using hp
    · simpa only [h, neg_smul, one_smul, neg_inj] using hp
  cases v
  cases u
  simp_all only [P1HOM.labV, Prod.mk.injEq]

open Classical in
private theorem image_subset_iff {m : ℕ} (hm : 1 ≤ m) {S T : Finset (FussVtx B)}
    (hS : S ∈ cpfL cs χ m) (hT : T ∈ cpfL cs χ m) :
    S ⊆ T ↔ S.image (g m) ⊆ T.image (g m) := by
  refine ⟨Finset.image_subset_image, ?_⟩
  intro h v hv
  obtain ⟨u, hu, e⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem (g m) hv))
  exact vertex_inj χ hm (label_in_full χ hT hu) (label_in_full χ hS hv) e ▸ hu

open Classical in
private theorem halfStep_face_preimage {m : ℕ} (hm : 1 ≤ m) {F : Finset Label}
    (hF : F ∈ gammaP κ m) : ∃ f ∈ gammaP χ m, f.image (H χ m) = F := by
  let f := (labelsM cs m).filter fun a => H χ m a ∈ F
  have hfL : f ⊆ labelsM cs m := Finset.filter_subset _ _
  have he : f.image (H χ m) = F := by
    ext b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp ha).2
    · intro hb
      obtain ⟨a, ha, e⟩ := Half.halfStep_onto χ m hm (((face_iff κ).mp hF).1 hb)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, by rwa [e]⟩, e⟩
  exact ⟨f, (halfStep_face_iff χ hm hfL).mp (he.symm ▸ hF), he⟩

open Classical in
private theorem image_bijOn {m : ℕ} (hm : 1 ≤ m) :
    Set.BijOn (Finset.image (g m)) (↑(cpfL cs χ m)) (↑(cpfL cs κ m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨f, z, hf, rfl⟩ := (pf_mem_iff χ).mp hS
    change (pf χ f z).image (g m) ∈ cpfL cs κ m
    rw [image_pf χ hm hf]
    exact (pf_mem_iff κ).mpr
      ⟨_, _, (halfStep_face_iff χ hm ((face_iff χ).mp hf).1).mpr hf, rfl⟩
  · intro S hS T hT e
    exact Finset.Subset.antisymm
      ((image_subset_iff χ hm hS hT).mpr (e ▸ Finset.Subset.rfl))
      ((image_subset_iff χ hm hT hS).mpr (e.symm ▸ Finset.Subset.rfl))
  · intro S hS
    obtain ⟨F, z, hF, rfl⟩ := (pf_mem_iff κ).mp hS
    obtain ⟨f, hf, e⟩ := halfStep_face_preimage χ hm hF
    refine ⟨pf χ f (z * ξ f), (pf_mem_iff χ).mpr ⟨f, z * ξ f, hf, rfl⟩, ?_⟩
    rw [image_pf χ hm hf, e, mul_assoc, xi_square, mul_one]

omit [Finite W] in
open Classical in
private theorem image_act (m : ℕ) (S : Finset (FussVtx B)) (w : W) :
    (S.image (P1BLK.actVtx cs w)).image (g m) = (S.image (g m)).image (P1BLK.actVtx cs w) := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro v _
  change FussVtx.mk (H χ m (lab v)).1 (H χ m (lab v)).2 (pointSign χ (lab v) • σ w v.pt) =
    FussVtx.mk (H χ m (lab v)).1 (H χ m (lab v)).2 (σ w (pointSign χ (lab v) • v.pt))
  congr 1
  rw [map_smul]

private theorem r25 : P1R25.R25 := by
  classical
  intro B W _ _ M _ _ cs χ m hm
  refine ⟨pointSign χ, sign_cases χ, ?_, ?_, image_bijOn χ hm, ?_, ?_, ?_⟩
  · exact fun f hf => (halfStep_face_iff χ hm ((face_iff χ).mp hf).1).mpr hf
  · exact fun f z hf => image_pf χ hm hf z
  · exact fun S hS T hT => image_subset_iff χ hm hS hT
  · exact fun S _ w => image_act χ m S w
  · exact fun f _ hp => xi_eq_on_positive χ f hp

end HXP1R25Aux

theorem P1R25.unitProof_P1R25 : P1R25.UNIT_P1R25 := by
  exact HXP1R25Aux.r25
