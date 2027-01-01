/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.Sg2
public import Library.Steps.K8n
public import Library.Steps.G1d
public import Library.Steps.P3htop

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P3C83W

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Corollary 8.3 of the earlier paper on the shellability of reflection-fixed complexes whole: the number of facets of a shelling with full restriction face is `N_F(w)`; the trace formula; the vanishing outside degree `n - 1`; the trace is zero exactly when `N_F(w) = 0`. -/
def UNIT_P3C83W : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B))),
    SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc →
      (((Finset.range N).filter fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i).card : ℚ) = SG2.NF Q F w) ∧
  SG2.UNIT_SG2 ∧ LTJ.G1 ∧
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G) (g : Equiv.Perm (LTJ.Vt Q)), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) →
    ∀ φ, LTJ.Induced Q g φ →
      (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = 0 ↔ SG2.NF Q F w = 0))

end P3C83W

namespace HXP3C83WAux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem toFinShelling {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling K N Fc) :
    P3HTOP.IsShelling (fun j : Fin N => Fc j.val) := by
  rintro j s hs ⟨i, hij, hsi⟩
  obtain ⟨_, k, hkj, hsub, v, hv, heq⟩ := h.2.2.2 i.val j.val hij j.isLt
  refine ⟨v, hv, ?_, ⟨⟨k, hkj.trans j.isLt⟩, hkj, ?_⟩⟩
  · change s ⊆ (Fc j.val).erase v
    rw [← heq]
    exact Finset.subset_inter ((Finset.subset_inter hsi hs).trans hsub) hs
  · change (Fc j.val).erase v ⊆ Fc k
    rw [← heq]
    exact Finset.inter_subset_left

theorem shelling_rchi {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling K N Fc) :
    P3HTOP.rchi (fun j : Fin N => Fc j.val) = LCTRE.rchi K := by
  have hfaces : P3HTOP.faces (fun j : Fin N => Fc j.val) = K := by
    ext s
    simp only [P3HTOP.faces, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    rw [h.2.1 s]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.val, j.isLt, hj⟩
    · rintro ⟨j, hj, hs⟩
      exact ⟨⟨j, hj⟩, hs⟩
  rw [P3HTOP.rchi, LCTRE.rchi, hfaces]
  exact Finset.sum_congr rfl fun s _ => by simp [pow_succ]

theorem card_full_restr {V : Type} [DecidableEq V] {N d : ℕ} (Fc : ℕ → Finset V)
    (hcard : ∀ j : Fin N, (Fc j.val).card = d) :
    ((Finset.univ : Finset (Fin N)).filter
      (fun j => (P3HTOP.restr (fun i : Fin N => Fc i.val) j).card = d)).card =
    ((Finset.range N).filter
      (fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i)).card := by
  have hfull (j : Fin N) :
      (P3HTOP.restr (fun i : Fin N => Fc i.val) j).card = d ↔
        ∀ v ∈ Fc j.val, ∃ i < j.val, (Fc j.val).erase v ⊆ Fc i := by
    have heq :
        (P3HTOP.restr (fun i : Fin N => Fc i.val) j).card = d ↔
          P3HTOP.restr (fun i : Fin N => Fc i.val) j = Fc j.val := by
      constructor
      · intro h
        exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (le_of_eq ((hcard j).trans h.symm))
      · intro h
        rw [h, hcard j]
    rw [heq]
    simp only [P3HTOP.restr, Finset.filter_eq_self]
    constructor
    · rintro h v hv
      obtain ⟨i, hi, hs⟩ := h v hv
      exact ⟨i.val, hi, hs⟩
    · rintro h v hv
      obtain ⟨i, hi, hs⟩ := h v hv
      exact ⟨⟨i, hi.trans j.isLt⟩, hi, hs⟩
  refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.isLt, (hfull j).mp (Finset.mem_filter.mp hj).2⟩
  · intro j hj
    obtain ⟨hjN, hjfull⟩ := Finset.mem_filter.mp hj
    let k : Fin N := ⟨j, Finset.mem_range.mp hjN⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfull k).mpr hjfull⟩, rfl⟩

theorem shelling_facet {V : Type} [LinearOrder V] {K : Finset (Finset V)}
    {N : ℕ} {Fc : ℕ → Finset V} (h : SHL.IsShelling K N Fc) {i : ℕ} (hi : i < N) :
    Fc i ∈ K ∧ ∀ A ∈ K, Fc i ⊆ A → A = Fc i := by
  refine ⟨(h.2.1 _).mpr ⟨i, hi, fun _ hs => hs⟩, ?_⟩
  intro A hA hsub
  obtain ⟨j, hj, hAj⟩ := (h.2.1 A).mp hA
  have hcards : (Fc j).card = (Fc i).card := by
    have hc := (h.2.2.1 j hj).trans (h.2.2.1 i hi).symm
    exact_mod_cast hc
  exact (Finset.eq_of_subset_of_card_le hsub
    ((Finset.card_le_card hAj).trans hcards.le)).symm

theorem shelling_count_eq_nf (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ)
    (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (h : SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) :
    (((Finset.range N).filter fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i).card : ℚ) =
      SG2.NF Q F w := by
  let d := (Fc 0).card
  have hcard (j : Fin N) : (Fc j.val).card = d := by
    have hc := (h.2.2.1 j.val j.isLt).trans (h.2.2.1 0 h.1).symm
    exact_mod_cast hc
  obtain ⟨hface, hmax⟩ := shelling_facet h h.1
  have htwo := (K8N.unitProof_K8N Q F w).2.1 (Fc 0) hface hmax
  have hrank : SG2.rJ Q F w = (d : ℤ) := by
    unfold SG2.rJ
    change 2 * (d : ℤ) = RHOP.twoR Q F w at htwo
    omega
  have htop := P3HTOP.unitProof_P3HTOP _ N d (fun j => Fc j.val) hcard (toFinShelling h)
  rw [card_full_restr Fc hcard, shelling_rchi h] at htop
  calc
    _ = (-1 : ℚ) ^ (d + 1) * (LCTRE.rchi (Kfw Q.cs Q.chi F w) : ℚ) := by
      exact_mod_cast htop
    _ = SG2.NF Q F w := by
      rw [SG2.NF, hrank, HXLTJAux.negpow_eq_sg]
      congr 1
      apply HXLTJAux.sg_congr
      push_cast
      omega

theorem sg_ne_zero (k : ℤ) : LTJ.sg k ≠ 0 := by
  intro h
  simpa [h] using HXLTJAux.sg_sq k

end HXP3C83WAux

theorem P3C83W.unitProof_P3C83W : P3C83W.UNIT_P3C83W := by
  refine ⟨HXP3C83WAux.shelling_count_eq_nf, SG2.unitProof_SG2, G1D.unitProof_G1D, ?_⟩
  intro Q F w g hg φ hφ
  have htrace := (((SG2.unitProof_SG2 Q F w).2 g hg).2 φ hφ).1
  rw [htrace]
  exact mul_eq_zero_iff_left (HXP3C83WAux.sg_ne_zero _)

namespace P3C83S

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Corollary 8.3 of the earlier paper on the shellability of reflection-fixed complexes with `N_F(w)` as printed: `R j` is the smallest set of vertices of the facet `Fc j` that lies in no
earlier facet, and `N_F(w)` counts the `j` with `R j = Fc j`; with the boundary cases of the sign and of the empty complex. -/
def UNIT_P3C83S : Prop :=
  (∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
    (∃ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B))), SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) ∧
    ∀ (N : ℕ) (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B))), SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc →
      (∀ j < N, ∃ R, IsLeast {S : Finset (AtomOf (CPFVtx Q.B)) | S ⊆ Fc j ∧ ∀ i < j, ¬ S ⊆ Fc i} R) ∧
      (∀ R : ℕ → Finset (AtomOf (CPFVtx Q.B)),
        (∀ j < N, IsLeast {S : Finset (AtomOf (CPFVtx Q.B)) | S ⊆ Fc j ∧ ∀ i < j, ¬ S ⊆ Fc i} (R j)) →
          (((Finset.range N).filter fun j => R j = Fc j).card : ℚ) = SG2.NF Q F w ∧
          ∀ (g : Equiv.Perm (LTJ.Vt Q)), (∀ v, (g v : CPFVtx Q.B) = Tmap Q.chi F w v) → ∀ φ, LTJ.Induced Q g φ →
            LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) =
                LTJ.sg ((Fintype.card Q.B : ℤ) - SG2.rJ Q F w) *
                  (((Finset.range N).filter fun j => R j = Fc j).card : ℚ) ∧
            (LinearMap.trace ℚ _ (φ (Fintype.card Q.B)) = 0 ↔ ((Finset.range N).filter fun j => R j = Fc j).card = 0)) ∧
      ((∃ A ∈ Kfw Q.cs Q.chi F w, A.Nonempty) →
        1 ≤ SG2.rJ Q F w ∧ ∀ j < N, ((Fc j).card : ℤ) = SG2.rJ Q F w) ∧
      (Kfw Q.cs Q.chi F w = {∅} →
        N = 1 ∧ Fc 0 = ∅ ∧ SG2.rJ Q F w = 0 ∧ LCTRE.rchi (Kfw Q.cs Q.chi F w) = -1 ∧
          ((Finset.range N).filter fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i).card = 1 ∧
          SG2.NF Q F w = 1)) ∧
  P3C83W.UNIT_P3C83W

end P3C83S

namespace HXP3C83SAux

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Step 7: in a shelling, the vertices of `Fc j` whose deletion lies in an earlier facet form the smallest subset of `Fc j`
that lies in no earlier facet. -/
theorem restr_isLeast {V : Type} [LinearOrder V] {K : Finset (Finset V)} {N : ℕ} {Fc : ℕ → Finset V}
    (h : SHL.IsShelling K N Fc) {j : ℕ} (hj : j < N) :
    IsLeast {S : Finset V | S ⊆ Fc j ∧ ∀ i < j, ¬ S ⊆ Fc i}
      ((Fc j).filter fun v => ∃ i < j, (Fc j).erase v ⊆ Fc i) := by
  have hP := HXP3C83WAux.toFinShelling h
  have hR : (Fc j).filter (fun v => ∃ i < j, (Fc j).erase v ⊆ Fc i) =
      P3HTOP.restr (fun i : Fin N => Fc i.val) ⟨j, hj⟩ := by
    ext v
    simp only [P3HTOP.restr, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i, hi, hs⟩
      exact ⟨⟨i, hi.trans hj⟩, hi, hs⟩
    · rintro ⟨i, hi, hs⟩
      exact ⟨i.val, hi, hs⟩
  have key : ∀ S ⊆ Fc j,
      ((Fc j).filter (fun v => ∃ i < j, (Fc j).erase v ⊆ Fc i) ⊆ S ↔ ∀ i < j, ¬ S ⊆ Fc i) := by
    intro S hS
    rw [hR]
    refine (HXP3HTOPAux.restr_subset_iff_first hP (j := ⟨j, hj⟩) hS).trans ?_
    constructor
    · intro hn i hi hsub
      exact hn ⟨⟨i, hi.trans hj⟩, hi, hsub⟩
    · rintro hn ⟨i, hi, hsub⟩
      exact hn i.val hi hsub
  refine ⟨⟨Finset.filter_subset _ _, (key _ (Finset.filter_subset _ _)).1 (Finset.Subset.refl _)⟩, ?_⟩
  rintro S ⟨hS, hnew⟩
  exact (key S hS).2 hnew

/-- The count with the printed restriction faces is `N_F(w)`. -/
theorem count_of_isLeast (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ)
    (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (h : SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) (R : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (hR : ∀ j < N, IsLeast {S : Finset (AtomOf (CPFVtx Q.B)) | S ⊆ Fc j ∧ ∀ i < j, ¬ S ⊆ Fc i} (R j)) :
    (((Finset.range N).filter fun j => R j = Fc j).card : ℚ) = SG2.NF Q F w := by
  rw [← HXP3C83WAux.shelling_count_eq_nf Q F w N Fc h]
  refine congrArg (fun s : Finset ℕ => (s.card : ℚ)) (Finset.filter_congr fun j hj => ?_)
  rw [(hR j (Finset.mem_range.mp hj)).unique (restr_isLeast h (Finset.mem_range.mp hj)),
    Finset.filter_eq_self]

/-- Every listed facet of a shelling of `K(F, w)` has `r_J(w)` atoms. -/
theorem rJ_eq_card (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ)
    (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (h : SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) {j : ℕ} (hj : j < N) :
    SG2.rJ Q F w = ((Fc j).card : ℤ) := by
  obtain ⟨hface, hmax⟩ := HXP3C83WAux.shelling_facet h hj
  have htwo := (K8N.unitProof_K8N Q F w).2.1 (Fc j) hface hmax
  unfold SG2.rJ
  change 2 * ((Fc j).card : ℤ) = RHOP.twoR Q F w at htwo
  omega

/-- Step 12: a nonempty face forces a nonnegative sign exponent `r_J(w) - 1`. -/
theorem nonempty_face (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ)
    (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (h : SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) (hne : ∃ A ∈ Kfw Q.cs Q.chi F w, A.Nonempty) :
    1 ≤ SG2.rJ Q F w ∧ ∀ j < N, ((Fc j).card : ℤ) = SG2.rJ Q F w := by
  have hall : ∀ j < N, ((Fc j).card : ℤ) = SG2.rJ Q F w :=
    fun j hj => (rJ_eq_card Q F w N Fc h hj).symm
  refine ⟨?_, hall⟩
  obtain ⟨A, hA, hAne⟩ := hne
  obtain ⟨i, hi, hAi⟩ := (h.2.1 A).mp hA
  have h1 : 1 ≤ (Fc i).card := Finset.card_pos.mpr (hAne.mono hAi)
  rw [← hall i hi]
  exact_mod_cast h1

/-- Steps 13 and 14: the complex whose only face is the empty face. -/
theorem empty_complex (Q : CoxFactor) (F : Refl) (w : Q.G) (N : ℕ)
    (Fc : ℕ → Finset (AtomOf (CPFVtx Q.B)))
    (h : SHL.IsShelling (Kfw Q.cs Q.chi F w) N Fc) (hK : Kfw Q.cs Q.chi F w = {∅}) :
    N = 1 ∧ Fc 0 = ∅ ∧ SG2.rJ Q F w = 0 ∧ LCTRE.rchi (Kfw Q.cs Q.chi F w) = -1 ∧
      ((Finset.range N).filter fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i).card = 1 ∧
      SG2.NF Q F w = 1 := by
  have h0 : ∀ i < N, Fc i = ∅ := by
    intro i hi
    have hm := (HXP3C83WAux.shelling_facet h hi).1
    rw [hK] at hm
    exact Finset.mem_singleton.mp hm
  have hN : N = 1 := by
    have hpos := h.1
    by_contra hne
    have h1 : 1 < N := by omega
    exact (h.2.2.2 0 1 Nat.zero_lt_one h1).1 (by rw [h0 0 hpos, h0 1 h1])
  have hr : SG2.rJ Q F w = 0 := by
    rw [rJ_eq_card Q F w N Fc h h.1, h0 0 h.1]
    simp
  have hchi : LCTRE.rchi (Kfw Q.cs Q.chi F w) = -1 := by
    rw [hK]
    simp [LCTRE.rchi]
  have hcount : ((Finset.range N).filter fun j => ∀ v ∈ Fc j, ∃ i < j, (Fc j).erase v ⊆ Fc i).card = 1 := by
    rw [Finset.filter_true_of_mem, Finset.card_range, hN]
    intro j hj v hv
    rw [h0 j (Finset.mem_range.mp hj)] at hv
    simp at hv
  refine ⟨hN, h0 0 h.1, hr, hchi, hcount, ?_⟩
  rw [← HXP3C83WAux.shelling_count_eq_nf Q F w N Fc h, hcount]
  norm_num

theorem _root_.P3C83S.unitProof_P3C83S : P3C83S.UNIT_P3C83S := by
  refine ⟨fun Q F w => ⟨(K8N.unitProof_K8N Q F w).1, fun N Fc h => ⟨?_, ?_, ?_, ?_⟩⟩,
    P3C83W.unitProof_P3C83W⟩
  · exact fun j hj => ⟨_, HXP3C83SAux.restr_isLeast h hj⟩
  · intro R hR
    have hc := HXP3C83SAux.count_of_isLeast Q F w N Fc h R hR
    refine ⟨hc, fun g hg φ hφ => ?_⟩
    have htrace := (((SG2.unitProof_SG2 Q F w).2 g hg).2 φ hφ).1
    refine ⟨by rw [htrace, hc], ?_⟩
    have hD := P3C83W.unitProof_P3C83W.2.2.2 Q F w g hg φ hφ
    rw [hD, ← hc, Nat.cast_eq_zero]
  · exact HXP3C83SAux.nonempty_face Q F w N Fc h
  · exact HXP3C83SAux.empty_complex Q F w N Fc h

end HXP3C83SAux
