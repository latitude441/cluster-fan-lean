/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.Steps.P6ju
public import Library.Steps.P6c54c

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace P6LF

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

/--
Lemma 5.3 (elimination) applied along the order. -/
def UNIT_P6S5C : Prop :=
  UNIT_P6LF → UNIT_P6LX → P6V.UNIT_P6S4C → P6V.UNIT_P6S5

end P6LF

open scoped BigOperators
open F16 P6V

attribute [local instance] F16.CPFVtx.linearOrder

namespace HXP6S5CAux

private theorem topFace_eq_cfacet {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {s : Finset (CPFVtx B)} (hs : s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    ∃ C ∈ clusters χ, ∃ z : W, s = cfacet χ C z := by
  classical
  obtain ⟨hsFace, hsCard⟩ := F1.Glue.mem_faces_iff.mp hs
  obtain ⟨C, hC, w, hmem⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).mp hsFace
  let z := w * (χ.prod false)⁻¹
  have hfacet : cfacet χ C z = s := by
    apply Finset.ext
    intro v
    rw [hmem v]
    simp only [cfacet, Finset.mem_image, vtx, lpt, z,
      F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hcard : C.card = Fintype.card B := by
    have hsC : s.card = C.card := by
      rw [← hfacet]
      unfold cfacet
      exact Finset.card_image_of_injective C (fun _ _ h => congrArg CPFVtx.root h)
    omega
  refine ⟨C, ?_, z, hfacet.symm⟩
  let : LinearOrder (B →₀ ℝ) := P6V.rootOrder B
  change C ∈ F1.facets (gammaC χ)
  refine F1.Glue.mem_facets_iff.mpr ⟨hC, ?_⟩
  intro E hE hCE
  exact Finset.eq_of_subset_of_card_le hCE (hcard.symm ▸ (F60.gamma_pure cs χ E hE).1)

private theorem span_of_unit_last {ι A K : Type} [LinearOrder K]
    (I : Finset ι) (key : ι → K) (face : ι → A) (g : ι → A → ℤ)
    (cycle : (A → ℤ) → Prop) (hkey : Set.InjOn key (I : Set ι))
    (hsub : ∀ c, cycle c → ∀ d ∈ I, ∀ a : ℤ, cycle (fun s => c s - a * g d s))
    (hpivot : ∀ c, cycle c → ∀ p ∈ I, c (face p) ≠ 0 →
      (∀ q ∈ I, q ≠ p → c (face q) ≠ 0 → key q < key p) →
      ∃ d ∈ I, (g d (face p) = 1 ∨ g d (face p) = -1) ∧
        ∀ q ∈ I, q ≠ p → g d (face q) ≠ 0 → key q < key p)
    (c : A → ℤ) (hc : cycle c) :
    ∃ k : ι → ℤ, ∀ p ∈ I, c (face p) = ∑ d ∈ I, k d * g d (face p) := by
  classical
  suffices h : ∀ t : Finset ι,
      (∀ p ∈ t, ∀ q ∈ I, key q < key p → q ∈ t) →
      ∀ f, cycle f → (∀ q ∈ I, f (face q) ≠ 0 → q ∈ t) →
        ∃ k : ι → ℤ, ∀ q ∈ I, f (face q) = ∑ d ∈ I, k d * g d (face q) by
    exact h I (fun _ _ _ hq _ => hq) c hc (fun _ hq _ => hq)
  intro t
  refine Finset.strongInductionOn t ?_
  intro t ih ht f hf hft
  let support := I.filter fun q => f (face q) ≠ 0
  by_cases hnonempty : support.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image support key hnonempty
    obtain ⟨hpI, hfp⟩ := Finset.mem_filter.mp hp
    have hlast (q : ι) (hq : q ∈ I) (hne : q ≠ p) (hnz : f (face q) ≠ 0) : key q < key p :=
      lt_of_le_of_ne (hmax q (Finset.mem_filter.mpr ⟨hq, hnz⟩))
        (fun h => hne (hkey hq hpI h))
    obtain ⟨d, hd, hunit, hgd⟩ := hpivot f hf p hpI hfp hlast
    let a := f (face p) * g d (face p)
    let f' := fun s => f s - a * g d s
    have hpzero : f' (face p) = 0 := by
      dsimp only [f', a]
      rcases hunit with h | h <;> rw [h] <;> ring
    let u := I.filter fun q => key q < key p
    have hu : u ⊂ t := by
      have hut : u ⊆ t := by
        intro q hq
        obtain ⟨hqI, hq_lt⟩ := Finset.mem_filter.mp hq
        exact ht p (hft p hpI hfp) q hqI hq_lt
      refine (Finset.ssubset_iff_of_subset hut).mpr ⟨p, hft p hpI hfp, ?_⟩
      exact fun h => (lt_irrefl (key p)) (Finset.mem_filter.mp h).2
    have hclosed : ∀ q ∈ u, ∀ r ∈ I, key r < key q → r ∈ u := by
      intro q hq r hr hlt
      exact Finset.mem_filter.mpr ⟨hr, hlt.trans (Finset.mem_filter.mp hq).2⟩
    have hfu : ∀ q ∈ I, f' (face q) ≠ 0 → q ∈ u := by
      intro q hq hnz
      refine Finset.mem_filter.mpr ⟨hq, ?_⟩
      by_contra hlt
      by_cases heq : q = p
      · exact hnz (heq.symm ▸ hpzero)
      · have hfzero : f (face q) = 0 := by
          by_contra h
          exact hlt (hlast q hq heq h)
        have hgzero : g d (face q) = 0 := by
          by_contra h
          exact hlt (hgd q hq heq h)
        exact hnz (by simp [f', hfzero, hgzero])
    obtain ⟨k, hk⟩ := ih u hu hclosed f' (hsub f hf d hd a) hfu
    let δ : ι → ℤ := fun j => if j = d then a else 0
    refine ⟨fun j => k j + δ j, ?_⟩
    intro q hq
    have hδ : (∑ j ∈ I, δ j * g j (face q)) = a * g d (face q) := by
      calc
        _ = δ d * g d (face q) :=
          Finset.sum_eq_single_of_mem d hd (fun j _ hj => by simp [δ, hj])
        _ = _ := by simp [δ]
    simp only [add_mul, Finset.sum_add_distrib, hδ]
    have hkq := hk q hq
    change f (face q) - a * g d (face q) = _ at hkq
    rw [← hkq, sub_add_cancel]
  · refine ⟨fun _ => 0, ?_⟩
    intro q hq
    have hz : f (face q) = 0 := by
      by_contra h
      exact hnonempty ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
    simp [hz]

end HXP6S5CAux

theorem P6LF.unitProof_P6S5C : P6LF.UNIT_P6S5C := by
  intro first order linkCycle B W _ _ M _ _ cs hirr hcryst χ o ho hsign c hc
  classical
  obtain ⟨⟨rk, hrk, hflip⟩, θ, η, hθ, hη, hgeneric⟩ := order B W M cs hirr hcryst χ
  let : Fintype W := Fintype.ofFinite W
  let indices := clusters χ ×ˢ (Finset.univ : Finset W)
  have memPair (p : Finset (B →₀ ℝ) × W) : p ∈ indices ↔ p.1 ∈ clusters χ := by
    simp [indices]
  let score : W → ℝ := fun z =>
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs z⁻¹ θ) η
  have hscore : Function.Injective score := hgeneric
  let key : (Finset (B →₀ ℝ) × W) → ℝ ×ₗ ℕ := fun p => toLex (-score p.2, rk p.1)
  have hkey : Set.InjOn key (indices : Set (Finset (B →₀ ℝ) × W)) := by
    intro p hp q hq he
    have hs : -score p.2 = -score q.2 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).1) he
    have hr : rk p.1 = rk q.1 := congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) he
    exact Prod.ext (hrk p.1 ((memPair p).mp hp) q.1 ((memPair q).mp hq) hr)
      (hscore (neg_inj.mp hs))
  have horder (p q : Finset (B →₀ ℝ) × W) :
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
  let face := fun p : Finset (B →₀ ℝ) × W => cfacet χ p.1 p.2
  let chain := fun p : Finset (B →₀ ℝ) × W => LKc χ o p.1 p.2
  let boundary := F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
  let cycle : (Finset (CPFVtx B) → ℤ) → Prop := fun f => boundary (fun s => f s.1) = 0
  have hsub : ∀ f, cycle f → ∀ d ∈ indices, ∀ a : ℤ,
      cycle (fun s => f s - a * chain d s) := by
    intro f hf d hd a
    have hdCycle : boundary (fun s => chain d s.1) = 0 :=
      linkCycle B W M cs hirr hcryst χ o ho d.1 ((memPair d).mp hd) d.2
    change boundary (fun s => f s.1) = 0 at hf
    change boundary (fun s => f s.1 - a * chain d s.1) = 0
    have hcoeff : (fun s : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) =>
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
    obtain ⟨D, hD, z, hunit, hsmall⟩ := first B W M cs hirr hcryst χ o ho hsign θ η
      hθ hη hgeneric rk hrk hflip f hf p.1 ((memPair p).mp hp) p.2 hpLast
    refine ⟨(D, z), (memPair (D, z)).mpr hD, hunit, ?_⟩
    intro q hq hne hnz
    exact (horder p q).mpr (hsmall q.1 ((memPair q).mp hq) q.2
      (fun h => hne (Prod.ext h.1 h.2)) hnz)
  obtain ⟨k, hk⟩ := HXP6S5CAux.span_of_unit_last indices key face chain cycle hkey hsub hpivot c hc
  refine ⟨fun D z => k (D, z), ?_⟩
  intro s hs
  obtain ⟨C, hC, z, rfl⟩ := HXP6S5CAux.topFace_eq_cfacet hs
  simpa only [indices, face, chain, Finset.sum_product] using hk (C, z) ((memPair (C, z)).mpr hC)
