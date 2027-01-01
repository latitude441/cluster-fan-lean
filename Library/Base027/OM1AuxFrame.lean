/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base027.OM1AuxBasic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F27

namespace OM1AuxFrame

section Frame

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem no_neg_one [Finite W] (cs : CoxeterSystem M W) (hSL : ∀ i j, M i j ≤ 3) (K1 : Set B)
    (hK1 : ((coxeterGraph M).induce K1).Connected) (hI : Defs.IrredFacts cs) (lam : B →₀ ℝ)
    (hlam : lam ∈ Submodule.span ℝ (simpleRoot '' K1))
    (hint : ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) lam = n)
    (hx : 2 * CoxeterMatrix.geometricForm M lam lam = 1) (hodd : Odd K1.ncard) :
    ¬ ∃ w ∈ parabolic cs K1, ∀ k ∈ K1,
      CoxeterSystem.geometricRepresentation cs w (simpleRoot k) = -simpleRoot k := by
  classical
  rintro ⟨w, hw, hwneg⟩
  haveI : Fintype W := Fintype.ofFinite W
  haveI := Glue.finite_index cs

  have hwV : ∀ μ ∈ Submodule.span ℝ (simpleRoot '' K1),
      CoxeterSystem.geometricRepresentation cs w μ = -μ :=
    fun μ hμ => OM1Aux.neg_of_mem_span cs hwneg hμ

  let O : Finset (B →₀ ℝ) := (Finset.univ.filter (fun u : W => u ∈ parabolic cs K1)).image
    (fun u => CoxeterSystem.geometricRepresentation cs u lam)
  have hmemO : ∀ g, g ∈ O ↔ ∃ u ∈ parabolic cs K1, CoxeterSystem.geometricRepresentation cs u lam = g := by
    intro g
    simp only [O, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlamO : lam ∈ O :=
    (hmemO lam).2 ⟨1, one_mem _, Glue.geometricRepresentation_one_apply cs lam⟩
  have hOV : ∀ g ∈ O, g ∈ Submodule.span ℝ (simpleRoot '' K1) := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := (hmemO g).1 hg
    exact OM1Aux.mem_span_of_parabolic cs hu hlam
  have hOQ : ∀ g ∈ O, g - lam ∈ AddSubgroup.closure (simpleRoot '' K1) := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := (hmemO g).1 hg
    exact OM1Aux.orbit_mem cs hSL hu hint
  have hOint : ∀ g ∈ O, ∀ j ∈ K1, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M (simpleRoot j) g = n :=
    fun g hg => OM1Aux.intPair_of_sub_mem hSL hint (hOQ g hg)
  have hOnorm : ∀ g ∈ O, 2 * CoxeterMatrix.geometricForm M g g = 1 := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := (hmemO g).1 hg
    rw [Glue.geometricForm_geometricRepresentation]
    exact hx
  have hOpair : ∀ g ∈ O, ∀ h ∈ O, ∃ n : ℤ, 2 * CoxeterMatrix.geometricForm M g h = n := by
    intro g hg h hh
    obtain ⟨a, ha⟩ := OM1Aux.two_form_int_of_mem_closure (hOint h hh) (hOQ g hg)
    obtain ⟨b, hb⟩ := OM1Aux.two_form_int_of_mem_closure hint (hOQ h hh)
    refine ⟨a + b + 1, ?_⟩
    have e1 : CoxeterMatrix.geometricForm M g h =
        CoxeterMatrix.geometricForm M (g - lam) h + CoxeterMatrix.geometricForm M h lam := by
      rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm lam h]
      ring
    have e2 : CoxeterMatrix.geometricForm M h lam =
        CoxeterMatrix.geometricForm M (h - lam) lam + CoxeterMatrix.geometricForm M lam lam := by
      rw [map_sub, LinearMap.sub_apply]
      ring
    rw [e1, e2]
    push_cast
    linear_combination ha + hb + hx
  have hO0 : ∀ g ∈ O, g ≠ 0 := by
    intro g hg h0
    have := hOnorm g hg
    rw [h0] at this
    simp at this
  have hOneg : ∀ g ∈ O, -g ∈ O := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := (hmemO _).1 hg
    refine (hmemO _).2 ⟨w * u, mul_mem hw hu, ?_⟩
    rw [Glue.geometricRepresentation_mul_apply]
    exact hwV _ (OM1Aux.mem_span_of_parabolic cs hu hlam)
  have hOsimple : ∀ j ∈ K1, ∀ g ∈ O, CoxeterSystem.geometricRepresentation cs (cs.simple j) g ∈ O := by
    intro j hj g hg
    obtain ⟨u, hu, rfl⟩ := (hmemO _).1 hg
    refine (hmemO _).2 ⟨cs.simple j * u, mul_mem (Glue.simple_mem_parabolic cs hj) hu, ?_⟩
    rw [Glue.geometricRepresentation_mul_apply]
  have hObound : ∀ g ∈ O, ∀ h ∈ O,
      -1 ≤ 2 * CoxeterMatrix.geometricForm M g h ∧ 2 * CoxeterMatrix.geometricForm M g h ≤ 1 := by
    intro g hg h hh
    have h1 := OM1Aux.form_self_nonneg cs (g + h)
    have h2 := OM1Aux.form_self_nonneg cs (g - h)
    rw [OM1Aux.form_add_self] at h1
    rw [OM1Aux.form_sub_self] at h2
    have n1 := hOnorm g hg
    have n2 := hOnorm h hh
    constructor <;> linarith
  have hOeq : ∀ g ∈ O, ∀ h ∈ O, 2 * CoxeterMatrix.geometricForm M g h = 1 → g = h := by
    intro g hg h hh e
    have h0 : CoxeterMatrix.geometricForm M (g - h) (g - h) = 0 := by
      rw [OM1Aux.form_sub_self]
      have n1 := hOnorm g hg
      have n2 := hOnorm h hh
      linarith
    exact sub_eq_zero.mp (OM1Aux.eq_zero_of_form_self_eq_zero cs h0)
  have hOeqneg : ∀ g ∈ O, ∀ h ∈ O, 2 * CoxeterMatrix.geometricForm M g h = -1 → g = -h := by
    intro g hg h hh e
    have h0 : CoxeterMatrix.geometricForm M (g + h) (g + h) = 0 := by
      rw [OM1Aux.form_add_self]
      have n1 := hOnorm g hg
      have n2 := hOnorm h hh
      linarith
    exact eq_neg_of_add_eq_zero_left (OM1Aux.eq_zero_of_form_self_eq_zero cs h0)
  -- the frame F: one vector of each pair ±g
  let F : Finset (B →₀ ℝ) := O.filter (fun g => WellOrderingRel g (-g))
  have hFO : ∀ f ∈ F, f ∈ O := fun f hf => (Finset.mem_filter.mp hf).1
  have hFcover : ∀ g ∈ O, g ∈ F ∨ -g ∈ F := by
    intro g hg
    have hne : g ≠ -g := by
      intro h
      have h1 : CoxeterMatrix.geometricForm M g (-g) = CoxeterMatrix.geometricForm M g g := by
        rw [← h]
      rw [map_neg] at h1
      have := hOnorm g hg
      linarith
    rcases trichotomous_of (WellOrderingRel (α := B →₀ ℝ)) g (-g) with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hg, h⟩)
    · exact absurd h hne
    · refine Or.inr (Finset.mem_filter.mpr ⟨hOneg g hg, ?_⟩)
      rw [neg_neg]
      exact h
  have hFanti : ∀ f ∈ F, -f ∉ F := by
    intro f hf hnf
    have h1 := (Finset.mem_filter.mp hf).2
    have h2 := (Finset.mem_filter.mp hnf).2
    rw [neg_neg] at h2
    exact asymm h1 h2
  have hFortho : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → CoxeterMatrix.geometricForm M f f' = 0 := by
    intro f hf f' hf' hne
    obtain ⟨n, hn⟩ := hOpair f (hFO f hf) f' (hFO f' hf')
    obtain ⟨hlo, hhi⟩ := hObound f (hFO f hf) f' (hFO f' hf')
    rw [hn] at hlo hhi
    have hlo' : -1 ≤ n := by exact_mod_cast hlo
    have hhi' : n ≤ 1 := by exact_mod_cast hhi
    have hc : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hc with h | h | h
    · exfalso
      have e : f = -f' := hOeqneg f (hFO f hf) f' (hFO f' hf') (by rw [hn, h]; norm_num)
      rw [e] at hf
      exact hFanti f' hf' hf
    · have h0 : (n : ℝ) = 0 := by exact_mod_cast h
      linarith
    · exfalso
      exact hne (hOeq f (hFO f hf) f' (hFO f' hf') (by rw [hn, h]; norm_num))
  have hFnorm : ∀ f ∈ F, 2 * CoxeterMatrix.geometricForm M f f = 1 := fun f hf => hOnorm f (hFO f hf)
  have hFV : ∀ f ∈ F, f ∈ Submodule.span ℝ (simpleRoot '' K1) := fun f hf => hOV f (hFO f hf)

  have hspanO : Submodule.span ℝ (O : Set (B →₀ ℝ)) = Submodule.span ℝ (simpleRoot '' K1) := by
    have hle : Submodule.span ℝ (O : Set (B →₀ ℝ)) ≤ Submodule.span ℝ (simpleRoot '' K1) :=
      Submodule.span_le.mpr (fun g hg => hOV g hg)
    have hstab : ∀ j ∈ K1, ∀ u ∈ Submodule.span ℝ (O : Set (B →₀ ℝ)),
        CoxeterSystem.geometricRepresentation cs (cs.simple j) u ∈ Submodule.span ℝ (O : Set (B →₀ ℝ)) := by
      intro j hj u hu
      induction hu using Submodule.span_induction with
      | mem x hx' => exact Submodule.subset_span (hOsimple j hj x hx')
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx' hy' => rw [map_add]; exact Submodule.add_mem _ hx' hy'
      | smul a x _ hx' => rw [map_smul]; exact Submodule.smul_mem _ a hx'
    rcases hI K1 hK1 _ hle hstab with h | h
    · exfalso
      have h1 : lam ∈ Submodule.span ℝ (O : Set (B →₀ ℝ)) := Submodule.subset_span hlamO
      rw [h, Submodule.mem_bot] at h1
      exact hO0 lam hlamO h1
    · exact h
  have hspanF : Submodule.span ℝ (F : Set (B →₀ ℝ)) = Submodule.span ℝ (simpleRoot '' K1) := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun f hf => hFV f hf)
    · rw [← hspanO]
      apply Submodule.span_le.mpr
      intro g hg
      rcases hFcover g hg with h | h
      · exact Submodule.subset_span h
      · have h1 : -g ∈ Submodule.span ℝ (F : Set (B →₀ ℝ)) := Submodule.subset_span h
        have h2 := Submodule.neg_mem _ h1
        rwa [neg_neg] at h2

  have hli : LinearIndepOn ℝ id (F : Set (B →₀ ℝ)) := by
    apply LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := CoxeterMatrix.geometricForm M)
    · intro a b hab
      exact hFortho a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
    · intro a
      have := hFnorm a.1 a.2
      intro h0
      have h0' : CoxeterMatrix.geometricForm M a.1 a.1 = 0 := h0
      linarith
  have hcard : F.card = K1.ncard := by
    have h1 := finrank_span_finset_eq_card hli
    rw [hspanF, OM1Aux.finrank_span_simpleRoot] at h1
    exact h1.symm
  have hoddF : Odd F.card := by rw [hcard]; exact hodd
  -- the invariant P(x) = ∏_{f ∈ F} B(f, x)
  have hfac : ∀ j : B, ∀ h x : B →₀ ℝ,
      CoxeterMatrix.geometricForm M h (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) =
        CoxeterMatrix.geometricForm M h x -
          2 * CoxeterMatrix.geometricForm M (simpleRoot j) x * CoxeterMatrix.geometricForm M h (simpleRoot j) := by
    intro j h x
    rw [Glue.geometricRepresentation_simple_apply, map_sub, map_smul, smul_eq_mul]
  have hPs : ∀ j ∈ K1, ∀ x : B →₀ ℝ,
      ∏ f ∈ F, CoxeterMatrix.geometricForm M f
        (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) =
      ∏ f ∈ F, CoxeterMatrix.geometricForm M f x := by
    intro j hj x
    by_cases hex : ∃ f ∈ F, CoxeterMatrix.geometricForm M (simpleRoot j) f ≠ 0
    · obtain ⟨f, hf, hcf⟩ := hex
      obtain ⟨n, hn⟩ := hOint f (hFO f hf) j hj
      have hgO := hOsimple j hj f (hFO f hf)
      -- 2 B(f, s_j f) = 1 - n²
      have hfg : 2 * CoxeterMatrix.geometricForm M f
          (CoxeterSystem.geometricRepresentation cs (cs.simple j) f) = 1 - (n : ℝ) * n := by
        rw [hfac, Glue.geometricForm_comm f (simpleRoot j)]
        have := hFnorm f hf
        linear_combination this - (2 * CoxeterMatrix.geometricForm M (simpleRoot j) f + (n : ℝ)) * hn
      have hn0 : n ≠ 0 := by
        intro h
        apply hcf
        rw [h] at hn
        push_cast at hn
        linarith
      have hn1 : (n : ℝ) * n = 1 := by
        obtain ⟨lo, _⟩ := hObound f (hFO f hf) _ hgO
        rw [hfg] at lo
        have hnn : n * n ≤ 2 := by
          have : (n : ℝ) * n ≤ 2 := by linarith
          exact_mod_cast this
        have h1 : n ≤ 1 := by nlinarith
        have h2 : -1 ≤ n := by nlinarith
        have h3 : n = 1 ∨ n = -1 := by omega
        rcases h3 with h3 | h3 <;> rw [h3] <;> norm_num
      have hfg0 : CoxeterMatrix.geometricForm M f
          (CoxeterSystem.geometricRepresentation cs (cs.simple j) f) = 0 := by
        linarith
      -- s_j f = e f' with f' ∈ F, e = ±1
      obtain ⟨f', hf', e, he, hge⟩ : ∃ f' ∈ F, ∃ e : ℝ, e * e = 1 ∧
          CoxeterSystem.geometricRepresentation cs (cs.simple j) f = e • f' := by
        rcases hFcover _ hgO with h | h
        · exact ⟨_, h, 1, by norm_num, by rw [one_smul]⟩
        · exact ⟨_, h, -1, by norm_num, by rw [neg_one_smul, neg_neg]⟩
      have hff' : f' ≠ f := by
        intro h
        rw [h] at hge
        rw [hge, map_smul, smul_eq_mul] at hfg0
        have := hFnorm f hf
        have he0 : e = 0 := by
          rcases mul_eq_zero.mp hfg0 with h1 | h1
          · exact h1
          · exfalso
            linarith
        rw [he0] at he
        norm_num at he
      -- c B(α_j, y) = B(f, y) - e B(f', y) for every y
      have hI1 : ∀ y : B →₀ ℝ, (n : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot j) y =
          CoxeterMatrix.geometricForm M f y - e * CoxeterMatrix.geometricForm M f' y := by
        intro y
        have h1 : CoxeterMatrix.geometricForm M
            (CoxeterSystem.geometricRepresentation cs (cs.simple j) f) y =
              e * CoxeterMatrix.geometricForm M f' y := by
          rw [hge, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [Glue.geometricRepresentation_simple_apply, hn, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul] at h1
        linarith
      have hff'0 : CoxeterMatrix.geometricForm M f f' = 0 := hFortho f hf f' hf' (Ne.symm hff')
      have hf'f0 : CoxeterMatrix.geometricForm M f' f = 0 := hFortho f' hf' f hf hff'
      have hfn := hFnorm f hf
      have hf'n := hFnorm f' hf'
      -- the factors at f and f'
      have hfacf : CoxeterMatrix.geometricForm M f
          (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) =
            e * CoxeterMatrix.geometricForm M f' x := by
        rw [hfac, Glue.geometricForm_comm f (simpleRoot j)]
        have ha := hI1 x
        linear_combination (-1 : ℝ) * ha - CoxeterMatrix.geometricForm M (simpleRoot j) x * hn
      have hfacf' : CoxeterMatrix.geometricForm M f'
          (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) =
            e * CoxeterMatrix.geometricForm M f x := by
        rw [hfac, Glue.geometricForm_comm f' (simpleRoot j)]
        have ha := hI1 x
        have hb := hI1 f'
        rw [hff'0] at hb
        linear_combination (-CoxeterMatrix.geometricForm M f' x) * he +
          ((CoxeterMatrix.geometricForm M f x - e * CoxeterMatrix.geometricForm M f' x) * e) * hf'n -
          (2 * (CoxeterMatrix.geometricForm M f x - e * CoxeterMatrix.geometricForm M f' x)) * hb -
          (2 * (n : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot j) f') * ha +
          (2 * CoxeterMatrix.geometricForm M (simpleRoot j) x * CoxeterMatrix.geometricForm M (simpleRoot j) f') * hn1
      -- the other factors
      have hrest : ∀ h ∈ (F.erase f).erase f',
          CoxeterMatrix.geometricForm M h (CoxeterSystem.geometricRepresentation cs (cs.simple j) x) =
            CoxeterMatrix.geometricForm M h x := by
        intro h hh
        have hh1 := Finset.mem_erase.mp hh
        have hh2 := Finset.mem_erase.mp hh1.2
        have hhf : CoxeterMatrix.geometricForm M f h = 0 := hFortho f hf h hh2.2 (Ne.symm hh2.1)
        have hhf' : CoxeterMatrix.geometricForm M f' h = 0 := hFortho f' hf' h hh2.2 (Ne.symm hh1.1)
        have hc := hI1 h
        rw [hhf, hhf', mul_zero, sub_zero] at hc
        have hjh : CoxeterMatrix.geometricForm M (simpleRoot j) h = 0 := by
          rcases mul_eq_zero.mp hc with h1 | h1
          · exfalso
            exact hn0 (by exact_mod_cast h1)
          · exact h1
        rw [hfac, Glue.geometricForm_comm h (simpleRoot j), hjh, mul_zero, sub_zero]
      have hsplit : ∀ y : B →₀ ℝ, ∏ h ∈ F, CoxeterMatrix.geometricForm M h y =
          CoxeterMatrix.geometricForm M f y * (CoxeterMatrix.geometricForm M f' y *
            ∏ h ∈ (F.erase f).erase f', CoxeterMatrix.geometricForm M h y) := by
        intro y
        rw [Finset.mul_prod_erase (F.erase f) (fun h => CoxeterMatrix.geometricForm M h y)
            (Finset.mem_erase.mpr ⟨hff', hf'⟩),
          Finset.mul_prod_erase F (fun h => CoxeterMatrix.geometricForm M h y) hf]
      rw [hsplit, hsplit, hfacf, hfacf', Finset.prod_congr rfl hrest]
      linear_combination (CoxeterMatrix.geometricForm M f x * CoxeterMatrix.geometricForm M f' x *
        ∏ h ∈ (F.erase f).erase f', CoxeterMatrix.geometricForm M h x) * he
    · push_neg at hex
      refine Finset.prod_congr rfl (fun h hh => ?_)
      rw [hfac, Glue.geometricForm_comm h (simpleRoot j), hex h hh, mul_zero, sub_zero]
  have hPw : ∀ ω : List B, (∀ i ∈ ω, i ∈ K1) → ∀ x : B →₀ ℝ,
      ∏ f ∈ F, CoxeterMatrix.geometricForm M f (CoxeterSystem.geometricRepresentation cs (cs.wordProd ω) x) =
      ∏ f ∈ F, CoxeterMatrix.geometricForm M f x := by
    intro ω
    induction ω with
    | nil =>
      intro _ x
      rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply]
    | cons i ω ih =>
      intro hω x
      rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply,
        hPs i (hω i (List.mem_cons.mpr (Or.inl rfl))),
        ih (fun j hj => hω j (List.mem_cons.mpr (Or.inr hj)))]
  -- the contradiction at x₀ = ∑_{f ∈ F} f
  have hx0V : ∑ f ∈ F, f ∈ Submodule.span ℝ (simpleRoot '' K1) :=
    Submodule.sum_mem _ (fun f hf => hFV f hf)
  have hval : ∀ f ∈ F, CoxeterMatrix.geometricForm M f (∑ f' ∈ F, f') = 1 / 2 := by
    intro f hf
    rw [map_sum, Finset.sum_eq_single f (fun b hb hbf => hFortho f hf b hb (Ne.symm hbf))
      (fun h => absurd hf h)]
    have := hFnorm f hf
    linarith
  have hP0 : ∏ f ∈ F, CoxeterMatrix.geometricForm M f (∑ f' ∈ F, f') = (1 / 2 : ℝ) ^ F.card := by
    rw [Finset.prod_congr rfl hval, Finset.prod_const]
  have hval' : ∀ f ∈ F, CoxeterMatrix.geometricForm M f (-∑ f' ∈ F, f') = -(1 / 2) := by
    intro f hf
    rw [map_neg, hval f hf]
  have hP1 : ∏ f ∈ F, CoxeterMatrix.geometricForm M f (-∑ f' ∈ F, f') = (-(1 / 2) : ℝ) ^ F.card := by
    rw [Finset.prod_congr rfl hval', Finset.prod_const]
  obtain ⟨ω, hω, hωw⟩ := (Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw
  have hinv := hPw ω hω (∑ f ∈ F, f)
  rw [hωw, hwV _ hx0V, hP1, hP0, Odd.neg_pow hoddF] at hinv
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ F.card := by positivity
  linarith

end Frame

end OM1AuxFrame

end F27
