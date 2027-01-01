/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base030.Glue
public import Library.Base030.Shared
public import Library.Base030.VocApi
public import Library.Base030.SwapApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F30

namespace AsideApi

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

open Glue Shared

section AsideHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `B(α_j, α_x) = 0` when `m_jx = 2` (`-cos (π / 2) = 0`). -/
theorem aside_form_simple_two {j x : B} (h : M j x = 2) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot x) = 0 := by
  simp [CoxeterMatrix.geometricForm, simpleRoot, Finsupp.linearCombination_single, h, Real.cos_pi_div_two]

/-- A vector whose only nonzero coordinate of colour `false` is at `x` has `v_X = v_x α_x`. -/
theorem aside_filter_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {x : B} (hx : χ.colour x = false)
    (v : B →₀ ℝ) (hv : ∀ i, χ.colour i = false → i ≠ x → v i = 0) :
    v.filter (fun i => χ.colour i = false) = v x • simpleRoot x := by
  classical
  ext i
  rw [Finsupp.filter_apply, Finsupp.smul_apply, simpleRoot, Finsupp.single_apply]
  by_cases hi : χ.colour i = false
  · rw [if_pos hi]
    by_cases hix : i = x
    · subst hix
      simp
    · rw [hv i hi hix, if_neg (Ne.symm hix), smul_zero]
  · rw [if_neg hi]
    have hix : x ≠ i := fun h => hi (h ▸ hx)
    rw [if_neg hix, smul_zero]

/-- `α_j ≠ -α_i`. -/
theorem aside_simpleRoot_ne_neg (i j : B) : simpleRoot j ≠ -simpleRoot i := by
  classical
  intro h
  have h1 : (simpleRoot j) j = (-simpleRoot i) j := by rw [h]
  unfold simpleRoot at h1
  rw [Finsupp.neg_apply, Finsupp.single_eq_same, Finsupp.single_apply] at h1
  split_ifs at h1 <;> norm_num at h1

/-- `S` on `±α_j` for `j` of colour `true` (`Sphi`'s second branch). -/
theorem aside_flab_S_simple [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = true) :
    Flab χ Refl.S (simpleRoot j) = -simpleRoot j ∧ Flab χ Refl.S (-simpleRoot j) = simpleRoot j := by
  constructor
  · show Sphi χ (simpleRoot j) = -simpleRoot j
    unfold Sphi
    split_ifs with h1 h2
    · obtain ⟨i, -, h⟩ := h1
      exact absurd h (aside_simpleRoot_ne_neg i j)
    · rfl
    · exact (h2 ⟨j, hj, Or.inl rfl⟩).elim
  · show Sphi χ (-simpleRoot j) = simpleRoot j
    unfold Sphi
    split_ifs with h1 h2
    · obtain ⟨i, hi, h⟩ := h1
      have h' : simpleRoot j = simpleRoot i := neg_injective h
      have hij : j = i := Finsupp.single_left_injective (one_ne_zero : (1 : ℝ) ≠ 0) h'
      rw [hij, hi] at hj
      exact absurd hj Bool.false_ne_true
    · rw [neg_neg]
    · exact (h2 ⟨j, hj, Or.inr rfl⟩).elim

/-- An element of `Φ_{≥-1}` is a root. -/
theorem aside_mem_roots_of_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {r : B →₀ ℝ}
    (hr : r ∈ aPos cs) : r ∈ roots cs := by
  rcases (mem_aPos cs r).1 hr with h | ⟨i, rfl⟩
  · exact h.1
  · exact (neg_mem_roots_iff cs _).2 (simpleRoot_mem_roots cs i)

/-- a root `r` with `r_j ≠ 0` at a node `j` of colour `true` not adjacent to `x`
(`m_xj = 2`), whose only possible nonzero coordinate of colour `false` is at `x`, is supported on `{j}`
(`Glue.supp_b`: the support is connected; a neighbour of `j` in it has colour `false`, hence is `x`). -/
theorem aside_supp_single [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {x j : B} (r : B →₀ ℝ) (hr : r ∈ roots cs) (hj : χ.colour j = true) (hrj : r j ≠ 0) (hxj : M x j = 2)
    (hsupp : ∀ i, χ.colour i = false → i ≠ x → r i = 0) :
    ∀ i, i ≠ j → r i = 0 := by
  intro i hij
  by_contra hri
  have hconn := supp_b cs r hr
  have hjs : j ∈ (r.support : Set B) := Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hrj)
  have his : i ∈ (r.support : Set B) := Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hri)
  obtain ⟨p⟩ := hconn.preconnected ⟨j, hjs⟩ ⟨i, his⟩
  have hvS : (⟨i, his⟩ : (r.support : Set B)) ∉ ({⟨j, hjs⟩} : Set (r.support : Set B)) := by
    rw [Set.mem_singleton_iff]
    intro h
    exact hij (congrArg Subtype.val h)
  obtain ⟨d, -, hd1, -⟩ := p.exists_boundary_dart {⟨j, hjs⟩} (Set.mem_singleton _) hvS
  rw [Set.mem_singleton_iff] at hd1
  have hadj : (coxeterGraph M).Adj d.fst.1 d.snd.1 := d.adj
  have hfst : d.fst.1 = j := by rw [hd1]
  rw [hfst] at hadj
  have hcol : χ.colour d.snd.1 = false := by
    have h := colour_ne_of_adj χ hadj
    rw [hj] at h
    cases hc : χ.colour d.snd.1
    · rfl
    · exact absurd hc.symm h
  have hrk : r d.snd.1 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp d.snd.2)
  have hkx : d.snd.1 = x := by
    by_contra hkx
    exact hrk (hsupp _ hcol hkx)
  rw [hkx] at hadj
  simp only [coxeterGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨-, h | h⟩ := hadj
  · exact h (by rw [M.symmetric]; exact hxj)
  · exact h hxj

/-- `B(α_j, r) = 0` for `j` of colour `true` with `r_j = 0` and `m_xj = 2`, when the only possible nonzero
coordinate of `r` of colour `false` is at `x` (the other terms: same-colour simple roots are orthogonal). -/
theorem aside_form_zero {cs : CoxeterSystem M W} (χ : Bicolouring cs) {x j : B} (r : B →₀ ℝ)
    (hj : χ.colour j = true) (hxj : M x j = 2) (hrj : r j = 0)
    (hsupp : ∀ i, χ.colour i = false → i ≠ x → r i = 0) :
    CoxeterMatrix.geometricForm M (simpleRoot j) r = 0 := by
  conv_lhs => rw [← Finsupp.sum_single r]
  rw [map_finsuppSum, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hri : r i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [← Finsupp.smul_single_one, map_smul, smul_eq_mul]
  cases hci : χ.colour i with
  | false =>
    have hix : i = x := by
      by_contra h
      exact hri (hsupp i hci h)
    rw [hix, show (Finsupp.single x (1 : ℝ)) = simpleRoot x from rfl,
      aside_form_simple_two (by rw [M.symmetric]; exact hxj), mul_zero]
  | true =>
    have hij : j ≠ i := by
      rintro rfl
      exact hri hrj
    rw [show (Finsupp.single i (1 : ℝ)) = simpleRoot i from rfl,
      geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij (hj.trans hci.symm), mul_zero]

open Classical in
/-- `m_xk = 2` for the nodes `k ≠ a` of `K` of colour `true`; `V_{K-a}^⊥ ⊆ Fix(w')`;
`α_x ∈ Fix(-w')`, has `d(r) ∈ Fix(w')` and `s(r) ∈ Fix(-w')`. -/
theorem aside_cap_S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (x a : B) (K : Set B) (w' : W) (r : B →₀ ℝ)
    (hra : r ∈ aPos cs) (hne : Flab χ Refl.S r ≠ r)
    (hpair : ∀ k, ({simpleRoot k, -simpleRoot k} : Finset (B →₀ ℝ)) ≠ {r, Flab χ Refl.S r})
    (hsupp : ∀ i, χ.colour i = false → i ≠ x → r i = 0)
    (hdpY : ∀ k, χ.colour k = true → CoxeterMatrix.geometricForm M (simpleRoot k) (dCap χ Refl.S r) =
      CoxeterMatrix.geometricForm M (simpleRoot k) r)
    (hdpX : ∀ j, χ.colour j = false → CoxeterMatrix.geometricForm M (simpleRoot j) (dCap χ Refl.S r) = 0)
    (hx : χ.colour x = false)
    (hK1 : ∀ k ∈ K, k ≠ a → χ.colour k = true → M x k = 2)
    (hK2 : ∀ v, (∀ j ∈ K, j ≠ a → CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) →
      CoxeterSystem.geometricRepresentation cs w' v = v)
    (hK3 : CoxeterSystem.geometricRepresentation cs w' (simpleRoot x) = -simpleRoot x) :
    CoxeterSystem.geometricRepresentation cs w' (dCap χ Refl.S r) = dCap χ Refl.S r ∧
      CoxeterSystem.geometricRepresentation cs w' (sCap χ Refl.S r) = -sCap χ Refl.S r := by
  have hA : r ∉ Aset χ (Equiv.refl B) Refl.S := fun h => hne (flab_of_mem_Aset cs χ Refl.S r h)
  have hlin : Flab χ Refl.S r = CoxeterSystem.geometricRepresentation cs (χ.prod true) r :=
    flab_linear cs χ Refl.S r hra hA
  have hroot : r ∈ roots cs := aside_mem_roots_of_aPos cs hra
  constructor
  · apply hK2
    intro j hjK hja
    cases hcj : χ.colour j with
    | false => exact hdpX j hcj
    | true =>
      rw [hdpY j hcj]
      have hxj : M x j = 2 := hK1 j hjK hja hcj
      have hrj : r j = 0 := by
        by_contra hrj
        have hsingle := aside_supp_single cs χ r hroot hcj hrj hxj hsupp
        obtain ⟨k, hk⟩ := hsc cs r hroot (fun i i' hi hi' => by
          have hij : i = j := by
            by_contra h
            exact hi (hsingle i h)
          have hij' : i' = j := by
            by_contra h
            exact hi' (hsingle i' h)
          rw [hij, hij']
          exact SimpleGraph.irrefl _)
        have hkj : k = j := by
          by_contra hkj
          apply hrj
          rcases hk with hk | hk
          · rw [hk, simpleRoot, Finsupp.single_apply, if_neg hkj]
          · rw [hk, Finsupp.neg_apply, simpleRoot, Finsupp.single_apply, if_neg hkj, neg_zero]
        rw [hkj] at hk
        obtain ⟨hS1, hS2⟩ := aside_flab_S_simple χ hcj
        rcases hk with hk | hk
        · apply hpair j
          rw [hk, hS1]
        · apply hpair j
          rw [hk, hS2, Finset.pair_comm]
      exact aside_form_zero χ r hcj hxj hrj hsupp
  · have hs : sCap χ Refl.S r = r x • simpleRoot x := by
      unfold sCap
      rw [hlin, (s_part cs χ).1 r]
      exact aside_filter_eq χ hx r hsupp
    rw [hs, map_smul, hK3, smul_neg]

theorem aside_broot_S [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (x : B) (w' : W) (b : B →₀ ℝ) (hb : IsBRoot χ Refl.S b)
    (hsupp : ∀ i, χ.colour i = false → i ≠ x → b i = 0) (hx : χ.colour x = false)
    (hK3 : CoxeterSystem.geometricRepresentation cs w' (simpleRoot x) = -simpleRoot x) :
    CoxeterSystem.geometricRepresentation cs w' (xv χ b) = -xv χ b ∧ xv χ b = (b x / 2) • simpleRoot x := by
  obtain ⟨hba, hfix, hA⟩ := hb
  have hlin := flab_linear cs χ Refl.S b hba hA
  have hc : CoxeterSystem.geometricRepresentation cs (χ.prod true) b = b := by
    rw [hfix] at hlin
    exact hlin.symm
  have h2 := (s_part cs χ).2.1 b hc
  rw [aside_filter_eq χ hx b hsupp] at h2
  have hxb : xv χ b = (b x / 2) • simpleRoot x := by
    have e : xv χ b = (1 / 2 : ℝ) • ((2 : ℝ) • xv χ b) := by
      rw [smul_smul]
      norm_num
    rw [e, h2, smul_smul]
    congr 1
    ring
  refine ⟨?_, hxb⟩
  rw [hxb, map_smul, hK3, smul_neg]

/-- Compatibility transfers to the other colouring on `Φ_{≥-1}` (`Rphi χ.swap` undoes `Rphi χ` there,
`Shared.swap_iterate_left_inv`, and `Rphi χ` has a period, `Glue.Rphi_periodic`). -/
theorem aside_compat_swap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (h : Compat χ a b) : Compat χ.swap a b := by
  obtain ⟨p, hp, hper⟩ := Rphi_periodic cs χ
  obtain ⟨k, i, h1, h2⟩ := h
  have hpk : (p - 1) * k + k = p * k := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have key : ∀ c ∈ aPos cs, (Rphi χ.swap)^[(p - 1) * k] c = (Rphi χ)^[k] c := by
    intro c hc
    have hc' : (Rphi χ)^[k] c ∈ aPos cs := Rphi_iterate_mem cs χ k c hc
    have e : (Rphi χ)^[(p - 1) * k] ((Rphi χ)^[k] c) = c := by
      rw [← Function.iterate_add_apply, hpk, iterate_mul_period cs χ hper k c hc]
    calc (Rphi χ.swap)^[(p - 1) * k] c
        = (Rphi χ.swap)^[(p - 1) * k] ((Rphi χ)^[(p - 1) * k] ((Rphi χ)^[k] c)) := by rw [e]
      _ = (Rphi χ)^[k] c := swap_iterate_left_inv cs χ _ _ hc'
  exact ⟨(p - 1) * k, i, by rw [key a ha]; exact h1, by rw [key b hb]; exact h2⟩

open Classical in
/-- A face of the cluster complex of `χ` is a face of that of `χ.swap`. -/
theorem aside_mem_gammaC_swap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset (B →₀ ℝ)} (h : f ∈ gammaC χ) : f ∈ gammaC χ.swap := by
  unfold gammaC at h ⊢
  rw [Finset.mem_filter] at h ⊢
  obtain ⟨hpow, hcomp⟩ := h
  refine ⟨hpow, ?_⟩
  have hsub := Finset.mem_powerset.mp hpow
  intro c hc d hd hcd
  exact aside_compat_swap cs χ (hsub hc) (hsub hd) (hcomp c hc d hd hcd)

open Classical in
/-- The root of an `F`-cap lies in `Φ_{≥-1}` (`gammaC` is a set of subsets of `Φ_{≥-1}`). -/
theorem aside_mem_aPos_of_cap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    {r : B →₀ ℝ} (hr : IsFCap χ F r) : r ∈ aPos cs := by
  obtain ⟨-, h⟩ := hr
  unfold gammaC at h
  rw [Finset.mem_filter, Finset.mem_powerset] at h
  exact h.1 (Finset.mem_insert_self _ _)

end AsideHelpers

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- `x` of colour X, `a` of colour Y, `m_xa ≠ 2`,
`x, a ∈ K`, no Y node of `K - a` adjacent to `x`, `V_{K-a}^⊥ ⊆ Fix(w')`, `α_x ∈ Fix(-w')`. "either (i) a cap
pair {r, Fr} with [r : alpha_i] = [Fr : alpha_i] = 0 for i in X - x, or (ii) a B root b (F b = b, sign -1, b != -alpha_x) with
[b : alpha_i] = 0 for i in X - x". "(1 - c) d(c) = c -
Fc.  For Y nodes k: (alpha_k, d) = (alpha_k, c) (S); (alpha_k, c_w d) = -(alpha_k, c) (SR); "alpha_i and -alpha_i are incompatible" (gammaC form). -/
theorem a_side_1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (F : Refl)
    (x a : B) (K : Set B) (w' : W)
    (hEX : (∃ r, IsFCap χ F r ∧ ∀ i, χ.colour i = !F.colour → i ≠ x → r i = 0 ∧ (Flab χ F r) i = 0) ∨
      ∃ b, IsBRoot χ F b ∧ b ≠ -simpleRoot x ∧ ∀ i, χ.colour i = !F.colour → i ≠ x → b i = 0)
    (hDP : (∀ (χ' : Bicolouring cs) (r : B →₀ ℝ), IsFCap χ' Refl.S r →
        dCap χ' Refl.S r - CoxeterSystem.geometricRepresentation cs (χ'.prod true * χ'.prod false) (dCap χ' Refl.S r) =
            r - Flab χ' Refl.S r ∧
          (∀ k, χ'.colour k = true → CoxeterMatrix.geometricForm M (simpleRoot k) (dCap χ' Refl.S r) =
            CoxeterMatrix.geometricForm M (simpleRoot k) r) ∧
          ∀ j, χ'.colour j = false → CoxeterMatrix.geometricForm M (simpleRoot j) (dCap χ' Refl.S r) = 0) ∧
      ∀ (χ' : Bicolouring cs) (r : B →₀ ℝ), IsFCap χ' Refl.SR r →
        dCap χ' Refl.SR r - CoxeterSystem.geometricRepresentation cs (χ'.prod true * χ'.prod false) (dCap χ' Refl.SR r) =
            r - Flab χ' Refl.SR r ∧
          ∀ k, χ'.colour k = false → CoxeterMatrix.geometricForm M (simpleRoot k)
              (CoxeterSystem.geometricRepresentation cs (χ'.prod false) (dCap χ' Refl.SR r)) =
            -CoxeterMatrix.geometricForm M (simpleRoot k) r)
    (hPAIR : ∀ k, ({simpleRoot k, -simpleRoot k} : Finset (B →₀ ℝ)) ∉ gammaC χ)
    (hx : χ.colour x = !F.colour) (ha : χ.colour a = F.colour) (hxa : M x a ≠ 2) (hxK : x ∈ K) (haK : a ∈ K)
    (hK1 : ∀ k ∈ K, k ≠ a → χ.colour k = F.colour → M x k = 2)
    (hK2 : ∀ v, (∀ j ∈ K, j ≠ a → CoxeterMatrix.geometricForm M (simpleRoot j) v = 0) →
      CoxeterSystem.geometricRepresentation cs w' v = v)
    (hK3 : CoxeterSystem.geometricRepresentation cs w' (simpleRoot x) = -simpleRoot x) :
    CapLin cs χ F w' ∨ ∃ v ∈ UB cs χ F w', ∃ t : ℝ, v.pt = t • simpleRoot x := by
  obtain ⟨hDPS, -⟩ := hDP
  cases F with
  | S =>
    -- Steps 3-4 for `S` (X = colour `false`, Y = colour `true`), witness `u = 1`.
    have hx' : χ.colour x = false := hx
    have hK1' : ∀ k ∈ K, k ≠ a → χ.colour k = true → M x k = 2 := hK1
    rcases hEX with ⟨r, hcap, hsupp⟩ | ⟨b, hb, -, hbsupp⟩
    · left
      have hra : r ∈ aPos cs := aside_mem_aPos_of_cap cs χ Refl.S hcap
      have hcap0 := hcap
      obtain ⟨hne, hface⟩ := hcap0
      have hpair : ∀ k, ({simpleRoot k, -simpleRoot k} : Finset (B →₀ ℝ)) ≠ {r, Flab χ Refl.S r} := by
        intro k hk
        apply hPAIR k
        rw [hk]
        exact hface
      obtain ⟨-, hdpY, hdpX⟩ := hDPS χ r hcap
      obtain ⟨hd, hs⟩ := aside_cap_S cs χ x a K w' r hra hne hpair (fun i hi hix => (hsupp i hi hix).1)
        hdpY hdpX hx' hK1' hK2 hK3
      refine ⟨r, hcap, 1, ?_, ?_⟩
      · rw [geometricRepresentation_one_apply]
        exact hd
      · rw [geometricRepresentation_one_apply]
        exact hs
    · right
      obtain ⟨h1, h2⟩ := aside_broot_S cs χ x w' b hb hbsupp hx' hK3
      refine ⟨⟨b, xv χ b⟩, ⟨hb, ⟨1, ?_⟩, h1⟩, b x / 2, h2⟩
      show xv χ b = CoxeterSystem.geometricRepresentation cs 1 (xv χ b)
      rw [geometricRepresentation_one_apply]
  | SR =>
    -- Step 5: `S` for the other colouring `χ.swap` (same `x`, `a`, `K`, `w'`), then back with `u = c = c_b c_w`.
    have hx' : χ.swap.colour x = false := by
      rw [swap_colour, hx]
      all_goals rfl
    have hK1' : ∀ k ∈ K, k ≠ a → χ.swap.colour k = true → M x k = 2 := by
      intro k hk hka hkc
      refine hK1 k hk hka ?_
      rw [swap_colour] at hkc
      show χ.colour k = false
      cases hc : χ.colour k
      · rfl
      · simp [hc] at hkc
    have hcol : ∀ i, χ.swap.colour i = false → χ.colour i = !Refl.SR.colour := by
      intro i hi
      rw [swap_colour] at hi
      show χ.colour i = true
      cases hc : χ.colour i
      · simp [hc] at hi
      · rfl
    rcases hEX with ⟨r, hcap, hsupp⟩ | ⟨b, hb, -, hbsupp⟩
    · left
      have hra : r ∈ aPos cs := aside_mem_aPos_of_cap cs χ Refl.SR hcap
      have hflab : Flab χ.swap Refl.S r = Flab χ Refl.SR r := swap_flab_S cs χ r hra
      have hcap0 := hcap
      obtain ⟨hne, hface⟩ := hcap0
      have hcap' : IsFCap χ.swap Refl.S r := by
        unfold IsFCap
        rw [hflab]
        exact ⟨hne, aside_mem_gammaC_swap cs χ hface⟩
      have hpair : ∀ k, ({simpleRoot k, -simpleRoot k} : Finset (B →₀ ℝ)) ≠ {r, Flab χ.swap Refl.S r} := by
        intro k hk
        apply hPAIR k
        rw [hk, hflab]
        exact hface
      obtain ⟨-, hdpY, hdpX⟩ := hDPS χ.swap r hcap'
      obtain ⟨hd, hs⟩ := aside_cap_S cs χ.swap x a K w' r hra (by rw [hflab]; exact hne) hpair
        (fun i hi hix => (hsupp i (hcol i hi) hix).1) hdpY hdpX hx' hK1' hK2 hK3
      have hd' : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (dCap χ Refl.SR r) =
          -dCap χ.swap Refl.S r := by
        unfold dCap
        rw [hflab, swap_xv cs χ r, swap_xv cs χ (Flab χ Refl.SR r), map_sub]
        abel
      have hs' : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (sCap χ Refl.SR r) =
          -sCap χ.swap Refl.S r := by
        unfold sCap
        rw [hflab, swap_xv cs χ r, swap_xv cs χ (Flab χ Refl.SR r), map_add]
        abel
      refine ⟨r, hcap, χ.prod true * χ.prod false, ?_, ?_⟩
      · rw [hd', map_neg, hd]
      · rw [hs', map_neg, hs, neg_neg]
    · right
      have hb' : IsBRoot χ.swap Refl.S b := (swap_isBRoot cs χ b).1.2 hb
      obtain ⟨h1, h2⟩ := aside_broot_S cs χ.swap x w' b hb'
        (fun i hi hix => hbsupp i (hcol i hi) hix) hx' hK3
      have e : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) =
          -xv χ.swap b := by
        rw [swap_xv, neg_neg]
      refine ⟨⟨b, CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)⟩,
        ⟨hb, ⟨χ.prod true * χ.prod false, rfl⟩, ?_⟩, -(b x / 2), ?_⟩
      · show CoxeterSystem.geometricRepresentation cs w'
            (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
          -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)
        rw [e, map_neg, h1]
      · show CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) =
          -(b x / 2) • simpleRoot x
        rw [e, h2, neg_smul]

end Exports

end AsideApi

end F30
