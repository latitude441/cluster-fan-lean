/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Base059.BaseApi
public import Library.Base059.Flat
public import Library.Base025.Main
public import Library.Base059.ShapeAux

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace F59.Shape

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- "(ii) ... f_A + f_B = 2 and p_B = p_A + f_A - 1. y'', J_b)` its B-side
normal form: `σ(π)(c' ω_b) = z'`, `σ(π) y'' = ω_t`); `ν = ι_{S-t} θ`, `ν_B = ι_{S-b} θ θ_op`; `f_X` the `ν`-fixed and `2 p_X`
the `ν`-moved support nodes of side `X`.  For every finite irreducible `W`, colouring and colour-preserving diagram involution. -/
theorem shape (Q : CoxFactor) (θ : Equiv.Perm Q.B) (hθ : IsColDiag Q θ) (hθ2 : θ * θ = 1)
    (ω : Q.B → Q.B →₀ ℝ) (hω : IsFundWt Q.M ω)
    (t : Q.B) (htθ : θ t = t) (J : Finset Q.B) (e : Q.B → ℝ) (z' : Q.B →₀ ℝ)
    (hJ : t ∉ J) (he : ∀ j ∈ J, 0 < e j) (hz : z' = ∑ j ∈ J, e j • omP Q.M ω t j) (hν : NuSym Q.cs θ t z')
    (b : Q.B) (Jb : Finset Q.B) (e' : Q.B → ℝ) (π : Q.G) (c' : ℝ) (hc' : 0 < c')
    (hb : F16.CoxeterSystem.geometricRepresentation Q.cs π (c' • ω b) = z') (hJb : b ∉ Jb) (he' : ∀ i ∈ Jb, 0 < e' i)
    (hy : F16.CoxeterSystem.geometricRepresentation Q.cs π (∑ i ∈ Jb, e' i • omP Q.M ω b i) = ω t) :
    (∃ pA pB : ℕ,
      (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j)).card = 2 * pA ∧
      (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i)).card = 2 * pB ∧
      (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card +
          (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card = 2 ∧
      pB + 1 = pA + (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card) ∧
    ((∃ j ∈ J, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j) ∨
      (∃ i ∈ Jb, F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i) ∨
      (J.card = 1 ∧ Jb.card = 1)) := by
  -- notation-free abbreviations
  have hθM := hθ.1
  have hJt : ∀ j ∈ J, j ≠ t := fun j hj h => hJ (h ▸ hj)
  have hJbb : ∀ i ∈ Jb, i ≠ b := fun i hi h => hJb (h ▸ hi)
  have hν' : rho Q.cs θ t z' = -z' := hν

  have hnuJ : ∀ j ∈ J, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ∈ J :=
    F59.ShapeAux.nu_mem Q.cs hω θ hθM htθ hJ he (by rw [← hz]; exact hν')
  have hevA : Even (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j)).card := by
    apply F59.ShapeAux.even_card_of_invol _ (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j))
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hnuJ x hx.1, ?_⟩
      rw [F59.ShapeAux.nu_nu Q.cs θ hθM hθ2 htθ (hJt x hx.1)]
      exact fun h => hx.2 h.symm
    · intro x hx
      exact F59.ShapeAux.nu_nu Q.cs θ hθM hθ2 htθ (hJt x (Finset.mem_filter.1 hx).1)
    · intro x hx
      exact (Finset.mem_filter.1 hx).2
  -- J is nonempty (z' ≠ 0)
  have hJne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hJe
    have h0 : z' = 0 := by rw [hz, hJe, Finset.sum_empty]
    have h3 : c' • ω b = 0 := by
      have h4 := congrArg (F16.CoxeterSystem.geometricRepresentation Q.cs π⁻¹) (hb.trans h0)
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at h4
    have h4 : ω b = 0 := (smul_eq_zero.1 h3).resolve_left hc'.ne'
    have h5 := hω b b
    rw [h4, map_zero, if_pos rfl] at h5
    exact zero_ne_one h5
  -- the B-side twist θ' = θ θ_op and -ρ_t = σ(h₀) θ'_*
  have hopinv : Function.Involutive (F16.opp Q.cs Set.univ) :=
    fun i => F59.BaseApi.opp_opp Q.cs Set.univ (Set.mem_univ i)
  let θ' : Equiv.Perm Q.B := (Function.Involutive.toPerm _ hopinv).trans θ
  have hθ'app : ∀ i, θ' i = θ (F16.opp Q.cs Set.univ i) := fun i => rfl
  have hθ'M : ∀ i i', Q.M (θ' i) (θ' i') = Q.M i i' := by
    intro i i'
    rw [hθ'app, hθ'app, hθM]
    exact (F13.Glue.opp_univ_involutive Q.cs).2 i i'
  have hneg := F59.ShapeAux.neg_rho Q.cs θ hθM θ' hθ'app t
  have hπb : F16.CoxeterSystem.geometricRepresentation Q.cs π (ω b) = c'⁻¹ • z' := by
    rw [← hb, map_smul, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
  have hyff : F16.CoxeterSystem.geometricRepresentation Q.cs
      (F16.longest Q.cs ({t}ᶜ : Set Q.B) * F16.longest Q.cs Set.univ)
      (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation Q.cs π (ω b))) =
      F16.CoxeterSystem.geometricRepresentation Q.cs π (ω b) := by
    rw [hneg, hπb, F59.BaseApi.rho_smul, hν', smul_neg, neg_neg]
  have hzff : F16.CoxeterSystem.geometricRepresentation Q.cs
      (F16.longest Q.cs ({t}ᶜ : Set Q.B) * F16.longest Q.cs Set.univ) (Finsupp.mapDomain θ' (ω t)) = -ω t := by
    rw [hneg, F59.BaseApi.rho_fundWt_self Q.cs hω θ hθM htθ]
  have hθ'b : θ' b = b := F59.ShapeAux.theta_fix Q.cs hω θ' hθ'M hc' hb (by rw [hneg, hν', neg_neg])

  obtain ⟨π', hπ', J', a, hbJ', ha, hzt, hcl, hact⟩ :=
    F59.Flat.forced_flat Q.cs hω θ' hθ'M (F16.longest Q.cs ({t}ᶜ : Set Q.B) * F16.longest Q.cs Set.univ) π b
      (ω t) hyff hzff
  have hgb : F16.CoxeterSystem.geometricRepresentation Q.cs (π⁻¹ * π') (ω b) = ω b :=
    (F59.BaseApi.fixer_fundWt Q.cs hω ({b} : Set Q.B) (π⁻¹ * π')).2 hπ' b (Set.mem_singleton b)
  have hπ'b : F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b) =
      F16.CoxeterSystem.geometricRepresentation Q.cs π (ω b) := by
    have h3 : π' = π * (π⁻¹ * π') := by group
    rw [h3, F16.Glue.geometricRepresentation_mul_apply, hgb]
  have hzt' : F16.CoxeterSystem.geometricRepresentation Q.cs π' (∑ j ∈ J', a j • omP Q.M ω b j) = ω t := by
    rw [map_sum]
    simp only [map_smul]
    exact hzt.symm
  have hs : F16.CoxeterSystem.geometricRepresentation Q.cs (π⁻¹ * π') (∑ j ∈ J', a j • omP Q.M ω b j) =
      ∑ i ∈ Jb, e' i • omP Q.M ω b i := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hzt', ← hy, F16.Glue.geometricRepresentation_inv_apply_apply]
  obtain ⟨hJ'eq, hs12⟩ := F59.ShapeAux.dom_uniq Q.cs hω hbJ' hJb ha he' hgb hs
  rw [hJ'eq] at hact hs12
  have hy' : F16.CoxeterSystem.geometricRepresentation Q.cs π' (∑ i ∈ Jb, e' i • omP Q.M ω b i) = ω t := by
    rw [← hs12, ← hJ'eq]
    exact hzt'
  have hb' : F16.CoxeterSystem.geometricRepresentation Q.cs π' (c' • ω b) = z' := by
    rw [map_smul, hπ'b, ← map_smul, hb]
  -- the two frames and their dual functionals
  let vA : Q.B → (Q.B →₀ ℝ) := fun i => if i = t then ω t else omP Q.M ω t i
  let φA : Q.B → (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := fun i => if i = t then
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) -
        ∑ j ∈ J, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot t) (omP Q.M ω t j) •
          F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j)
    else F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i)
  let v0 : Q.B → (Q.B →₀ ℝ) := fun i => if i = b then ω b else omP Q.M ω b i
  let φ0 : Q.B → (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := fun i => if i = b then
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot b) -
        ∑ j ∈ Jb, F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot b) (omP Q.M ω b j) •
          F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j)
    else F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i)
  let vB : Q.B → (Q.B →₀ ℝ) := fun i => F16.CoxeterSystem.geometricRepresentation Q.cs π' (v0 i)
  let ψ : Q.B → (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := fun i => φ0 i ∘ₗ F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹
  have hdA : ∀ i ∈ insert t J, ∀ j ∈ insert t J, φA i (vA j) = if i = j then 1 else 0 :=
    fun i hi j hj => F59.ShapeAux.dual_frame hω hJ vA (fun _ => rfl) φA (fun _ => rfl) hi hj
  have hd0 : ∀ i ∈ insert b Jb, ∀ j ∈ insert b Jb, φ0 i (v0 j) = if i = j then 1 else 0 :=
    fun i hi j hj => F59.ShapeAux.dual_frame hω hJb v0 (fun _ => rfl) φ0 (fun _ => rfl) hi hj
  have hφA : ∀ i j : ↥(insert t J), φA i (vA j) = if i = j then 1 else 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Subtype.mk.injEq]
    exact hdA i hi j hj
  have hψ : ∀ i j : ↥(insert b Jb), ψ i (vB j) = if i = j then 1 else 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Subtype.mk.injEq]
    show φ0 i (F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹
      (F16.CoxeterSystem.geometricRepresentation Q.cs π' (v0 j))) = _
    rw [F16.Glue.geometricRepresentation_inv_apply_apply]
    exact hd0 i hi j hj

  have hincl1 : ∀ i ∈ insert b Jb, ∀ k, k ∉ insert t J →
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k) (vB i) = 0 :=
    fun i hi k hk => F59.ShapeAux.incl Q.cs hω he' (c₂ := 1) hc' (hb'.trans hz) (by rw [one_smul]; exact hy') hk hi
  have hincl2 : ∀ i ∈ insert t J, ∀ k, k ∉ insert b Jb →
      F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot k)
        (F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹ (vA i)) = 0 :=
    fun i hi k hk => F59.ShapeAux.incl Q.cs hω he (c₁ := 1) (c₂ := c') one_pos
      (by rw [one_smul, ← hy', F16.Glue.geometricRepresentation_inv_apply_apply])
      (by rw [← hz, ← hb', F16.Glue.geometricRepresentation_inv_apply_apply]) hk hi
  have hSBA : Submodule.span ℝ (Set.range (fun i : ↥(insert b Jb) => vB i)) ≤
      Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact F59.ShapeAux.mem_span_frame Q.cs hω vA (fun _ => rfl) _ (fun k hk => hincl1 i i.2 k hk)
  have hSAB : Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i)) ≤
      Submodule.span ℝ (Set.range (fun i : ↥(insert b Jb) => vB i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h0' : F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹ (vA i) ∈
        Submodule.span ℝ (Set.range (fun j : ↥(insert b Jb) => v0 j)) :=
      F59.ShapeAux.mem_span_frame Q.cs hω v0 (fun _ => rfl) _ (fun k hk => hincl2 i i.2 k hk)
    have h1' := Submodule.apply_mem_span_image_of_mem_span
      (F16.CoxeterSystem.geometricRepresentation Q.cs π') h0'
    rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h1'
    have himg : (F16.CoxeterSystem.geometricRepresentation Q.cs π') ''
        Set.range (fun j : ↥(insert b Jb) => v0 j) = Set.range (fun j : ↥(insert b Jb) => vB j) := by
      rw [← Set.range_comp]
      rfl
    rw [himg] at h1'
    exact h1'
  have hspan := le_antisymm hSAB hSBA
  have hcard : J.card = Jb.card := by
    have h3 := F59.ShapeAux.card_eq_of_span_eq _ _ hφA _ _ hψ hspan
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_insert_of_notMem hJ,
      Finset.card_insert_of_notMem hJb] at h3
    omega

  let kL : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) :=
    (F16.CoxeterSystem.geometricRepresentation Q.cs (F16.longest Q.cs ({t}ᶜ : Set Q.B))) ∘ₗ
      Finsupp.lmapDomain ℝ ℝ θ
  have hkL : ∀ x, kL x = rho Q.cs θ t x := fun x => rfl
  have hkt : kL (ω t) = ω t := by rw [hkL]; exact F59.BaseApi.rho_fundWt_self Q.cs hω θ hθM htθ
  have hkj : ∀ j, j ≠ t → kL (omP Q.M ω t j) = -omP Q.M ω t (F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j)) :=
    fun j hj => by rw [hkL]; exact F59.BaseApi.rho_omP Q.cs hω θ hθM htθ hj
  have hvAt : vA t = ω t := if_pos rfl
  have hk : ∀ x ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i)),
      kL x ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i)) := by
    have h3 : Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i)) ≤
        (Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i))).comap kL := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      show kL (vA i) ∈ Submodule.span ℝ (Set.range (fun i : ↥(insert t J) => vA i))
      by_cases hit : i = t
      · have h4 : vA i = ω t := by rw [hit]; exact hvAt
        rw [h4, hkt, ← hvAt]
        exact Submodule.subset_span ⟨⟨t, Finset.mem_insert_self _ _⟩, rfl⟩
      · have hiJ : i ∈ J := (Finset.mem_insert.1 hi).resolve_left hit
        have h4 : vA i = omP Q.M ω t i := if_neg hit
        have hνJ := hnuJ i hiJ
        have h5 : vA (F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ i)) = omP Q.M ω t (F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ i)) :=
          if_neg (hJt _ hνJ)
        rw [h4, hkj i hit, ← h5]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨_, Finset.mem_insert_of_mem hνJ⟩, rfl⟩)
    exact fun x hx => h3 hx
  have htr := (F59.ShapeAux.trace_eq_sum_dual _ (fun i : ↥(insert t J) => vA i) (fun i => φA i) hφA rfl kL hk).symm.trans
    (F59.ShapeAux.trace_eq_sum_dual _ (fun i : ↥(insert b Jb) => vB i) (fun i => ψ i) hψ hspan.symm kL hk)
  have hLHS : ∑ i : ↥(insert t J), φA i (kL (vA i)) =
      1 - ((J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card : ℝ) := by
    rw [Finset.sum_coe_sort (insert t J) (fun i => φA i (kL (vA i))), Finset.sum_insert hJ]
    have h1 : φA t (kL (vA t)) = 1 := by
      rw [hvAt, hkt, ← hvAt, hdA t (Finset.mem_insert_self _ _) t (Finset.mem_insert_self _ _), if_pos rfl]
    have h2 : ∀ j ∈ J, φA j (kL (vA j)) =
        -(if F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j then (1 : ℝ) else 0) := by
      intro j hj
      have hjt := hJt j hj
      have hv : vA j = omP Q.M ω t j := if_neg hjt
      have hφ : φA j = F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot j) := if_neg hjt
      rw [hv, hkj j hjt, hφ, map_neg, F59.BaseApi.form_simpleRoot_omP hω hjt]
      by_cases h : F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j
      · rw [if_pos h.symm, if_pos h]
      · rw [if_neg (Ne.symm h), if_neg h]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, Finset.sum_boole]
    ring
  have hRHS : ∑ i : ↥(insert b Jb), ψ i (kL (vB i)) =
      ((Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card : ℝ) - 1 := by
    rw [Finset.sum_coe_sort (insert b Jb) (fun i => ψ i (kL (vB i))), Finset.sum_insert hJb]
    have hv0b : v0 b = ω b := if_pos rfl
    have h1 : ψ b (kL (vB b)) = -1 := by
      have hvb : vB b = F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b) := by
        show F16.CoxeterSystem.geometricRepresentation Q.cs π' (v0 b) = _
        rw [hv0b]
      have hkb : kL (F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b)) =
          -F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b) := by
        rw [hkL, hπ'b, hπb, F59.BaseApi.rho_smul, hν', smul_neg]
      rw [hvb, hkb, map_neg]
      show -(φ0 b (F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹
        (F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b)))) = -1
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, ← hv0b,
        hd0 b (Finset.mem_insert_self _ _) b (Finset.mem_insert_self _ _), if_pos rfl]
    have hfixb : F16.CoxeterSystem.geometricRepresentation Q.cs
        (F16.longest Q.cs ({t}ᶜ : Set Q.B) * F16.longest Q.cs Set.univ)
        (Finsupp.mapDomain θ' (F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs π' (ω b) := by
      rw [hπ'b]
      exact hyff
    have h2 : ∀ i ∈ Jb, ψ i (kL (vB i)) =
        (if F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i then (1 : ℝ) else 0) := by
      intro i hi
      have hib := hJbb i hi
      have hv : vB i = F16.CoxeterSystem.geometricRepresentation Q.cs π' (omP Q.M ω b i) := by
        show F16.CoxeterSystem.geometricRepresentation Q.cs π' (v0 i) = _
        rw [show v0 i = omP Q.M ω b i from if_neg hib]
      have hφ : φ0 i = F16.CoxeterMatrix.geometricForm Q.M (F16.simpleRoot i) := if_neg hib
      rw [hv]
      show φ0 i (F16.CoxeterSystem.geometricRepresentation Q.cs π'⁻¹
        (kL (F16.CoxeterSystem.geometricRepresentation Q.cs π' (omP Q.M ω b i)))) = _
      rw [hφ, F59.ShapeAux.diagB Q.cs hω hib θ' kL (fun x => by rw [hneg, neg_neg]; exact hkL x) (hact i hi) hfixb]
      -- [ι i = θ' i] ↔ [ι (θ' i) = i]
      have hiK : i ∈ ({b}ᶜ : Set Q.B) := hib
      have hθiK : θ' i ∈ ({b}ᶜ : Set Q.B) := by
        intro h3
        apply hib
        apply θ'.injective
        rw [hθ'b]
        exact h3
      have hiff : F16.opp Q.cs ({b}ᶜ : Set Q.B) i = θ' i ↔
          F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i := by
        rw [← hθ'app]
        constructor
        · intro h3
          rw [← h3, F59.BaseApi.opp_opp Q.cs _ hiK]
        · intro h3
          calc F16.opp Q.cs ({b}ᶜ : Set Q.B) i
              = F16.opp Q.cs ({b}ᶜ : Set Q.B) (F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ' i)) := by rw [h3]
            _ = θ' i := F59.BaseApi.opp_opp Q.cs _ hθiK
      by_cases h3 : F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i
      · rw [if_pos (hiff.2 h3), if_pos h3]
      · rw [if_neg (fun h4 => h3 (hiff.1 h4)), if_neg h3]
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_boole]
    ring
  rw [hLHS, hRHS] at htr

  have hA : (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card +
      (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j)).card = J.card :=
    Finset.card_filter_add_card_filter_not _
  have hB : (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card +
      (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i)).card = Jb.card :=
    Finset.card_filter_add_card_filter_not _
  have hf : (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card +
      (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card = 2 := by
    have h3 : ((J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card : ℝ) +
        ((Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) = i)).card : ℝ) = 2 := by
      linarith
    exact_mod_cast h3
  obtain ⟨pA, hpA⟩ := hevA
  have hJpos : 1 ≤ J.card := Finset.card_pos.2 hJne
  refine ⟨⟨pA, (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) = j)).card + pA - 1,
    by omega, by omega, hf, by omega⟩, ?_⟩
  by_cases h1 : ∃ j ∈ J, F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j
  · exact Or.inl h1
  by_cases h2 : ∃ i ∈ Jb, F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i
  · exact Or.inr (Or.inl h2)
  right
  right
  have hmA : (J.filter (fun j => F16.opp Q.cs ({t}ᶜ : Set Q.B) (θ j) ≠ j)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 (fun j hj hn => h1 ⟨j, hj, hn⟩))
  have hmB : (Jb.filter (fun i => F16.opp Q.cs ({b}ᶜ : Set Q.B) (θ (F16.opp Q.cs Set.univ i)) ≠ i)).card = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 (fun i hi hn => h2 ⟨i, hi, hn⟩))
  omega

end Exports

end F59.Shape
